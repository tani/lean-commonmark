"""Exercise the native synchronized codec without feeding the parser expected output."""
import json
from pathlib import Path
import subprocess


def run(args, data):
    proc = subprocess.run([".lake/build/bin/cmsync", *args], input=data, capture_output=True)
    if proc.returncode or proc.stderr:
        raise ValueError(f"cmsync {args!r} returned {proc.returncode}: {proc.stderr[:500]!r}")
    return proc.stdout


def batch(option, sources, ascii_only=False):
    data = b"".join(json.dumps(s, ensure_ascii=ascii_only).encode() + b"\n" for s in sources)
    lines = run([option], data).split(b"\n")
    if lines.pop() != b"" or len(lines) != len(sources):
        raise ValueError(f"wrong record count for {option}")
    return [json.loads(line) for line in lines]


def verify(s, record):
    cells, packets = record["cells"], record["packets"]
    if (len(cells) != len(s) or len(packets) != len(s) or
            any(c != ch or not role for ch, (c, role) in zip(s, cells))):
        raise ValueError(f"unaligned source or roles on {s!r}")
    if record["mode"] != "direct" or record["replay"] != [False] * len(s):
        raise ValueError(f"unexpected replay on {s!r}")
    stack = []
    filled = True
    for packet in packets:
        if len(packet) > 32 or (packet and not filled):
            raise ValueError(f"invalid packet sizes on {s!r}")
        filled = len(packet) == 32
        for kind, value in packet:
            if kind == "open":
                stack.append(value)
            elif kind == "close":
                if not stack or stack.pop() != value:
                    raise ValueError(f"mismatched edge on {s!r}")
            elif kind == "glyph":
                if len(value) != 1:
                    raise ValueError(f"invalid scalar on {s!r}")
            elif kind not in ("tag", "binding"):
                raise ValueError(f"unknown symbol {kind!r}")
    if stack:
        raise ValueError(f"unclosed edge on {s!r}")
    return sum(map(len, packets)) / max(1, len(s))


def main():
    spec = json.loads(Path("test/spec.json").read_text(encoding="utf-8"))
    if len(spec) != 652:
        raise ValueError("expected the 652 CommonMark examples")
    sources = [case["markdown"] for case in spec]
    for mode in ("--html-jsonl", "--direct-html-jsonl"):
        for case, html in zip(spec, batch(mode, sources)):
            if html != case["html"]:
                raise ValueError(f'{mode} differs on example {case["example"]}')
    extra = ["", "**α\x00🌍**\r\n*水*\r", "\u2028\U0001f9ea", r"\ud83c\udf0d", "[x]: url\n\n[x]"]
    records = batch("--full-jsonl", sources + extra)
    sizes = [verify(s, w) for s, w in zip(sources + extra, records)]
    if batch("--full-jsonl", extra, True) != records[len(spec):]:
        raise ValueError("ASCII escaped JSON and UTF-8 annotations disagree")
    compact = [{"mode": w["mode"], "cells": w["cells"]} for w in records]
    if batch("--jsonl", sources + extra) != compact:
        raise ValueError("compact and full annotations disagree")
    for i, s in enumerate(extra, start=len(spec)):
        if (json.loads(run([], s.encode())) != compact[i] or
                json.loads(run(["--full"], s.encode())) != records[i]):
            raise ValueError(f"single and batch annotations disagree on {s!r}")
    ratio = max(sizes[:len(spec)])
    print(f"Sync CLI | {len(spec)} exact HTML in both modes, {len(records)} direct records, "
          f"peak spec packet stream {ratio:.2f} symbols/scalar")


if __name__ == "__main__":
    main()
