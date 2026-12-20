"""Cross-check the native syntax CLI from Markdown source alone."""
import itertools
import json
from pathlib import Path
import subprocess


def batch(option, sources, ascii_only=False):
    data = b"".join(json.dumps(s, ensure_ascii=ascii_only).encode() + b"\n" for s in sources)
    proc = subprocess.run([".lake/build/bin/surface", option], input=data,
                          capture_output=True, check=True)
    if proc.stderr:
        raise ValueError(proc.stderr[:500])
    lines = proc.stdout.split(b"\n")
    if lines.pop() != b"" or len(lines) != len(sources):
        raise ValueError(f"wrong record count for {option}")
    for s, line in zip(sources, lines):
        result = json.loads(line)
        if option == "--jsonl":
            verify(s, result)
        yield result


def verify(s, word):
    if not isinstance(word, list) or "".join(x for x in word if len(x) == 1) != s:
        raise ValueError(f"source mismatch {s!r}")
    stack = []
    for item in word:
        if len(item) == 1:
            continue
        if not item.startswith("<") or not item.endswith(">"):
            raise ValueError(f"invalid tag {item!r}")
        if item.startswith("</"):
            if not stack or stack.pop() != item[2:-1]:
                raise ValueError(f"unbalanced tags on {s!r}: {word!r}")
        else:
            stack.append(item[1:-1])
    if stack:
        raise ValueError(f"unclosed tag on {s!r}")


TOKENS = [r"*a\.", r"_a\.", r"a*\.", r"a_\.", r"[\.", r"]\.", r"](p)\."]
REJECT = {"<stray>", "<link>", "<image>", "<refImage>", "<reference>"}


def valid(ops):
    stack, n = [], 0
    for op in ops:
        if op < 2:
            stack.append(op)
        elif op < 4:
            if not stack or stack.pop() != op - 2:
                return False
        elif op == 4:
            n += 1
        elif op == 5:
            n = max(0, n - 1)
        elif n:
            return False
    return not stack


def check_programs(cases):
    programs = [r"\." + "".join(TOKENS[op] for op in ops) + "z" for ops in cases]
    accepted = 0
    for ops, word in zip(cases, batch("--jsonl", programs)):
        ok = REJECT.isdisjoint(word)
        if ok != valid(ops):
            raise ValueError(f"machine mismatch {ops!r}: {word!r}")
        accepted += ok
    return accepted


def rounds(n, widths):
    ops = [0, 4] * n
    for k, m in widths:
        ops += [2] + [5, 1] * k + [6] + [3, 4] * m
    return ops


def main():
    spec = json.loads(Path("test/spec.json").read_text(encoding="utf-8"))
    sources = [case["markdown"] for case in spec]
    if len(spec) != 652 or list(batch("--html-jsonl", sources)) != [c["html"] for c in spec]:
        raise ValueError("HTML differs from the official examples")
    extra = ["", "α\x00🌍\r\n*水*\r", "<para></para>🧪\u2028", r"\ud83c\udf0d", "[x]: url\n\n[x]"]
    words = list(batch("--jsonl", sources + extra))
    if list(batch("--jsonl", extra, True)) != words[-len(extra):]:
        raise ValueError("ASCII escaped JSON and UTF-8 annotations disagree")
    print(f"Surface CLI | {len(spec)} exact HTML, {len(spec)+len(extra)} source and tag checks")
    accepted, count = 0, 0
    for size in range(6):
        cases = list(itertools.product(range(7), repeat=size))
        count += len(cases)
        accepted += check_programs(cases)
    wide = []
    for n in [2, 4, 8, 16]:
        wide += [rounds(n, [(n, n)] * n),
                 rounds(n, [(k, k) for k in range(n, 2*n)]),
                 rounds(n, [(n+1, n+1)] + [(n, n)] * (n-1)),
                 rounds(n, [(n, n)] * (n-1) + [(n, n-1)])]
    if check_programs(wide) != len(wide) // 2:
        raise ValueError("unexpected accepted round count")
    print(f"Machine | {count} programs of length ≤ 5, {accepted} accepted, {len(wide)} longer checks")
    fences, expected = [], []
    for n in [3, 4, 7, 13]:
        for ms in [[], [0], [n-1]*n, [n], [1, n+1], [n-1, n, 0], [0, 1, n-1]]:
            fences.append("~"*n + "\n" + "".join("~"*m + "\n" for m in ms) + "x\n")
            expected.append(all(m < n for m in ms))
    for src, ok, word in zip(fences, expected, batch("--jsonl", fences)):
        if (word == ["<codeBlock>", *src, "</codeBlock>"]) != ok:
            raise ValueError(f"fence mismatch {src!r}: {word!r}")
    print(f"Surface fences | {len(fences)} checks")


if __name__ == "__main__":
    main()
