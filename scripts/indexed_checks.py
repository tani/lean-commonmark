#!/usr/bin/env python3
"""Regression checks for the indexed grammar. Run from the project root.

    python3 scripts/indexed_checks.py
    python3 scripts/indexed_checks.py --exe .lake/build/bin/indexed_checks

No external Markdown library is used. The baseline is the Lean attribute
grammar, so these checks measure compatibility rather than spec conformance.
"""

import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
import random
import subprocess
import sys


def cases():
    blanks = ["", " ", "  ", "   ", "    ", "\t", " \t", "\t \t"]
    markers = ["> ", ">", "- ", "+ ", "* ", "1. ", "2) ", "009. ", "0. ", "1.\t", "-\t"]
    terms = ["", "\n", "\r", "\r\n"]
    for b, end, m in product(blanks, terms, blanks):
        yield "blank", b + end + m + end
    for n, b, l, r in product(range(9), blanks, ["", "abc", "*語*", "#"], ["", " #"]):
        yield "heading", b + "#" * n + " " + l + r + "\nnext"
    for first, second, mark in product(
        markers, markers, ["-", "---", "=", "==", "- - -"]
    ):
        yield "setext", first + "α\n" + second + mark + "\ntrial\n"
    for x, y, z in product(markers, repeat=3):
        yield "lazy", x + y + z + "outer\ncontinuation\n" + x + "tail\n"
    for outer, inner, tab in product(markers, markers, ["\t", " \t", "   ", "     "]):
        yield (
            "tab",
            outer + "a\n\n" + tab + inner + "b\n" + tab + "\tc\n\n" + outer + "d",
        )
    for n, marker, indent in product([3, 4, 7, 13], ["~", "`"], blanks):
        for m, k in product([0, n - 1, n, n + 1], [n - 1, n, n + 1]):
            for pattern in ["", "> ", "- "]:
                body = pattern if pattern != "- " else "  "
                yield (
                    "block-fence",
                    "\n".join(
                        [
                            pattern + indent + marker * n + "lang",
                            body + "x",
                            body + marker * m,
                            body + marker * k + " ",
                            "tail",
                        ]
                    ),
                )
    for n, m, left, right in product(
        range(1, 7), range(8), ["é ", "[a] ", "\\", "b*"], [" *", "", "\nend"]
    ):
        yield "span", left + "`" * n + " a " + "`" * m + " b " + "`" * n + right
    for lead, eol, title in product(
        markers, terms[1:], ["", ' "ok"', " '漢字'", " (word)"]
    ):
        yield (
            "reference",
            eol.join([lead + "[α][Id]", "", "[id]: /u" + title, "[id]: /v", "> [ID]"]),
        )
    for outer, inner, eol in product(
        markers,
        [
            "<pre>\n\n<tag>",
            "<script>",
            "<div>",
            "<x a='>'>",
            "<!--",
            "<?x",
            "<![CDATA[",
            "<!DOCTYPE html>",
        ],
        terms[1:],
    ):
        yield (
            "raw",
            eol.join([outer + inner, "a & b", "</script>", "", "## heading", ""]),
        )
    for n in [8, 16, 32, 64]:
        for x in [">", "> ", "- ", "1. ", "0) ", "> - "]:
            yield "deep", x * n + "item\ncontinuation\n\n" + x * (n // 2) + "end"
    yield "nul", "a\x00b\r\n> c\x00d"
    rng = random.Random(902141)
    atoms = [
        "α",
        "日本語",
        "A",
        "💀",
        " ",
        "\t",
        "-",
        "*",
        "_",
        "_a_",
        "*b",
        "``",
        "\\",
        "\x00",
        "[r]",
        "[r]: <q>",
        "![](",
        "[link](u)",
        "&lt;",
        "<a@b.co>",
        "</x>",
        "1)",
        "~~~",
        "===",
    ]
    for _ in range(1200):
        lines = []
        for _ in range(rng.randint(1, 6)):
            lead = "".join(rng.choices(blanks + markers, k=rng.randint(0, 3)))
            line = lead + "".join(rng.choices(atoms, k=rng.randint(0, 8)))
            lines.append(line + rng.choice(terms))
        yield "mixed", "".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--exe", help="Use a previously built test.IndexedCheck executable"
    )
    parser.add_argument(
        "--group", action="append", help="Include only this family (repeatable)"
    )
    parser.add_argument(
        "--emit", action="store_true", help="Print generated JSONL only"
    )
    args = parser.parse_args()
    seen = {
        item["markdown"]
        for item in json.loads(Path("test/spec.json").read_text(encoding="utf-8"))
    }
    tests = []
    groups = Counter()
    for group, src in cases():
        if src in seen:
            continue
        seen.add(src)
        if args.group and group not in args.group:
            continue
        groups[group] += 1
        tests.append(
            json.dumps({"group": group, "src": src}, ensure_ascii=False) + "\n"
        )
    if not tests:
        parser.error("No matching tests")
    data = "".join(tests).encode("utf-8")
    if args.emit:
        sys.stdout.buffer.write(data)
        return 0
    if not args.exe:
        subprocess.run(["lake", "build", "indexed_checks"], check=True)
        args.exe = ".lake/build/bin/indexed_checks"
    print("Unique inputs excluding spec.json", dict(groups), flush=True)
    return subprocess.run([args.exe], input=data).returncode


if __name__ == "__main__":
    sys.exit(main())
