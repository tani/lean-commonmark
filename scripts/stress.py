#!/usr/bin/env python3
"""Exploratory three-way differential, no oracle or acceptance threshold.
Pass a path to cmark 0.31.1's shared library. Requires CPython, node with
commonmark@0.31.2 on NODE_PATH, and the native Lean executable.
"""

import ctypes as ct
import json
import random
import subprocess
import sys


def inlines():
    r = random.Random(405)
    gs = [
        [
            "*",
            "**",
            "***",
            "****",
            "*****",
            "_",
            "__",
            "____",
            "-",
            "a",
            " ",
            ".",
            "(foo)",
            "b",
            "\u00a0",
            "💀",
            "−",
            "<b>",
        ],
        [
            "[",
            "![",
            "]",
            "[r]",
            "[]",
            "](url)",
            r"\]",
            r"\[",
            " ",
            "a",
            "[foo]",
            "b",
            r"\*",
            "*",
            "`",
            "<u>",
            "<https://www.example.org>",
        ],
        [
            "`",
            "``",
            r"\`",
            r"\ ",
            r"\*",
            "a",
            "b",
            " ",
            "   ",
            "  \n",
            " \t\n",
            "\t",
            "\t  ",
            "\n ",
            "\n  ",
            " \n",
            "\\\n",
            "&amp;",
            "***",
            "*",
            "__",
            "💀",
            "&#39;",
        ],
    ]
    return [
        (
            "a"
            + "".join(r.choices(g, k=r.randint(3, 19)))
            + "b\n\n[r]: /r\n[foo]: /foo\n"
        )
        for g in gs
        for _ in range(3000)
    ]


def lexical():
    r = random.Random(735)
    gs = [
        [
            "<",
            ">",
            "<a",
            "<b",
            "<l-foo",
            "/",
            "/>",
            "/>",
            "/ >",
            " ",
            ",",
            "foo",
            "bar",
            "qux",
            "b",
            "_",
            "=",
            "-",
            "_",
            "\t",
            "\n",
            '"',
            '"v"',
            '\\"',
            "'v'",
            "\\",
            "&amp;",
        ],
        [
            "\\",
            "<&;>",
            ">",
            "<",
            "foo",
            "\\>",
            "\\<",
            '\\"',
            "\\(",
            "\\)",
            "(",
            ")",
            "a",
            "\t",
            "\n",
            " ",
            "&amp;",
            "_",
            "<url>",
            "!",
            ":",
            "/",
            '"foo"',
            ' "bar"',
            " (bar)",
        ],
        [
            "http",
            "a",
            "-",
            "%",
            "%20",
            "%2",
            "<",
            ">",
            "&",
            ";",
            "&amp;",
            "\\",
            "\\+",
            "-",
            "_",
            "é",
            "1",
            "o",
            "-",
            ":",
            "/",
            "+",
            "@",
            "x.y",
            "foo",
            "\t",
            " ",
            ".",
            "\n",
        ],
        [
            "foo",
            "\t",
            "a",
            "  ",
            " ",
            "\n",
            "\\n",
            "\\",
            "(",
            "\\(",
            "\\)",
            "!",
            r"\!",
            r"\[",
            r"\]",
            "]",
            "[",
            "a",
            "b",
            "/",
        ],
    ]

    def wrap(i, s):
        return [
            f"a <{s}> tail\n",
            f"a [txt]({s}) tail\n",
            f"a <{s}> tail\n",
            f'a [txt][{s}]\n\n[{s}]: /url "ok"\n',
        ][i]

    ts = [
        (i, wrap(i, "".join(r.choices(g, k=r.randint(1, 12)))))
        for i, g in enumerate(gs)
        for _ in range(2000)
    ]
    return [s for _, s in ts]


def invoke(command, data):
    raw = subprocess.run(command, input=data.encode(), capture_output=True, check=True)
    return [json.loads(line) for line in raw.stdout.decode().split("\n") if line]


JS = r"""
const cm = require('commonmark');
const parser = new cm.Parser(), writer = new cm.HtmlRenderer();
const data = require("fs").readFileSync(0,"utf8").trim().split("\n");
for (const line of data) console.log(JSON.stringify(writer.render(parser.parse(JSON.parse(line)))));
"""


def comparator(libpath):
    cm = ct.CDLL(libpath)
    cm.cmark_version_string.restype = ct.c_char_p
    assert cm.cmark_version_string() == b"0.31.1"
    render = cm.cmark_markdown_to_html
    render.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_int]
    render.restype = ct.c_void_p
    free = ct.CDLL(None).free
    free.argtypes = [ct.c_void_p]
    free.restype = None

    def html(s):
        buf = s.encode()
        p = render(buf, len(buf), 1 << 17)  # CMARK_OPT_UNSAFE for the raw HTML examples
        if not p:
            raise MemoryError
        try:
            return ct.string_at(p).decode()
        finally:
            free(p)

    return html


if __name__ == "__main__":
    render = comparator(sys.argv[1])
    blocks = json.loads(subprocess.check_output(["node", "scripts/block-cases.cjs"]))
    for name, docs in [
        ("block", blocks),
        ("inline", inlines()),
        ("lexical", lexical()),
    ]:
        data = "".join(json.dumps(s, ensure_ascii=False) + "\n" for s in docs)
        lean = invoke([".lake/build/bin/cm", "--jsonl"], data)
        js = invoke(["node", "-e", JS], data)
        assert len(lean) == len(js) == len(docs)
        counts = dict(both=0, c_only=0, js_only=0, neither_agree=0, all_differ=0)
        for i, (src, a, b) in enumerate(zip(docs, lean, js)):
            c = render(src)
            key = (
                "both"
                if a == b == c
                else "c_only"
                if a == c
                else "js_only"
                if a == b
                else "neither_agree"
                if b == c
                else "all_differ"
            )
            counts[key] += 1
            if key != "both" and "--all" in sys.argv:
                print(
                    json.dumps(
                        dict(group=name, i=i, src=src, lean=a, js=b, c=c, outcome=key),
                        ensure_ascii=False,
                    )
                )
        print(name, len(docs), counts, file=sys.stderr)
