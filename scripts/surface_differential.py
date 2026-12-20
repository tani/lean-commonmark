"""Optional independent checks of the one-paragraph obstruction.

Use the same cmark 0.31.1 shared library and commonmark.js 0.31.2
installation as scripts/stress.py. The Lean proof uses neither.
"""
import itertools
import json
import sys

from stress import comparator, invoke, JS
from surface_cli import TOKENS, rounds, valid


def examples():
    for n in range(6):
        yield from itertools.product(range(len(TOKENS)), repeat=n)
    for n in [2, 4, 8, 16]:
        yield rounds(n, [(n, n)] * n)
        yield rounds(n, [(k, k) for k in range(n, 2*n)])
        yield rounds(n, [(n+1, n+1)] + [(n, n)] * (n-1))
        yield rounds(n, [(n, n)] * (n-1) + [(n, n-1)])


def passes(html):
    # Only the chosen chunks can occur. These contain no HTML, images,
    # or escaped asterisks/underscores. Unpaired markers stay literal.
    return not any(t in html for t in ["*", "_", "<a "])


def main(path):
    render = comparator(path)
    cases = list(examples())
    docs = [r"\." + "".join(TOKENS[op] for op in ops) + "z" for ops in cases]
    data = "".join(json.dumps(s) + "\n" for s in docs)
    js = invoke(["node", "-e", """
const dir = require("path").dirname(require.resolve("commonmark"));
const pkg = require("path").join(dir, "..", "package.json");
if (require(pkg).version !== "0.31.2") throw Error("expected commonmark.js 0.31.2");
""" + JS], data)
    lean = invoke([".lake/build/bin/surface", "--html-jsonl"], data)
    if len(js) != len(docs) or len(lean) != len(docs):
        raise ValueError("wrong number of HTML documents")
    exact = 0
    print(f"{len(docs)} programs, cmark 0.31.1, commonmark.js 0.31.2, Lean surface")
    failures = [0, 0, 0]
    for ops, src, a, b in zip(cases, docs, lean, js):
        c = render(src)
        exact += a == b == c
        for i, html in enumerate([a, b, c]):
            if passes(html) != valid(ops):
                failures[i] += 1
    print(f"Three-way HTML agreement {exact}/{len(cases)}")
    print("Predicate mismatches (Lean, JS, C)", *failures)
    if any(failures):
        raise ValueError("unexpected observation on a program")


if __name__ == "__main__":
    main(sys.argv[1])
