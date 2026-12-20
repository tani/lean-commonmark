"""Black-box tests for the two finite-alphabet syntax outputs."""
import json
import subprocess


def tape(option, src):
    buf = subprocess.check_output([".lake/build/bin/cm", option], input=src.encode("utf-8"))
    word = json.loads(buf)
    header = ["s:" + c for c in src] + ["t:doc"]
    if word[:len(header)] != header:
        raise ValueError("source was normalized before encoding")
    return word[len(header):]


def project(word):
    table = {"c:(": "(", "c:)": ")", "c: ": "#"}
    return "".join(table.get(t, "") for t in word)


def main():
    for w in ["", "()", "(()())", "()" * 20, "(" * 25 + ")" * 25]:
        src = f"[x]: p{w}\n\n[x] [x] [x]"
        expanded = tape("--syntax", src)
        shared = tape("--shared-syntax", src)
        if project(expanded) != "#".join([w] * 3):
            raise ValueError("wrong Dyck projection")
        if project(shared) != "##" or shared.count("t:link") != 3:
            raise ValueError("wrong shared body")
    for w in ["(", ")", ")(", "())("]:
        src = f"[x]: p{w}\n\n[x] [x] [x]"
        if tape("--syntax", src).count("t:para") != 2:
            raise ValueError("wrong malformed destination result")
    for mode in ["--syntax", "--shared-syntax"]:
        tape(mode, "λ\0🌏\r\n**a**\r")
    print("Syntax CLI | 5 positive triples, 4 malformed destinations, 2 input-preservation checks")


if __name__ == "__main__":
    main()
