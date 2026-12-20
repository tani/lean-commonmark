"""Black-box regression check. Only Markdown is sent to cm --jsonl."""
import hashlib
import json
import subprocess
import sys
from pathlib import Path


def digest(src):
    return hashlib.sha256(src.encode("utf-8")).hexdigest()


def main():
    spec = json.loads(Path("test/spec.json").read_text(encoding="utf-8"))
    if [e["example"] for e in spec] != list(range(1, 653)):
        raise ValueError("Expected the 652 examples of spec 0.31.2 in order")
    feed = "".join(json.dumps(e["markdown"], ensure_ascii=False) + "\n" for e in spec)
    out = subprocess.check_output([".lake/build/bin/cm", "--jsonl"], input=feed.encode())
    rows = out.decode("utf-8").split("\n")
    if len(rows) != len(spec) + 1 or rows[-1]:
        raise ValueError("Malformed response")
    matches = 0
    for e, response in zip(spec, rows):
        html = json.loads(response)
        passed = html == e["html"]
        matches += int(passed)
        record = dict(example=e["example"], section=e["section"], passed=passed,
                      input_sha256=digest(e["markdown"]), actual_sha256=digest(html),
                      expected_sha256=digest(e["html"]))
        if not passed:
            record["actual"] = html
        print(json.dumps(record, ensure_ascii=False))
    print(f"cm --jsonl | {matches}/{len(spec)} exact HTML strings", file=sys.stderr)
    return int(matches != len(spec))


if __name__ == "__main__":
    sys.exit(main())
