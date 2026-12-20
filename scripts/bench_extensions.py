"""Paired native-CLI measurements, including startup and JSON I/O."""
import argparse
import json
from pathlib import Path
import resource
from statistics import median
import subprocess
import time


def cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", required=True)
    parser.add_argument("--candidate", default=".lake/build/bin/cm")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--surface", action="store_true",
                      help="use --html-jsonl on the candidate surface executable")
    mode.add_argument("--sync", action="store_true",
                      help="compare surface --html-jsonl to cmsync --direct-html-jsonl")
    parser.add_argument("--pairs", type=int, default=9)
    parser.add_argument("--cycles", type=int, default=3)
    args = parser.parse_args()
    if min(args.pairs, args.cycles) < 1:
        parser.error("positive pairs and cycles required")
    spec = json.loads(Path("test/spec.json").read_text(encoding="utf-8"))
    if [e["example"] for e in spec] != list(range(1, 653)):
        raise ValueError("Expected CommonMark 0.31.2")
    payload = "".join(json.dumps(e["markdown"], ensure_ascii=False) + "\n"
                      for e in spec).encode() * args.cycles
    expected = [e["html"] for e in spec] * args.cycles

    def measure(command):
        start_cpu, start_wall = cpu(), time.monotonic()
        buf = subprocess.check_output(command, input=payload)
        row = (cpu() - start_cpu, time.monotonic() - start_wall)
        lines = buf.split(b"\n")
        if lines[-1] or [json.loads(line) for line in lines[:-1]] != expected:
            raise ValueError(f"output mismatch from {command}")
        return row

    binaries = [[args.baseline, "--jsonl"],
                [args.candidate, "--html-jsonl" if args.surface else "--jsonl"]]
    if args.sync:
        binaries = [[args.baseline, "--html-jsonl"], [args.candidate, "--direct-html-jsonl"]]
        print("A  surface --html-jsonl (syntax, interpretation and HTML)")
        print("B  cmsync --direct-html-jsonl (also emits cells in memory and decodes the tree)")
    samples = [[], []]
    for binary in binaries:
        measure(binary)
    print(f"one warm-up each; {args.pairs} alternating pairs; "
          f"{len(expected)} documents per process; all HTML verified")
    print("pair  order   base_cpu_s  new_cpu_s  base_wall_s new_wall_s")
    for pair in range(args.pairs):
        order = [pair % 2, 1 - pair % 2]
        for i in order:
            samples[i].append(measure(binaries[i]))
        ((b, wb), (n, wn)) = [rows[-1] for rows in samples]
        print(f"{pair+1:4}  {''.join('AB'[i] for i in order):>5} "
              f"{b:12.6f} {n:10.6f} {wb:12.6f} {wn:10.6f}")
    for index, name in enumerate(["CPU", "wall"]):
        b, n = [median(row[index] for row in rows) for rows in samples]
        print(f"{name} median: {b:.6f} -> {n:.6f} s ({(n/b-1)*100:+.1f}%)")


if __name__ == "__main__":
    main()
