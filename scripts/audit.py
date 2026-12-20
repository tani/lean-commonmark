"""Check every requested #print axioms result against the Lean standard axioms."""
from pathlib import Path
import re
import subprocess
import sys


def main():
    source = Path("test/Audit.lean")
    wanted = re.findall(r"^#print axioms (\S+)$", source.read_text(), re.M)
    if not wanted or len(wanted) != len(set(wanted)):
        raise SystemExit("empty or duplicate declarations in audit")
    proc = subprocess.run(["lake", "env", "lean", str(source)],
                          stdout=subprocess.PIPE, text=True)
    sys.stdout.write(proc.stdout)
    proc.check_returncode()
    pattern = re.compile(r"^'([^']+)' (?:does not depend on any axioms"
                         r"|depends on axioms: \[([^\]]+)\])$", re.M)
    matches = pattern.findall(proc.stdout)
    if [name for name, _ in matches] != wanted:
        raise SystemExit("missing, unexpected or reordered axiom reports")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name, result in matches:
        extra = set(result.split(", ")) - allowed if result else set()
        if extra:
            raise SystemExit(f"unexpected axioms in {name}: {sorted(extra)}")
    print(f"Axiom audit | {len(matches)} declarations passed")


if __name__ == "__main__":
    main()
