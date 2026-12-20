"""Check the direct grammar route in Lean 4.19's generated C."""
from pathlib import Path
import re

ir = Path(".lake/build/ir")
grammar = (ir / "CM/Transducer/CommonMark.c").read_text()
for name in ("Whole_References_dispatch", "Whole_Deferred_step", "Surface_Pending_resolve",
             "normalize", "Whole_References_extract", "Surface_presence", "Surface_tree"):
    symbol = f"l_CM_Transducer_Generated_CM_{name}"
    if not re.search(rf"^LEAN_EXPORT .*? {symbol}\(.*\) \{{", grammar, re.M):
        raise SystemExit(f"missing executable production {name}")
# Standard library specializations can contain a CM source location in
# their suffix. Check the defining namespace of the function itself.
external = set(re.findall(r"\bl_(?:__private_)?CM_(?!Transducer_)\w+", grammar))
if external:
    raise SystemExit(f"unexpected CM calls in generated grammar: {sorted(external)}")
for mod in ("Main", "SurfaceMain", "SyncMain", "Test"):
    code = (ir / f"{mod}.c").read_text()
    if "l_CM_Transducer_grammar" not in code or "l_CM_Transducer_Flow_denote___rarg(" not in code:
        raise SystemExit(f"{mod} does not evaluate the DSL")
print("DSL native | 7 generated control/entry functions, 4 clients evaluate grammar, no legacy CM calls")
