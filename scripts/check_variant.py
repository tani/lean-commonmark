"""Change the ATX marker only in an isolated copy of the grammar."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

src = Path("CM/Transducer")
rows = (src / "CommonMark.td").read_text().splitlines()
for i, row in enumerate(rows):
    rule = json.loads(row)
    if rule[1] == "CM.BlockGrammar.openingRules":
        node = rule[5].index(["n", ord("#")])
        rule[5][node] = ["n", ord("@")]
        rows[i] = json.dumps(rule, ensure_ascii=False, separators=(",", ":"))
        break
else:
    raise SystemExit("missing heading rule")

with TemporaryDirectory(dir=".") as folder:
    root = Path(folder)
    (root / "CommonMark.td").write_text("\n".join(rows) + "\n")
    test = root / "Variant.lean"
    test.write_text((src / "CommonMark.lean").read_text() + """
open CM.Transducer
#guard (execute "@ title").trees == [.heading 1 [.text "title"]]
#guard (execute "# title").trees == [.para [.text "#", .text " title"]]
#guard (CM.Surface.parse "@ title").trees == [.para [.text "@", .text " title"]]
#guard (CM.Surface.parse "# title").trees == [.heading 1 [.text "title"]]
""")
    subprocess.run(["lake", "env", "lean", str(test)], check=True)
print("DSL variant | changing only the ATX terminal from # to @ changes both parses as expected")
