"""Check the output of `lake env lean AxiomCheck.lean` against comparator.json.

Every theorem in comparator.json's theorem_names must be printed exactly once,
and each must depend on exactly the permitted_axioms of comparator.json, no more.
"""
import json, pathlib, re, sys

cfg = json.loads(pathlib.Path("comparator.json").read_text(encoding="utf-8"))
want, allowed = cfg["theorem_names"], set(cfg["permitted_axioms"])
out = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
found = {}
for name, axioms in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", out, re.M):
    found.setdefault(name, []).append({a.strip() for a in axioms.split(",") if a.strip()})
bad = []
for name in want:
    if len(found.get(name, [])) != 1:
        bad.append("%s: printed %d times" % (name, len(found.get(name, []))))
    elif not found[name][0] <= allowed:
        bad.append("%s: extra axioms %s" % (name, sorted(found[name][0] - allowed)))
extra = sorted(set(found) - set(want))
print("theorems checked:", len(want), "| printed but not compared:", extra)
for b in bad: print("FAIL", b)
sys.exit(1 if bad else 0)
