"""Fail unless the only `sorry`/`admit` in code are the deliberate ones in the Challenge.

The Challenge (comparator.json challenge_module, e.g. G3Face.Challenge -> G3Face/Challenge.lean)
states each compared theorem of comparator.json with one `sorry`, so both the file and the
expected count are read from comparator.json, not written here.
"""
import json, pathlib, re, sys

def code(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if depth == 0 and two == "--":
            j = text.find("\n", i); i = len(text) if j < 0 else j; continue
        if two == "/-": depth += 1; i += 2; continue
        if depth and two == "-/": depth -= 1; i += 2; continue
        if not depth: out.append(text[i])
        i += 1
    return "".join(out)

cfg = json.loads(pathlib.Path("comparator.json").read_text(encoding="utf-8"))
challenge = cfg["challenge_module"].replace(".", "/") + ".lean"
expected = len(cfg["theorem_names"])
hits = {}
for f in sorted(pathlib.Path(".").rglob("*.lean")):
    if ".lake" in f.parts: continue
    n = len(re.findall(r"\b(?:sorry|admit)\b", code(f.read_text(encoding="utf-8"))))
    if n: hits[str(f)] = n
print(hits, "expected", {challenge: expected})
sys.exit(0 if hits == {challenge: expected} else 1)
