"""Fail unless the only `sorry`/`admit` in code are the deliberate ones in Challenge.lean.

Challenge.lean states each compared theorem of comparator.json with one `sorry`,
so the expected count is read from comparator.json, not written here.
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

expected = len(json.loads(pathlib.Path("comparator.json").read_text(encoding="utf-8"))["theorem_names"])
hits = {}
for f in sorted(pathlib.Path(".").rglob("*.lean")):
    if ".lake" in f.parts: continue
    n = len(re.findall(r"\b(?:sorry|admit)\b", code(f.read_text(encoding="utf-8"))))
    if n: hits[str(f)] = n
print(hits, "expected", {"Challenge.lean": expected})
sys.exit(0 if hits == {"Challenge.lean": expected} else 1)
