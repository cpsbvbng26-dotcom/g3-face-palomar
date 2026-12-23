"""Fail unless each GoldenWindow definition that comparator.json compares has the same text
in G3Face/Challenge.lean, in G3Face/Solution.lean and in the Challenge.lean of the existing
Palomar entry PALOMAR-2026-12-19-000318 (golden-window-palomar, commit 345abc6), whose
sha256 is fixed here.

A definition is the line that declares it and the lines after it, up to a blank line, a
doc comment or the next declaration. Runs of whitespace count as one space.
`--break` changes each definition in turn, removes one, and checks that each change fails.
"""
import hashlib, json, pathlib, re, sys, urllib.request

REF_URL = ("https://raw.githubusercontent.com/cpsbvbng26-dotcom/golden-window-palomar/"
           "345abc66773174983003db7726556238573c60a4/Challenge.lean")
REF_SHA256 = "09c6e6e983e01927c11e9924070ab7d86e610f2b8353129093a2c6ed80975edf"
TARGETS = ["G3Face/Challenge.lean", "G3Face/Solution.lean"]
START = re.compile(r"^(?:noncomputable\s+)?(?:abbrev|def)\s+(\S+)")


def definitions(text):
    out, lines, i = {}, text.splitlines(), 0
    while i < len(lines):
        m = START.match(lines[i])
        if not m:
            i += 1
            continue
        body = [lines[i]]
        i += 1
        while i < len(lines) and lines[i].strip() and not lines[i].lstrip().startswith("/-") and not START.match(lines[i]):
            body.append(lines[i])
            i += 1
        out.setdefault(m.group(1), []).append(" ".join(" ".join(body).split()))
    return out


def problems(ref, files, names):
    bad, want = [], definitions(ref)
    for n in names:
        if len(want.get(n, [])) != 1:
            bad.append(f"reference: {n} is declared {len(want.get(n, []))} times")
            continue
        for path, text in files.items():
            got = definitions(text).get(n, [])
            if got != want[n]:
                bad.append(f"{path}: {n} differs from the existing entry" if got else f"{path}: {n} is missing")
    return bad


def main():
    cfg = json.loads(pathlib.Path("comparator.json").read_text(encoding="utf-8"))
    names = [n.split(".", 1)[1] for n in cfg["definition_names"] if n.startswith("GoldenWindow.")]
    raw = urllib.request.urlopen(REF_URL, timeout=60).read()
    if hashlib.sha256(raw).hexdigest() != REF_SHA256:
        print("reference: sha256 differs from the fixed value")
        return 1
    ref = raw.decode("utf-8")
    files = {p: pathlib.Path(p).read_text(encoding="utf-8") for p in TARGETS}
    if not names:
        print("comparator.json names no GoldenWindow definition")
        return 1
    if "--break" in sys.argv:
        caught = []
        for n in names:
            for p in TARGETS:
                (decl,) = [l for l in files[p].splitlines() if START.match(l) and START.match(l).group(1) == n]
                changed = dict(files, **{p: files[p].replace(decl, decl + " + 0", 1)})
                caught.append(bool(problems(ref, changed, names)))
        gone = dict(files, **{TARGETS[0]: re.sub(r"(?m)^(noncomputable\s+)?def\s+window\b", "def window_gone", files[TARGETS[0]])})
        caught.append(bool(problems(ref, gone, names)))
        print(f"break: {sum(caught)} of {len(caught)} changes caught")
        return 0 if all(caught) else 1
    bad = problems(ref, files, names)
    for b in bad:
        print(b)
    print(f"{len(names)} GoldenWindow definitions compared in {len(TARGETS)} files: " + ("FAIL" if bad else "OK"))
    return 1 if bad else 0


sys.exit(main())
