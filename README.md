# Trinity-Infinity paper 4: the pure-strategy set on the face x₁ = 1 — Lean formalisation bundle (1)(2)(3)(4)(5)

Palomar Registry submission project (new registration, prepared
2026-12-22; a first submission on 2026-12-22 failed Palomar's
mechanical verification because the top-level module name
Challenge collided with a module of the same name in the
palomar-golden-window dependency, and the surface modules were
renamed to G3Face.Challenge and G3Face.Solution for a new
submission) for five results of Takuya Nemoto's
Trinity-Infinity paper 4, about the pure-strategy set `Q(δ)` on the
face `x₁ = 1` of the three-player game `G3` of the Trinity-Infinity
Series II paper (Figshare DOI 10.6084/m9.figshare.35050300, a
non-peer-reviewed preprint).

`Q(δ)` is *defined* as the greatest fixed point of the operator
`Φ(F) = ⋃_{a ∈ {0,1}²} G_a(F ∩ D ∩ [0,1]²)`, where
`G_a(y) = δy + (1-δ)a` and `D = {y | y₂ + y₃ ≥ 1/δ}` is player 1's
incentive constraint alone. The bundle proves:

- (1) the operator built from all three players' incentive
  constraints, and the operator of the source manuscript's
  §Setting in its conditional form (a player's constraint is
  imposed only when that player cooperates), both coincide with
  `Φ`;
- (2) `Q(δ) = ∅` for `δ < 1/2`;
- (3) `Q(δ) = {(1,1), (1,δ), (δ,1), (δ,δ)}` for `1/2 ≤ δ < 1/φ`;
- (4) the projection identity `u '' (Q(δ) ∩ D) = survivorS δ` in
  the golden window `1/φ < δ < 2/3`, where `survivorS` is the
  survivor set of the existing Palomar entry
  PALOMAR-2026-12-19-000318, declared in the Challenge with the
  same name and body as in that entry's Challenge (see below);
- (5) `[1/(2δ), 1]² ⊆ Q(δ)` for `3/4 ≤ δ < 1` (inclusion only;
  no statement about `volume (Q δ)` is made).

The APS/Abreu characterisation "the subgame-perfect equilibrium
payoff set equals the greatest fixed point of this operator" is
*not* proved here; it is the manuscript's claim, and `Q` is
defined as the gfp. See `formalization.yaml` for provenance,
automation disclosure and fidelity divergences.

## Layout

- `G3Face/Challenge.lean` (module `G3Face.Challenge`) — the
  auditable statement surface (the `TrinityFace` definitions and
  the nine bundle theorems with deliberate `sorry`s).
- `G3Face/Solution.lean` (module `G3Face.Solution`) — the same
  declarations, proved by delegation to the proof library along
  `rfl` transport lemmas.
- `TrinityFaceProof/Basic.lean`, `TrinityFaceProof/Main.lean`,
  `TrinityFaceProof/Projection.lean` — the proof library
  (foundation and items (2), (5); items (1), (3); item (4)).
- `TrinityFaceProof/GoldenWindowBridge.lean` — the existing
  entry's `Challenge.lean` (commit
  `345abc66773174983003db7726556238573c60a4`), copied verbatim,
  with proofs that its `GoldenWindow` definitions agree with the
  `GoldenWindowProof` library definitions used by the proof
  library. The `GoldenWindow` blocks of `G3Face/Challenge.lean`
  and `G3Face/Solution.lean` are byte-identical to it.
- The `GoldenWindowProof` library of the existing Palomar entry
  PALOMAR-2026-12-19-000318 (`golden-window-palomar`) is vendored
  in this repository (`GoldenWindowProof.lean` and
  `GoldenWindowProof/Basic.lean`), copied from commit
  `345abc66773174983003db7726556238573c60a4` of that repository
  (sha256 `61bea55bef118a7a9d235f5008b9ebcfa19b56d97cdff98a02bf0a3b37937ce2`
  and `04be41a8aaf625cf5716feda518871a049796665858521c61e4134f6fcb0449f`);
  the proof library uses its definitions, and the bridge module
  above proves they agree with the `GoldenWindow` definitions
  the Challenge compares. It was originally a `[[require]]`
  dependency; the second submission (2026-12-22, commit
  `c7be5c308d7c2807cecd3b3d4264786ca9c49456`) failed Palomar's
  mechanical verification because the canonical Challenge
  environment's search path contains only the Mathlib-family
  packages, not repository dependencies, and vendoring it did
  not change that (third submission). The Challenge therefore
  follows the existing entry's own form and imports only
  Mathlib.
- `comparator.json` — Comparator configuration: the nine bundle
  theorems, the fourteen Challenge definitions and the seven
  `GoldenWindow` definitions the item (4) statement rests on,
  permitted axioms `propext`, `Classical.choice`, `Quot.sound`.
- `AxiomCheck.lean` — `#print axioms` record for the nine
  Solution theorems (not a build target; run with
  `lake env lean AxiomCheck.lean`).

## Checking

```sh
lake exe cache get
lake build G3Face.Challenge G3Face.Solution
lake comparator
```

`lake build G3Face.Challenge G3Face.Solution` builds the library,
`G3Face.Challenge` (with its nine deliberate `sorry` warnings) and
`G3Face.Solution`.
`lake comparator` judges `G3Face.Solution` against
`G3Face.Challenge` in a sandbox:
same statements and definitions, no axioms beyond the three
standard ones, kernel replay.

Toolchain: `leanprover/lean4:v4.35.0-rc2` with the matching
Mathlib, pinned in `lean-toolchain` and `lake-manifest.json`.
Mathlib is the only `[[require]]` in `lakefile.toml`; the
`GoldenWindowProof` library is vendored. `.lake/` is not part of the
repository.

## What has and has not been checked

Checked by CI (`.github/workflows/build.yml`) on every push and pull
request:

- `lake build` of the libraries, `G3Face.Challenge` and
  `G3Face.Solution`;
- that the only `sorry`s in code are the deliberate ones in the
  Challenge that `comparator.json` names (`G3Face/Challenge.lean`),
  one per compared theorem;
- that each `GoldenWindow` definition compared in `comparator.json`
  has the same text in `G3Face/Challenge.lean`, in
  `G3Face/Solution.lean` and in the `Challenge.lean` of the existing
  entry at commit `345abc66773174983003db7726556238573c60a4`, fetched
  with a fixed sha256 (`.github/same_definitions.py`; its `--break`
  run changes each definition and removes one, and each change must
  fail);
- that `#print axioms` (`AxiomCheck.lean`) shows each compared
  theorem of Solution depending only on the permitted axioms of
  `comparator.json` (`propext`, `Classical.choice`, `Quot.sound`).

Not run in CI: `lake comparator`, the Palomar judge, which needs its
own sandbox.

Verified by Lean, from the stated definitions: the nine compared
theorems listed in `comparator.json`. Not verified here: the
characterisation of the subgame-perfect equilibrium payoff set as the
greatest fixed point `Q` (it is a definition here); the golden-window
payoff set `T_δ` itself; any statement about `volume (Q δ)`, so item
(5) is an inclusion only and the area results of paper 4 are not
formalised; and the survivor-set results of the existing entry, which
this bundle uses but does not re-prove.

Registration status: registered with the Palomar Registry as
PALOMAR-2026-12-23-000098, version 1, on 2026-12-23 (07:35 UTC), at
commit `617598cb8bd6580d7447a4f4492f6efc72363411`, as shown on the
submission page. The public entry is
<https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000098&version=1>;
read on 2026-12-23, it shows "Registered on 23 December 2026" and the
same commit. A Palomar registration records a proof replay; it is not a
peer review, and no human expert has reviewed the statements or the
proofs.

Archived with a DOI: the code at the registered commit and the
technical report in `report/` are deposited together at Figshare,
[10.6084/m9.figshare.35476471](https://doi.org/10.6084/m9.figshare.35476471)
(published 2026-12-23; item type Preprint; the report under CC BY 4.0,
the code under MIT). The MD5 of both files there matches the files
built here.

## Language models

The formalisation, the Challenge/Solution surface, the proof
libraries, `comparator.json`, `formalization.yaml` and the rest of
this README were made with the language model Muse (Meta), as
recorded under `automation` in `formalization.yaml`. Claude Code
(Anthropic) added the CI and its check scripts, `CITATION.cff`,
`codemeta.json`, `LICENSE`, the community files, and the sections
"What has and has not been checked", "Language models" and
"Repository apparatus" (2026-12-22, rewritten on 2026-12-23). No
language model is an author.

## Repository apparatus

- `.github/workflows/build.yml`, `.github/no_sorry.py`,
  `.github/same_definitions.py`, `.github/axioms.py`: the CI
  described above.
- `CITATION.cff`, `codemeta.json`: citation metadata.
- `report/g3-face-report.tex` and `report/g3-face-report.pdf`: a short technical report on the scope, assumptions and checks of the formalisation at the registered commit, written for deposit on Figshare with the code (CC BY 4.0).
- `SECURITY.md`, `CODE_OF_CONDUCT.md`, `SUPPORT.md`,
  `CONTRIBUTING.md`, `.github/pull_request_template.md`: the
  community files, copies of the canonical files kept in
  [cpsbvbng26-dotcom](https://github.com/cpsbvbng26-dotcom/cpsbvbng26-dotcom).

The surface files `Challenge.lean` and `Solution.lean` at the root,
left over from before the modules were renamed to `G3Face.Challenge`
and `G3Face.Solution` (commit `c7be5c3`), were removed on
2026-12-23. They were not built and nothing referred to them.

## Archive

Software Heritage archived this repository on 2026-12-23 at 02:52 UTC, at the operator's request (Save code now): snapshot
`swh:1:snp:ab950da2a7690fab99fbe7378839a81d22df5a8c`, with `main` at
`swh:1:rev:595dac7edbeb400b94a4201760399ad8cd08c8c0`. Later commits are not in this snapshot.
The archive preserves the code; it is not a review and not an index.

## Licence

MIT. See `LICENSE` at the repository root. Grounds: the author's standing rule
(decision 7) that implementations are MIT and prose is CC BY 4.0 —
the Lean code here is an implementation; and the
golden-window-palomar submission repository is likewise MIT, by
the author's decision of 2026-12-19.
