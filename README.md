# Trinity-Infinity paper 4: the pure-strategy set on the face x₁ = 1 — Lean formalisation bundle (1)(2)(3)(4)(5)

Palomar Registry submission project (new registration, prepared
2026-12-22; not yet submitted) for five results of Takuya Nemoto's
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
  PALOMAR-2026-12-19-000318, imported from that entry's repository
  at a pinned commit (see below), not redefined here;
- (5) `[1/(2δ), 1]² ⊆ Q(δ)` for `3/4 ≤ δ < 1` (inclusion only;
  no statement about `volume (Q δ)` is made).

The APS/Abreu characterisation "the subgame-perfect equilibrium
payoff set equals the greatest fixed point of this operator" is
*not* proved here; it is the manuscript's claim, and `Q` is
defined as the gfp. See `formalization.yaml` for provenance,
automation disclosure and fidelity divergences.

## Layout

- `Challenge.lean` — the auditable statement surface (the
  `TrinityFace` definitions and the nine bundle theorems with
  deliberate `sorry`s).
- `Solution.lean` — the same declarations, proved by delegation to
  the proof library along `rfl` transport lemmas.
- `TrinityFaceProof/Basic.lean`, `TrinityFaceProof/Main.lean`,
  `TrinityFaceProof/Projection.lean` — the proof library
  (foundation and items (2), (5); items (1), (3); item (4)).
- The `GoldenWindowProof` library of the existing Palomar entry
  PALOMAR-2026-12-19-000318 (`golden-window-palomar`) is a pinned
  dependency (`[[require]]` in `lakefile.toml`, commit
  `345abc66773174983003db7726556238573c60a4`, recorded in
  `lake-manifest.json`); its `survivorS`, `φ`, `X`, `L`, `R`, `T`
  and `window` definitions are imported, not copied or redefined.
- `comparator.json` — Comparator configuration: the nine bundle
  theorems, the fourteen Challenge definitions and the seven
  imported `GoldenWindowProof` definitions the item (4) statement
  rests on, permitted axioms `propext`, `Classical.choice`,
  `Quot.sound`.
- `AxiomCheck.lean` — `#print axioms` record for the nine
  Solution theorems (not a build target; run with
  `lake env lean AxiomCheck.lean`).

## Checking

```sh
lake exe cache get
lake build Challenge Solution
lake comparator
```

`lake build Challenge Solution` builds the library, Challenge
(with its nine deliberate `sorry` warnings) and Solution.
`lake comparator` judges Solution against Challenge in a sandbox:
same statements and definitions, no axioms beyond the three
standard ones, kernel replay.

Toolchain: `leanprover/lean4:v4.35.0-rc2` with the matching
Mathlib, pinned in `lean-toolchain` and `lake-manifest.json`.
Dependencies are resolved through the `[[require]]` in
`lakefile.toml`; `.lake/` is not part of the repository.

## What has and has not been checked

Checked by CI (`.github/workflows/build.yml`) on every push and pull
request: `lake build` of the library, Challenge and Solution; that the
only `sorry`s in code are the deliberate ones in `Challenge.lean`, one
per compared theorem of `comparator.json`; and that `#print axioms`
(`AxiomCheck.lean`) shows each compared theorem of Solution depending
on the permitted axioms of `comparator.json` only (`propext`,
`Classical.choice`, `Quot.sound`).

Not run in CI: `lake comparator`, the Palomar judge, which needs its
own sandbox. The language model that prepared the bundle reported on
2026-12-22 that it passed; that run is not recorded in this
repository.

Verified by Lean, from the stated definitions: the nine compared
theorems listed in `comparator.json`. Not verified here: the
characterisation of the subgame-perfect equilibrium payoff set as the
greatest fixed point `Q` (it is a definition here); the golden-window
payoff set `T_δ` itself; any statement about `volume (Q δ)`, so item
(5) is an inclusion only and the area results of paper 4 are not
formalised; and the survivor-set results of the existing entry, which
this bundle imports but does not re-prove.

Registration status: not yet registered. A Palomar registration
records a proof replay; it is not a peer review, and no human expert
has reviewed the statements or the proofs.

## Language models

The formalisation, the Challenge/Solution surface, `comparator.json`,
`formalization.yaml` and the rest of this README were made with the
language model Muse (Meta), as recorded under `automation` in
`formalization.yaml`. Claude Code (Anthropic) added the CI and its two
check scripts, `CITATION.cff`, `codemeta.json`, `LICENSE`, the
community files, and the two sections above on 2026-12-22. No language
model is an author.

## Repository apparatus

- `.github/workflows/build.yml`, `.github/no_sorry.py`,
  `.github/axioms.py` — the CI described above.
- `CITATION.cff`, `codemeta.json` — citation metadata.
- `SECURITY.md`, `CODE_OF_CONDUCT.md`, `SUPPORT.md`, `CONTRIBUTING.md`,
  `.github/pull_request_template.md` — the community files, copies of
  the canonical files kept in
  [cpsbvbng26-dotcom](https://github.com/cpsbvbng26-dotcom/cpsbvbng26-dotcom).

## Licence

MIT. See `LICENSE` at the repository root. Grounds: the author's standing rule
(decision 7) that implementations are MIT and prose is CC BY 4.0 —
the Lean code here is an implementation; and the
golden-window-palomar submission repository is likewise MIT, by
the author's decision of 2026-12-19.
