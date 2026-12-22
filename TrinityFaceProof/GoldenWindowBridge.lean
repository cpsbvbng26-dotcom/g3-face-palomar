module

public import Mathlib
public import GoldenWindowProof.Basic

/-!
# Bridge: `GoldenWindowDecl` (Challenge surface) = `GoldenWindowProof` (library)

The `GoldenWindowDecl` namespace in `G3Face/Challenge.lean` and
`G3Face/Solution.lean` is the existing Palomar registration
PALOMAR-2026-12-19-000318's `Challenge.lean` surface at commit
345abc66773174983003db7726556238573c60a4, copied verbatim.  This
module proves the bridges to the `GoldenWindowProof` library
definitions; `X`, `L`, `R` and `window` are also `rfl` in
`TrinityFaceProof/Projection.lean`.
-/

@[expose] public section

namespace GoldenWindowDecl

open Classical

/-- The golden ratio `φ`.  The window is `1/φ < δ < 2/3`,
equivalently `β = 1/δ ∈ (3/2, φ)`. -/
noncomputable abbrev φ : ℝ := Real.goldenRatio

/-- `X = (2δ - 1)/(δ(1 - δ))` (§2.1 of the paper). -/
noncomputable def X (δ : ℝ) : ℝ := (2 * δ - 1) / (δ * (1 - δ))

/-- The two branches' domains: `L = [0, δX]`, `R = [1, X]`. -/
def L (δ : ℝ) : Set ℝ := Set.Icc 0 (δ * X δ)
def R (δ : ℝ) : Set ℝ := Set.Icc 1 (X δ)

/-- The piecewise map `T(x) = βx` on `L`, `T(x) = β(x - 1)` on
`R`, with `β = 1/δ` (§2.1).  Outside `L ∪ R` the `L` branch is
used; the value there is irrelevant to the survivor set. -/
noncomputable def T (δ x : ℝ) : ℝ :=
  if x ∈ R δ then (x - 1) / δ else x / δ

/-- The survivor set `S = {x ∈ [0, X] : Tⁿx ∈ L ∪ R ∀ n}` (§2.1). -/
def survivorS (δ : ℝ) : Set ℝ :=
  {x ∈ Set.Icc 0 (X δ) | ∀ n : ℕ, (T δ)^[n] x ∈ L δ ∪ R δ}

/-- The forced path (§2.3): `s₀ = X`, continued formally past the
stopping point by the same two branches. -/
noncomputable def forcedPath (δ : ℝ) : ℕ → ℝ
  | 0 => X δ
  | (k + 1) =>
      if 1 ≤ forcedPath δ k then (forcedPath δ k - 1) / δ
      else forcedPath δ k / δ

/-- The first-return set `Aδ = {k + 1 : sₖ ≥ δX}` (§2.3), read
along the forced path until it stops. -/
def returnSet (δ : ℝ) : Set ℕ :=
  {n | ∃ k, n = k + 1 ∧ δ * X δ ≤ forcedPath δ k ∧
        ∀ j < k, forcedPath δ j ∉ Set.Ico (δ * X δ) 1}

/-- The generating function `Gδ(z) = ∑_{n ∈ Aδ} zⁿ` (§2.3). -/
noncomputable def G (δ z : ℝ) : ℝ := ∑' n : returnSet δ, z ^ (n : ℕ)

/-- `z*(δ)`, a root of `Gδ = 1` in `(0, 1)` chosen by classical
choice when one exists, else `0` (§2.3).  Existence in the window
follows from the dimension-formula hypothesis below. -/
noncomputable def zStar (δ : ℝ) : ℝ :=
  if h : ∃ z ∈ Set.Ioo 0 1, G δ z = 1 then Classical.choose h else 0

/-- The entropy `h(δ) = -log z*(δ)` (§2.3). -/
noncomputable def h (δ : ℝ) : ℝ := -Real.log (zStar δ)

/-- The Hausdorff dimension of `S`, as a real number.  In the
window the dimension formula gives `dimH S < 1`, so
`ENNReal.toReal` loses nothing there. -/
noncomputable def dim (δ : ℝ) : ℝ := (dimH (survivorS δ)).toReal

/-- The golden window `1/φ < δ < 2/3`. -/
def window : Set ℝ := Set.Ioo (1 / φ) (2 / 3)

end GoldenWindowDecl

namespace TrinityFaceProof

theorem bridge_φ : GoldenWindowDecl.φ = GoldenWindowProof.φ := rfl

theorem bridge_T : ∀ δ x : ℝ, GoldenWindowDecl.T δ x = GoldenWindowProof.T δ x := by
  intro δ x
  unfold GoldenWindowDecl.T GoldenWindowProof.T GoldenWindowDecl.R GoldenWindowProof.R
    GoldenWindowDecl.X GoldenWindowProof.X
  split_ifs <;> rfl

theorem bridge_survivorS :
    ∀ δ : ℝ, GoldenWindowDecl.survivorS δ = GoldenWindowProof.survivorS δ := by
  intro δ
  have hT : ∀ x : ℝ, GoldenWindowDecl.T δ x = GoldenWindowProof.T δ x := fun x => bridge_T δ x
  have hfun : GoldenWindowDecl.T δ = GoldenWindowProof.T δ := funext hT
  unfold GoldenWindowDecl.survivorS GoldenWindowProof.survivorS
  rw [hfun]
  have hL : GoldenWindowDecl.L δ = GoldenWindowProof.L δ := rfl
  have hR : GoldenWindowDecl.R δ = GoldenWindowProof.R δ := rfl
  have hX : GoldenWindowDecl.X δ = GoldenWindowProof.X δ := rfl
  rw [hL, hR, hX]

end TrinityFaceProof
