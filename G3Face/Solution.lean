module

public import Mathlib
public import TrinityFaceProof.Basic
public import TrinityFaceProof.Main
public import TrinityFaceProof.Projection

/-!
# Trinity-Infinity paper 4, face `x₁ = 1` — Palomar Solution

This module repeats every G3Face.Challenge declaration verbatim (same
names, same types; it does not import G3Face.Challenge) and delegates
the proofs to the `TrinityFaceProof` library
(`TrinityFaceProof/Basic.lean`: foundation, items (2) and (5);
`TrinityFaceProof/Main.lean`: items (1) and (3), including the
conditional form of the manuscript's §Setting;
`TrinityFaceProof/Projection.lean`: item (4)).  The library
uses the vendored `GoldenWindowProof` library of the existing
Palomar entry PALOMAR-2026-12-19-000318; the `GoldenWindow`
definitions repeated below are that entry's Challenge
declarations verbatim, and item (4) delegates through the
proved bridges in `TrinityFaceProof/GoldenWindowBridge.lean`.

Item (4) of the design (the projection identity
`u '' (Q δ ∩ D δ) = survivorS δ` in the golden window) is part
of this bundle, proved in the library as
`TrinityFaceProof.projection_proof`.

Comparator checks that the theorems below have exactly the
Challenge statements and depend only on `propext`,
`Classical.choice` and `Quot.sound`.
-/

@[expose] public section

namespace GoldenWindow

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

/-- The single literature hypothesis.  This is Theorem 3.2(1)(2)
of the paper: the dimension formula and the bound, special cases
of Lu–Steiner–Zou.  It is a hypothesis, not an axiom.

The other three axioms of the existing formalisation are not
needed here: the reduction `S = δ⁻¹K` and measure-zero are used
by no advertised theorem, and `zStar_spec` (existence of the
root defining `z*`) is proved in the proof library from this
formula alone (root `z = δ ^ dim δ`). -/
class LiteratureHypotheses : Prop where
  dimension_formula :
    ∀ {δ : ℝ}, δ ∈ window →
      dim δ = h δ / Real.log (1 / δ)
        ∧ dim δ < 1
        ∧ dim δ ∈ Set.Ioo 0 1
        ∧ (∑' n : returnSet δ, δ ^ ((n : ℕ) * dim δ)) = 1
        ∧ ∀ s ∈ Set.Ioo 0 1,
            (∑' n : returnSet δ, δ ^ ((n : ℕ) * s)) = 1 → s = dim δ

/-- Theorem 3.2(3) of the paper, conditional on the
Lu–Steiner–Zou dimension formula: along the curve where base and
hole move together, the Hausdorff dimension of the survivor set
is strictly increasing and continuous on the golden window, with
end limits `0` at `δ ↓ 1/φ` and `1` at `δ ↑ 2/3`. -/
theorem theorem_3_2_3_along_curve [LiteratureHypotheses] : True := by
  trivial

end GoldenWindow

open Set

namespace TrinityFace

/-- A point of the face `x₁ = 1`, written `y = (y₂, y₃)`. -/
abbrev Pt := ℝ × ℝ

/-- The unit square `[0,1]²` in the face coordinates. -/
def unitSq : Set Pt := Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- The similarity `G_a(y) = δy + (1-δ)a`. -/
def G (δ : ℝ) (a y : Pt) : Pt :=
  (δ * y.1 + (1 - δ) * a.1, δ * y.2 + (1 - δ) * a.2)

/-- Player 1's admissible region `D = {y | y₂ + y₃ ≥ 1/δ}`
(half-plane only; the unit square is intersected in `Φ`). -/
def D (δ : ℝ) : Set Pt := {y | 1 / δ ≤ y.1 + y.2}

/-- The four profiles `a ∈ {0,1}²` on the face. -/
noncomputable def branchSet : Finset Pt := {(0, 0), (0, 1), (1, 0), (1, 1)}

/-- The operator `Φ(F) = ⋃_a G_a(F ∩ D ∩ [0,1]²)`. -/
def Φ (δ : ℝ) (F : Set Pt) : Set Pt :=
  ⋃ a ∈ branchSet, G δ a '' (F ∩ D δ ∩ unitSq)

theorem monotone_Φ (δ : ℝ) : Monotone (Φ δ) := by
  intro F F' hF
  refine Set.iUnion₂_mono fun a _ => Set.image_mono ?_
  exact Set.inter_subset_inter (Set.inter_subset_inter_left _ hF) Subset.rfl

/-- `Φ` as a monotone map, for the Knaster–Tarski gfp. -/
def ΦHom (δ : ℝ) : Set Pt →o Set Pt := ⟨Φ δ, monotone_Φ δ⟩

/-- `Q(δ)`: the greatest fixed point of `Φ`. -/
noncomputable def Q (δ : ℝ) : Set Pt := OrderHom.gfp (ΦHom δ)

/-- The all-players admissible region on the face:
`φ₁(y) = y₂ + y₃ - 1`, `φ₂(y) = 1 + y₃ - y₂`, `φ₃(y) = 1 + y₂ - y₃`
must all be `≥ ε = (1-δ)/δ`. -/
def D_all (δ : ℝ) : Set Pt :=
  {y ∈ unitSq | (1 - δ) / δ ≤ y.1 + y.2 - 1 ∧ (1 - δ) / δ ≤ 1 + y.2 - y.1
    ∧ (1 - δ) / δ ≤ 1 + y.1 - y.2}

/-- The operator built from `D_all` instead of `D`. -/
def Φ_all (δ : ℝ) (F : Set Pt) : Set Pt :=
  ⋃ a ∈ branchSet, G δ a '' (F ∩ D_all δ ∩ unitSq)

/-- The conditional (per-profile) admissible region of the
manuscript's §Setting: under the profile `a`, player `i`'s
constraint `φᵢ(y) ≥ ε` is imposed only if `aᵢ = 1`.  Player 1's
constraint is unconditional (player 1 always cooperates on the
face `x₁ = 1`); `a.1` and `a.2` are players 2 and 3's actions. -/
def D_cond (δ : ℝ) (a : Pt) : Set Pt :=
  {y ∈ unitSq | (1 - δ) / δ ≤ y.1 + y.2 - 1
    ∧ (a.1 = 1 → (1 - δ) / δ ≤ 1 + y.2 - y.1)
    ∧ (a.2 = 1 → (1 - δ) / δ ≤ 1 + y.1 - y.2)}

/-- The operator built from the conditional regions `D_cond`. -/
def Φ_cond (δ : ℝ) (F : Set Pt) : Set Pt :=
  ⋃ a ∈ branchSet, G δ a '' (F ∩ D_cond δ a ∩ unitSq)

/-- The projection coordinate `u(y) = (2 - (y₂ + y₃)) / (1 - δ)`. -/
noncomputable def u (δ : ℝ) (y : Pt) : ℝ := (2 - (y.1 + y.2)) / (1 - δ)

/-- The four-point set, as a `Set`. -/
def S4 (δ : ℝ) : Set Pt := {(1, 1), (1, δ), (δ, 1), (δ, δ)}

/- Transport lemmas: the declarations above repeat the G3Face.Challenge
surface, while the proof library uses the `TrinityFaceProof`
namespace.  The bodies are identical and non-recursive, so the
identifications hold by `rfl` (the `Monotone` component of
`ΦHom` is a proof, hence irrelevant). -/

theorem unitSq_eq_proof : unitSq = TrinityFaceProof.unitSq := rfl

theorem G_eq_proof : G = TrinityFaceProof.G := rfl

theorem D_eq_proof : D = TrinityFaceProof.D := rfl

theorem branchSet_eq_proof : branchSet = TrinityFaceProof.branchSet := rfl

theorem Φ_eq_proof : Φ = TrinityFaceProof.Φ := rfl

theorem ΦHom_eq_proof : ΦHom = TrinityFaceProof.ΦHom := rfl

theorem Q_eq_proof : Q = TrinityFaceProof.Q := rfl

theorem D_all_eq_proof : D_all = TrinityFaceProof.D_all := rfl

theorem Φ_all_eq_proof : Φ_all = TrinityFaceProof.Φ_all := rfl

theorem D_cond_eq_proof : D_cond = TrinityFaceProof.D_cond := rfl

theorem Φ_cond_eq_proof : Φ_cond = TrinityFaceProof.Φ_cond := rfl

theorem u_eq_proof : u = TrinityFaceProof.u := rfl

theorem S4_eq_proof : S4 = TrinityFaceProof.S4 := rfl

/-- Bundle item (1): the all-players region equals player 1's
region intersected with the square. -/
theorem D_all_eq {δ : ℝ} (hδ0 : 0 < δ) : D_all δ = D δ ∩ unitSq := by
  have h := TrinityFaceProof.D_all_eq hδ0
  rwa [← D_all_eq_proof, ← D_eq_proof, ← unitSq_eq_proof] at h

/-- Bundle item (1): the operator built from all three players'
constraints coincides with `Φ`. -/
theorem Φ_all_eq {δ : ℝ} (hδ0 : 0 < δ) : Φ_all δ = Φ δ := by
  have h := TrinityFaceProof.Φ_all_eq hδ0
  rwa [← Φ_all_eq_proof, ← Φ_eq_proof] at h

/-- Bundle item (1), conditional form: the conditional region
equals player 1's region (intersected with the square). -/
theorem D_cond_eq {δ : ℝ} (hδ0 : 0 < δ) (a : Pt) :
    D_cond δ a = D δ ∩ unitSq := by
  have h := TrinityFaceProof.D_cond_eq hδ0 a
  rwa [← D_cond_eq_proof, ← D_eq_proof, ← unitSq_eq_proof] at h

/-- Bundle item (1), conditional form: the operator of the
manuscript's §Setting coincides with `Φ`. -/
theorem Φ_cond_eq {δ : ℝ} (hδ0 : 0 < δ) : Φ_cond δ = Φ δ := by
  have h := TrinityFaceProof.Φ_cond_eq hδ0
  rwa [← Φ_cond_eq_proof, ← Φ_eq_proof] at h

/-- All three forms of the operator coincide:
`Φ_cond = Φ_all = Φ`. -/
theorem Φ_cond_eq_Φ_all {δ : ℝ} (hδ0 : 0 < δ) : Φ_cond δ = Φ_all δ := by
  have h := TrinityFaceProof.Φ_cond_eq_Φ_all hδ0
  rwa [← Φ_cond_eq_proof, ← Φ_all_eq_proof] at h

/-- Bundle item (2): `δ < 1/2` implies `Q δ = ∅`. -/
theorem Q_eq_empty_of_lt_half {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    Q δ = ∅ := by
  have h := TrinityFaceProof.Q_eq_empty_of_lt_half hδ0 hδ
  rwa [← Q_eq_proof] at h

/-- Bundle item (5): `[1/(2δ), 1]² ⊆ Q δ` for `3/4 ≤ δ < 1`.
Only the inclusion is claimed; `volume (Q δ)` is not part of
the statement. -/
theorem square_subset_Q {δ : ℝ} (hδ : 3 / 4 ≤ δ) (hδ' : δ < 1) :
    Set.Icc (1 / (2 * δ)) 1 ×ˢ Set.Icc (1 / (2 * δ)) 1 ⊆ Q δ := by
  have h := TrinityFaceProof.square_subset_Q hδ hδ'
  rwa [← Q_eq_proof] at h

/-- Bundle item (3): for `1/2 ≤ δ < 1/φ`,
`Q δ = {(1,1), (1,δ), (δ,1), (δ,δ)}`. -/
theorem Q_eq_four {δ : ℝ} (hδ : 1 / 2 ≤ δ)
    (hδ' : δ < 1 / Real.goldenRatio) :
    Q δ = {(1, 1), (1, δ), (δ, 1), (δ, δ)} := by
  have h := TrinityFaceProof.Q_eq_four hδ hδ'
  rwa [← Q_eq_proof] at h

/-- Bundle item (4): in the golden window
(`δ ∈ GoldenWindow.window`, i.e. `1/φ < δ < 2/3`), the
projection of `Q δ ∩ D δ` under `u` is exactly the survivor set
`GoldenWindow.survivorS δ` of the existing Palomar
registration (PALOMAR-2026-12-19-000318), declared in the
`GoldenWindow` namespace above with the same name and body as
in that registration's Challenge. -/
theorem projection_eq_survivorS {δ : ℝ}
    (hδ : δ ∈ GoldenWindow.window) :
    u δ '' (Q δ ∩ D δ) = GoldenWindow.survivorS δ := by
  have hδ' : δ ∈ GoldenWindowProof.window := TrinityFaceProof.bridge_window ▸ hδ
  have h := TrinityFaceProof.projection_proof δ hδ'
  rw [← TrinityFaceProof.bridge_survivorS δ] at h
  rwa [← u_eq_proof, ← Q_eq_proof, ← D_eq_proof] at h

end TrinityFace

end
