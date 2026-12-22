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
imports `GoldenWindowProof.Basic` from the pinned
`palomar-golden-window` package (the existing Palomar entry
PALOMAR-2026-12-19-000318), for `GoldenWindowProof.φ`,
`GoldenWindowProof.X`, `GoldenWindowProof.window` and
`GoldenWindowProof.survivorS`; `survivorS` is not redefined here.

Item (4) of the design (the projection identity
`u '' (Q δ ∩ D δ) = survivorS δ` in the golden window) is part
of this bundle, proved in the library as
`TrinityFaceProof.projection_proof`.

Comparator checks that the theorems below have exactly the
Challenge statements and depend only on `propext`,
`Classical.choice` and `Quot.sound`.
-/

@[expose] public section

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
(`δ ∈ GoldenWindowProof.window`, i.e. `1/φ < δ < 2/3`), the
projection of `Q δ ∩ D δ` under `u` is exactly the survivor set
`GoldenWindowProof.survivorS δ` of the existing Palomar
registration (PALOMAR-2026-12-19-000318), imported from the
pinned `palomar-golden-window` package, not redefined here. -/
theorem projection_eq_survivorS {δ : ℝ}
    (hδ : δ ∈ GoldenWindowProof.window) :
    u δ '' (Q δ ∩ D δ) = GoldenWindowProof.survivorS δ := by
  have h := TrinityFaceProof.projection_proof δ hδ
  rwa [← u_eq_proof, ← Q_eq_proof, ← D_eq_proof] at h

end TrinityFace

end
