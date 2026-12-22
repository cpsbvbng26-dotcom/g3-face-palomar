module

public import Mathlib
public import GoldenWindowProof.Basic

/-!
# Trinity-Infinity paper 4, face `x₁ = 1`: Palomar bundle, foundation

The pure-strategy set `Q(δ)` on the face `x₁ = 1` of the G3 game,
defined as the greatest fixed point of the operator

`Φ(F) = ⋃_{a ∈ {0,1}²} G_a(F ∩ D ∩ [0,1]²)`,  `G_a(y) = δy + (1-δ)a`,

where `D = {y | y₂ + y₃ ≥ 1/δ}` is player 1's incentive constraint
alone.  This file contains the foundation (definitions, monotonicity,
the gfp lemmas) and bundle items (2) and (5); `Main.lean` adds (1)
and (3).  Item (4) (projection = `survivorS`) is stated in
`Projection.lean` as a `Prop`-valued definition; its proof is not
yet formalised (see the project README).

Honesty note (for the eventual `formalization.yaml` fidelity field):
the APS/Abreu characterisation "SPE payoff set = greatest fixed
point of this operator" is *not* proved in Lean; `Q` is *defined*
as the gfp.  The objects here live on the face `x₁ = 1`; they are
not the golden-window payoff set `T_δ` itself.
-/

@[expose] public section

open Set

namespace TrinityFaceProof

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

theorem ΦHom_apply (δ : ℝ) (F : Set Pt) : ΦHom δ F = Φ δ F := rfl

/-- `Q(δ)`: the greatest fixed point of `Φ`. -/
noncomputable def Q (δ : ℝ) : Set Pt := OrderHom.gfp (ΦHom δ)

/-- Membership in `Φ δ F`, unfolded. -/
theorem mem_Φ {δ : ℝ} {F : Set Pt} {y : Pt} :
    y ∈ Φ δ F ↔ ∃ a ∈ branchSet, ∃ z ∈ F ∩ D δ ∩ unitSq, G δ a z = y := by
  simp only [Φ, Set.mem_iUnion, Set.mem_image, Set.mem_inter_iff, exists_prop]

/-- The fixed-point equation `Φ (Q δ) = Q δ`. -/
theorem Φ_Q (δ : ℝ) : Φ δ (Q δ) = Q δ := by
  have h := (ΦHom δ).map_gfp
  rwa [ΦHom_apply] at h

/-- Coinduction: any post-fixed set is contained in `Q`. -/
theorem subset_Q {δ : ℝ} {F : Set Pt} (h : F ⊆ Φ δ F) : F ⊆ Q δ := by
  have h' : F ≤ ΦHom δ F := h
  exact OrderHom.le_gfp (ΦHom δ) h'

/-- The first coordinate of a branch `a ∈ {0,1}²` is `0` or `1`. -/
theorem branch_fst_eq {a : Pt} (ha : a ∈ branchSet) : a.1 = 0 ∨ a.1 = 1 := by
  simp only [branchSet, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl

/-- The second coordinate of a branch `a ∈ {0,1}²` is `0` or `1`. -/
theorem branch_snd_eq {a : Pt} (ha : a ∈ branchSet) : a.2 = 0 ∨ a.2 = 1 := by
  simp only [branchSet, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem branch_fst_mem {a : Pt} (ha : a ∈ branchSet) : a.1 ∈ Set.Icc (0 : ℝ) 1 := by
  rcases branch_fst_eq ha with h | h <;> rw [h]
  · exact ⟨le_refl 0, zero_le_one⟩
  · exact ⟨zero_le_one, le_refl 1⟩

theorem branch_snd_mem {a : Pt} (ha : a ∈ branchSet) : a.2 ∈ Set.Icc (0 : ℝ) 1 := by
  rcases branch_snd_eq ha with h | h <;> rw [h]
  · exact ⟨le_refl 0, zero_le_one⟩
  · exact ⟨zero_le_one, le_refl 1⟩

/-- Every point of `Q δ` (for `0 ≤ δ ≤ 1`) lies in the unit square:
it is a convex combination of a point of the square and a branch. -/
theorem Q_subset_unitSq {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : Q δ ⊆ unitSq := by
  intro y hy
  have hy' : y ∈ Φ δ (Q δ) := by rw [Φ_Q]; exact hy
  rw [mem_Φ] at hy'
  obtain ⟨a, ha, z, hz, rfl⟩ := hy'
  have hz1 : z.1 ∈ Set.Icc (0 : ℝ) 1 := hz.2.1
  have hz2 : z.2 ∈ Set.Icc (0 : ℝ) 1 := hz.2.2
  have ha1 : a.1 ∈ Set.Icc (0 : ℝ) 1 := branch_fst_mem ha
  have ha2 : a.2 ∈ Set.Icc (0 : ℝ) 1 := branch_snd_mem ha
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact add_nonneg (mul_nonneg hδ0 hz1.1) (mul_nonneg (by linarith) ha1.1)
  · have e1 : δ * z.1 ≤ δ * 1 := mul_le_mul_of_nonneg_left hz1.2 hδ0
    have e2 : (1 - δ) * a.1 ≤ (1 - δ) * 1 :=
      mul_le_mul_of_nonneg_left ha1.2 (by linarith)
    simp only [G] at *
    linarith
  · exact add_nonneg (mul_nonneg hδ0 hz2.1) (mul_nonneg (by linarith) ha2.1)
  · have e1 : δ * z.2 ≤ δ * 1 := mul_le_mul_of_nonneg_left hz2.2 hδ0
    have e2 : (1 - δ) * a.2 ≤ (1 - δ) * 1 :=
      mul_le_mul_of_nonneg_left ha2.2 (by linarith)
    simp only [G] at *
    linarith

/-! ## Bundle item (2): `δ < 1/2` implies `Q δ = ∅` -/

theorem Q_eq_empty_of_lt_half {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    Q δ = ∅ := by
  have h2 : (2 : ℝ) < 1 / δ := by
    have h := one_div_lt_one_div_of_lt hδ0 hδ
    simpa using h
  apply Set.eq_empty_of_forall_notMem
  intro y hy
  have hy' : y ∈ Φ δ (Q δ) := by rw [Φ_Q]; exact hy
  rw [mem_Φ] at hy'
  obtain ⟨a, -, z, hz, -⟩ := hy'
  have hzD : 1 / δ ≤ z.1 + z.2 := hz.1.2
  have hz1 : z.1 ∈ Set.Icc (0 : ℝ) 1 := hz.2.1
  have hz2 : z.2 ∈ Set.Icc (0 : ℝ) 1 := hz.2.2
  have h1 := hz1.2
  have h2' := hz2.2
  linarith

/-! ## Bundle item (5): for `δ ≥ 3/4`, the square `[1/(2δ), 1]² ⊆ Q δ` -/

/-- One-coordinate covering: every `t ∈ [c, 1]` (with `c = 1/(2δ)`,
`3/4 ≤ δ < 1`) is `δz + (1-δ)a` for some `a ∈ {0,1}` and `z ∈ [c,1]`. -/
theorem coord_cover {δ : ℝ} (hδ : 3 / 4 ≤ δ) (hδ' : δ < 1)
    {t : ℝ} (ht : t ∈ Set.Icc (1 / (2 * δ)) 1) :
    ∃ a ∈ ({0, 1} : Finset ℝ), ∃ z ∈ Set.Icc (1 / (2 * δ)) 1,
      t = δ * z + (1 - δ) * a := by
  have hδ0 : (0 : ℝ) < δ := by linarith
  set c := 1 / (2 * δ) with hc
  have hcδ : δ * c = 1 / 2 := by
    rw [hc]; field_simp
  have hc12 : (1 : ℝ) / 2 ≤ c := by
    rw [hc]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  by_cases h : t ≤ δ
  · refine ⟨0, Finset.mem_insert_self 0 {1}, t / δ, ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hδ0]
      calc c * δ = δ * c := by ring
        _ = 1 / 2 := hcδ
        _ ≤ t := le_trans hc12 ht.1
    · rw [div_le_one hδ0]; linarith
    · have e : δ * (t / δ) = t := mul_div_cancel₀ t (ne_of_gt hδ0)
      linarith
  · push_neg at h
    refine ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self 1),
      (t - (1 - δ)) / δ, ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hδ0]
      linarith [hcδ]
    · rw [div_le_one hδ0]
      linarith [ht.2]
    · have e : δ * ((t - (1 - δ)) / δ) = t - (1 - δ) :=
        mul_div_cancel₀ _ (ne_of_gt hδ0)
      linarith

/-- Bundle item (5): `[1/(2δ), 1]² ⊆ Q δ` for `3/4 ≤ δ < 1`,
by coinduction (`OrderHom.le_gfp`): the square is a post-fixed set. -/
theorem square_subset_Q {δ : ℝ} (hδ : 3 / 4 ≤ δ) (hδ' : δ < 1) :
    Set.Icc (1 / (2 * δ)) 1 ×ˢ Set.Icc (1 / (2 * δ)) 1 ⊆ Q δ := by
  have hδ0 : (0 : ℝ) < δ := by linarith
  set c := 1 / (2 * δ) with hc
  have hcδ : δ * c = 1 / 2 := by rw [hc]; field_simp
  have h2c : 2 * c = 1 / δ := by
    rw [hc]; field_simp
  have hc0 : (0 : ℝ) ≤ c := by rw [hc]; positivity
  apply subset_Q
  intro y hy
  obtain ⟨hy1, hy2⟩ := hy
  rw [mem_Φ]
  obtain ⟨a₁, ha₁, z₁, hz₁, ht₁⟩ := coord_cover hδ hδ' hy1
  obtain ⟨a₂, ha₂, z₂, hz₂, ht₂⟩ := coord_cover hδ hδ' hy2
  have ha₁' : a₁ = 0 ∨ a₁ = 1 := by simpa using ha₁
  have ha₂' : a₂ = 0 ∨ a₂ = 1 := by simpa using ha₂
  have hmem : (a₁, a₂) ∈ branchSet := by
    simp only [branchSet, Finset.mem_insert, Finset.mem_singleton]
    rcases ha₁' with rfl | rfl <;> rcases ha₂' with rfl | rfl <;> tauto
  refine ⟨(a₁, a₂), hmem, (z₁, z₂), ⟨⟨⟨hz₁, hz₂⟩, ?_⟩, ⟨⟨?_, hz₁.2⟩, ⟨?_, hz₂.2⟩⟩⟩, ?_⟩
  · -- (z₁, z₂) ∈ D δ, since z₁ + z₂ ≥ 2c = 1/δ
    show 1 / δ ≤ (z₁, z₂).1 + (z₁, z₂).2
    linarith [hz₁.1, hz₂.1, h2c]
  · exact le_trans hc0 hz₁.1
  · exact le_trans hc0 hz₂.1
  · -- G δ (a₁, a₂) (z₁, z₂) = y, componentwise
    rw [Prod.ext_iff]
    constructor
    · show δ * z₁ + (1 - δ) * a₁ = y.1
      linarith [ht₁]
    · show δ * z₂ + (1 - δ) * a₂ = y.2
      linarith [ht₂]

end TrinityFaceProof
