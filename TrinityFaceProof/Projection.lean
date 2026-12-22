module

public import Mathlib
public import GoldenWindowProof.Basic
public import TrinityFaceProof.Basic
public import TrinityFaceProof.GoldenWindowBridge
public import TrinityFaceProof.Main

/-!
# Bundle item (4): projection = `survivorS`

The statement is fixed as the `Prop`-valued definition
`projection_statement` below; the proof is `projection_proof`.
Proof strategy (full design in `PROJECTION-DESIGN.md` in this
project directory):

* `⊆`: no coinduction.  From `y ∈ Q ∩ D`, dependent choice on the
  subtype `QD δ` (via `Classical.choose` on the one-step
  decomposition) gives an orbit whose `u`-values are exactly the
  iterates of `GoldenWindowProof.T`, and each `u`-value lies in
  `L ∪ R` by the one-step analysis `step_analysis`.
* `⊇`: coinduction (`subset_Q`) *is* used, but with the candidate
  set `PathSet δ` of points admitting an infinite decomposition
  path — the naive candidate `{y ∈ unitSq | u y ∈ survivorS ∧ y ∈ D}`
  does not work, because the preimage under `G_a` is forced
  coordinatewise and membership in the square depends on the
  fibre's coordinate split, which the projection forgets.  A path
  above a given `x ∈ survivorS` is built once, by a series with a
  fixed digit-choice rule.
-/

@[expose] public section

open Set Topology

namespace TrinityFaceProof

/-- Bridges to the `GoldenWindow` definitions declared in
`G3Face/Challenge.lean` and `G3Face/Solution.lean` (verbatim
copies of the existing Palomar registration's Challenge
declarations, commit
345abc66773174983003db7726556238573c60a4): `X`, `L`, `R` and
`window` agree with the library definitions by `rfl`; `φ`, `T`
and `survivorS` are proved in
`TrinityFaceProof/GoldenWindowBridge.lean`. -/
theorem bridge_X : ∀ δ : ℝ, GoldenWindowDecl.X δ = GoldenWindowProof.X δ := fun _ => rfl
theorem bridge_L : ∀ δ : ℝ, GoldenWindowDecl.L δ = GoldenWindowProof.L δ := fun _ => rfl
theorem bridge_R : ∀ δ : ℝ, GoldenWindowDecl.R δ = GoldenWindowProof.R δ := fun _ => rfl
theorem bridge_window : GoldenWindowDecl.window = GoldenWindowProof.window := rfl

/-- Bundle item (4), statement: in the golden window, the
projection of `Q δ ∩ D δ` under `u` is exactly the survivor set
`survivorS δ` of the existing Palomar registration
(PALOMAR-2026-12-19-000318), whose `survivorS` is reused here
verbatim (no redefinition). -/
def projection_statement : Prop :=
  ∀ δ ∈ GoldenWindowProof.window,
    u δ '' (Q δ ∩ D δ) = GoldenWindowProof.survivorS δ

/-! ## Window facts -/

/-! ## Window facts

The elementary facts about the window are reproved here rather
than taken from `GoldenWindowProof`: every lemma there after the
`LiteratureHypotheses` section variable carries that class as an
instance argument, and this bundle must not depend on it. -/

/-- Elementary window facts, proved directly from
`δ ∈ Ioo (1/φ) (2/3)` and `φ² = φ + 1`. -/
theorem window_facts {δ : ℝ} (hδ : δ ∈ GoldenWindowProof.window) :
    0 < δ ∧ δ < 1 ∧ 1 / 2 < δ ∧ δ < 2 / 3 ∧
      0 < GoldenWindowProof.X δ ∧ 1 < GoldenWindowProof.X δ ∧
        δ * GoldenWindowProof.X δ < 1 := by
  obtain ⟨hlo, hhi⟩ := hδ
  have hφ : (0 : ℝ) < GoldenWindowProof.φ := Real.goldenRatio_pos
  have h1φ : (0 : ℝ) < 1 / GoldenWindowProof.φ := by positivity
  have hδ0 : 0 < δ := lt_trans h1φ hlo
  have hδ1 : δ < 1 := lt_trans hhi (by norm_num)
  have hδne : δ ≠ 0 := hδ0.ne'
  have h1ne : (1 : ℝ) - δ ≠ 0 := by linarith
  have hhalf : 1 / 2 < δ := by
    have hφ2 : GoldenWindowProof.φ < 2 := by
      have h5 : Real.sqrt 5 < 3 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      simp only [GoldenWindowProof.φ, Real.goldenRatio]; linarith
    have h12 : (1 : ℝ) / 2 < 1 / GoldenWindowProof.φ :=
      one_div_lt_one_div_of_lt hφ hφ2
    linarith
  have hquad : 0 < δ ^ 2 + δ - 1 := by
    have hφsq : GoldenWindowProof.φ ^ 2 = GoldenWindowProof.φ + 1 :=
      Real.goldenRatio_sq
    have hinv : (1 / GoldenWindowProof.φ) ^ 2 + 1 / GoldenWindowProof.φ
        = 1 := by
      have hφne : GoldenWindowProof.φ ≠ 0 := hφ.ne'
      have hφdef : GoldenWindowProof.φ = (1 + Real.sqrt 5) / 2 := rfl
      have h5sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      field_simp
      nlinarith [hφsq, h5sq, hφdef]
    have hprod := mul_pos (sub_pos.mpr hlo) (add_pos hδ0 h1φ)
    nlinarith [hinv, hprod]
  refine ⟨hδ0, hδ1, hhalf, hhi, ?_, ?_, ?_⟩
  · rw [GoldenWindowProof.X]
    exact div_pos (by linarith) (mul_pos hδ0 (by linarith))
  · rw [GoldenWindowProof.X,
      lt_div_iff₀ (mul_pos hδ0 (by linarith : (0 : ℝ) < 1 - δ))]
    nlinarith [hquad]
  · have e : δ * GoldenWindowProof.X δ = (2 * δ - 1) / (1 - δ) := by
      rw [GoldenWindowProof.X]; field_simp
    rw [e, div_lt_one (by linarith : (0 : ℝ) < 1 - δ)]
    linarith

/-- In the window, `X δ < 2` (since `2 - X = (1 - 2δ²)/(δ(1-δ))`
and `δ < 2/3`).  This is what excludes the digit `b = 2`. -/
theorem X_lt_two {δ : ℝ} (hδ : δ ∈ GoldenWindowProof.window) :
    GoldenWindowProof.X δ < 2 := by
  obtain ⟨hδ0, hδ1, -, h23, -, -, -⟩ := window_facts hδ
  have hsq : δ ^ 2 < 4 / 9 := by
    have h := mul_pos (sub_pos.mpr h23)
      (show (0 : ℝ) < 2 / 3 + δ by linarith)
    nlinarith
  rw [GoldenWindowProof.X,
    div_lt_iff₀ (mul_pos hδ0 (by linarith : (0 : ℝ) < 1 - δ))]
  nlinarith [hsq]

/-- Membership in `D` in `u`-coordinates: `y ∈ D δ ↔ u δ y ≤ X δ`
(for `0 < δ < 1`), since `X δ * (1 - δ) = 2 - 1/δ`. -/
theorem mem_D_iff_u_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {y : Pt} :
    y ∈ D δ ↔ u δ y ≤ GoldenWindowProof.X δ := by
  have hX : GoldenWindowProof.X δ * (1 - δ) = 2 - 1 / δ := by
    have hδne : δ ≠ 0 := hδ0.ne'
    have h1ne : (1 : ℝ) - δ ≠ 0 := by linarith
    rw [GoldenWindowProof.X]; field_simp
  have hpos : (0 : ℝ) < 1 - δ := by linarith
  constructor
  · intro hy
    have hy' : (1 : ℝ) / δ ≤ y.1 + y.2 := hy
    rw [u, div_le_iff₀ hpos, hX]
    linarith
  · intro hu
    rw [u, div_le_iff₀ hpos, hX] at hu
    show (1 : ℝ) / δ ≤ y.1 + y.2
    linarith

/-! ## The one-step decomposition and its analysis -/

/-- One-step decomposition: `y ∈ Q ∩ D` is `G_a(z)` for some
`a ∈ {0,1}²` and `z ∈ Q ∩ D ∩ [0,1]²` (the fixed-point equation). -/
theorem step_exists {δ : ℝ} {y : Pt} (hy : y ∈ Q δ ∩ D δ) :
    ∃ a ∈ branchSet, ∃ z ∈ Q δ ∩ D δ ∩ unitSq, y = G δ a z := by
  have hy' : y ∈ Φ δ (Q δ) := by rw [Φ_Q]; exact hy.1
  rw [mem_Φ] at hy'
  obtain ⟨a, ha, z, hz, hG⟩ := hy'
  exact ⟨a, ha, z, hz, hG.symm⟩

/-- One-step analysis in the window: for a decomposition
`y = G_a(z)` of `y ∈ Q ∩ D`, the value `u δ y` lies in `L ∪ R`
(the digit `b = 2 - (a.1 + a.2)` is never `2`, since `X < 2`),
and `T δ (u δ y) = u δ z`. -/
theorem step_analysis {δ : ℝ} (hδ : δ ∈ GoldenWindowProof.window)
    {a y z : Pt} (ha : a ∈ branchSet) (hy : y ∈ Q δ ∩ D δ)
    (hz : z ∈ Q δ ∩ D δ ∩ unitSq) (hyz : y = G δ a z) :
    u δ y ∈ GoldenWindowProof.L δ ∪ GoldenWindowProof.R δ ∧
      GoldenWindowProof.T δ (u δ y) = u δ z := by
  obtain ⟨hδ0, hδ1, -, -, -, -, hδX⟩ := window_facts hδ
  have hX2 : GoldenWindowProof.X δ < 2 := X_lt_two hδ
  have huG : u δ y = (2 - (a.1 + a.2)) + δ * u δ z := by
    rw [hyz]; exact u_G (ne_of_lt hδ1) a z
  have huz_le : u δ z ≤ GoldenWindowProof.X δ :=
    (mem_D_iff_u_le hδ0 hδ1).mp hz.1.2
  have huz_nn : 0 ≤ u δ z := u_nonneg hδ1 hz.2
  have huy_le : u δ y ≤ GoldenWindowProof.X δ :=
    (mem_D_iff_u_le hδ0 hδ1).mp hy.2
  have hδz : 0 ≤ δ * u δ z := mul_nonneg hδ0.le huz_nn
  rcases branch_fst_eq ha with ha1 | ha1 <;>
    rcases branch_snd_eq ha with ha2 | ha2
  · -- a.1 = 0, a.2 = 0: digit b = 2, impossible since u y ≤ X < 2 ≤ u y
    exfalso
    have hb : (2 : ℝ) - (a.1 + a.2) = 2 := by linarith
    rw [hb] at huG
    nlinarith
  · -- a.1 = 0, a.2 = 1: digit b = 1, so u y ∈ R and T (u y) = u z
    have hb : u δ y = 1 + δ * u δ z := by
      have h2 : (2 : ℝ) - (a.1 + a.2) = 1 := by linarith
      rw [h2] at huG; linarith
    refine ⟨Or.inr ⟨by linarith, huy_le⟩, ?_⟩
    have hmem : u δ y ∈ GoldenWindowProof.R δ := ⟨by linarith, huy_le⟩
    unfold GoldenWindowProof.T
    rw [if_pos hmem]
    have hsub : u δ y - 1 = δ * u δ z := by linarith
    rw [hsub]
    exact mul_div_cancel_left₀ _ hδ0.ne'
  · -- a.1 = 1, a.2 = 0: digit b = 1, same as above
    have hb : u δ y = 1 + δ * u δ z := by
      have h2 : (2 : ℝ) - (a.1 + a.2) = 1 := by linarith
      rw [h2] at huG; linarith
    refine ⟨Or.inr ⟨by linarith, huy_le⟩, ?_⟩
    have hmem : u δ y ∈ GoldenWindowProof.R δ := ⟨by linarith, huy_le⟩
    unfold GoldenWindowProof.T
    rw [if_pos hmem]
    have hsub : u δ y - 1 = δ * u δ z := by linarith
    rw [hsub]
    exact mul_div_cancel_left₀ _ hδ0.ne'
  · -- a.1 = 1, a.2 = 1: digit b = 0, so u y = δ * u z ∈ L, T (u y) = u z
    have hb : u δ y = δ * u δ z := by
      have h2 : (2 : ℝ) - (a.1 + a.2) = 0 := by linarith
      rw [h2] at huG; linarith
    have huL : u δ y ≤ δ * GoldenWindowProof.X δ := by
      rw [hb]; exact mul_le_mul_of_nonneg_left huz_le hδ0.le
    refine ⟨Or.inl ⟨by rw [hb]; exact hδz, huL⟩, ?_⟩
    have hnotR : u δ y ∉ GoldenWindowProof.R δ := by
      intro h
      have h1 : (1 : ℝ) ≤ u δ y := h.1
      linarith
    unfold GoldenWindowProof.T
    rw [if_neg hnotR, hb]
    exact mul_div_cancel_left₀ _ hδ0.ne'

/-! ## The `⊆` direction: orbit by dependent choice -/

/-- The subtype of points of `Q ∩ D ∩ unitSq`, for dependent
choice. -/
def QD (δ : ℝ) : Type := {y : Pt // y ∈ Q δ ∩ D δ ∩ unitSq}

/-- The branch chosen by `step_exists` at `y ∈ Q ∩ D`. -/
noncomputable def stepA {δ : ℝ} {y : Pt} (hy : y ∈ Q δ ∩ D δ) : Pt :=
  Classical.choose (step_exists hy)

theorem stepA_spec {δ : ℝ} {y : Pt} (hy : y ∈ Q δ ∩ D δ) :
    stepA hy ∈ branchSet ∧
      ∃ z ∈ Q δ ∩ D δ ∩ unitSq, y = G δ (stepA hy) z :=
  Classical.choose_spec (step_exists hy)

/-- The continuation point chosen by `step_exists` at `y`. -/
noncomputable def stepZ {δ : ℝ} {y : Pt} (hy : y ∈ Q δ ∩ D δ) : Pt :=
  Classical.choose (stepA_spec hy).2

theorem stepZ_mem {δ : ℝ} {y : Pt} (hy : y ∈ Q δ ∩ D δ) :
    stepZ hy ∈ Q δ ∩ D δ ∩ unitSq :=
  (Classical.choose_spec (stepA_spec hy).2).1

theorem stepZ_eq {δ : ℝ} {y : Pt} (hy : y ∈ Q δ ∩ D δ) :
    y = G δ (stepA hy) (stepZ hy) :=
  (Classical.choose_spec (stepA_spec hy).2).2

/-- The next point of the orbit. -/
noncomputable def orbitNext {δ : ℝ} (s : QD δ) : QD δ :=
  ⟨stepZ s.2.1, stepZ_mem s.2.1⟩

/-- The orbit of `y ∈ Q ∩ D ∩ unitSq` under repeated
decomposition. -/
noncomputable def orbit {δ : ℝ} (y : Pt) (hy : y ∈ Q δ ∩ D δ ∩ unitSq)
    (n : ℕ) : QD δ :=
  (orbitNext)^[n] ⟨y, hy⟩

/-- Index correspondence: the `u`-value of the `n`-th orbit point
is the `n`-th iterate of `T` applied to `u δ y`. -/
theorem u_orbit {δ : ℝ} (hδ : δ ∈ GoldenWindowProof.window) {y : Pt}
    (hy : y ∈ Q δ ∩ D δ ∩ unitSq) (n : ℕ) :
    u δ ((orbit y hy n).1) = (GoldenWindowProof.T δ)^[n] (u δ y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hstep : GoldenWindowProof.T δ (u δ ((orbit y hy n).1))
          = u δ ((orbit y hy (n + 1)).1) := by
        have e : orbit y hy (n + 1) = orbitNext (orbit y hy n) :=
          Function.iterate_succ_apply' _ _ _
        rw [e]
        exact (step_analysis hδ (stepA_spec _).1 (orbit y hy n).2.1
          (stepZ_mem _) (stepZ_eq _)).2
      rw [Function.iterate_succ_apply', ← ih]
      exact hstep.symm

/-- The `⊆` direction: `u '' (Q ∩ D) ⊆ survivorS`. -/
theorem image_subset {δ : ℝ} (hδ : δ ∈ GoldenWindowProof.window) :
    u δ '' (Q δ ∩ D δ) ⊆ GoldenWindowProof.survivorS δ := by
  obtain ⟨hδ0, hδ1, -, -, -, -, -⟩ := window_facts hδ
  rintro x ⟨y, hy, rfl⟩
  have hyU : y ∈ Q δ ∩ D δ ∩ unitSq :=
    ⟨hy, Q_subset_unitSq hδ0.le hδ1.le hy.1⟩
  refine ⟨⟨u_nonneg hδ1 hyU.2, (mem_D_iff_u_le hδ0 hδ1).mp hy.2⟩,
    fun n => ?_⟩
  rw [← u_orbit hδ hyU n]
  obtain ⟨a, ha, z, hz, hyz⟩ := step_exists (orbit y hyU n).2.1
  exact (step_analysis hδ ha (orbit y hyU n).2.1 hz hyz).1

/-! ## The `⊇` direction: paths, digits, and the series lift -/

/-- The set of points admitting an infinite decomposition path.
The coinduction candidate for `⊇`: the naive candidate
`{y ∈ unitSq | u y ∈ survivorS ∧ y ∈ D}` fails, because the
preimage of `y` under `G_a` is forced coordinatewise and whether
it lies in the square depends on the fibre's coordinate split,
which `u` forgets.  A path remembers the split. -/
def PathSet (δ : ℝ) : Set Pt :=
  {y | ∃ z : ℕ → Pt, z 0 = y ∧ ∀ n, z n ∈ D δ ∧ z n ∈ unitSq ∧
    ∃ a ∈ branchSet, z n = G δ a (z (n + 1))}

theorem PathSet_subset_Φ {δ : ℝ} : PathSet δ ⊆ Φ δ (PathSet δ) := by
  rintro y ⟨z, hz0, hz⟩
  obtain ⟨a, ha, hstep⟩ := (hz 0).2.2
  rw [mem_Φ]
  refine ⟨a, ha, z 1, ⟨⟨?_, (hz 1).1⟩, (hz 1).2.1⟩, ?_⟩
  · exact ⟨fun n => z (n + 1), rfl, fun n => hz (n + 1)⟩
  · rw [← hz0]; exact hstep.symm

theorem PathSet_subset_Q {δ : ℝ} : PathSet δ ⊆ Q δ :=
  subset_Q PathSet_subset_Φ

open Classical in
/-- The digit of the `n`-th `T`-iterate of a survivor:
`1` on `R`, `0` on `L`. -/
noncomputable def sDigit (δ : ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  if (GoldenWindowProof.T δ)^[n] x ∈ GoldenWindowProof.R δ then 1 else 0

open Classical in
/-- The branch chosen above a survivor digit: `(1, 0)` for digit
`1`, `(1, 1)` for digit `0`; the coordinate sum is `2 - digit`. -/
noncomputable def sBranch (δ : ℝ) (x : ℝ) (n : ℕ) : Pt :=
  if (GoldenWindowProof.T δ)^[n] x ∈ GoldenWindowProof.R δ
    then (1, 0) else (1, 1)

theorem sDigit_nonneg {δ : ℝ} {x : ℝ} {n : ℕ} : 0 ≤ sDigit δ x n := by
  unfold sDigit; split_ifs <;> norm_num

theorem sDigit_le_one {δ : ℝ} {x : ℝ} {n : ℕ} : sDigit δ x n ≤ 1 := by
  unfold sDigit; split_ifs <;> norm_num

theorem sBranch_mem {δ : ℝ} {x : ℝ} {n : ℕ} :
    sBranch δ x n ∈ branchSet := by
  unfold sBranch; split_ifs <;> simp [branchSet]

theorem sBranch_fst {δ : ℝ} {x : ℝ} {n : ℕ} :
    (sBranch δ x n).1 = 1 := by
  unfold sBranch; split_ifs <;> rfl

theorem sBranch_snd {δ : ℝ} {x : ℝ} {n : ℕ} :
    (sBranch δ x n).2 = 1 - sDigit δ x n := by
  unfold sBranch sDigit; split_ifs <;> norm_num

theorem sBranch_sum {δ : ℝ} {x : ℝ} {n : ℕ} :
    (sBranch δ x n).1 + (sBranch δ x n).2 = 2 - sDigit δ x n := by
  rw [sBranch_fst, sBranch_snd]; ring

/-- Weighted geometric series with weights in `[0, 1]` are
summable. -/
theorem summable_weighted {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {c : ℕ → ℝ} (hc : ∀ k, c k ≤ 1) (hc0 : ∀ k, 0 ≤ c k) :
    Summable (fun k => δ ^ k * c k) := by
  apply GoldenWindowProof.summable_of_norm_bounded (fun k => δ ^ k)
    (summable_geometric_of_lt_one hδ0 hδ1)
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hδ0,
    abs_of_nonneg (hc0 k)]
  calc δ ^ k * c k ≤ δ ^ k * 1 :=
        mul_le_mul_of_nonneg_left (hc k) (pow_nonneg hδ0 k)
    _ = δ ^ k := mul_one _

/-- … and their sums lie in `[0, (1-δ)⁻¹]`. -/
theorem tsum_weighted_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {c : ℕ → ℝ} (hc : ∀ k, c k ≤ 1) (hc0 : ∀ k, 0 ≤ c k) :
    0 ≤ ∑' k, δ ^ k * c k ∧ ∑' k, δ ^ k * c k ≤ (1 - δ)⁻¹ := by
  have hs := summable_weighted hδ0 hδ1 hc hc0
  refine ⟨tsum_nonneg (fun k => mul_nonneg (pow_nonneg hδ0 k) (hc0 k)),
    ?_⟩
  calc ∑' k, δ ^ k * c k ≤ ∑' k, δ ^ k * 1 :=
        hs.tsum_le_tsum
          (fun k => mul_le_mul_of_nonneg_left (hc k) (pow_nonneg hδ0 k))
          (by simpa using summable_geometric_of_lt_one hδ0 hδ1)
    _ = (1 - δ)⁻¹ := by
        simp only [mul_one]
        exact tsum_geometric_of_lt_one hδ0 hδ1

open Classical in
/-- The survivor orbit recursion: `(T δ)^[n] x = b n + δ (T δ)^[n+1] x`,
where `b n` is the digit of the `n`-th iterate. -/
theorem survivor_orbit_rec {δ : ℝ} (hδ : δ ∈ GoldenWindowProof.window)
    {x : ℝ} (hx : x ∈ GoldenWindowProof.survivorS δ) (n : ℕ) :
    (GoldenWindowProof.T δ)^[n] x
      = sDigit δ x n + δ * (GoldenWindowProof.T δ)^[n + 1] x := by
  obtain ⟨hδ0, -, -, -, -, -, -⟩ := window_facts hδ
  have hsucc : (GoldenWindowProof.T δ)^[n + 1] x
      = GoldenWindowProof.T δ ((GoldenWindowProof.T δ)^[n] x) :=
    Function.iterate_succ_apply' _ _ _
  rw [hsucc]
  by_cases hR : (GoldenWindowProof.T δ)^[n] x ∈ GoldenWindowProof.R δ
  · have hd : sDigit δ x n = 1 := by
      unfold sDigit; rw [if_pos hR]
    have hT : GoldenWindowProof.T δ ((GoldenWindowProof.T δ)^[n] x)
        = ((GoldenWindowProof.T δ)^[n] x - 1) / δ := by
      show (if (GoldenWindowProof.T δ)^[n] x ∈ GoldenWindowProof.R δ
          then ((GoldenWindowProof.T δ)^[n] x - 1) / δ
          else (GoldenWindowProof.T δ)^[n] x / δ)
        = ((GoldenWindowProof.T δ)^[n] x - 1) / δ
      rw [if_pos hR]
    rw [hd, hT, mul_div_cancel₀ _ hδ0.ne']
    ring
  · have hd : sDigit δ x n = 0 := by
      unfold sDigit; rw [if_neg hR]
    have hT : GoldenWindowProof.T δ ((GoldenWindowProof.T δ)^[n] x)
        = (GoldenWindowProof.T δ)^[n] x / δ := by
      show (if (GoldenWindowProof.T δ)^[n] x ∈ GoldenWindowProof.R δ
          then ((GoldenWindowProof.T δ)^[n] x - 1) / δ
          else (GoldenWindowProof.T δ)^[n] x / δ)
        = (GoldenWindowProof.T δ)^[n] x / δ
      rw [if_neg hR]
    rw [hd, hT, mul_div_cancel₀ _ hδ0.ne']
    ring

/-- The weight series of the survivor digits:
`w n = ∑' k, δ^k * b (n + k)`. -/
noncomputable def sWeight (δ : ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  ∑' k, δ ^ k * sDigit δ x (n + k)

/-- The weight series equals the survivor orbit:
`w n = (T δ)^[n] x`.  Both sides satisfy the same recursion
`w n = b n + δ w (n+1)`; the difference is `δ^N` times a bounded
term for every `N`, hence zero. -/
theorem sWeight_eq_orbit {δ : ℝ} (hδ : δ ∈ GoldenWindowProof.window)
    {x : ℝ} (hx : x ∈ GoldenWindowProof.survivorS δ) (n : ℕ) :
    sWeight δ x n = (GoldenWindowProof.T δ)^[n] x := by
  obtain ⟨hδ0, hδ1, -, -, hX0, hX1, hδX⟩ := window_facts hδ
  have hd1 : ∀ m k, sDigit δ x (m + k) ≤ 1 := fun m k => sDigit_le_one
  have hd0 : ∀ m k, 0 ≤ sDigit δ x (m + k) := fun m k => sDigit_nonneg
  have hrec : ∀ m, sWeight δ x m
      = sDigit δ x m + δ * sWeight δ x (m + 1) := by
    intro m
    have hs : Summable (fun k => δ ^ k * sDigit δ x (m + k)) :=
      summable_weighted hδ0.le hδ1 (hd1 m) (hd0 m)
    have h := hs.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one] at h
    have h0 : δ ^ 0 * sDigit δ x (m + 0) = sDigit δ x m := by simp
    rw [h0] at h
    have hshift : (∑' k, δ ^ (k + 1) * sDigit δ x (m + (k + 1)))
        = δ * sWeight δ x (m + 1) := by
      unfold sWeight
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      have e : m + (k + 1) = m + 1 + k := by omega
      rw [e, pow_succ]; ring
    rw [hshift] at h
    exact h.symm
  have hw_bound : ∀ m, |sWeight δ x m| ≤ (1 - δ)⁻¹ := by
    intro m
    have hb : 0 ≤ sWeight δ x m ∧ sWeight δ x m ≤ (1 - δ)⁻¹ :=
      tsum_weighted_le hδ0.le hδ1 (hd1 m) (hd0 m)
    rw [abs_of_nonneg hb.1]
    exact hb.2
  have hT_bound : ∀ m, |(GoldenWindowProof.T δ)^[m] x|
      ≤ GoldenWindowProof.X δ := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | -
    · show |x| ≤ GoldenWindowProof.X δ
      rw [abs_of_nonneg hx.1.1]; exact hx.1.2
    · rcases hx.2 m with hL | hR
      · rw [abs_of_nonneg hL.1]
        have hδX' : δ * GoldenWindowProof.X δ ≤ GoldenWindowProof.X δ :=
          mul_le_of_le_one_left hX0.le hδ1.le
        linarith [hL.2]
      · rw [abs_of_nonneg (by linarith [hR.1])]; exact hR.2
  have hC : ∀ m, |sWeight δ x m - (GoldenWindowProof.T δ)^[m] x|
      ≤ (1 - δ)⁻¹ + GoldenWindowProof.X δ := by
    intro m
    calc |sWeight δ x m - (GoldenWindowProof.T δ)^[m] x|
        ≤ |sWeight δ x m| + |(GoldenWindowProof.T δ)^[m] x| :=
          abs_sub _ _
      _ ≤ (1 - δ)⁻¹ + GoldenWindowProof.X δ :=
          add_le_add (hw_bound m) (hT_bound m)
  have he : ∀ N, sWeight δ x n - (GoldenWindowProof.T δ)^[n] x
      = δ ^ N * (sWeight δ x (n + N)
        - (GoldenWindowProof.T δ)^[n + N] x) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        have e1 : sWeight δ x (n + N) - (GoldenWindowProof.T δ)^[n + N] x
            = δ * (sWeight δ x (n + N + 1)
              - (GoldenWindowProof.T δ)^[n + N + 1] x) := by
          rw [hrec (n + N), survivor_orbit_rec hδ hx (n + N)]
          ring
        have e2 : n + (N + 1) = n + N + 1 := by omega
        rw [e2, pow_succ, mul_assoc, ← e1, ← ih]
  by_contra hne
  have he0 : sWeight δ x n - (GoldenWindowProof.T δ)^[n] x ≠ 0 :=
    sub_ne_zero.mpr hne
  have htend : Filter.Tendsto
      (fun N : ℕ => δ ^ N * ((1 - δ)⁻¹ + GoldenWindowProof.X δ))
      Filter.atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1
    simpa using h.mul_const _
  obtain ⟨N, hN⟩ :=
    (htend.eventually (Iio_mem_nhds (abs_pos.mpr he0))).exists
  have hle : |sWeight δ x n - (GoldenWindowProof.T δ)^[n] x|
      ≤ δ ^ N * ((1 - δ)⁻¹ + GoldenWindowProof.X δ) := by
    have h1 : |sWeight δ x n - (GoldenWindowProof.T δ)^[n] x|
        = |δ ^ N * (sWeight δ x (n + N)
          - (GoldenWindowProof.T δ)^[n + N] x)| := by rw [he N]
    rw [h1, abs_mul, abs_of_nonneg (pow_nonneg hδ0.le N)]
    exact mul_le_mul_of_nonneg_left (hC (n + N)) (pow_nonneg hδ0.le N)
  linarith

/-- The series point above the survivor orbit: the point whose
`n`-th tail is built from the branches from step `n` on. -/
noncomputable def sPoint (δ : ℝ) (x : ℝ) (n : ℕ) : Pt :=
  ((1 - δ) * ∑' k, δ ^ k * (sBranch δ x (n + k)).1,
   (1 - δ) * ∑' k, δ ^ k * (sBranch δ x (n + k)).2)

theorem sBranch_snd_mem {δ : ℝ} {x : ℝ} {n : ℕ} :
    (sBranch δ x n).2 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [sBranch_snd]
  exact ⟨by linarith [sDigit_le_one (δ := δ) (x := x) (n := n)],
    by linarith [sDigit_nonneg (δ := δ) (x := x) (n := n)]⟩

theorem sPoint_mem_unitSq {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (x : ℝ) (n : ℕ) : sPoint δ x n ∈ unitSq := by
  have h1ne : (1 : ℝ) - δ ≠ 0 := by linarith
  have key : ∀ c : ℕ → ℝ, (∀ k, c k ≤ 1) → (∀ k, 0 ≤ c k) →
      (1 - δ) * ∑' k, δ ^ k * c k ∈ Set.Icc (0 : ℝ) 1 := by
    intro c hc hc0
    have hb := tsum_weighted_le hδ0 hδ1 hc hc0
    refine ⟨mul_nonneg (by linarith) hb.1, ?_⟩
    calc (1 - δ) * ∑' k, δ ^ k * c k ≤ (1 - δ) * (1 - δ)⁻¹ :=
          mul_le_mul_of_nonneg_left hb.2 (by linarith)
      _ = 1 := mul_inv_cancel₀ h1ne
  refine ⟨key _ (fun k => le_of_eq sBranch_fst) (fun k => ?_),
    key _ (fun k => ?_) (fun k => ?_)⟩
  · rw [sBranch_fst]; norm_num
  · exact (sBranch_snd_mem (δ := δ) (x := x) (n := n + k)).2
  · exact (sBranch_snd_mem (δ := δ) (x := x) (n := n + k)).1

/-- The `u`-value of the series point is the weight series. -/
theorem u_sPoint {δ : ℝ} (hδ : δ ∈ GoldenWindowProof.window)
    (x : ℝ) (n : ℕ) : u δ (sPoint δ x n) = sWeight δ x n := by
  obtain ⟨hδ0, hδ1, -, -, -, -, -⟩ := window_facts hδ
  have h1ne : (1 : ℝ) - δ ≠ 0 := by linarith
  have hs1 : Summable (fun k => δ ^ k * (sBranch δ x (n + k)).1) := by
    apply summable_weighted hδ0.le hδ1
    · intro k; exact le_of_eq sBranch_fst
    · intro k; rw [sBranch_fst]; norm_num
  have hs2 : Summable (fun k => δ ^ k * (sBranch δ x (n + k)).2) := by
    apply summable_weighted hδ0.le hδ1
    · intro k
      exact (sBranch_snd_mem (δ := δ) (x := x) (n := n + k)).2
    · intro k
      exact (sBranch_snd_mem (δ := δ) (x := x) (n := n + k)).1
  have hsum : (sPoint δ x n).1 + (sPoint δ x n).2
      = (1 - δ) * ∑' k, δ ^ k * (2 - sDigit δ x (n + k)) := by
    show (1 - δ) * (∑' k, δ ^ k * (sBranch δ x (n + k)).1)
        + (1 - δ) * (∑' k, δ ^ k * (sBranch δ x (n + k)).2) = _
    rw [← mul_add, ← hs1.tsum_add hs2]
    congr 1
    apply tsum_congr
    intro k
    rw [← mul_add, sBranch_sum]
  have htsum : ∑' k, δ ^ k * (2 - sDigit δ x (n + k))
      = 2 * (1 - δ)⁻¹ - sWeight δ x n := by
    have hA : Summable (fun k => 2 * δ ^ k) :=
      (summable_geometric_of_lt_one hδ0.le hδ1).mul_left 2
    have hB : Summable (fun k => δ ^ k * sDigit δ x (n + k)) :=
      summable_weighted hδ0.le hδ1 (fun k => sDigit_le_one)
        (fun k => sDigit_nonneg)
    have hfun : (fun k => δ ^ k * (2 - sDigit δ x (n + k)))
        = (fun k => 2 * δ ^ k - δ ^ k * sDigit δ x (n + k)) := by
      funext k; ring
    rw [hfun, hA.tsum_sub hB, tsum_mul_left,
      tsum_geometric_of_lt_one hδ0.le hδ1]
    rfl
  have hmul : (1 - δ) * (2 * (1 - δ)⁻¹ - sWeight δ x n)
      = 2 - (1 - δ) * sWeight δ x n := by
    have e : (1 - δ) * (2 * (1 - δ)⁻¹) = 2 := by
      calc (1 - δ) * (2 * (1 - δ)⁻¹)
          = 2 * ((1 - δ) * (1 - δ)⁻¹) := by ring
        _ = 2 := by rw [mul_inv_cancel₀ h1ne, mul_one]
    rw [mul_sub, e]
  rw [u, hsum, htsum, hmul]
  have e2 : 2 - (2 - (1 - δ) * sWeight δ x n)
      = (1 - δ) * sWeight δ x n := by ring
  rw [e2]
  exact mul_div_cancel_left₀ _ h1ne

/-- One series step: peeling the head term off the series. -/
theorem series_step {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {d : ℕ → ℝ} (hd : ∀ k, d k ≤ 1) (hd0 : ∀ k, 0 ≤ d k) (n : ℕ) :
    (1 - δ) * ∑' k, δ ^ k * d (n + k)
      = δ * ((1 - δ) * ∑' k, δ ^ k * d (n + 1 + k)) + (1 - δ) * d n := by
  have hs : Summable (fun k => δ ^ k * d (n + k)) :=
    summable_weighted hδ0 hδ1 (fun k => hd _) (fun k => hd0 _)
  have h := hs.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at h
  have h0 : δ ^ 0 * d (n + 0) = d n := by simp
  rw [h0] at h
  have hshift : (∑' k, δ ^ (k + 1) * d (n + (k + 1)))
      = δ * ∑' k, δ ^ k * d (n + 1 + k) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    have e : n + (k + 1) = n + 1 + k := by omega
    rw [e, pow_succ]; ring
  rw [hshift] at h
  rw [← h]
  ring

theorem sPoint_step {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (x : ℝ) (n : ℕ) :
    sPoint δ x n = G δ (sBranch δ x n) (sPoint δ x (n + 1)) := by
  rw [Prod.ext_iff]
  constructor
  · show (1 - δ) * ∑' k, δ ^ k * (sBranch δ x (n + k)).1
        = δ * ((1 - δ) * ∑' k, δ ^ k * (sBranch δ x (n + 1 + k)).1)
          + (1 - δ) * (sBranch δ x n).1
    exact series_step hδ0 hδ1
      (fun k => le_of_eq (sBranch_fst (δ := δ) (x := x) (n := k)))
      (fun k => by rw [sBranch_fst (δ := δ) (x := x) (n := k)]; norm_num) n
  · show (1 - δ) * ∑' k, δ ^ k * (sBranch δ x (n + k)).2
        = δ * ((1 - δ) * ∑' k, δ ^ k * (sBranch δ x (n + 1 + k)).2)
          + (1 - δ) * (sBranch δ x n).2
    exact series_step hδ0 hδ1
      (fun k => (sBranch_snd_mem (δ := δ) (x := x) (n := k)).2)
      (fun k => (sBranch_snd_mem (δ := δ) (x := x) (n := k)).1) n

theorem sPoint_mem_D {δ : ℝ} (hδ : δ ∈ GoldenWindowProof.window)
    {x : ℝ} (hx : x ∈ GoldenWindowProof.survivorS δ) (n : ℕ) :
    sPoint δ x n ∈ D δ := by
  obtain ⟨hδ0, hδ1, -, -, hX0, hX1, hδX⟩ := window_facts hδ
  rw [mem_D_iff_u_le hδ0 hδ1, u_sPoint hδ x n, sWeight_eq_orbit hδ hx n]
  rcases Nat.eq_zero_or_pos n with rfl | -
  · show x ≤ GoldenWindowProof.X δ; exact hx.1.2
  · rcases hx.2 n with hL | hR
    · have hδX' : δ * GoldenWindowProof.X δ ≤ GoldenWindowProof.X δ :=
        mul_le_of_le_one_left hX0.le hδ1.le
      linarith [hL.2]
    · exact hR.2

/-- The `⊇` direction: every survivor lifts to a point of
`Q ∩ D`, via the series path and coinduction on `PathSet`. -/
theorem survivorS_subset {δ : ℝ} (hδ : δ ∈ GoldenWindowProof.window) :
    GoldenWindowProof.survivorS δ ⊆ u δ '' (Q δ ∩ D δ) := by
  obtain ⟨hδ0, hδ1, -, -, -, -, -⟩ := window_facts hδ
  intro x hx
  refine ⟨sPoint δ x 0, ⟨?_, sPoint_mem_D hδ hx 0⟩, ?_⟩
  · apply PathSet_subset_Q
    exact ⟨fun n => sPoint δ x n, rfl, fun n =>
      ⟨sPoint_mem_D hδ hx n, sPoint_mem_unitSq hδ0.le hδ1 x n,
        sBranch δ x n, sBranch_mem, sPoint_step hδ0.le hδ1 x n⟩⟩
  · rw [u_sPoint hδ x 0, sWeight_eq_orbit hδ hx 0]
    rfl

/-- Bundle item (4): in the golden window, the projection of
`Q δ ∩ D δ` under `u` is exactly `survivorS δ`. -/
theorem projection_proof : projection_statement := by
  intro δ hδ
  exact Set.Subset.antisymm (image_subset hδ) (survivorS_subset hδ)

end TrinityFaceProof
