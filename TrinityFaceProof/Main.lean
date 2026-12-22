module

public import Mathlib
public import GoldenWindowProof.Basic
public import TrinityFaceProof.Basic

/-!
# Trinity-Infinity paper 4, face `x₁ = 1`: bundle items (1) and (3)

Item (1): the operator defined by all three players' incentive
constraints coincides with the operator `Φ` defined by player 1's
constraint alone.  The all-players region `D_all` is taken in the
"three conditions on the continuation point" form.  The
conditional, per-profile form of the manuscript's §Setting was
subsequently checked verbatim (Claude Code, 2026-12-22, against
`golden-window-resolution.tex` lines 388–411 and 755) and is
formalised below as `D_cond` / `Φ_cond`: under a profile `a`, the
constraint `φᵢ(y) ≥ ε` is imposed only on players with `aᵢ = 1`.
On the face `x₁ = 1` the three operators coincide, by the sandwich
`Φ_all ⊆ Φ_cond ⊆ Φ` together with `Φ_all = Φ`; see `Φ_cond_eq`.

Item (3): for `1/2 ≤ δ < 1/φ`, `Q δ` is the four-point set
`{(1,1), (1,δ), (δ,1), (δ,δ)}`.
-/

@[expose] public section

open Set Topology

namespace TrinityFaceProof

/-! ## Bundle item (1): all players' constraints = player 1's alone -/

/-- The all-players admissible region on the face:
`φ₁(y) = y₂ + y₃ - 1`, `φ₂(y) = 1 + y₃ - y₂`, `φ₃(y) = 1 + y₂ - y₃`
must all be `≥ ε = (1-δ)/δ`. -/
def D_all (δ : ℝ) : Set Pt :=
  {y ∈ unitSq | (1 - δ) / δ ≤ y.1 + y.2 - 1 ∧ (1 - δ) / δ ≤ 1 + y.2 - y.1
    ∧ (1 - δ) / δ ≤ 1 + y.1 - y.2}

/-- The operator built from `D_all` instead of `D`. -/
def Φ_all (δ : ℝ) (F : Set Pt) : Set Pt :=
  ⋃ a ∈ branchSet, G δ a '' (F ∩ D_all δ ∩ unitSq)

theorem D_all_eq {δ : ℝ} (hδ0 : 0 < δ) : D_all δ = D δ ∩ unitSq := by
  have hδne : δ ≠ 0 := ne_of_gt hδ0
  have hε : (1 - δ) / δ = 1 / δ - 1 := by
    rw [sub_div, div_self hδne]
  ext y
  constructor
  · intro h
    obtain ⟨hsq, h1, -, -⟩ := h
    refine ⟨?_, hsq⟩
    show 1 / δ ≤ y.1 + y.2
    rw [hε] at h1
    linarith
  · intro h
    obtain ⟨hD, hsq⟩ := h
    have hsq' := hsq
    obtain ⟨⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩⟩ := hsq'
    have hD' : (1 : ℝ) / δ ≤ y.1 + y.2 := hD
    refine ⟨hsq, ?_, ?_, ?_⟩ <;> rw [hε] <;> linarith

theorem Φ_all_eq {δ : ℝ} (hδ0 : 0 < δ) : Φ_all δ = Φ δ := by
  have key : ∀ F : Set Pt, F ∩ D_all δ ∩ unitSq = F ∩ D δ ∩ unitSq := by
    intro F
    rw [D_all_eq hδ0]
    ext z
    simp only [Set.mem_inter_iff]
    tauto
  funext F
  simp only [Φ_all, Φ, key]

/-! ## Bundle item (1), conditional form: the manuscript's §Setting

Claude Code's verbatim check of the manuscript
(`golden-window-resolution.tex`, §Setting, lines 388–411 and 755):
the incentive constraints there are *conditional* — under a
profile `a`, the constraint `φᵢ(y) ≥ ε` (with `ε = (1-δ)/δ`) is
imposed only on players `i` who cooperate (`aᵢ = 1`); a
defector's constraint is void.  The expectation `E` in the
manuscript belongs to the public-randomisation device and drops
out for the pure-strategy, device-free set `Q` here.  On the face
`x₁ = 1`, player 1 always cooperates, so the `φ₁` constraint is
imposed unconditionally, and players 2 and 3 correspond to the
two coordinates of `a`. -/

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

/-- Sandwich, left side: the all-players region is contained in
every conditional region — imposing all three constraints is
stronger than imposing only the cooperators'. -/
theorem D_all_subset_D_cond {δ : ℝ} (a : Pt) : D_all δ ⊆ D_cond δ a := by
  intro y hy
  obtain ⟨hsq, h1, h2, h3⟩ := hy
  exact ⟨hsq, h1, fun _ => h2, fun _ => h3⟩

/-- Sandwich, right side: every conditional region is contained
in player 1's region (intersected with the square), because
player 1 always cooperates on the face, so the `φ₁` constraint —
which is exactly player 1's condition `y.1 + y.2 ≥ 1/δ` — is
imposed under every profile. -/
theorem D_cond_subset {δ : ℝ} (hδ0 : 0 < δ) (a : Pt) :
    D_cond δ a ⊆ D δ ∩ unitSq := by
  have hε : (1 - δ) / δ = 1 / δ - 1 := by
    rw [sub_div, div_self (ne_of_gt hδ0)]
  intro y hy
  obtain ⟨hsq, h1, -, -⟩ := hy
  refine ⟨?_, hsq⟩
  show 1 / δ ≤ y.1 + y.2
  rw [hε] at h1
  linarith

/-- The conditional region equals player 1's region (intersected
with the square): `⊆` is `D_cond_subset`, and `⊇` goes through
`D_all` — player 1's constraint alone implies all three
(`D_all_eq`), hence in particular the conditional ones. -/
theorem D_cond_eq {δ : ℝ} (hδ0 : 0 < δ) (a : Pt) :
    D_cond δ a = D δ ∩ unitSq := by
  apply Set.Subset.antisymm (D_cond_subset hδ0 a)
  intro y hy
  exact D_all_subset_D_cond a (by rw [D_all_eq hδ0]; exact hy)

/-- Bundle item (1), conditional form: the operator of the
manuscript's §Setting coincides with `Φ`. -/
theorem Φ_cond_eq {δ : ℝ} (hδ0 : 0 < δ) : Φ_cond δ = Φ δ := by
  have key : ∀ (a : Pt) (F : Set Pt),
      F ∩ D_cond δ a ∩ unitSq = F ∩ D δ ∩ unitSq := by
    intro a F
    rw [D_cond_eq hδ0 a]
    ext z
    simp only [Set.mem_inter_iff]
    tauto
  funext F
  simp only [Φ_cond, Φ, key]

/-- All three forms of the operator coincide:
`Φ_cond = Φ_all = Φ`. -/
theorem Φ_cond_eq_Φ_all {δ : ℝ} (hδ0 : 0 < δ) : Φ_cond δ = Φ_all δ := by
  rw [Φ_cond_eq hδ0, Φ_all_eq hδ0]

/-! ## The projection coordinate `u` and the bound `X` -/

/-- The projection coordinate `u(y) = (2 - (y₂ + y₃)) / (1 - δ)`. -/
noncomputable def u (δ : ℝ) (y : Pt) : ℝ := (2 - (y.1 + y.2)) / (1 - δ)

theorem u_le_X {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {y : Pt} (hy : y ∈ D δ) :
    u δ y ≤ GoldenWindowProof.X δ := by
  have hδne : δ ≠ 0 := ne_of_gt hδ0
  have h1ne : (1 : ℝ) - δ ≠ 0 := by linarith
  have hXu : (2 - 1 / δ) / (1 - δ) = GoldenWindowProof.X δ := by
    rw [GoldenWindowProof.X]
    field_simp
  rw [← hXu]
  show (2 - (y.1 + y.2)) / (1 - δ) ≤ (2 - 1 / δ) / (1 - δ)
  have hy' : (1 : ℝ) / δ ≤ y.1 + y.2 := hy
  gcongr <;> linarith

theorem u_nonneg {δ : ℝ} (hδ1 : δ < 1) {y : Pt} (hy : y ∈ unitSq) :
    0 ≤ u δ y := by
  apply div_nonneg _ (by linarith : (0 : ℝ) ≤ 1 - δ)
  have h1 := hy.1.2
  have h2 := hy.2.2
  linarith

theorem u_G {δ : ℝ} (hδ1 : δ ≠ 1) (a w : Pt) :
    u δ (G δ a w) = (2 - (a.1 + a.2)) + δ * u δ w := by
  simp only [u, G]
  field_simp
  ring

theorem δ_lt_one_of_window {δ : ℝ} (hδ' : δ < 1 / GoldenWindowProof.φ) :
    δ < 1 := by
  have hφ1 : (1 : ℝ) < GoldenWindowProof.φ := Real.one_lt_goldenRatio
  have h : 1 / GoldenWindowProof.φ < 1 := by
    have h2 := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hφ1
    simpa using h2
  linarith

/-- `X δ < 1` exactly on `δ < 1/φ` (for `δ ≥ 1/2`):
`X < 1 ↔ δ² + δ - 1 < 0 ↔ δ < φ - 1 = 1/φ`. -/
theorem X_lt_one {δ : ℝ} (hδ : 1 / 2 ≤ δ)
    (hδ' : δ < 1 / GoldenWindowProof.φ) : GoldenWindowProof.X δ < 1 := by
  have hδ1 : δ < 1 := δ_lt_one_of_window hδ'
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hφpos : (0 : ℝ) < Real.goldenRatio := Real.goldenRatio_pos
  have h1φ : 1 / Real.goldenRatio = Real.goldenRatio - 1 := by
    rw [div_eq_iff (ne_of_gt hφpos)]
    nlinarith [hsq]
  have hδ'' : δ < Real.goldenRatio - 1 := by
    have h := hδ'
    rw [h1φ] at h
    exact h
  have hkey : δ ^ 2 + δ - 1 < 0 := by
    have hprod : (δ - (Real.goldenRatio - 1)) * (δ + Real.goldenRatio) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr hδ'') (by linarith)
    nlinarith [hsq, hprod]
  rw [GoldenWindowProof.X, div_lt_one (by positivity : (0 : ℝ) < δ * (1 - δ))]
  nlinarith [hkey]

/-! ## Bundle item (3): the four-point set -/

/-- Iteration along the fixed-point equation: if `y ∈ Q ∩ D` then
for every `n` there is `z ∈ Q ∩ D ∩ [0,1]²` with `u y = δⁿ · u z`,
because the digit `b = 2 - a₂ - a₃` is forced to be `0`. -/
theorem u_iter {δ : ℝ} (hδpos : 0 < δ) (hδ1 : δ < 1)
    (hX : GoldenWindowProof.X δ < 1)
    {y : Pt} (hy : y ∈ Q δ ∩ D δ) :
    ∀ n : ℕ, ∃ z ∈ Q δ ∩ D δ ∩ unitSq, u δ y = δ ^ n * u δ z := by
  intro n
  induction n with
  | zero =>
      refine ⟨y, ⟨hy, Q_subset_unitSq hδpos.le hδ1.le hy.1⟩, by simp⟩
  | succ n ih =>
      obtain ⟨z, hz, hEq⟩ := ih
      have hzQ : z ∈ Φ δ (Q δ) := by rw [Φ_Q]; exact hz.1.1
      rw [mem_Φ] at hzQ
      obtain ⟨a, ha, w, hw, hG⟩ := hzQ
      have huG : u δ z = (2 - (a.1 + a.2)) + δ * u δ w := by
        rw [← hG]; exact u_G (ne_of_lt hδ1) a w
      have huW : 0 ≤ u δ w := u_nonneg hδ1 hw.2
      have huZ : u δ z ≤ GoldenWindowProof.X δ := u_le_X hδpos hδ1 hz.1.2
      have hδuw : 0 ≤ δ * u δ w := mul_nonneg hδpos.le huW
      have hb0 : 2 - (a.1 + a.2) = 0 := by
        rcases branch_fst_eq ha with ha1 | ha1 <;>
          rcases branch_snd_eq ha with ha2 | ha2
        · exfalso; linarith
        · exfalso; linarith
        · exfalso; linarith
        · linarith
      refine ⟨w, hw, ?_⟩
      rw [hEq, huG, hb0, zero_add, pow_succ]
      ring

/-- Hence `u y = 0` for `y ∈ Q ∩ D` in the range `X δ < 1`. -/
theorem u_eq_zero {δ : ℝ} (hδpos : 0 < δ) (hδ1 : δ < 1)
    (hX : GoldenWindowProof.X δ < 1)
    {y : Pt} (hy : y ∈ Q δ ∩ D δ) : u δ y = 0 := by
  have hu0 : 0 ≤ u δ y :=
    u_nonneg hδ1 (Q_subset_unitSq hδpos.le hδ1.le hy.1)
  by_contra hne
  have hupos : 0 < u δ y := lt_of_le_of_ne hu0 (Ne.symm hne)
  by_cases hX0 : GoldenWindowProof.X δ ≤ 0
  · obtain ⟨z, hz, hEq⟩ := u_iter hδpos hδ1 hX hy 0
    have h1 : u δ y = u δ z := by simpa using hEq
    have h2 : u δ y ≤ GoldenWindowProof.X δ := by
      rw [h1]; exact u_le_X hδpos hδ1 hz.1.2
    linarith
  · have hX0 : (0 : ℝ) < GoldenWindowProof.X δ := not_le.mp hX0
    have htend : Filter.Tendsto (fun n : ℕ => δ ^ n) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hδpos.le hδ1
    have hev : ∀ᶠ n : ℕ in Filter.atTop, δ ^ n < u δ y / GoldenWindowProof.X δ :=
      htend.eventually (gt_mem_nhds (div_pos hupos hX0))
    obtain ⟨n, hn⟩ := Filter.Eventually.exists hev
    obtain ⟨z, hz, hEq⟩ := u_iter hδpos hδ1 hX hy n
    have hle : u δ y ≤ δ ^ n * GoldenWindowProof.X δ := by
      rw [hEq]
      exact mul_le_mul_of_nonneg_left (u_le_X hδpos hδ1 hz.1.2)
        (pow_nonneg hδpos.le n)
    have hlt : δ ^ n * GoldenWindowProof.X δ < u δ y := by
      rwa [lt_div_iff₀ hX0] at hn
    linarith

/-- The four-point set, as a `Set`. -/
def S4 (δ : ℝ) : Set Pt := {(1, 1), (1, δ), (δ, 1), (δ, δ)}

theorem one_one_mem_D {δ : ℝ} (hδ : 1 / 2 ≤ δ) (hδ0 : 0 < δ) :
    (1, 1) ∈ D δ := by
  have h : (1 : ℝ) / δ ≤ 2 := by
    have h2 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hδ
    simpa using h2
  show 1 / δ ≤ (1, 1).1 + (1, 1).2
  linarith

theorem S4_subset_Φ {δ : ℝ} (hδ : 1 / 2 ≤ δ) (hδ0 : 0 < δ) :
    S4 δ ⊆ Φ δ (S4 δ) := by
  have h11 : (1, 1) ∈ S4 δ ∩ D δ ∩ unitSq :=
    ⟨⟨by simp [S4], one_one_mem_D hδ hδ0⟩,
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
  intro y hy
  rw [mem_Φ]
  simp only [S4, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact ⟨(1, 1), by simp [branchSet], (1, 1), h11, by
      rw [Prod.ext_iff]; constructor <;> simp [G] <;> ring⟩
  · exact ⟨(1, 0), by simp [branchSet], (1, 1), h11, by
      rw [Prod.ext_iff]; constructor <;> simp [G] <;> ring⟩
  · exact ⟨(0, 1), by simp [branchSet], (1, 1), h11, by
      rw [Prod.ext_iff]; constructor <;> simp [G] <;> ring⟩
  · exact ⟨(0, 0), by simp [branchSet], (1, 1), h11, by
      rw [Prod.ext_iff]; constructor <;> simp [G] <;> ring⟩

theorem S4_subset_Q {δ : ℝ} (hδ : 1 / 2 ≤ δ) (hδ0 : 0 < δ) :
    S4 δ ⊆ Q δ :=
  subset_Q (S4_subset_Φ hδ hδ0)

theorem Q_inter_D_eq {δ : ℝ} (hδ : 1 / 2 ≤ δ)
    (hδ' : δ < 1 / GoldenWindowProof.φ) : Q δ ∩ D δ = {(1, 1)} := by
  have hδpos : (0 : ℝ) < δ := by linarith
  have hδ1 : δ < 1 := δ_lt_one_of_window hδ'
  have hX : GoldenWindowProof.X δ < 1 := X_lt_one hδ hδ'
  ext y
  constructor
  · intro hy
    have hu0 := u_eq_zero hδpos hδ1 hX hy
    have hsq := Q_subset_unitSq hδpos.le hδ1.le hy.1
    have hsum : y.1 + y.2 = 2 := by
      have h0 : (2 - (y.1 + y.2)) / (1 - δ) = 0 := hu0
      have hne : (1 : ℝ) - δ ≠ 0 := by linarith
      rcases div_eq_zero_iff.mp h0 with h | h
      · linarith
      · linarith
    have h1 : y.1 = 1 := by linarith [hsq.1.2, hsq.2.2]
    have h2 : y.2 = 1 := by linarith [hsq.1.2, hsq.2.2]
    exact Set.mem_singleton_iff.mpr (Prod.ext h1 h2)
  · intro hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact ⟨S4_subset_Q hδ hδpos (by simp [S4]), one_one_mem_D hδ hδpos⟩

theorem S4_mem_iff {δ : ℝ} {y : Pt} :
    y ∈ S4 δ ↔ (y.1 = 1 ∨ y.1 = δ) ∧ (y.2 = 1 ∨ y.2 = δ) := by
  constructor
  · intro h
    simp only [S4, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inl rfl, Or.inr rfl⟩
    · exact ⟨Or.inr rfl, Or.inl rfl⟩
    · exact ⟨Or.inr rfl, Or.inr rfl⟩
  · rintro ⟨h1, h2⟩
    simp only [S4, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Or.inl (Prod.ext h1 h2))
    · exact Or.inr (Or.inr (Or.inl (Prod.ext h1 h2)))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext h1 h2)))

/-- Bundle item (3): for `1/2 ≤ δ < 1/φ`,
`Q δ = {(1,1), (1,δ), (δ,1), (δ,δ)}`. -/
theorem Q_eq_four {δ : ℝ} (hδ : 1 / 2 ≤ δ)
    (hδ' : δ < 1 / GoldenWindowProof.φ) :
    Q δ = {(1, 1), (1, δ), (δ, 1), (δ, δ)} := by
  have hδpos : (0 : ℝ) < δ := by linarith
  have hδ1 : δ < 1 := δ_lt_one_of_window hδ'
  have hQD : Q δ ∩ D δ = {(1, 1)} := Q_inter_D_eq hδ hδ'
  have hQDS : Q δ ∩ D δ ∩ unitSq = {(1, 1)} := by
    ext z
    constructor
    · intro hz
      rw [← hQD]
      exact ⟨hz.1.1, hz.1.2⟩
    · intro hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      have h11 : (1, 1) ∈ Q δ ∩ D δ := by
        rw [hQD]; exact Set.mem_singleton (1, 1)
      exact ⟨h11, Q_subset_unitSq hδpos.le hδ1.le h11.1⟩
  have hz11 : (1, 1) ∈ Q δ ∩ D δ ∩ unitSq := by
    rw [hQDS]; exact Set.mem_singleton (1, 1)
  calc Q δ = Φ δ (Q δ) := (Φ_Q δ).symm
    _ = S4 δ := by
        ext y
        rw [mem_Φ]
        constructor
        · rintro ⟨a, ha, z, hz, rfl⟩
          have hz1 : z = (1, 1) := by
            have hzz : z ∈ Q δ ∩ D δ ∩ unitSq := hz
            rw [hQDS] at hzz
            exact Set.mem_singleton_iff.mp hzz
          rw [hz1]
          rw [S4_mem_iff]
          constructor
          · rcases branch_fst_eq ha with h | h
            · right
              show δ * 1 + (1 - δ) * a.1 = δ
              rw [h]; ring
            · left
              show δ * 1 + (1 - δ) * a.1 = 1
              rw [h]; ring
          · rcases branch_snd_eq ha with h | h
            · right
              show δ * 1 + (1 - δ) * a.2 = δ
              rw [h]; ring
            · left
              show δ * 1 + (1 - δ) * a.2 = 1
              rw [h]; ring
        · intro hy
          simp only [S4, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact ⟨(1, 1), by simp [branchSet], (1, 1), hz11, by
              rw [Prod.ext_iff]; constructor <;> simp [G] <;> ring⟩
          · exact ⟨(1, 0), by simp [branchSet], (1, 1), hz11, by
              rw [Prod.ext_iff]; constructor <;> simp [G] <;> ring⟩
          · exact ⟨(0, 1), by simp [branchSet], (1, 1), hz11, by
              rw [Prod.ext_iff]; constructor <;> simp [G] <;> ring⟩
          · exact ⟨(0, 0), by simp [branchSet], (1, 1), hz11, by
              rw [Prod.ext_iff]; constructor <;> simp [G] <;> ring⟩
    _ = {(1, 1), (1, δ), (δ, 1), (δ, δ)} := rfl

end TrinityFaceProof
