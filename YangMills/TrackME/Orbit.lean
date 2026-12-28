import YangMills.TrackME.Reference

/-!
# Track ME, part 3: one decimation step, telescoped

`f_n = decW su2 2 β n` is the Migdal-Kadanoff orbit of the Wilson weight (`b = 2`, `d = 4`).
**Unproved inputs**, as `Prop`s:

* `OneStep δ L₀ A`: along the orbit, for the first `A β` steps, doubling the box in the theory with weight
  `f_n` lowers the defect at least as much as one decimation step does, unless it is already `≤ δ`.
* `SharpFlow A ε L₀`: after `⌊A β⌋` steps the decimated weight has defect `≤ ε` on the fixed box `L₀`.
  This concerns weights on one copy of SU(2) and one fixed box only.

`lossySeed_of_oneStep`: they give `LossySeed s` when `3π²/11 < A log 2 < s · 3π²/11`.
`su2ScalingSeed_of_oneStep`: with `TwoSpacing` they give T3.

The statement for U(1) is expected to be false (not proved here): the decimation flow moves the U(1)
coupling by an exponentially small amount, and in the Coulomb phase the defect does not fall at all.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMills.TrackF

namespace YangMills.TrackME

/-- **UNPROVED INPUT.** One decimation step dominates one doubling, on the SU(2) orbit. -/
def OneStep (δ : ℝ) (L₀ : ℕ) (A : ℝ) : Prop :=
  ∀ᶠ β in atTop, ∀ n m : ℕ, ((n + m + 1 : ℕ) : ℝ) ≤ A * β →
    defectW UGroup.su2 (decW UGroup.su2 2 β n) (2 ^ (m + 1) * L₀) ≤
      max (defectW UGroup.su2 (decW UGroup.su2 2 β (n + 1)) (2 ^ m * L₀)) δ

/-- **UNPROVED INPUT (one-link analysis).** The flow is at strong coupling after `⌊A β⌋` steps. -/
def SharpFlow (A ε : ℝ) (L₀ : ℕ) : Prop :=
  ∀ᶠ β in atTop, defectW UGroup.su2 (decW UGroup.su2 2 β ⌊A * β⌋₊) L₀ ≤ ε

/-- Telescoping: `m` doublings against `m` decimation steps. -/
theorem telescope {W : ℕ → ℕ → ℝ} {δ : ℝ} {L₀ N : ℕ}
    (h : ∀ n m, n + m + 1 ≤ N → W n (2 ^ (m + 1) * L₀) ≤ max (W (n + 1) (2 ^ m * L₀)) δ) :
    ∀ m n, n + m = N → W n (2 ^ m * L₀) ≤ max (W N L₀) δ := by
  intro m
  induction m with
  | zero => rintro n rfl; simp
  | succ m ih =>
    intro n hn
    exact (h n m (by omega)).trans (max_le (ih (n + 1) (by omega)) (le_max_right _ _))

theorem defect_le_of_oneStep {δ ε A : ℝ} {L₀ : ℕ} (hA : 0 ≤ A) (h1 : OneStep δ L₀ A)
    (h2 : SharpFlow A ε L₀) :
    ∀ᶠ β in atTop, defect UGroup.su2 β (2 ^ ⌊A * β⌋₊ * L₀) ≤ max ε δ := by
  filter_upwards [h1, h2, eventually_ge_atTop 0] with β a1 a2 hβ
  have h := telescope (W := fun n L => defectW UGroup.su2 (decW UGroup.su2 2 β n) L)
    (N := ⌊A * β⌋₊) (fun n m hnm => a1 n m
      ((Nat.cast_le.2 hnm).trans (Nat.floor_le (by positivity)))) ⌊A * β⌋₊ 0 (by omega)
  rw [← defectW_wilson]
  exact h.trans (max_le_max_right _ a2)

/-- The leading exponent of the two-loop length. -/
def c₀ : ℝ := 3 * Real.pi ^ 2 / 11

theorem c₀_pos : 0 < c₀ := by unfold c₀; positivity

/-- Any exponential rate below `s c₀` is eventually below `ξ^s`. -/
theorem eventually_exp_le {a s M : ℝ} (hs : 0 < s) (ha : a < s * c₀) :
    ∀ᶠ β in atTop, Real.exp (M + a * β) ≤ twoLoopLength β ^ s := by
  set k : ℝ := 6 * Real.pi ^ 2 / 11 with hk
  have hk0 : 0 < k := by positivity
  set g := s * c₀ - a with hg
  have hg0 : 0 < g := sub_pos.2 ha
  have hη : 0 < g / (2 * s * k) := by positivity
  have hlog := (tendsto_id.const_mul_atTop hk0).eventually
    (Real.isLittleO_log_id_atTop.bound hη)
  filter_upwards [hlog, eventually_gt_atTop 0, eventually_ge_atTop (2 * M / g),
    eventually_ge_atTop (1 / k)] with β h1 hβ h2 h3
  have hkβ : 0 < k * β := by positivity
  have h1k : 1 ≤ k * β := by rw [div_le_iff₀ hk0] at h3; linarith
  have hl0 : 0 ≤ Real.log (k * β) := Real.log_nonneg h1k
  simp only [id, Real.norm_eq_abs, abs_of_nonneg hl0, abs_of_pos hkβ] at h1
  have h1' : s * Real.log (k * β) ≤ g / 2 * β := by
    calc s * Real.log (k * β) ≤ s * (g / (2 * s * k) * (k * β)) := by gcongr
      _ = _ := by field_simp
  have h2' : M ≤ g / 2 * β := by rw [div_le_iff₀ hg0] at h2; linarith
  have e : twoLoopLength β = Real.exp (c₀ * β - 51 / 121 * Real.log (k * β)) := by
    unfold twoLoopLength c₀
    rw [show 6 * Real.pi ^ 2 * β / 11 = k * β by rw [hk]; ring, Real.rpow_def_of_pos hkβ,
      ← Real.exp_add]
    congr 1; ring
  rw [e, ← Real.exp_mul]
  refine Real.exp_le_exp.2 ?_
  have : 51 / 121 * (s * Real.log (k * β)) ≤ s * Real.log (k * β) := by
    nlinarith [mul_nonneg hs.le hl0]
  have hgβ : g * β = s * c₀ * β - a * β := by rw [hg]; ring
  nlinarith

/-- Any exponential rate above `c₀` is eventually above `ξ`. -/
theorem eventually_le_exp {a M : ℝ} (ha : c₀ < a) :
    ∀ᶠ β in atTop, twoLoopLength β ≤ Real.exp (a * β - M) := by
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (M / (a - c₀)),
    eventually_ge_atTop (11 / (6 * Real.pi ^ 2))] with β hβ h2 h3
  have h1k : 1 ≤ 6 * Real.pi ^ 2 * β / 11 := by
    rw [div_le_iff₀ (by positivity)] at h3; linarith
  have h2' : M ≤ β * (a - c₀) := (div_le_iff₀ (sub_pos.2 ha)).1 h2
  unfold twoLoopLength
  calc _ ≤ 1 * Real.exp (3 * Real.pi ^ 2 * β / 11) := by
        gcongr; exact Real.rpow_le_one_of_one_le_of_nonpos h1k (by norm_num)
    _ ≤ _ := by
        rw [one_mul]; refine Real.exp_le_exp.2 ?_
        have : c₀ * β = 3 * Real.pi ^ 2 * β / 11 := by unfold c₀; ring
        nlinarith

/-- **A lossy seed from one decimation step and the sharp flow.** -/
theorem lossySeed_of_oneStep {δ ε A s : ℝ} {L₀ : ℕ} (hL₀ : 8 ≤ L₀) (hA : 0 < A) (hs : 0 < s)
    (hlo : c₀ < A * Real.log 2) (hhi : A * Real.log 2 < s * c₀) (hδ : δ ≤ 0.02) (hε : ε ≤ 0.02)
    (h1 : OneStep δ L₀ A) (h2 : SharpFlow A ε L₀) : LossySeed s := by
  have hL : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Eventually.frequently ?_
  filter_upwards [defect_le_of_oneStep hA.le h1 h2, eventually_gt_atTop 0,
    eventually_exp_le (M := Real.log L₀) hs hhi, eventually_le_exp (M := Real.log 2) hlo]
    with β hd hβ hup hdn
  have hfl := Nat.floor_le (show 0 ≤ A * β by positivity)
  have hfl' := Nat.lt_floor_add_one (A * β)
  have e2 : ((2 ^ ⌊A * β⌋₊ : ℕ) : ℝ) = Real.exp (⌊A * β⌋₊ * Real.log 2) := by
    push_cast; rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  refine ⟨2 ^ ⌊A * β⌋₊ * L₀, hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity)),
    hd.trans (max_le hε hδ), hdn.trans ?_, le_trans ?_ hup⟩
  · rw [Nat.cast_mul, e2]
    refine le_trans (Real.exp_le_exp.2 ?_) (le_mul_of_one_le_right (Real.exp_pos _).le
      (by exact_mod_cast (by omega : 1 ≤ L₀)))
    nlinarith
  · rw [Nat.cast_mul, e2, Real.exp_add, Real.exp_log hL, mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hL.le
    nlinarith

/-- **T3 from one decimation step, the sharp flow and the two-spacing comparison.** The decimation rate
may exceed the true one by the factor `1 + α/4`. All three inputs are open. -/
theorem su2ScalingSeed_of_oneStep {δ ε A C α b K : ℝ} {L₀ : ℕ} (hL₀ : 8 ≤ L₀) (hA : 0 < A)
    (hC : 0 ≤ C) (hK : 0 < K) (hb : 0 < b)
    (hlo : c₀ < A * Real.log 2) (hhi : A * Real.log 2 < (1 + α / 4) * c₀)
    (hδ : δ ≤ 0.02) (hε : ε ≤ 0.02)
    (h1 : OneStep δ L₀ A) (h2 : SharpFlow A ε L₀) (h3 : TwoSpacing C α b K) : SU2ScalingSeed := by
  have hc := c₀_pos
  obtain ⟨s, hs1, hs2⟩ := exists_between ((div_lt_iff₀ hc).2 hhi)
  have hs0 : 0 < s := lt_trans (div_pos (hc.trans hlo) hc) hs1
  exact su2ScalingSeed_of_lossy hC hK hb (by linarith) h3
    (lossySeed_of_oneStep hL₀ hA hs0 hlo ((div_lt_iff₀ hc).1 hs1) hδ hε h1 h2)

/-- The rate `A = 4` seen in the numerics fits as soon as `α ≥ 1/2`. -/
theorem rate_four_admissible : c₀ < 4 * Real.log 2 ∧ 4 * Real.log 2 < (1 + (1 / 2 : ℝ) / 4) * c₀ := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  unfold c₀
  constructor <;> nlinarith

end YangMills.TrackME

#print axioms YangMills.TrackME.lossySeed_of_oneStep
#print axioms YangMills.TrackME.su2ScalingSeed_of_oneStep
#print axioms YangMills.TrackME.rate_four_admissible
