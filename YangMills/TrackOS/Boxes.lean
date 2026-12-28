import YangMills.TrackOS.Stop
import YangMills.TrackSF.Flow

/-!
# Track OS, part 2: larger starting boxes, a wider step, and the strong-coupling range

* `oneStep_enlarge`: `OneStep δ L₀ A` gives `OneStep δ (2^j L₀) A'` for `A' < A`. So the inequality gets
  weaker as `L₀` grows, while T3 follows from it at any `L₀ ≥ 8`: `su2ScalingSeed_of_someBox`.
* `su2ScalingSeed_of_step_three`: the same with scale factor `3`, where the flow input is a theorem of
  Track SF and the one-loop margin is above `25%` (`margin_three`), at the price of `α ≥ 1.6` in `TwoSpacing`.
* `oneStep_range`: the inequality is true, with no hypothesis, once
  `n ≥ 4β + (28/3) log (β π² (V + 1) / δ)`, `V` the plaquette count of the larger box.

`OneStep`, `StepTo` and `TwoSpacing` are open.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMills.TrackF YangMills.TrackME

namespace YangMills.TrackOS

/-- A larger starting box asks for less. -/
theorem oneStep_enlarge {δ A A' : ℝ} {L₀ : ℕ} (j : ℕ) (hA : A' < A) (h : OneStep δ L₀ A) :
    OneStep δ (2 ^ j * L₀) A' := by
  filter_upwards [h, eventually_ge_atTop ((j : ℝ) / (A - A'))] with β h1 h2 n m hnm
  rw [div_le_iff₀ (sub_pos.2 hA)] at h2
  have := h1 n (m + j) (by push_cast at hnm ⊢; nlinarith)
  rwa [show 2 ^ (m + j + 1) * L₀ = 2 ^ (m + 1) * (2 ^ j * L₀) by ring,
    show 2 ^ (m + j) * L₀ = 2 ^ m * (2 ^ j * L₀) by ring] at this

/-- **T3 from the one-step inequality at one starting box, however large.** -/
theorem su2ScalingSeed_of_someBox {δ C α b K : ℝ} (hC : 0 ≤ C) (hK : 0 < K) (hb : 0 < b)
    (hα : 1 / 4 ≤ α) (hδ : δ ≤ 0.02) (h1 : ∃ L₀ : ℕ, 8 ≤ L₀ ∧ OneStep δ L₀ 4.1)
    (h3 : TwoSpacing C α b K) : SU2ScalingSeed := by
  obtain ⟨L₀, hL, h⟩ := h1
  exact TrackSF.su2ScalingSeed_of_oneStep_sharp hL (by norm_num) hC hK hb
    (TrackSF.rate_admissible hα) hδ h h3

/-- Plaquette count entering the defect of the box `M`. -/
def V (M : ℕ) : ℝ := 2 * nP ![M, 2 * M, 2 * M, 2 * M] + nP ![2 * M, 2 * M, 2 * M, 2 * M]

theorem V_nonneg (M : ℕ) : 0 ≤ V M := by
  have := nP_nonneg ![M, 2 * M, 2 * M, 2 * M]
  have := nP_nonneg ![2 * M, 2 * M, 2 * M, 2 * M]
  unfold V; positivity

/-- **The strong-coupling range of `OneStep`, unconditional.** -/
theorem oneStep_range {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) {n m L₀ : ℕ} (hn1 : 1 ≤ n)
    (hn : 4 * β + 28 / 3 * Real.log (β * Real.pi ^ 2 / (δ / (V (2 ^ (m + 1) * L₀) + 1))) ≤ n) :
    defectW UGroup.su2 (decW UGroup.su2 2 β n) (2 ^ (m + 1) * L₀) ≤
      max (defectW UGroup.su2 (decW UGroup.su2 2 β (n + 1)) (2 ^ m * L₀)) δ := by
  have hV := V_nonneg (2 ^ (m + 1) * L₀)
  have he : 0 < δ / (V (2 ^ (m + 1) * L₀) + 1) := by positivity
  refine step_of_small he.le (fun x => TrackSF.su2_sharp_steps_two hβ le_rfl he hn1 hn x) ?_ _
  change V (2 ^ (m + 1) * L₀) * _ ≤ δ
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

/-- The flow at scale factor `b` is at strong coupling after `⌊A β⌋` steps, for `A > 1 / c0 b`. -/
theorem terminal_of_rate {b L₀ : ℕ} (hb : 2 ≤ b) {A ε : ℝ} (hA : 1 / TrackSF.c0 b < A)
    (hc : 0 < TrackSF.c0 b) (hh : 0 ≤ TrackSF.h0 b) (hε : 0 < ε) :
    Terminal b ε L₀ fun β => ⌊A * β⌋₊ := by
  have hV := V_nonneg L₀
  set e := ε / (V L₀ + 1) with he'
  have he : 0 < e := by positivity
  set c := TrackSF.c0 b
  set h := TrackSF.h0 b
  have hg : 0 < A * c - 1 := by rw [div_lt_iff₀ hc] at hA; linarith
  have hA0 : 0 < A := lt_trans (by positivity) hA
  have hlog := Real.isLittleO_log_id_atTop.bound (show 0 < (A * c - 1) / (2 * (h + 1)) by positivity)
  filter_upwards [hlog, eventually_ge_atTop 1, eventually_ge_atTop (1 / A),
    eventually_ge_atTop (2 * (h * Real.log (Real.pi ^ 2 / e) + c) / (A * c - 1))] with β h1 h2 h4 h3
  have hβ : 0 < β := by linarith
  simp only [id, Real.norm_eq_abs, abs_of_pos hβ, abs_of_nonneg (Real.log_nonneg h2)] at h1
  have hn1 : 1 ≤ ⌊A * β⌋₊ := by
    rw [Nat.one_le_floor_iff]; rw [div_le_iff₀ hA0] at h4; linarith
  have hfl := Nat.lt_floor_add_one (A * β)
  have key : (β + h * Real.log (β * Real.pi ^ 2 / e)) / c ≤ (⌊A * β⌋₊ : ℝ) := by
    rw [div_le_iff₀ hc, mul_div_assoc, Real.log_mul hβ.ne' (by positivity)]
    rw [div_le_iff₀ hg] at h3
    have h5 : h * Real.log β ≤ (A * c - 1) / 2 * β := by
      calc h * Real.log β ≤ (h + 1) * Real.log β := by nlinarith [Real.log_nonneg h2]
        _ ≤ (h + 1) * ((A * c - 1) / (2 * (h + 1)) * β) := by gcongr
        _ = _ := by field_simp
    nlinarith
  have hcp := decW_cont_pos UGroup.su2 b β ⌊A * β⌋₊
  refine (TrackSF.defectW_le hcp.1 hcp.2 he.le (fun u => TrackSF.su2_sharp_steps hβ hb le_rfl he hn1
    key u) L₀).trans ?_
  change V L₀ * e ≤ ε
  rw [he', mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

/-- The stopping step `⌊A β⌋` has rate `A log b`. -/
theorem rate_floor {b : ℕ} (hb : 1 ≤ b) {A : ℝ} (hA : 0 ≤ A) :
    Rate b (fun β => ⌊A * β⌋₊) (A * Real.log b) (A * Real.log b) := by
  have hl : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb)
  refine ⟨Real.log b, ?_⟩
  filter_upwards [eventually_ge_atTop 0] with β hβ
  have h1 := Nat.floor_le (show 0 ≤ A * β by positivity)
  have h2 := Nat.lt_floor_add_one (A * β)
  constructor <;> nlinarith

/-- **T3 from the one-step inequality at scale factor `3`** and `TwoSpacing` with `α ≥ 1.6`. The flow
input is proved. Here the decimated drop is below `3/4` of the true one at one loop. -/
theorem su2ScalingSeed_of_step_three {δ C α b' K : ℝ} {L₀ : ℕ} (hL₀ : 8 ≤ L₀) (hC : 0 ≤ C)
    (hK : 0 < K) (hb' : 0 < b') (hα : 1.6 ≤ α) (hδ : δ ≤ 0.02)
    (h1 : StepTo 3 δ L₀ fun β => ⌊3.38 * β⌋₊) (h3 : TwoSpacing C α b' K) : SU2ScalingSeed := by
  have hm := margin_three
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl' : Real.log 3 < 1.103 := by
    have e : 2 * Real.log 3 = 3 * Real.log 2 + Real.log (9 / 8) := by
      rw [show (9 / 8 : ℝ) = 3 ^ 2 / 2 ^ 3 by norm_num, Real.log_div (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]; push_cast; ring
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
    have := Real.log_two_lt_d9
    linarith
  have hc := c₀_pos
  have hc2 : (2.69 : ℝ) < c₀ := by unfold c₀; nlinarith [Real.pi_gt_d4]
  have c3 : TrackSF.c0 3 = 8 / 27 := by unfold TrackSF.c0; norm_num
  have h33 : 0 ≤ TrackSF.h0 3 := by unfold TrackSF.h0; positivity
  have hR := rate_floor (b := 3) (by norm_num) (A := 3.38) (by norm_num)
  push_cast at hR
  exact su2ScalingSeed_of_stepTo (by norm_num) hL₀ hC hK hb' hR (by nlinarith [hm.2.1])
    (by nlinarith [hm.2.2]) (by positivity) hδ le_rfl h1
    (terminal_of_rate (by norm_num) (by rw [c3]; norm_num) (by rw [c3]; norm_num) h33 (by norm_num)) h3

end YangMills.TrackOS

#print axioms YangMills.TrackOS.oneStep_enlarge
#print axioms YangMills.TrackOS.su2ScalingSeed_of_someBox
#print axioms YangMills.TrackOS.oneStep_range
#print axioms YangMills.TrackOS.su2ScalingSeed_of_step_three
