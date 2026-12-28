import YangMills.TrackSF.Step
import YangMills.TrackBE.Slow
import YangMills.TrackME.Orbit

/-!
# Track SF: the sharp flow

* `su2_sharp_steps`: `|log f_n| ≤ ε` for `n ≥ (β + h0 b · log (β π²/ε)) / c0 b`; every `d ≤ 4`, `b ≥ 2`, `β > 0`.
* `su2_sharp_steps_two`: at `b = 2` this is `n ≥ 4 β + (28/3) log (β π²/ε)`.
* `sharpFlow`: `SharpFlow A ε L₀` for every `A > 4`, `ε > 0` and `L₀`.
* `su2ScalingSeed_of_oneStep_sharp`: T3 from `OneStep` and `TwoSpacing` alone. Both are open.
* `u1_not_linear`: for U(1) the weight is still far from `1` after `A β` steps, for every `A`.
-/

set_option autoImplicit false

open MeasureTheory Matrix YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B Filter Topology

noncomputable section

namespace YangMills.TrackSF

open YangMills.TrackF YangMills.TrackBE YangMills.TrackME

/-! ## The scalar recursion -/

theorem h0_pos (b : ℕ) : 0 < h0 b := by unfold h0; positivity

theorem nxt_pos {b : ℕ} (hb : 2 ≤ b) {κ : ℝ} (hκ : 0 < κ) : 0 < nxt b κ := by
  have h1 := h0_pos b
  have h2 : c0 b < h0 b := (c0_lt_h0 b).resolve_right (by omega)
  have h3 : c0 b * (κ / (κ + h0 b)) < κ := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  unfold nxt; linarith

/-- The potential `κ + h0 log κ` drops by at least `c0` per step. -/
theorem pot_nxt {b : ℕ} (hb : 2 ≤ b) {κ : ℝ} (hκ : 0 < κ) :
    nxt b κ + h0 b * Real.log (nxt b κ) ≤ κ + h0 b * Real.log κ - c0 b := by
  have hn := nxt_pos hb hκ
  have hh := h0_pos b
  have h1 : Real.log (nxt b κ) - Real.log κ ≤ nxt b κ / κ - 1 := by
    rw [← Real.log_div hn.ne' hκ.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hn hκ)
  have h2 : h0 b * (nxt b κ / κ - 1) + (nxt b κ - κ) = -c0 b := by
    have : κ + h0 b ≠ 0 := by positivity
    unfold nxt; field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left h1 hh.le]

/-- The iterated bound. -/
def orb (b : ℕ) (κ : ℝ) : ℕ → ℝ
  | 0 => κ
  | n + 1 => nxt b (orb b κ n)

theorem orb_pos {b : ℕ} (hb : 2 ≤ b) {κ : ℝ} (hκ : 0 < κ) (n : ℕ) : 0 < orb b κ n := by
  induction n with
  | zero => exact hκ
  | succ n ih => exact nxt_pos hb ih

theorem pot_orb {b : ℕ} (hb : 2 ≤ b) {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    orb b κ n + h0 b * Real.log (orb b κ n) ≤ κ + h0 b * Real.log κ - n * c0 b := by
  induction n with
  | zero => simp [orb]
  | succ n ih =>
    have := pot_nxt hb (orb_pos hb hκ n)
    simp only [orb]; push_cast; linarith

theorem orb_le {b : ℕ} (hb : 2 ≤ b) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) {n : ℕ}
    (hn : (β + h0 b * Real.log (β / δ)) / c0 b ≤ n) : orb b β n ≤ δ := by
  have h1 := pot_orb hb hβ n
  have h2 := orb_pos hb hβ n
  have hh := h0_pos b
  rw [div_le_iff₀ (c0_pos hb), Real.log_div hβ.ne' hδ.ne'] at hn
  rw [← Real.log_le_log_iff h2 hδ]
  have h3 : h0 b * Real.log (orb b β n) ≤ h0 b * Real.log δ := by linarith
  exact le_of_mul_le_mul_left h3 hh

/-! ## The flow -/

theorem flow_sharp {f : S2 → ℝ} {κ : ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x)
    (cf : IsClass f) (hκ : 0 < κ) (C : Curv torusSU2 f κ) {b d : ℕ} (hb : 2 ≤ b) (hd : d ≤ 4)
    (n : ℕ) : Curv torusSU2 (mkFlow hS b d f n) (orb b κ n) := by
  induction n with
  | zero => exact C
  | succ n ih =>
    have h := mkFlow_cont_pos hS hf hf0 b d n
    exact mkStep_sharp h.1 h.2 (isClass_mkFlow cf b d n) (orb_pos hb hκ n).le ih hb (pow_dim_le hb hd)

/-- **The sharp linear flow of SU(2).** For `d ≤ 4`, `b ≥ 2`, `β > 0`: `|log f_n| ≤ ε` at every
`n ≥ 1` with `n ≥ (β + h0 b log (β π²/ε)) / c0 b`, where `c0 b = (1 - 1/b²)/3`. -/
theorem su2_sharp_steps {β : ℝ} (hβ : 0 < β) {b d : ℕ} (hb : 2 ≤ b) (hd : d ≤ 4) {ε : ℝ}
    (hε : 0 < ε) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : (β + h0 b * Real.log (β * Real.pi ^ 2 / ε)) / c0 b ≤ n) (u : S2) :
    |Real.log (mkFlow hS b d (wilsonW UGroup.su2 β) n u)| ≤ ε := by
  have hδ : 0 < ε / Real.pi ^ 2 := by positivity
  have hc := (flow_sharp (continuous_wilsonW _ β) (wilsonW_pos _ β) (isClass_wilson β) hβ
    (curv_wilson_su2 hβ.le) hb hd n).mono (orb_le hb hβ hδ (by rwa [div_div_eq_mul_div]))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := mkFlow_cont_pos hS (continuous_wilsonW UGroup.su2 β) (wilsonW_pos _ β) b d m
  have h' := mkFlow_cont_pos hS (continuous_wilsonW UGroup.su2 β) (wilsonW_pos _ β) b d (m + 1)
  refine abs_log_le_of_osc hS h'.1 h'.2 (integral_mkStep hS h.1 h.2 (by omega) _) (fun x y => ?_) u
  have := hc.osc hδ.le h'.1 h'.2 x y
  rwa [div_mul_cancel₀ _ (by positivity)] at this

/-- At `b = 2`: strong coupling after `4 β + (28/3) log (β π²/ε)` steps. -/
theorem su2_sharp_steps_two {β : ℝ} (hβ : 0 < β) {d : ℕ} (hd : d ≤ 4) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : 4 * β + 28 / 3 * Real.log (β * Real.pi ^ 2 / ε) ≤ n) (u : S2) :
    |Real.log (mkFlow hS 2 d (wilsonW UGroup.su2 β) n u)| ≤ ε := by
  refine su2_sharp_steps hβ le_rfl hd hε hn1 ?_ u
  rw [c0_two, h0_two, div_le_iff₀ (by norm_num)]
  linarith

/-- A weight close to `1` has a small defect on a fixed box. -/
theorem defectW_le {d : ℕ} {G : UGroup d} {f : G.carrier → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, 0 < f x) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ x, |Real.log (f x)| ≤ ε) (M : ℕ) :
    defectW G f M ≤ (2 * nP ![M, 2 * M, 2 * M, 2 * M] + nP ![2 * M, 2 * M, 2 * M, 2 * M]) * ε := by
  have h1 := abs_le.1 (abs_log_ZW_le hf hf0 hε h 1 ![M, 2 * M, 2 * M, 2 * M])
  have h2 := abs_le.1 (abs_log_ZW_le hf hf0 hε h 1 ![2 * M, 2 * M, 2 * M, 2 * M])
  unfold defectW E8.seed0
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- Any rate above `4` is eventually above the step count. -/
theorem eventually_steps {A C : ℝ} (hA : 4 < A) (hC : 0 < C) :
    ∀ᶠ β : ℝ in atTop, 4 * β + 28 / 3 * Real.log (β * C) ≤ (⌊A * β⌋₊ : ℝ) := by
  have hg : 0 < A - 4 := by linarith
  have hlog := Real.isLittleO_log_id_atTop.bound (show 0 < 3 * (A - 4) / 56 by positivity)
  filter_upwards [hlog, eventually_ge_atTop 1,
    eventually_ge_atTop (2 * (28 / 3 * Real.log C + 1) / (A - 4))] with β h1 h2 h3
  have hβ : 0 < β := by linarith
  simp only [id, Real.norm_eq_abs, abs_of_pos hβ, abs_of_nonneg (Real.log_nonneg h2)] at h1
  rw [div_le_iff₀ hg] at h3
  have h4 := Nat.lt_floor_add_one (A * β)
  rw [Real.log_mul hβ.ne' hC.ne']
  nlinarith

/-- **`SharpFlow A ε L₀` for every `A > 4`**, every `ε > 0` and every box. -/
theorem sharpFlow {A ε : ℝ} (hA : 4 < A) (hε : 0 < ε) (L₀ : ℕ) : SharpFlow A ε L₀ := by
  set D := 2 * nP ![L₀, 2 * L₀, 2 * L₀, 2 * L₀] + nP ![2 * L₀, 2 * L₀, 2 * L₀, 2 * L₀] with hD
  have hD0 : 0 ≤ D := by
    have := nP_nonneg ![L₀, 2 * L₀, 2 * L₀, 2 * L₀]
    have := nP_nonneg ![2 * L₀, 2 * L₀, 2 * L₀, 2 * L₀]
    positivity
  have he : 0 < ε / (D + 1) := by positivity
  filter_upwards [eventually_steps hA (show 0 < Real.pi ^ 2 / (ε / (D + 1)) by positivity),
    eventually_ge_atTop 1] with β h1 hβ
  have hc := decW_cont_pos UGroup.su2 2 β ⌊A * β⌋₊
  have hn1 : 1 ≤ ⌊A * β⌋₊ := Nat.one_le_floor_iff _ |>.2 (by nlinarith)
  refine (defectW_le hc.1 hc.2 he.le (fun u => su2_sharp_steps_two (by linarith) le_rfl he hn1
    (by rwa [mul_div_assoc]) u) L₀).trans ?_
  rw [← hD, mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

/-! ## Use in Track ME -/

/-- **T3 from `OneStep` and `TwoSpacing`**, both open; the flow input of
`TrackME.su2ScalingSeed_of_oneStep` is now proved. -/
theorem su2ScalingSeed_of_oneStep_sharp {δ A C α b K : ℝ} {L₀ : ℕ} (hL₀ : 8 ≤ L₀) (hA : 4 < A)
    (hC : 0 ≤ C) (hK : 0 < K) (hb : 0 < b) (hhi : A * Real.log 2 < (1 + α / 4) * c₀) (hδ : δ ≤ 0.02)
    (h1 : OneStep δ L₀ A) (h3 : TwoSpacing C α b K) : SU2ScalingSeed := by
  have hlo : c₀ < A * Real.log 2 := by
    have := rate_four_admissible.1
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  exact su2ScalingSeed_of_oneStep hL₀ (by linarith) hC hK hb hlo hhi hδ le_rfl h1
    (sharpFlow hA (by norm_num) L₀) h3

/-- `A = 4.1` is admissible as soon as the lattice error has order `α ≥ 1/4`. -/
theorem rate_admissible {α : ℝ} (hα : 1 / 4 ≤ α) : (4.1 : ℝ) * Real.log 2 < (1 + α / 4) * c₀ := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.log_two_lt_d9
  have h3 : (2.6915 : ℝ) < c₀ := by unfold c₀; nlinarith
  nlinarith

/-! ## Control: U(1) -/

/-- **U(1) has no linear drop.** For every rate `A` and every `M`, at large `β` the decimated U(1) weight
still has `|log f_n| ≥ M` somewhere at every step `n ≤ A β`. -/
theorem u1_not_linear (A M : ℝ) : ∀ᶠ β in atTop, ∀ n : ℕ, (n : ℝ) ≤ A * β →
    ∃ u, M ≤ |Real.log (mkFlow hU 2 4 (wilsonW u1 β) n u)| := by
  have h1 : ∀ᶠ β : ℝ in atTop, A * β ≤ Real.exp (β / 5) := by
    have h := (Real.isLittleO_pow_exp_atTop (n := 1)).bound
      (show 0 < 1 / (5 * |A| + 1) by positivity)
    have h' := (tendsto_id.atTop_div_const (show (0 : ℝ) < 5 by norm_num)).eventually h
    filter_upwards [h', eventually_ge_atTop 0] with β h2 hβ
    simp only [id, pow_one, Real.norm_eq_abs, Real.abs_exp,
      abs_of_nonneg (show 0 ≤ β / 5 by positivity)] at h2
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h2
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self A) hβ
    nlinarith
  have h2 : Tendsto (fun β : ℝ => 1 / 2 * Real.log (β / 16)) atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by norm_num))).const_mul_atTop
      (by norm_num)
  filter_upwards [h1, h2.eventually_ge_atTop M, eventually_ge_atTop (2 * 10 ^ 10)] with β a1 a2 a3 n hn
  obtain ⟨u, hu⟩ := u1_slow a3 (hn.trans a1)
  exact ⟨u, a2.trans hu⟩

end YangMills.TrackSF

#print axioms YangMills.TrackSF.su2_sharp_steps
#print axioms YangMills.TrackSF.sharpFlow
#print axioms YangMills.TrackSF.su2ScalingSeed_of_oneStep_sharp
#print axioms YangMills.TrackSF.rate_admissible
#print axioms YangMills.TrackSF.u1_not_linear
