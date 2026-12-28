import YangMills.TrackCR.Stop
import YangMills.TrackOS.Loss
import YangMills.TrackLB.Margin

/-!
# Track CR, part 3: T3 from a step inequality above a fixed width, a pointwise gap and `TwoSpacing`

**Unproved inputs**, with `f_n = decW su2 b β n` and `N = stop b κ β` the first step of width at most `κ`:

* `StepAbove b δ L₀ κ`: the one-step inequality at the steps `n < N` only.
* `Carry b δ L₀ κ`: weaker. If `f_(n+1)` passes on `b ^ m L₀` then `f_n` passes on `b ^ (m + 1 + k n) L₀`, for
  `n < N` and `n + m + 1 ≥ N` only, with a total loss `Σ k n` bounded independently of `β`.
* `LimitGap b δ L₀ κ` (part 2): each limit weight passes on some box. No uniformity.
* `TrackME.TwoSpacing`.

`su2ScalingSeed_of_split`: `Carry`, `LimitGap` and `TwoSpacing` give T3. No lower bound on the flow is used: if the
box found is below `ξ`, purity for the Wilson weight enlarges it.

**What the split does not do.** `orbit_pass`, `diag_iff`: the instances of the step inequality that are used are those with
both boxes at or above the scale of the gap. Given `LimitGap`, they say that every weight of the orbit, the weak ones
included, has a gap at the scale predicted by decimation. So the step input is about weak weights, but not about
weak coupling: its boxes are in the infrared.
-/

set_option autoImplicit false

open Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B

noncomputable section

namespace YangMills.TrackCR

open YangMills.TrackF YangMills.TrackSF YangMills.TrackME YangMills.TrackOS

/-! ## The step inputs -/

/-- **UNPROVED INPUT.** The one-step inequality while the width is above `κ`. `J` is any number of extra scales, so
that the terminal box may be chosen after `L₀`. -/
def StepAbove (b : ℕ) (δ : ℝ) (L₀ : ℕ) (κ : ℝ) : Prop :=
  ∀ J : ℕ, ∀ᶠ β in atTop, ∀ n m : ℕ, n < stop b κ β → n + m + 1 ≤ stop b κ β + J →
    defectW UGroup.su2 (decW UGroup.su2 b β n) (b ^ (m + 1) * L₀) ≤
      max (defectW UGroup.su2 (decW UGroup.su2 b β (n + 1)) (b ^ m * L₀)) δ

/-- **UNPROVED INPUT, weaker.** Passing is carried back one step, with losses `k n` of bounded total. -/
def Carry (b : ℕ) (δ : ℝ) (L₀ : ℕ) (κ : ℝ) : Prop :=
  ∀ J : ℕ, ∃ J' : ℕ, ∀ᶠ β in atTop, ∃ k : ℕ → ℕ, (∑ i ∈ Finset.range (stop b κ β), k i) ≤ J' ∧
    ∀ n m : ℕ, n < stop b κ β → stop b κ β ≤ n + m + 1 → n + m + 1 ≤ stop b κ β + J + J' →
      defectW UGroup.su2 (decW UGroup.su2 b β (n + 1)) (b ^ m * L₀) ≤ δ →
      defectW UGroup.su2 (decW UGroup.su2 b β n) (b ^ (m + 1 + k n) * L₀) ≤ δ

theorem StepAbove.carry {b L₀ : ℕ} {δ κ : ℝ} (h : StepAbove b δ L₀ κ) : Carry b δ L₀ κ := fun J => by
  refine ⟨0, ?_⟩
  filter_upwards [h J] with β h1
  exact ⟨fun _ => 0, by simp, fun n m hn _ hm hp => (h1 n m hn hm).trans (max_le hp le_rfl)⟩

/-- A larger starting box asks for less. No rate is lost, unlike in `TrackOS.oneStep_enlarge`. -/
theorem StepAbove.enlarge {b L₀ : ℕ} {δ κ : ℝ} (h : StepAbove b δ L₀ κ) (j : ℕ) :
    StepAbove b δ (b ^ j * L₀) κ := fun J => by
  filter_upwards [h (J + j)] with β h1 n m hn hm
  have := h1 n (m + j) hn (by omega)
  rwa [show b ^ (m + j + 1) * L₀ = b ^ (m + 1) * (b ^ j * L₀) by ring,
    show b ^ (m + j) * L₀ = b ^ m * (b ^ j * L₀) by ring] at this

theorem Carry.enlarge {b L₀ : ℕ} {δ κ : ℝ} (h : Carry b δ L₀ κ) (j : ℕ) :
    Carry b δ (b ^ j * L₀) κ := fun J => by
  obtain ⟨J', h'⟩ := h (J + j)
  refine ⟨J', ?_⟩
  filter_upwards [h'] with β ⟨k, hk, h1⟩
  refine ⟨k, hk, fun n m hn hm1 hm2 hp => ?_⟩
  have := h1 n (m + j) hn (by omega) (by omega)
    (by rwa [show b ^ (m + j) * L₀ = b ^ m * (b ^ j * L₀) by ring])
  rwa [show b ^ (m + j + 1 + k n) * L₀ = b ^ (m + 1 + k n) * (b ^ j * L₀) by ring] at this

/-- Stopping at a larger width asks for less. -/
theorem StepAbove.mono {b L₀ : ℕ} {δ κ κ' : ℝ} (hb : 2 ≤ b) (hκ : 0 < κ) (hk : κ ≤ κ')
    (h : StepAbove b δ L₀ κ) : StepAbove b δ L₀ κ' := fun J => by
  filter_upwards [h J, eventually_gt_atTop 0] with β h1 hβ n m hn hm
  have := stop_anti hb hκ hk hβ
  exact h1 n m (by omega) (by omega)

/-- Any rate above `1 / c0 b` is eventually above the stopping step, with room `J`. -/
theorem stop_add_le_floor {b : ℕ} (hb : 2 ≤ b) {κ A : ℝ} (hκ : 0 < κ) (hA : 1 / c0 b < A) (J : ℕ) :
    ∀ᶠ β in atTop, stop b κ β + J ≤ ⌊A * β⌋₊ := by
  obtain ⟨a, h1, h2⟩ := exists_between hA
  filter_upwards [stop_le_linear hb hκ h1, eventually_ge_atTop ((J : ℝ) / (A - a))] with β h3 h4
  rw [div_le_iff₀ (sub_pos.2 h2)] at h4
  exact Nat.le_floor (by push_cast; nlinarith)

/-- `StepAbove` is weaker than the inequality of Track OS on the whole orbit. -/
theorem stepAbove_of_stepTo {b L₀ : ℕ} (hb : 2 ≤ b) {δ κ A : ℝ} (hκ : 0 < κ) (hA : 1 / c0 b < A)
    (h : StepTo b δ L₀ fun β => ⌊A * β⌋₊) : StepAbove b δ L₀ κ := fun J => by
  filter_upwards [h, stop_add_le_floor hb hκ hA J] with β h1 h2 n m _ hm
  exact h1 n m (hm.trans h2)

/-- `Carry` is weaker than Track OS's inequality with bounded loss. -/
theorem carry_of_stepLoss {b L₀ J₀ : ℕ} (hb : 2 ≤ b) {δ κ A : ℝ} (hκ : 0 < κ) (hA : 1 / c0 b < A)
    (h : StepLoss b δ L₀ A J₀) : Carry b δ L₀ κ := fun J => by
  refine ⟨J₀, ?_⟩
  filter_upwards [h, stop_add_le_floor hb hκ hA J] with β ⟨k, hk, h1⟩ h2
  refine ⟨k, le_trans (Finset.sum_le_sum_of_subset fun i hi => ?_) hk, fun n m hn _ hm hp => ?_⟩
  · simp only [Finset.mem_range] at hi ⊢; omega
  · exact (h1 n m (by omega) (by omega)).trans (max_le hp le_rfl)

/-! ## Telescoping -/

theorem chain {D : ℕ → ℕ → ℝ} {δ : ℝ} {b L₀ N J J' j : ℕ} {k : ℕ → ℕ}
    (hk : ∑ i ∈ Finset.range N, k i ≤ J') (hj : j ≤ J)
    (h : ∀ n m, n < N → N ≤ n + m + 1 → n + m + 1 ≤ N + J + J' → D (n + 1) (b ^ m * L₀) ≤ δ →
      D n (b ^ (m + 1 + k n) * L₀) ≤ δ) (h0 : D N (b ^ j * L₀) ≤ δ) :
    ∀ r n, n + r = N → D n (b ^ (r + j + ∑ i ∈ Finset.Ico n N, k i) * L₀) ≤ δ := by
  intro r
  induction r with
  | zero => rintro n rfl; simpa using h0
  | succ r ih =>
    intro n hn
    have hsum : ∑ i ∈ Finset.Ico n N, k i = k n + ∑ i ∈ Finset.Ico (n + 1) N, k i :=
      Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    have hle : ∑ i ∈ Finset.Ico (n + 1) N, k i ≤ J' := by
      refine le_trans (Finset.sum_le_sum_of_subset fun i hi => ?_) hk
      simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
    have h1 := h n (r + j + ∑ i ∈ Finset.Ico (n + 1) N, k i) (by omega) (by omega) (by omega)
      (ih (n + 1) (by omega))
    rwa [hsum, show r + 1 + j + (k n + ∑ i ∈ Finset.Ico (n + 1) N, k i) =
      r + j + ∑ i ∈ Finset.Ico (n + 1) N, k i + 1 + k n by ring]

/-- **The two inputs give a gap for every weight of the orbit**, at the scale predicted by decimation up to a
factor independent of `β` and `n`. -/
theorem orbit_pass {b L₀ : ℕ} (hb : 2 ≤ b) {δ κ : ℝ} (hκ : 0 < κ) (h1 : Carry b δ L₀ κ)
    (h2 : LimitGap b δ L₀ κ) : ∃ J₁ : ℕ, ∀ᶠ β in atTop, ∀ n ≤ stop b κ β, ∃ i ≤ J₁,
      defectW UGroup.su2 (decW UGroup.su2 b β n) (b ^ (stop b κ β - n + i) * L₀) ≤ δ := by
  obtain ⟨J, δ', hδ, ht⟩ := (limitGap_iff hb hκ).1 h2
  obtain ⟨J', hc⟩ := h1 J
  refine ⟨J + J', ?_⟩
  filter_upwards [ht, hc] with β ⟨j, hj, hd⟩ ⟨k, hk, hs⟩ n hn
  have h := chain (D := fun n L => defectW UGroup.su2 (decW UGroup.su2 b β n) L) hk hj hs
    (hd.trans hδ.le) (stop b κ β - n) n (by omega)
  refine ⟨j + ∑ i ∈ Finset.Ico n (stop b κ β), k i, add_le_add hj (le_trans
    (Finset.sum_le_sum_of_subset fun i hi => ?_) hk), by rwa [← add_assoc]⟩
  simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega

/-- **On the diagonal that is used, the step inequality is a gap for every weight, and nothing else.** Once the
weight at the stopping step passes, carrying the test back is equivalent to: each `f_n` passes on
`b ^ (N + j - n) L₀`. -/
theorem diag_iff {D : ℕ → ℕ → ℝ} {δ : ℝ} {b L₀ N j : ℕ} (h0 : D N (b ^ j * L₀) ≤ δ) :
    (∀ n m, n < N → n + m + 1 = N + j → D (n + 1) (b ^ m * L₀) ≤ δ → D n (b ^ (m + 1) * L₀) ≤ δ) ↔
      ∀ n ≤ N, D n (b ^ (N + j - n) * L₀) ≤ δ := by
  constructor
  · intro h
    have key : ∀ r n, n + r = N → D n (b ^ (r + j) * L₀) ≤ δ := by
      intro r
      induction r with
      | zero => rintro n rfl; simpa using h0
      | succ r ih =>
        intro n hn
        have := h n (r + j) (by omega) (by omega) (ih (n + 1) (by omega))
        rwa [show r + 1 + j = r + j + 1 by ring]
    intro n hn
    have := key (N - n) n (by omega)
    rwa [show N + j - n = N - n + j by omega]
  · intro h n m hn hm _
    have := h n hn.le
    rwa [show N + j - n = m + 1 by omega] at this

/-! ## T3 -/

/-- Below `0.02` at side at least `8`, the Wilson defect stays below `0.02` on larger boxes. -/
theorem wilson_pass_mono {β : ℝ} (hβ : 0 ≤ β) {M S : ℕ} (hM : 8 ≤ M) (hS : M ≤ S)
    (h : defect UGroup.su2 β M ≤ 0.02) : defect UGroup.su2 β S ≤ 0.02 := by
  refine (TrackX.wilson_defect_antitone hβ (by omega) ?_ le_rfl hS).trans h
  have hM8 : (8 : ℝ) ≤ M := by exact_mod_cast hM
  have hq : TrackX.q0 = 3.486 := rfl
  have h1 : 2 * TrackX.q0 / (M : ℝ) ≤ TrackX.q0 / 4 := by
    rw [hq, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  refine h.trans (TrackX.thr_le_phi (x := TrackX.q0 + TrackX.q0 / 4) (U := 78.5) ?_ (by norm_num)
    (Real.exp_le_exp.2 (by linarith)) ?_)
  · refine le_trans (Real.exp_le_exp.2 ?_) TrackME.exp_row4
    push_cast; linarith
  · refine le_trans (Real.exp_le_exp.2 ?_) TrackX.barrier_q0.2.1
    have : 0 ≤ 2 * TrackX.q0 / (M : ℝ) := by rw [hq]; positivity
    linarith

theorem c₀_eq_rate : c₀ = TrackLB.rate := rfl

/-- A lossy seed from the step input and the pointwise gap. -/
theorem lossySeed_of_split {b L₀ : ℕ} {δ κ s : ℝ} (hb : 2 ≤ b) (hL₀ : 8 ≤ L₀) (hκ : 0 < κ)
    (hδ : δ ≤ 0.02) (hs : Real.log b / c0 b < s * c₀) (h1 : Carry b δ L₀ κ)
    (h2 : LimitGap b δ L₀ κ) : LossySeed s := by
  have hc := c₀_pos
  have hcb := c0_pos hb
  have hl := TrackLB.log_pos_of_two_le hb
  have hs1 : 1 < s := by
    have := TrackLB.c0_mul_rate_lt hb
    rw [← c₀_eq_rate] at this
    rw [div_lt_iff₀ hcb] at hs
    by_contra! hle
    nlinarith [mul_pos hc hcb]
  have hs0 : 0 < s := by linarith
  obtain ⟨a, ha1, ha2⟩ := exists_between (show 1 / c0 b < s * c₀ / Real.log b by
    rw [lt_div_iff₀ hl]; calc _ = Real.log b / c0 b := by ring
      _ < _ := hs)
  have ha : a * Real.log b < s * c₀ := (lt_div_iff₀ hl).1 ha2
  obtain ⟨J₁, hp⟩ := orbit_pass hb hκ h1 h2
  have hL : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hξ2 : ∀ᶠ β in atTop, (2 : ℝ) ≤ twoLoopLength β ^ (s - 1) :=
    ((tendsto_rpow_atTop (sub_pos.2 hs1)).comp tendsto_twoLoopLength).eventually_ge_atTop 2
  refine Eventually.frequently ?_
  filter_upwards [hp, stop_le_linear hb hκ ha1, eventually_ge_atTop 0, hξ2,
    tendsto_twoLoopLength.eventually_ge_atTop 1,
    eventually_exp_le (M := Real.log L₀ + J₁ * Real.log b) hs0 ha] with β h3 h4 hβ h5 h6 hup
  obtain ⟨i, hi, hd⟩ := h3 0 (Nat.zero_le _)
  set N := stop b κ β
  set M := b ^ (N - 0 + i) * L₀ with hM
  have hd' : defect UGroup.su2 β M ≤ 0.02 := by rw [← defectW_wilson]; exact hd.trans hδ
  have hM8 : 8 ≤ M := hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨max M ⌈twoLoopLength β⌉₊, hM8.trans (le_max_left _ _),
    wilson_pass_mono hβ hM8 (le_max_left _ _) hd', (Nat.le_ceil _).trans
      (by exact_mod_cast le_max_right _ _), ?_⟩
  rw [Nat.cast_max]
  refine max_le (le_trans ?_ hup) ?_
  · have e2 : ((b ^ (N - 0 + i) : ℕ) : ℝ) = Real.exp (((N + i : ℕ) : ℝ) * Real.log b) := by
      push_cast; rw [Nat.sub_zero, show ((N : ℝ) + i) * Real.log b = ((N + i : ℕ) : ℝ) * Real.log b by
        push_cast; ring, Real.exp_nat_mul, Real.exp_log hb0]
    rw [hM, Nat.cast_mul, e2, show Real.log L₀ + J₁ * Real.log b + a * Real.log b * β =
      (J₁ * Real.log b + a * Real.log b * β) + Real.log L₀ by ring, Real.exp_add, Real.exp_log hL]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hL.le
    have h7 : (i : ℝ) ≤ J₁ := by exact_mod_cast hi
    push_cast; nlinarith
  · have h8 := (Nat.ceil_lt_add_one (show 0 ≤ twoLoopLength β by linarith)).le
    have h9 : twoLoopLength β ^ s = twoLoopLength β ^ (s - 1) * twoLoopLength β := by
      rw [Real.rpow_sub_one (by linarith)]; field_simp
    rw [h9]; nlinarith

/-- **T3 from the split.** Open inputs: `Carry` (weights of width above `κ`), `LimitGap` (one fixed weight at a time, no
uniformity), `TwoSpacing`. Any `κ > 0`, any `L₀ ≥ 8`, any `b ≥ 2` with `sigmaMin b < α/4`. -/
theorem su2ScalingSeed_of_split {b L₀ : ℕ} {δ κ C α b' K : ℝ} (hb : 2 ≤ b) (hL₀ : 8 ≤ L₀)
    (hκ : 0 < κ) (hC : 0 ≤ C) (hK : 0 < K) (hb' : 0 < b') (hα : TrackLB.sigmaMin b < α / 4)
    (hδ : δ ≤ 0.02) (h1 : Carry b δ L₀ κ) (h2 : LimitGap b δ L₀ κ) (h3 : TwoSpacing C α b' K) :
    SU2ScalingSeed := by
  have hc := c₀_pos
  have hcb := c0_pos hb
  have h : Real.log b / c0 b / c₀ < 1 + α / 4 := by
    unfold TrackLB.sigmaMin at hα
    rw [← c₀_eq_rate] at hα
    rw [div_div]; linarith
  obtain ⟨s, hs1, hs2⟩ := exists_between h
  exact su2ScalingSeed_of_lossy hC hK hb' (by linarith) h3
    (lossySeed_of_split hb hL₀ hκ hδ ((div_lt_iff₀ hc).1 hs1) h1 h2)

/-- `b = 2`, with the plain step inequality at one starting box, however large. -/
theorem su2ScalingSeed_of_split_two {δ κ C α b' K : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C) (hK : 0 < K)
    (hb' : 0 < b') (hα : 1 / 8 ≤ α) (hδ : δ ≤ 0.02)
    (h : ∃ L₀ : ℕ, 8 ≤ L₀ ∧ StepAbove 2 δ L₀ κ ∧ LimitGap 2 δ L₀ κ) (h3 : TwoSpacing C α b' K) :
    SU2ScalingSeed := by
  obtain ⟨L₀, hL, h1, h2⟩ := h
  exact su2ScalingSeed_of_split le_rfl hL hκ hC hK hb' (by linarith [TrackLB.sigmaMin_two.2]) hδ
    h1.carry h2 h3

/-- `b = 3`: larger margin in the step, larger `α` in `TwoSpacing`. -/
theorem su2ScalingSeed_of_split_three {δ κ C α b' K : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C) (hK : 0 < K)
    (hb' : 0 < b') (hα : 1.52 ≤ α) (hδ : δ ≤ 0.02)
    (h : ∃ L₀ : ℕ, 8 ≤ L₀ ∧ StepAbove 3 δ L₀ κ ∧ LimitGap 3 δ L₀ κ) (h3 : TwoSpacing C α b' K) :
    SU2ScalingSeed := by
  obtain ⟨L₀, hL, h1, h2⟩ := h
  exact su2ScalingSeed_of_split (by norm_num) hL hκ hC hK hb'
    (by linarith [TrackLB.sigmaMin_three.2]) hδ h1.carry h2 h3

/-- **The only `κ` at which the pointwise gap is proved here**: `κ = 10⁻⁹` at `L₀ = 8`. There the split is empty, and all
of the crossover is back in `Carry`. -/
theorem limitGap_tiny : LimitGap 2 0.02 8 (1 / 10 ^ 9) := by
  refine limitGap_of_pointGap le_rfl (by norm_num) (pointGap_small (by norm_num) ?_)
  have h1 := Real.pi_lt_d2
  have h2 := Real.pi_pos
  have h3 : Real.pi ^ 2 < 10 := by nlinarith
  simp only [nP, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  linarith

/-! ## Control: U(1) -/

/-- **For U(1) the stopping step does not have a linear rate, for any width `κ`**: at large `β` no step
`1 ≤ n ≤ A β` has width at most `κ`. So `stop_le_linear` is false for U(1) and the scheme gives no box of side a
power of `exp β`. -/
theorem u1_never_stops (A κ : ℝ) : ∀ᶠ β in atTop, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ A * β →
    ¬ Curv torusU1 (decW u1 2 β n) κ := by
  filter_upwards [u1_not_linear A (max κ 0 * Real.pi ^ 2 + 1)] with β h n hn1 hn hC
  obtain ⟨u, hu⟩ := h n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hc := decW_cont_pos u1 2 β m
  have hc' := decW_cont_pos u1 2 β (m + 1)
  have h1 := abs_log_le_of_osc (haarG u1) hc'.1 hc'.2
    (integral_mkStep (haarG u1) hc.1 hc.2 (by norm_num) _)
    ((hC.mono (le_max_left κ 0)).osc (le_max_right κ 0) hc'.1 hc'.2) u
  change _ ≤ |Real.log (decW u1 2 β (m + 1) u)| at hu
  linarith

end YangMills.TrackCR

#print axioms YangMills.TrackCR.orbit_pass
#print axioms YangMills.TrackCR.diag_iff
#print axioms YangMills.TrackCR.su2ScalingSeed_of_split
#print axioms YangMills.TrackCR.su2ScalingSeed_of_split_two
#print axioms YangMills.TrackCR.su2ScalingSeed_of_split_three
#print axioms YangMills.TrackCR.stepAbove_of_stepTo
#print axioms YangMills.TrackCR.carry_of_stepLoss
#print axioms YangMills.TrackCR.limitGap_tiny
#print axioms YangMills.TrackCR.u1_never_stops
