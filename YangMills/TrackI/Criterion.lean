import YangMills.TrackI.Mixing

/-!
# Track I, item 2b: seed criteria

* `defect_le_integral`: `P_{(2L)⁴} − P_{L×(2L)³} ≤ e(t)` for each orientation on `[0, β]` gives
  `defect ≤ ∫₀^β 96 L⁴ e(t) dt`.
* `defect_le_of_timeMixing`, `seedAt_of_timeMixing`: clustering with constants `C, ξ` in the `(2L)⁴`
  box for all `t ∈ [0, β]` gives `|defect| ≤ 288 β C L⁴ e^{−L/(2ξ)}`, hence the seed once
  `L ≥ 16 ξ log(16 ξ) + 4 ξ log K`, `K ≥ max(1, 4966 β C)`.
* `seedUpTo_of_timeMixing`, `su2AllCouplings_of_timeMixing`: T1 and T2 from clustering.
* `su2ScalingSeed_of_plaquette`: T3 from a scale-covariant bound `A L⁻⁴ (ξ(t)/L)^p`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set
open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open Dob.Seed

namespace YangMills.TrackI

variable {d : ℕ} {G : UGroup d}

theorem card_ori : Fintype.card Ori = 6 := card_dirPairs

section Criterion

variable {L : ℕ} [NeZero L]

/-- Criterion for the orientation-summed difference. -/
theorem defect_le_integral_sum {β : ℝ} (hβ : 0 ≤ β) {e : ℝ → ℝ}
    (hi : IntervalIntegrable e volume 0 β) (h : ∀ t ∈ Icc 0 β, plaqDiff G L t ≤ e t) :
    defect G β L ≤ ∫ t in (0 : ℝ)..β, 16 * (L : ℝ) ^ 4 * e t := by
  rw [defect_eq_integral hβ]
  exact intervalIntegral.integral_mono_on hβ ((intervalIntegrable_plaqDiff hβ).const_mul _)
    (hi.const_mul _) fun t ht => mul_le_mul_of_nonneg_left (h t ht) (by positivity)

/-- **Criterion**: a one-sided bound `e(t)` on the finite-size difference of each mean plaquette. -/
theorem defect_le_integral {β : ℝ} (hβ : 0 ≤ β) {e : ℝ → ℝ}
    (hi : IntervalIntegrable e volume 0 β)
    (h : ∀ t ∈ Icc 0 β, ∀ o : Ori, meanPlaq G (2 * L) (Ssp L) t o.1.1 o.1.2
      - meanPlaq G L (Ssp L) t o.1.1 o.1.2 ≤ e t) :
    defect G β L ≤ ∫ t in (0 : ℝ)..β, 96 * (L : ℝ) ^ 4 * e t := by
  have h2 := defect_le_integral_sum (G := G) (L := L) hβ (e := fun t => 6 * e t) (hi.const_mul 6)
    fun t ht => by
      calc plaqDiff G L t ≤ ∑ _o : Ori, e t := Finset.sum_le_sum fun o _ => h t ht o
        _ = 6 * e t := by rw [Finset.sum_const, Finset.card_univ, card_ori]; simp
  refine h2.trans (le_of_eq ?_)
  congr 1; funext t; ring

/-- Exponential clustering rate. -/
noncomputable def expRate (C ξ : ℝ) (R : ℕ) : ℝ := C * Real.exp (-(R / ξ))

theorem expRate_half {C ξ : ℝ} (hC : 0 ≤ C) (hξ : 1 ≤ ξ) :
    expRate C ξ ((L - 1) / 2) ≤ 3 * C * Real.exp (-(L / (2 * ξ))) := by
  have hξ0 : 0 < ξ := by linarith
  have h1 : (L : ℝ) ≤ 2 * ((L - 1) / 2 : ℕ) + 2 := by
    have := NeZero.pos L
    exact_mod_cast (show L ≤ 2 * ((L - 1) / 2) + 2 by omega)
  have h2 : -(((L - 1) / 2 : ℕ) / ξ : ℝ) ≤ 1 + -(L / (2 * ξ)) := by
    have e1 : (L : ℝ) / (2 * ξ) ≤ (2 * ((L - 1) / 2 : ℕ) + 2) / (2 * ξ) := by gcongr
    have e2 : (2 * (((L - 1) / 2 : ℕ) : ℝ) + 2) / (2 * ξ) = ((L - 1) / 2 : ℕ) / ξ + 1 / ξ := by
      field_simp
    have e3 : 1 / ξ ≤ 1 := by rw [div_le_one hξ0]; exact hξ
    linarith
  have h3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  unfold expRate
  calc C * Real.exp (-(((L - 1) / 2 : ℕ) / ξ)) ≤ C * (Real.exp 1 * Real.exp (-(L / (2 * ξ)))) := by
        rw [← Real.exp_add]; gcongr
    _ ≤ C * (3 * Real.exp (-(L / (2 * ξ)))) := by gcongr
    _ = _ := by ring

/-- **Clustering up to `β` bounds the defect.** -/
theorem defect_le_of_timeMixing {β C ξ : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C) (hξ : 1 ≤ ξ) (hL : 3 ≤ L)
    (hmix : ∀ t ∈ Icc 0 β, TimeMixing G t (2 * L) (Ssp L) (expRate C ξ)) :
    defect G β L ≤ 288 * β * C * (L : ℝ) ^ 4 * Real.exp (-(L / (2 * ξ))) := by
  have h := defect_le_integral (G := G) (L := L) hβ
    (e := fun _ => 3 * C * Real.exp (-(L / (2 * ξ)))) intervalIntegrable_const
    fun t ht o => by
      have h1 := (abs_le.1 (meanPlaq_compare ht.1 (hmix t ht) hL o)).1
      have h2 := expRate_half (L := L) hC hξ
      linarith
  refine h.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]; ring

/-- **The seed at `L ~ ξ log ξ`.** Clustering with constants `(C, ξ)` for every coupling in `[0, β]`,
in the single box `(2L)⁴`. -/
theorem seedAt_of_timeMixing {β C ξ K : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C) (hξ : 1 ≤ ξ)
    (hK : 1 ≤ K) (hKC : 4966 * β * C ≤ K) (hL : 256 ≤ L)
    (hsize : 16 * ξ * Real.log (16 * ξ) + 4 * ξ * Real.log K ≤ L)
    (hmix : ∀ t ∈ Icc 0 β, TimeMixing G t (2 * L) (Ssp L) (expRate C ξ)) :
    SeedAt G β L := by
  refine ⟨hL, (defect_le_of_timeMixing hβ hC hξ (by omega) hmix).trans ?_⟩
  have hξ0 : 0 < ξ := by linarith
  have hK0 : 0 < K := by linarith
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hlog : Real.log L ≤ L / (16 * ξ) + Real.log (16 * ξ) := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (L : ℝ) / (16 * ξ) by positivity)
    rw [Real.log_div hL0.ne' (by positivity)] at h1
    linarith
  have hsize' : 4 * Real.log (16 * ξ) + Real.log K ≤ L / (4 * ξ) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hsum : (L : ℝ) / (2 * ξ) = L / (4 * ξ) + 4 * (L / (16 * ξ)) := by field_simp; norm_num
  have hkey : 4 * Real.log L + Real.log K ≤ L / (2 * ξ) := by rw [hsum]; linarith
  have hexp : K * (L : ℝ) ^ 4 * Real.exp (-(L / (2 * ξ))) ≤ 1 := by
    have : K * (L : ℝ) ^ 4 = Real.exp (4 * Real.log L + Real.log K) := by
      rw [Real.exp_add, Real.exp_log hK0, mul_comm 4, Real.exp_mul, Real.exp_log hL0]
      norm_cast; ring
    rw [this, ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by linarith)
  have hE : 0 ≤ (L : ℝ) ^ 4 * Real.exp (-(L / (2 * ξ))) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hKC hE]

end Criterion

/-- The explicit scale used below. -/
noncomputable def seedScale (ξ K : ℝ) : ℕ :=
  ⌈16 * ξ * Real.log (16 * ξ) + 4 * ξ * Real.log K⌉₊ + 256

instance (ξ K : ℝ) : NeZero (seedScale ξ K) := ⟨by unfold seedScale; omega⟩

/-- **T1 from clustering**, in one box, at one explicit scale. -/
theorem seedUpTo_of_timeMixing {β₁ C ξ K : ℝ} (hC : 0 ≤ C) (hξ : 1 ≤ ξ) (hK : 1 ≤ K)
    (hKC : 4966 * β₁ * C ≤ K)
    (hmix : ∀ t ∈ Icc 0 β₁, TimeMixing G t (2 * seedScale ξ K) (Ssp (seedScale ξ K))
      (expRate C ξ)) : SeedUpTo G β₁ := by
  intro β hβ hβ1
  refine ⟨seedScale ξ K, seedAt_of_timeMixing hβ hC hξ hK ?_ ?_ ?_
    fun t ht => hmix t ⟨ht.1, ht.2.trans hβ1⟩⟩
  · nlinarith
  · unfold seedScale; omega
  · unfold seedScale; push_cast
    have := Nat.le_ceil (16 * ξ * Real.log (16 * ξ) + 4 * ξ * Real.log K)
    linarith

/-- **T2 from clustering** with constants that may depend on the coupling range but not on `L`. -/
theorem su2AllCouplings_of_timeMixing
    (h : ∀ β₁ : ℝ, 0 ≤ β₁ → ∃ C ξ : ℝ, 0 ≤ C ∧ 1 ≤ ξ ∧ ∀ t ∈ Icc 0 β₁, ∀ (L : ℕ) [NeZero L],
      256 ≤ L → TimeMixing UGroup.su2 t (2 * L) (Ssp L) (expRate C ξ)) : SU2AllCouplings := by
  intro β hβ
  obtain ⟨C, ξ, hC, hξ, hmix⟩ := h β hβ
  refine seedUpTo_of_timeMixing (K := max 1 (4966 * β * C)) hC hξ (le_max_left _ _)
    (le_max_right _ _) (fun t ht => hmix t ht _ ?_) β hβ le_rfl
  unfold seedScale; omega

/-! ## A criterion without the logarithm -/

theorem integral_exp_le {β k : ℝ} (hk : 0 < k) :
    ∫ t in (0 : ℝ)..β, Real.exp (-(k * (β - t))) ≤ 1 / k := by
  have hd : ∀ t ∈ uIcc 0 β, HasDerivAt (fun t => Real.exp (-(k * (β - t))) / k)
      (Real.exp (-(k * (β - t)))) t := fun t _ => by
    have h1 : HasDerivAt (fun t => -(k * (β - t))) k t := by
      have h0 := ((hasDerivAt_id t).const_sub β).const_mul (-k)
      refine (h0.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      simp
    have h2 := h1.exp.div_const k
    rwa [mul_div_assoc, div_self hk.ne', mul_one] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have : 0 < Real.exp (-(k * (β - 0))) / k := by positivity
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero] at *
  linarith

/-- **Scale-covariant criterion.** If the summed plaquette difference at coupling `t` is at most
`A L⁻⁴ (ξ(t)/L)^p` and `ξ` grows at least like `e^{c t}` up to `β`, the defect at `β` is at most
`16 A/(c p) · (ξ(β)/L)^p`: no logarithm. -/
theorem defect_le_of_scaling {L : ℕ} [NeZero L] {β A c p : ℝ} {ξ : ℝ → ℝ} (hβ : 0 ≤ β)
    (hA : 0 ≤ A) (hc : 0 < c) (hp : 0 < p) (hξ0 : ∀ t ∈ Icc 0 β, 0 ≤ ξ t)
    (hξ : ∀ t ∈ Icc 0 β, ξ t ≤ ξ β * Real.exp (-(c * (β - t))))
    (h : ∀ t ∈ Icc 0 β, plaqDiff G L t ≤ A * (ξ t / L) ^ p / (L : ℝ) ^ 4) :
    defect G β L ≤ 16 * A / (c * p) * (ξ β / L) ^ p := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hβξ := hξ0 β ⟨hβ, le_rfl⟩
  have hq : 0 ≤ (ξ β / L) ^ p := Real.rpow_nonneg (by positivity) _
  have h1 := defect_le_integral_sum (G := G) (L := L) hβ
    (e := fun t => A * (ξ β / L) ^ p / (L : ℝ) ^ 4 * Real.exp (-(c * p * (β - t))))
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => by
      refine (h t ht).trans ?_
      have h2 : (ξ t / L) ^ p ≤ (ξ β / L) ^ p * Real.exp (-(c * p * (β - t))) := by
        have h3 : ξ t / L ≤ ξ β / L * Real.exp (-(c * (β - t))) := by
          rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (hξ t ht) hL0.le
        have h4 := Real.rpow_le_rpow (div_nonneg (hξ0 t ht) hL0.le) h3 hp.le
        rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul] at h4
        rwa [show -(c * (β - t)) * p = -(c * p * (β - t)) by ring] at h4
      calc A * (ξ t / L) ^ p / (L : ℝ) ^ 4
          ≤ A * ((ξ β / L) ^ p * Real.exp (-(c * p * (β - t)))) / (L : ℝ) ^ 4 := by gcongr
        _ = _ := by ring
  refine h1.trans ?_
  have e : ∀ t, 16 * (L : ℝ) ^ 4 * (A * (ξ β / L) ^ p / (L : ℝ) ^ 4
      * Real.exp (-(c * p * (β - t)))) = 16 * A * (ξ β / L) ^ p
        * Real.exp (-(c * p * (β - t))) := fun t => by field_simp
  simp only [e]
  rw [intervalIntegral.integral_const_mul]
  calc 16 * A * (ξ β / L) ^ p * ∫ t in (0 : ℝ)..β, Real.exp (-(c * p * (β - t)))
      ≤ 16 * A * (ξ β / L) ^ p * (1 / (c * p)) :=
        mul_le_mul_of_nonneg_left (integral_exp_le (by positivity)) (by positivity)
    _ = _ := by ring

/-- **T3 from a scale-covariant plaquette bound** (hypotheses `hξ1`, `hgrow`, `htwo`, `hdiff` are
unproved for SU(2)). -/
theorem su2ScalingSeed_of_plaquette {A c p K₀ β₀ : ℝ} {ξ : ℝ → ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (hp : 0 < p) (hK₀ : 0 < K₀) (hβ₀ : 0 < β₀) (hξ0 : ∀ t, 0 ≤ t → 0 ≤ ξ t)
    (hξ1 : ∀ β, β₀ ≤ β → 1 ≤ ξ β)
    (hgrow : ∀ β, β₀ ≤ β → ∀ t ∈ Icc 0 β, ξ t ≤ ξ β * Real.exp (-(c * (β - t))))
    (htwo : ∀ β, β₀ ≤ β → ξ β ≤ K₀ * twoLoopLength β)
    (hdiff : ∀ t, 0 ≤ t → ∀ (L : ℕ) [NeZero L], 256 ≤ L → ξ t ≤ L →
      plaqDiff UGroup.su2 L t ≤ A * (ξ t / L) ^ p / (L : ℝ) ^ 4) : SU2ScalingSeed := by
  obtain ⟨M, hM1, hM⟩ : ∃ M : ℝ, 1 ≤ M ∧ 16 * A / (c * p) * (1 / M) ^ p ≤ 0.058 := by
    have h1 : Filter.Tendsto (fun M : ℝ => 16 * A / (c * p) * (1 / M) ^ p) Filter.atTop
        (nhds 0) := by
      have h2 := (tendsto_rpow_neg_atTop hp).const_mul (16 * A / (c * p))
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 0] with M hM
      rw [one_div, Real.inv_rpow hM, Real.rpow_neg hM]
    obtain ⟨M, h2, h3⟩ := ((h1.eventually_le_const (show (0 : ℝ) < 0.058 by norm_num)).and
      (Filter.eventually_ge_atTop 1)).exists
    exact ⟨M, h3, h2⟩
  refine ⟨(M + 257) * K₀, β₀, by positivity, hβ₀, fun β hβ => ?_⟩
  have hβ0 : 0 ≤ β := by linarith
  have hx1 := hξ1 β hβ
  have hx0 : 0 < ξ β := by linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = ⌈M * ξ β⌉₊ + 256 := ⟨_, rfl⟩
  have hLR : (L : ℝ) = ⌈M * ξ β⌉₊ + 256 := by rw [hLdef]; push_cast; rfl
  haveI : NeZero L := ⟨by omega⟩
  have hLge : M * ξ β ≤ L := by
    have := Nat.le_ceil (M * ξ β)
    linarith
  have hLle : (L : ℝ) ≤ (M + 257) * ξ β := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ M * ξ β by positivity)).le
    rw [hLR]; nlinarith
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hL256 : 256 ≤ L := by omega
  refine ⟨L, ⟨hL256, ?_⟩, ?_⟩
  · refine (defect_le_of_scaling hβ0 hA hc hp (fun t ht => hξ0 t ht.1) (hgrow β hβ)
      fun t ht => hdiff t ht.1 L hL256 ?_).trans (le_trans ?_ hM)
    · have h1 := hgrow β hβ t ht
      have h2 : Real.exp (-(c * (β - t))) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc.le (sub_nonneg.2 ht.2)))
      nlinarith
    · refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hp.le) (by positivity)
      rw [div_le_div_iff₀ hL0 (by linarith)]; linarith
  · calc (L : ℝ) ≤ (M + 257) * ξ β := hLle
      _ ≤ (M + 257) * (K₀ * twoLoopLength β) :=
        mul_le_mul_of_nonneg_left (htwo β hβ) (by linarith)
      _ = _ := by ring

end YangMills.TrackI

#print axioms YangMills.TrackI.defect_le_integral
#print axioms YangMills.TrackI.seedAt_of_timeMixing
#print axioms YangMills.TrackI.seedUpTo_of_timeMixing
#print axioms YangMills.TrackI.su2AllCouplings_of_timeMixing
#print axioms YangMills.TrackI.defect_le_of_scaling
#print axioms YangMills.TrackI.su2ScalingSeed_of_plaquette
