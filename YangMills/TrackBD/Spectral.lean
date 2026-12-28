import YangMills.TrackBD.Insert
import YangMills.TrackA.Operator
import YangMills.TrackI.Expect

/-!
# Track BD, part 2: the mean action of a torus through the spectrum of the transfer operator

For a slab function `g` with `|g| ≤ C`, the expectation on the torus of time extent `t = k + 2` is
`Σ_i μ_i^{t-1} q_i / Σ_i μ_i^t` with `|q_i| ≤ C ‖T‖`. So it differs from `q_0/‖T‖` by at most
`2 C X(t-1)`, where `X(s) = Σ_{i ≠ 0} (μ_i/μ_0)^s` is the excited weight. The mean action is `t` times
the expectation of the slab action.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open Dob.Seed

namespace YangMills.TrackBD

variable {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-! ## The inserted operator -/

/-- The kernel of the operator with `g` inserted (transposed). -/
def tker (β : ℝ) (g : Slab G S → ℝ) (p : SConfigG G S × SConfigG G S) : ℝ := gker β g p.2 p.1

theorem measurable_tker (β : ℝ) {g : Slab G S → ℝ} (hg : Continuous g) :
    Measurable (tker β g) := by
  have hp : Measurable fun p : SConfigG G S × SConfigG G S => (p.2, p.1) := measurable_swap
  have h := (measurable_gker β hg).comp hp
  exact h

/-- **Domination**: `|g| ≤ C` gives `‖T_g‖ ≤ C ‖T‖`. -/
theorem norm_tOp_le {β : ℝ} (hβ : 0 ≤ β) {g : Slab G S → ℝ} (hg : Continuous g) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ z, |g z| ≤ C) (f : SliceHilbertG G S) :
    ‖kOp (measurable_tker β hg) (fun p => abs_gker_le' hβ hC0 hC p.2 p.1) f‖ ≤
      C * ‖transferOpG G (S := S) hβ‖ * ‖f‖ := by
  have hm : MemLp (fun V => ((‖f V‖ : ℝ) : ℂ)) 2 (sHaarG G (S := S)) := by
    refine MemLp.of_le (Lp.memLp f) ?_ (Filter.Eventually.of_forall fun V => by simp)
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f).norm
  set a : SliceHilbertG G S := hm.toLp _ with ha
  have hna : ‖a‖ = ‖f‖ := norm_slice_eq_of_ae (by
    filter_upwards [hm.coeFn_toLp] with V hV
    rw [ha, hV]; simp)
  have hle : ‖kOp (measurable_tker β hg) (fun p => abs_gker_le' hβ hC0 hC p.2 p.1) f‖ ≤
      ‖(C : ℂ) • transferOpG G (S := S) hβ a‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [coeFn_kOp (measurable_tker β hg) (fun p => abs_gker_le' hβ hC0 hC p.2 p.1) f,
      Lp.coeFn_smul (C : ℂ) (transferOpG G (S := S) hβ a), coeFn_transferOp hβ a] with V e1 e2 e3
    rw [e1, e2, Pi.smul_apply, e3]
    have hr : applyFunG G β a V = ((∫ V', kernel β V V' * ‖f V'‖ ∂(sHaarG G (S := S)) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [hm.coeFn_toLp] with V' hV'
      rw [ha, hV']; push_cast; rfl
    have h0 : 0 ≤ ∫ V', kernel β V V' * ‖f V'‖ ∂(sHaarG G (S := S)) :=
      integral_nonneg fun V' => mul_nonneg (kernel_pos hβ V V').le (norm_nonneg _)
    rw [hr, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hC0, abs_of_nonneg h0, ← integral_const_mul]
    have hi := (integrable_kernel_mul hβ V f).norm
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (kernel_pos hβ V _)] at hi
    refine norm_integral_le_of_norm_le (hi.const_mul C) (Filter.Eventually.of_forall fun V' => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    show |gker β g V' V| ≤ _
    rw [kernel_symm]; exact abs_gker_le hβ hC V' V
  refine hle.trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC0, mul_assoc, ← hna]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hC0

/-- The unnormalised expectation of a slab function in an eigenbasis. -/
theorem hasSum_insert {β : ℝ} (hβ : 0 ≤ β) {g : Slab G S → ℝ} (hg : Continuous g) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ z, |g z| ≤ C) {ι : Type} (b : HilbertBasis ι ℂ (SliceHilbertG G S))
    {μ : ι → ℝ} (hb : ∀ i, transferOpG G hβ (b i) = (μ i : ℂ) • b i) :
    ∃ q : ι → ℝ, (∀ i, |q i| ≤ C * ‖transferOpG G (S := S) hβ‖) ∧ ∀ k : ℕ,
      HasSum (fun i => μ i ^ (k + 1) * q i)
        (∫ U, boltz β U * g (slabAt U 0) ∂(haarConfigG G (Site := RTorus (k + 2) S))) := by
  set A := kOp (measurable_tker β hg) (fun p => abs_gker_le' hβ hC0 hC p.2 p.1) with hA
  refine ⟨fun i => (inner ℂ (A (b i)) (b i)).re, fun i => ?_, fun k => ?_⟩
  · have h1 := norm_tOp_le hβ hg hC0 hC (b i)
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (A (b i)) (b i)
    rw [b.orthonormal.1 i, mul_one] at h1 h2
    exact (Complex.abs_re_le_norm _).trans (h2.trans h1)
  · have hs := hasSum_inner_kOp b (measurable_tker β hg) (measurable_kpow β k)
      (fun p => abs_gker_le' hβ hC0 hC p.2 p.1) (abs_kpow_le hβ k)
    rw [← transferOp_pow hβ k, ← hA] at hs
    have hs' := Complex.hasSum_re hs
    rw [Complex.ofReal_re] at hs'
    have hint : Integrable (Function.uncurry fun a c : SConfigG G S =>
        gker β g a c * kpowG G β k (c, a)) ((sHaarG G (S := S)).prod (sHaarG G (S := S))) := by
      refine Integrable.of_bound (((measurable_gker β hg).mul
        ((measurable_kpow β k).comp measurable_swap)).aestronglyMeasurable) (C * 1)
        (Filter.Eventually.of_forall fun p => ?_)
      show ‖gker β g p.1 p.2 * kpowG G β k (p.2, p.1)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_gker_le' hβ hC0 hC _ _) (abs_kpow_le hβ k _) (abs_nonneg _) hC0
    rw [integral_insert hβ k hg hC0 hC, integral_integral_swap hint]
    refine hs'.congr_fun fun i => ?_
    rw [EigenBasis.pow_apply_eigen _ (hb i), inner_smul_right, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul]

/-! ## The slab action -/

/-- The action of one time step. -/
def slabAct (z : Slab G S) : ℝ := sActionG G z.1.1 + tAction z.1.1 z.1.2 z.2

theorem continuous_slabAct : Continuous (slabAct : Slab G S → ℝ) :=
  (continuous_sAction.comp (continuous_fst.comp continuous_fst)).add continuous_tAction_full

theorem slabAct_nonneg (z : Slab G S) : 0 ≤ slabAct z :=
  add_nonneg (sAction_nonneg _) (tAction_nonneg _ _ _)

theorem slabAct_le (z : Slab G S) :
    |slabAct z| ≤ 2 * (Fintype.card (SPlaq S) + Fintype.card (SLink S)) := by
  rw [abs_of_nonneg (slabAct_nonneg z)]
  have h1 := tAction_le z.1.1 z.1.2 z.2
  have h2 : sActionG G z.1.1 ≤ 2 * Fintype.card (SPlaq S) := by
    have h : sActionG G z.1.1 ≤ ∑ _q : SPlaq S, (2 : ℝ) :=
      Finset.sum_le_sum fun q _ => by
        have := (abs_le.1 (abs_re_trace_div_le (sHol z.1.1 q))).1
        unfold reTrG; linarith
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    linarith
  unfold slabAct; linarith

theorem act_eq_slabs {n : ℕ} [NeZero n] (U : GaugeConfig G (RTorus n S)) :
    act U = ∑ t, slabAct (slabAt U t) := plaqSum_slices U

/-- Every time step has the same expectation. -/
theorem expect_slab {n : ℕ} [NeZero n] {β : ℝ} (hβ : 0 ≤ β) (t : ZMod n) :
    ∫ U, slabAct (slabAt U t) ∂(ymMeasureG G (Site := RTorus n S) β) =
      ∫ U, slabAct (slabAt U 0) ∂(ymMeasureG G (Site := RTorus n S) β) := by
  have hs : ∀ (x : RTorus n S) (μ : Fin 4), Equiv.addRight ((t, 0) : RTorus n S) (Lattice4D.shift x μ) =
      Lattice4D.shift (Equiv.addRight ((t, 0) : RTorus n S) x) (Equiv.refl (Fin 4) μ) := by
    intro x μ
    induction μ using Fin.cases with
    | zero =>
      refine Prod.ext ?_ rfl
      show x.1 + 1 + t = x.1 + t + 1
      ring
    | succ k =>
      refine Prod.ext rfl (funext fun j => ?_)
      show (x.2 j + if j = k then 1 else 0) + 0 = (x.2 j + 0) + if j = k then 1 else 0
      ring
  rw [TrackI.expect_iso (G := G) (Equiv.addRight ((t, 0) : RTorus n S)) (Equiv.refl _) hs hβ
    (fun U => slabAct (slabAt U 0))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  have h : ∀ (r : ZMod n) (y : SSite S), ((r, y) : RTorus n S) + (t, 0) = (r + t, y) := fun r y =>
    Prod.ext rfl (add_zero y)
  show slabAct (slabAt V t) = slabAct (slabAt (fun ℓ => V (LSymm.linkMap _ _ ℓ)) 0)
  congr 1
  refine Prod.ext (Prod.ext (funext fun e => ?_) (funext fun e => ?_)) (funext fun y => ?_)
  · show V ⟨(t, e.1), e.2.succ⟩ = V ⟨((0 : ZMod n), e.1) + (t, 0), e.2.succ⟩
    rw [h, zero_add]
  · show V ⟨(t + 1, e.1), e.2.succ⟩ = V ⟨((0 : ZMod n) + 1, e.1) + (t, 0), e.2.succ⟩
    rw [h, zero_add, add_comm t 1]
  · show V ⟨(t, y), 0⟩ = V ⟨((0 : ZMod n), y) + (t, 0), 0⟩
    rw [h, zero_add]

variable (G S) in
/-- Mean action of the torus of time extent `n`. -/
def meanAct (n : ℕ) [NeZero n] (β : ℝ) : ℝ := ∫ U, act U ∂(ymMeasureG G (Site := RTorus n S) β)

theorem meanAct_eq {n : ℕ} [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    meanAct G S n β = n * ((partitionG G (Site := RTorus n S) β)⁻¹ *
      ∫ U, boltz β U * slabAct (slabAt U 0) ∂(haarConfigG G (Site := RTorus n S))) := by
  haveI := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus n S) hβ
  have hc : ∀ t : ZMod n, Continuous fun U : GaugeConfig G (RTorus n S) => slabAct (slabAt U t) :=
    fun t => continuous_slabAct.comp (((continuous_pi fun _ => continuous_apply _).prodMk
      (continuous_pi fun _ => continuous_apply _)).prodMk (continuous_pi fun _ => continuous_apply _))
  have h1 : meanAct G S n β = ∑ t : ZMod n, ∫ U, slabAct (slabAt U t)
      ∂(ymMeasureG G (Site := RTorus n S) β) := by
    unfold meanAct
    simp only [act_eq_slabs]
    exact integral_finsetSum _ fun t _ => Integrable.of_bound (hc t).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun U => slabAct_le _)
  rw [h1, Finset.sum_congr rfl fun t _ => expect_slab hβ t, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, integral_ym hβ]
  congr 2

/-- `d/dβ log Z = −⟨act⟩`. -/
theorem hasDerivAt_log_partition {n : ℕ} [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    HasDerivAt (fun b => Real.log (partitionG G (Site := RTorus n S) b)) (-meanAct G S n β) β := by
  have hZ := (partition_pos (G := G) (Site := RTorus n S) hβ).ne'
  have h := TrackI.hasDerivAt_num (G := G) (X := RTorus n S) β (f := fun _ => 1) continuous_const
  simp only [mul_one, ← TrackI.partition_eq_num] at h
  refine (h.log hZ).congr_deriv ?_
  unfold meanAct
  rw [TrackI.expect_eq_num hβ, neg_div, div_eq_inv_mul]

/-! ## The mean action per time step against its ground-state value -/

/-- Real-number core: `(q₀ + e)/(1 + x)` differs from `q₀` by at most `C (y + x)`. -/
theorem ratio_core {q e x y C : ℝ} (hx : 0 ≤ x) (hq : |q| ≤ C) (he : |e| ≤ C * y) :
    |(q + e) / (1 + x) - q| ≤ C * (y + x) := by
  have h1 : 0 < 1 + x := by linarith
  have e1 : (q + e) / (1 + x) - q = (e - q * x) / (1 + x) := by field_simp; ring
  rw [e1, abs_div, abs_of_pos h1, div_le_iff₀ h1]
  have h2 : |e - q * x| ≤ C * y + C * x := by
    refine (abs_sub _ _).trans (add_le_add he ?_)
    rw [abs_mul, abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_right hq hx
  have h3 : 0 ≤ C * y + C * x := (abs_nonneg _).trans h2
  nlinarith

variable (G S) in
/-- **The mean action through the spectrum.** One eigenvalue family `r` (excited ratios) and one
number `q` serve every time extent `t ≥ 3`. -/
theorem meanAct_spectral {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type) (μ : ι → ℝ) (j0 : ι) (q : ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j0) ∧ 0 < μ j0 ∧
      (∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (ZqG G β (Fin.cons t S))) ∧
      ∀ (t : ℕ) [NeZero t], 3 ≤ t →
        |meanAct G S t β / t - q| ≤ 2 * (Fintype.card (SPlaq S) + Fintype.card (SLink S)) *
          (RPrime.X (exRatio μ j0) (t - 1) + RPrime.X (exRatio μ j0) t) := by
  classical
  obtain ⟨ι, b, μ, j0, -, -, h0, hmax, hj0, hpos, hb, hZ, -⟩ := TrackA.spectral_data (G := G) (S := S) hβ
  set C : ℝ := 2 * (Fintype.card (SPlaq S) + Fintype.card (SLink S)) with hCdef
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨q, hq, hs⟩ := hasSum_insert hβ continuous_slabAct hC0 slabAct_le b hb
  rw [← hj0] at hq
  refine ⟨ι, μ, j0, q j0 / μ j0, h0, hmax, hpos, hZ, fun t _ ht => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
  have hk : 1 ≤ k := by omega
  have hr0 : ∀ i, 0 ≤ exRatio μ j0 i := fun i => by
    unfold exRatio; split_ifs; exacts [le_rfl, div_nonneg (h0 i) hpos.le]
  have hsum : ∀ s, 2 ≤ s → Summable fun i => exRatio μ j0 i ^ s := fun s hs2 => by
    refine Summable.of_nonneg_of_le (fun i => pow_nonneg (hr0 i) s) (fun i => ?_)
      ((hZ s hs2).summable.div_const (μ j0 ^ s))
    unfold exRatio; split_ifs
    · rw [zero_pow (by omega)]; exact div_nonneg (pow_nonneg (h0 i) s) (pow_pos hpos s).le
    · rw [div_pow]
  have hp1 : 0 < μ j0 ^ (k + 1) := pow_pos hpos _
  -- the partition function
  have hZt : partitionG G (Site := RTorus (k + 2) S) β =
      μ j0 ^ (k + 2) * (1 + RPrime.X (exRatio μ j0) (k + 2)) := by
    rw [partition_rtorus_eq_Zq]
    have h1 := log_tsum_eq_spectral h0 hpos (t := k + 2) (by omega) (hZ _ (by omega)).summable
    rw [(hZ _ (by omega)).tsum_eq] at h1
    have hX := RPrime.X_nonneg hr0 (k + 2)
    have hZp : 0 < ZqG G β (Fin.cons (k + 2) S) := by
      rw [← partition_rtorus_eq_Zq]; exact partition_pos hβ
    rw [← Real.log_pow, ← Real.log_mul (pow_pos hpos _).ne' (by linarith)] at h1
    exact Real.log_injOn_pos hZp (Set.mem_Ioi.2 (mul_pos (pow_pos hpos _) (by linarith))) h1
  -- the inserted trace
  have hsk := hs k
  set N := ∫ U, boltz β U * slabAct (slabAt U 0) ∂(haarConfigG G (Site := RTorus (k + 2) S)) with hN
  have hsplit := hsk.summable.tsum_eq_add_tsum_ite j0
  rw [hsk.tsum_eq] at hsplit
  set E : ℝ := ∑' i, if i = j0 then 0 else μ i ^ (k + 1) * q i with hE
  have hEb : |E| ≤ C * μ j0 * (μ j0 ^ (k + 1) * RPrime.X (exRatio μ j0) (k + 1)) := by
    have hX : HasSum (fun i => C * μ j0 * (μ j0 ^ (k + 1) * exRatio μ j0 i ^ (k + 1)))
        (C * μ j0 * (μ j0 ^ (k + 1) * RPrime.X (exRatio μ j0) (k + 1))) :=
      ((hsum (k + 1) (by omega)).hasSum.mul_left _).mul_left _
    rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded hX fun i => ?_
    unfold exRatio
    split_ifs with hi
    · simp
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (h0 i) _), div_pow,
        mul_div_cancel₀ _ hp1.ne', mul_comm]
      exact mul_le_mul_of_nonneg_right (hq i) (pow_nonneg (h0 i) _)
  have hm : meanAct G S (k + 2) β / ((k + 2 : ℕ) : ℝ) =
      (q j0 / μ j0 + E / (μ j0 * μ j0 ^ (k + 1))) / (1 + RPrime.X (exRatio μ j0) (k + 2)) := by
    have hX := RPrime.X_nonneg hr0 (k + 2)
    have h2 : (((k + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
    have h3 : (1 + RPrime.X (exRatio μ j0) (k + 2)) ≠ 0 := by linarith
    rw [meanAct_eq hβ, ← hN, hsplit, hZt, pow_succ (μ j0) (k + 1)]
    field_simp
  rw [hm, show k + 2 - 1 = k + 1 from rfl]
  refine ratio_core (RPrime.X_nonneg hr0 _) ?_ ?_
  · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; exact hq j0
  · rw [abs_div, abs_of_pos (by positivity : 0 < μ j0 * μ j0 ^ (k + 1)), div_le_iff₀ (by positivity)]
    refine hEb.trans (le_of_eq ?_)
    ring

end YangMills.TrackBD

#print axioms YangMills.TrackBD.meanAct_spectral
