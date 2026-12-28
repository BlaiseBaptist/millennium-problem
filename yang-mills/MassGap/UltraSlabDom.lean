import MassGap.UltraThermal
import MassGap.UltraGraded
import MassGap.Reference

/-! # The defect is a domination constant on one hypercubic torus

**The mass gap is not proved.** Take the Wilson law on the hypercubic torus of side `2 h` and the joint law `J` of its slices at times
`0` and `h`. `Dominated h B` says `J ≤ B (p × p')` for some probability laws `p`, `p'` on slices.

* `dominated_iff`: for `h ≥ 3` and `B > 0` this holds **exactly** if `defectAt h ≤ log B` (`defectAt_le_of_dominated`, `dominated_of_defectAt`).
  So the least `log B` is the defect of the box test. No torus with unequal sides and no constant is lost;
* `DominatedAlong C Q B`: domination at one physical size, at every large period, for infinitely many spacings. **OPEN**;
* `seedAlongCouplings_iff_dominated`: with `log B = 0.058` it is equivalent to `SeedAlongCouplings`. So it **restates the known form of
  the gap**;
* `su2_massGapStrong_of_dominated`, `yangMillsMassGapStrong_of_dominated_or_localDecay`: the strong goal;
* `massGapStrongFor_of_graded_only`: the graded criterion alone, for any simple group.

The identity was found on paper by track UB (`UltraFixed.md` section 1). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.UltraSlab
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 BoxBridge
open YangMills.Transfer YangMills.Transfer.Slab YangMills.Ultra
open scoped InnerProductSpace ComplexConjugate Topology ENNReal

/-! ## Domination on squares bounds the diagonal -/

section Diagonal
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {ν p p' : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure p] [IsProbabilityMeasure p']

/-- One small cell. -/
theorem cell_le {K : X × X → ℝ} {D : Set X} {a ε b : ℝ} (mD : MeasurableSet D) (hb : 0 ≤ b)
    (iK : Integrable (fun q => K q ^ 2) (ν.prod ν)) (iD : Integrable (fun x => K (x, x)) ν)
    (osc : ∀ y ∈ D, ∀ z ∈ D, |K (y, z) - a| ≤ ε)
    (dom : ∫ q in D ×ˢ D, K q ^ 2 ∂(ν.prod ν) ≤ b * (p.real D * p'.real D)) :
    ∫ x in D, K (x, x) ∂ν ≤ 2 * ε * ν.real D + √b * ((p.real D + p'.real D) / 2) := by
  have up : ∫ x in D, K (x, x) ∂ν ≤ (a + ε) * ν.real D := by
    have h := setIntegral_mono_on iD.integrableOn (integrableOn_const (μ := ν) (s := D) (C := a + ε) (measure_ne_top _ _)) mD
      fun x hx => by have := (abs_le.1 (osc x hx x hx)).2; linarith
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h
  have low : (a - ε) * ν.real D ≤ √b * ((p.real D + p'.real D) / 2) := by
    have r0 : 0 ≤ √b * ((p.real D + p'.real D) / 2) := by positivity
    by_cases ha : a ≤ ε
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) measureReal_nonneg).trans r0
    · rw [not_le] at ha
      have h := setIntegral_mono_on (integrableOn_const (μ := ν.prod ν) (s := D ×ˢ D) (C := (a - ε) ^ 2) (measure_ne_top _ _))
        iK.integrableOn (mD.prod mD) fun q hq => pow_le_pow_left₀ (by linarith)
          (by have := (abs_le.1 (osc q.1 hq.1 q.2 hq.2)).1; linarith : a - ε ≤ K q) 2
      rw [setIntegral_const, smul_eq_mul, measureReal_prod_prod] at h
      refine le_of_sq_le_sq ?_ r0
      have am : p.real D * p'.real D ≤ ((p.real D + p'.real D) / 2) ^ 2 := by nlinarith [sq_nonneg (p.real D - p'.real D)]
      calc ((a - ε) * ν.real D) ^ 2 = ν.real D * ν.real D * (a - ε) ^ 2 := by ring
        _ ≤ _ := h.trans (dom.trans (mul_le_mul_of_nonneg_left am hb))
        _ = _ := by rw [mul_pow, Real.sq_sqrt hb]
  linarith

/-- **If `K² ≤ b (p × p')` on squares, then `∫ K(x, x) ≤ √b`**, for a continuous kernel. -/
theorem diagonal_le {K : X × X → ℝ} (cK : Continuous K) (mK : Measurable K) {b : ℝ} (hb : 0 ≤ b)
    (dom : ∀ D : Set X, MeasurableSet D → ∫ q in D ×ˢ D, K q ^ 2 ∂(ν.prod ν) ≤ b * (p.real D * p'.real D)) :
    ∫ x, K (x, x) ∂ν ≤ √b := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, ∀ q, |K q| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_range cK.abs).bddAbove
    exact ⟨M, fun q => hM ⟨q, rfl⟩⟩
  have iK : Integrable (fun q => K q ^ 2) (ν.prod ν) := Integrable.of_bound (mK.pow_const 2).aestronglyMeasurable (M ^ 2)
    (Eventually.of_forall fun q => by rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM q) 2)
  have cD : Continuous fun x => K (x, x) := cK.comp (continuous_id.prodMk continuous_id)
  have iD : Integrable (fun x => K (x, x)) ν := Integrable.of_bound cD.measurable.aestronglyMeasurable M
    (Eventually.of_forall fun x => hM _)
  refine le_of_forall_pos_le_add fun η hη => ?_
  set ε := η / 2 with hε
  have ε0 : 0 < ε := by positivity
  -- small open sets
  have nb : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ z ∈ U, |K (y, z) - K (x, x)| ≤ ε := fun x => by
    have h : ∀ᶠ q in 𝓝 (x, x), |K q - K (x, x)| < ε := by
      have := (cK.tendsto (x, x)).eventually (Metric.ball_mem_nhds _ ε0)
      exact this.mono fun q hq => by rwa [← Real.dist_eq]
    rw [nhds_prod_eq] at h
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.eventually_prod_iff.1 h
    obtain ⟨U, hU, oU, xU⟩ := mem_nhds_iff.1 (hA.and hB)
    exact ⟨U, oU, xU, fun y hy z hz => (hAB (hU hy).1 (hU hz).2).le⟩
  choose U oU xU osc using nb
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U oU fun x _ => Set.mem_iUnion.2 ⟨x, xU x⟩
  let e := t.equivFin
  let V : ℕ → Set X := fun i => if h : i < t.card then U (e.symm ⟨i, h⟩) else ∅
  have mV : ∀ i, MeasurableSet (V i) := fun i => by
    simp only [V]; split_ifs; exacts [(oU _).measurableSet, MeasurableSet.empty]
  let D := disjointed V
  have mD : ∀ i, MeasurableSet (D i) := fun i => MeasurableSet.disjointed mV i
  have dD : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed V
  have cov : ⋃ i ∈ Finset.range t.card, D i = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    have hx : x ∈ ⋃ i, D i := by
      rw [iUnion_disjointed]
      refine Set.mem_iUnion.2 ⟨e ⟨y, hy⟩, ?_⟩
      simp only [V, dif_pos (e ⟨y, hy⟩).2, Fin.eta, Equiv.symm_apply_apply]
      exact hxy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    refine Set.mem_iUnion₂.2 ⟨i, Finset.mem_range.2 ?_, hi⟩
    by_contra hc
    have := disjointed_subset V i hi
    simp only [V, dif_neg hc] at this
    exact this
  have one : ∀ (q : Measure X) [IsProbabilityMeasure q], ∑ i ∈ Finset.range t.card, q.real (D i) = 1 := fun q _ => by
    rw [← measureReal_biUnion_finset (fun i _ j _ h => dD h) fun i _ => mD i, cov, probReal_univ]
  have cell : ∀ i ∈ Finset.range t.card, ∫ x in D i, K (x, x) ∂ν ≤
      2 * ε * ν.real (D i) + √b * ((p.real (D i) + p'.real (D i)) / 2) := fun i hi => by
    have hi' := Finset.mem_range.1 hi
    have sub : D i ⊆ U (e.symm ⟨i, hi'⟩) := fun x hx => by
      have := disjointed_subset V i hx
      simpa only [V, dif_pos hi'] using this
    exact cell_le (mD i) hb iK iD (fun y hy z hz => osc _ y (sub hy) z (sub hz)) (dom _ (mD i))
  have split : ∫ x, K (x, x) ∂ν = ∑ i ∈ Finset.range t.card, ∫ x in D i, K (x, x) ∂ν := by
    rw [← integral_biUnion_finset _ (fun i _ => mD i) (fun i _ j _ h => dD h) fun i _ => iD.integrableOn, cov, setIntegral_univ]
  rw [split]
  refine (Finset.sum_le_sum cell).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, one ν, one p, one p', hε]
  ring

end Diagonal

/-! ## The kernel -/

section Kernel
variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

theorem continuous_kpow {β : ℝ} (hβ : 0 ≤ β) : ∀ m : ℕ, Continuous (kpowG G (S := S) β m)
  | 0 => continuous_kernel hβ
  | m + 1 => by
    have ih := continuous_kpow hβ m
    have ck := continuous_kernel (G := G) (S := S) hβ
    show Continuous fun q : SConfigG G S × SConfigG G S => ∫ c, kernel β q.1 c * kpowG G β m (c, q.2) ∂(sHaarG G (S := S))
    refine continuous_of_dominated (bound := fun _ => 1) (fun q => ?_) (fun q => Eventually.of_forall fun c => ?_)
      (integrable_const _) (Eventually.of_forall fun c => ?_)
    · exact (((measurable_kernel β).comp measurable_prodMk_left).mul
        ((measurable_kpow β m).comp measurable_prodMk_right)).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_one₀ (abs_kernel_le hβ _ _) (norm_nonneg _) (abs_kpow_le hβ m _)
    · exact (ck.comp (continuous_fst.prodMk continuous_const)).mul (ih.comp (continuous_const.prodMk continuous_snd))

theorem kernel_memLp {β : ℝ} (hβ : 0 ≤ β) (x : SConfigG G S) :
    MemLp (fun c => ((kernel β x c : ℝ) : ℂ)) 2 (sHaarG G (S := S)) :=
  MemLp.of_bound (Complex.measurable_ofReal.comp ((measurable_kernel β).comp measurable_prodMk_left)).aestronglyMeasurable 1
    (Eventually.of_forall fun c => by rw [Complex.norm_real]; exact abs_kernel_le hβ x c)

/-- The kernel of `T ^ (n + 3)` is a matrix element of `T ^ (n + 1)`. -/
theorem kpow_eq_inner {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (x y : SConfigG G S) :
    ⟪(kernel_memLp hβ x).toLp _, (transferOpG G (S := S) hβ ^ (n + 1)) ((kernel_memLp hβ y).toLp _)⟫_ℂ =
      ((kpowG G β (n + 2) (x, y) : ℝ) : ℂ) := by
  rw [MeasureTheory.L2.inner_def, transferOp_pow hβ n,
    show kpowG G β (n + 2) (x, y) = ∫ c, kernel β x c * kpowG G β (n + 1) (c, y) ∂(sHaarG G (S := S)) from rfl,
    ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [(kernel_memLp hβ x).coeFn_toLp, coeFn_kOp (measurable_kpow β n) (abs_kpow_le hβ n) ((kernel_memLp hβ y).toLp _)]
    with c a b
  rw [RCLike.inner_apply', a, b]
  have e : applyK (kpowG G β n) ((kernel_memLp hβ y).toLp _) c = ((kpowG G β (n + 1) (c, y) : ℝ) : ℂ) := by
    rw [← kpow_comm hβ n (c, y)]
    unfold applyK kcomp
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [(kernel_memLp hβ y).coeFn_toLp] with z hz
    rw [hz, kernel_symm β y z]; push_cast; rfl
  rw [e, show (starRingEnd ℂ) ((kernel β x c : ℝ) : ℂ) = ((kernel β x c : ℝ) : ℂ) from Complex.conj_ofReal _]
  push_cast; rfl

theorem pow_form_nonneg {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) (f : SliceHilbertG G S) :
    0 ≤ (⟪f, (transferOpG G (S := S) hβ ^ k) f⟫_ℂ).re := by
  obtain ⟨ι, b, μ, h0, -, hb⟩ := YangMillsMassGap.EigenBasis.exists_pos_eigen_hilbertBasis
    (transferOpG G (S := S) hβ) (transferOp_isCompactOperator hβ) (transferOp_isPositive hβ)
  have hsym := isSymmetric_pow (transferOp_isSymmetric (G := G) (S := S) hβ) k
  have h1 := b.hasSum_inner_mul_inner f ((transferOpG G (S := S) hβ ^ k) f)
  have e : ∀ j, ⟪f, b j⟫_ℂ * ⟪b j, (transferOpG G (S := S) hβ ^ k) f⟫_ℂ = ((μ j ^ k * ‖⟪b j, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun j => by
    have h2 : ⟪b j, (transferOpG G (S := S) hβ ^ k) f⟫_ℂ = ((μ j ^ k : ℝ) : ℂ) * ⟪b j, f⟫_ℂ := by
      have h3 : ⟪(transferOpG G (S := S) hβ ^ k) (b j), f⟫_ℂ = ⟪b j, (transferOpG G (S := S) hβ ^ k) f⟫_ℂ := hsym (b j) f
      rw [← h3,
        YangMillsMassGap.EigenBasis.pow_apply_eigen _ (hb j), inner_smul_left]
      congr 1
      rw [map_pow, Complex.conj_ofReal]; push_cast; rfl
    rw [h2, ← inner_conj_symm f (b j), mul_left_comm, Complex.conj_mul']
    push_cast; rfl
  simp_rw [e] at h1
  have h2 := Complex.hasSum_re h1
  simp only [Complex.ofReal_re] at h2
  exact h2.nonneg fun j => mul_nonneg (pow_nonneg (h0 j) k) (by positivity)

/-- **The kernel of `T ^ h`, `h ≥ 3`, is dominated by its diagonal**, at every point. -/
theorem kpow_sq_le_diagonal {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (x y : SConfigG G S) :
    kpowG G β (n + 2) (x, y) ^ 2 ≤ kpowG G β (n + 2) (x, x) * kpowG G β (n + 2) (y, y) := by
  set A := transferOpG G (S := S) hβ ^ (n + 1)
  set u := (kernel_memLp hβ x).toLp _
  set v := (kernel_memLp hβ y).toLp _
  have q : ∀ t : ℝ, 0 ≤ kpowG G β (n + 2) (y, y) * (t * t) + 2 * kpowG G β (n + 2) (x, y) * t + kpowG G β (n + 2) (x, x) := fun t => by
    have h := pow_form_nonneg hβ (n + 1) (u + (t : ℂ) • v)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right] at h
    rw [kpow_eq_inner, kpow_eq_inner, kpow_eq_inner, kpow_eq_inner, kpow_symm hβ _ y x, Complex.conj_ofReal] at h
    refine h.trans (le_of_eq ?_)
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    ring
  have := discrim_le_zero q
  unfold discrim at this
  nlinarith

end Kernel

/-! ## The joint law of two slices -/

section Torus
variable {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

/-- The joint law of the slices at times `0` and `h` on the hypercubic torus of side `2 h`. -/
def pairLaw (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (h : ℕ+) :
    Measure (SConfigG (toUGroup g) (Sl (2 * h)) × SConfigG (toUGroup g) (Sl (2 * h))) :=
  (wilsonLaw g (2 * h) β haar).map fun V => (slice 0 V, slice ((h : ℕ) : ZMod (2 * h : ℕ+).val) V)

/-- **Domination with constant `B`.** -/
def Dominated (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (h : ℕ+) (B : ℝ) : Prop :=
  ∃ p p' : Measure (SConfigG (toUGroup g) (Sl (2 * h))), IsProbabilityMeasure p ∧ IsProbabilityMeasure p' ∧
    pairLaw g haar β h ≤ ENNReal.ofReal B • p.prod p'

theorem side_eq (h : ℕ+) {m : ℕ} (hm : (h : ℕ) = m + 1) : (2 * h : ℕ+).val = 2 * (m + 1) := by
  rw [← hm]; exact PNat.mul_coe 2 h

theorem pairLaw_real {β : ℝ} (hβ : 0 ≤ β) {h : ℕ+} {m : ℕ} (hm : (h : ℕ) = m + 1)
    {E : Set (SConfigG (toUGroup g) (Sl (2 * h)) × SConfigG (toUGroup g) (Sl (2 * h)))} (mE : MeasurableSet E) :
    Zl g (2 * h) haar β * (pairLaw g haar β h).real E =
      ∫ q in E, kpowG (toUGroup g) β m q ^ 2 ∂((sHaarG (toUGroup g) (S := Sl (2 * h))).prod (sHaarG (toUGroup g) (S := Sl (2 * h)))) := by
  classical
  have ms : Measurable fun V : Configuration g (2 * h) => (slice 0 V, slice ((h : ℕ) : ZMod (2 * h : ℕ+).val) V) :=
    (measurable_slice _).prodMk (measurable_slice _)
  have key := integral_two_slices haar hβ (l := 2 * h) (side_eq h hm) (F := E.indicator fun _ => 1) (measurable_const.indicator mE)
    fun q => by by_cases hq : q ∈ E <;> simp [hq]
  rw [← hm] at key
  have e1 : ∫ V, E.indicator (fun _ => (1 : ℝ)) (slice 0 V, slice ((h : ℕ) : ZMod (2 * h : ℕ+).val) V) ∂wilsonLaw g (2 * h) β haar =
      (pairLaw g haar β h).real E := by
    rw [← integral_map ms.aemeasurable (f := E.indicator fun _ => (1 : ℝ)) (measurable_const.indicator mE).aestronglyMeasurable,
      integral_indicator_const _ mE, smul_eq_mul, mul_one]
    rfl
  rw [e1] at key
  rw [key, ← integral_indicator mE]
  congr 1; funext q
  by_cases hq : q ∈ E <;> simp [hq]

/-- The partition function at time length `h` is the diagonal integral. -/
theorem partition_eq_diagonal {β : ℝ} (hβ : 0 ≤ β) {n l : ℕ+} {m : ℕ} (hm : (n : ℕ) = m + 1) :
    partitionFunction g haar β (slab n l) = ∫ x, kpowG (toUGroup g) β m (x, x) ∂(sHaarG (toUGroup g) (S := Sl l)) := by
  have e : partitionFunction g haar β (slab n l) =
      YangMillsMassGap.R5.ZqG (toUGroup g) β (Fin.cons (m + 1) (Sl l) : Fin 4 → ℕ) := by
    rw [partitionFunction_eq_ZqG, ← YangMillsMassGap.R5.Zq_perm β _ (Equiv.swap 0 3)]
    congr 1
    funext i
    fin_cases i
    · exact hm
    all_goals rfl
  rw [e, ← partition_rtorus_eq_Zq, partition_eq_trace hβ]

/-- **Domination bounds the defect.** -/
theorem defectAt_le_of_dominated {β : ℝ} (hβ : 0 ≤ β) {h : ℕ+} {B : ℝ} (hB : 0 < B) (dom : Dominated g haar β h B) :
    defectAt g haar β h ≤ Real.log B := by
  obtain ⟨p, p', ip, ip', dom⟩ := dom
  obtain ⟨m, hm⟩ : ∃ m, (h : ℕ) = m + 1 := ⟨h - 1, (Nat.succ_pred_eq_of_pos h.pos).symm⟩
  have Zh := YangMills.partitionFunction_pos haar hβ (slab h (2 * h))
  have Z2 : 0 < Zl g (2 * h) haar β := YangMills.partitionFunction_pos haar hβ _
  have d := diagonal_le (ν := sHaarG (toUGroup g) (S := Sl (2 * h))) (p := p) (p' := p') (continuous_kpow hβ m) (measurable_kpow β m)
    (b := Zl g (2 * h) haar β * B) (by positivity) fun D mD => by
      rw [← pairLaw_real haar hβ hm (mD.prod mD), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ Z2.le
      have h1 := ENNReal.toReal_mono (by
        rw [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (dom (D ×ˢ D))
      rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB.le] at h1
      rw [← measureReal_prod_prod]
      exact h1
  rw [← partition_eq_diagonal haar hβ hm] at d
  have l1 := Real.log_le_log (by positivity) (pow_le_pow_left₀ Zh.le d 2)
  rw [Real.sq_sqrt (by positivity), Real.log_pow, Real.log_mul Z2.ne' hB.ne'] at l1
  push_cast at l1
  unfold defectAt
  rw [slab_self]
  linarith

/-- **The defect is attained**, for `h ≥ 3`. -/
theorem dominated_of_defectAt {β : ℝ} (hβ : 0 ≤ β) {h : ℕ+} (h3 : 3 ≤ (h : ℕ)) {B : ℝ} (hB : 0 < B)
    (def' : defectAt g haar β h ≤ Real.log B) : Dominated g haar β h B := by
  obtain ⟨n, hn⟩ : ∃ n, (h : ℕ) = n + 2 + 1 := ⟨h - 3, by omega⟩
  set ν := sHaarG (toUGroup g) (S := Sl (2 * h)) with hν
  set Zh := partitionFunction g haar β (slab h (2 * h)) with hZh
  set Z2 := Zl g (2 * h) haar β with hZ2
  have Zh0 : 0 < Zh := YangMills.partitionFunction_pos haar hβ _
  have Z20 : 0 < Z2 := YangMills.partitionFunction_pos haar hβ _
  have mk := measurable_kpow (G := toUGroup g) (S := Sl (2 * h)) β (n + 2)
  let f : SConfigG (toUGroup g) (Sl (2 * h)) → ℝ := fun x => kpowG (toUGroup g) β (n + 2) (x, x) / Zh
  have mf : Measurable f := (mk.comp (measurable_id.prodMk measurable_id)).div_const _
  have f0 : ∀ x, 0 ≤ f x := fun x => div_nonneg (kpow_nonneg hβ _ _) Zh0.le
  have i_f : Integrable f ν := (Integrable.of_bound (mk.comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable 1
    (Eventually.of_forall fun x => abs_kpow_le hβ _ _)).div_const _
  let p := ν.withDensity fun x => ENNReal.ofReal (f x)
  have ip : IsProbabilityMeasure p := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal i_f (Eventually.of_forall f0)]
    simp only [f]
    rw [integral_div, ← partition_eq_diagonal haar hβ hn, div_self Zh0.ne', ENNReal.ofReal_one]⟩
  refine ⟨p, p, ip, ip, ?_⟩
  have bound : Zh ^ 2 ≤ B * Z2 := by
    unfold defectAt at def'
    rw [slab_self] at def'
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_mul hB.ne' Z20.ne']
    push_cast; linarith
  have epp : p.prod p = (ν.prod ν).withDensity fun q => ENNReal.ofReal (f q.1) * ENNReal.ofReal (f q.2) :=
    prod_withDensity mf.ennreal_ofReal mf.ennreal_ofReal
  haveI := YangMills.Sanity.wilsonLaw_isProbability (g := g) (2 * h) β haar
  have ms : Measurable fun V : Configuration g (2 * h) => (slice 0 V, slice ((h : ℕ) : ZMod (2 * h : ℕ+).val) V) :=
    (measurable_slice _).prodMk (measurable_slice _)
  haveI : IsProbabilityMeasure (pairLaw g haar β h) := Measure.isProbabilityMeasure_map ms.aemeasurable
  refine Measure.le_iff.2 fun E mE => ?_
  have iff : Integrable (fun q : SConfigG (toUGroup g) (Sl (2 * h)) × SConfigG (toUGroup g) (Sl (2 * h)) => f q.1 * f q.2) (ν.prod ν) :=
    i_f.mul_prod i_f
  have e2 : (p.prod p) E = ENNReal.ofReal (∫ q in E, f q.1 * f q.2 ∂(ν.prod ν)) := by
    rw [epp, withDensity_apply _ mE, ofReal_integral_eq_lintegral_ofReal iff.integrableOn
      (Eventually.of_forall fun q => mul_nonneg (f0 _) (f0 _))]
    simp_rw [ENNReal.ofReal_mul (f0 _)]
  rw [Measure.smul_apply, smul_eq_mul, e2, ← ENNReal.ofReal_mul hB.le, ← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have r := pairLaw_real haar hβ hn mE
  have iK : Integrable (fun q => kpowG (toUGroup g) β (n + 2) q ^ 2) (ν.prod ν) :=
    Integrable.of_bound (mk.pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_kpow_le hβ _ q))
  have m1 : ∫ q in E, kpowG (toUGroup g) β (n + 2) q ^ 2 ∂(ν.prod ν) ≤ ∫ q in E, Zh ^ 2 * (f q.1 * f q.2) ∂(ν.prod ν) := by
    refine setIntegral_mono iK.integrableOn (iff.const_mul _).integrableOn fun q => ?_
    refine (kpow_sq_le_diagonal hβ n q.1 q.2).trans (le_of_eq ?_)
    simp only [f]; field_simp
  rw [integral_const_mul] at m1
  have I0 : 0 ≤ ∫ q in E, f q.1 * f q.2 ∂(ν.prod ν) := integral_nonneg fun q => mul_nonneg (f0 _) (f0 _)
  refine le_of_mul_le_mul_left ?_ Z20
  calc Z2 * (pairLaw g haar β h).real E ≤ Zh ^ 2 * ∫ q in E, f q.1 * f q.2 ∂(ν.prod ν) := r.le.trans m1
    _ ≤ B * Z2 * ∫ q in E, f q.1 * f q.2 ∂(ν.prod ν) := mul_le_mul_of_nonneg_right bound I0
    _ = _ := by ring

/-- **The least `log B` is the defect of the box test.** -/
theorem dominated_iff {β : ℝ} (hβ : 0 ≤ β) {h : ℕ+} (h3 : 3 ≤ (h : ℕ)) {B : ℝ} (hB : 0 < B) :
    Dominated g haar β h B ↔ defectAt g haar β h ≤ Real.log B :=
  ⟨defectAt_le_of_dominated haar hβ hB, dominated_of_defectAt haar hβ h3 hB⟩

end Torus

/-! ## One physical size -/

variable {g : GaugeGroup}

/-- **OPEN. Domination at one physical size.** `Q` is a fixed physical length. At every large period, for infinitely many spacings, at
the coupling of the family: on the hypercubic torus of physical side `2 Q`, the joint law of two slices at distance `Q` is at most `B`
times a product of two laws. With `log B = 0.058` it is **the box test itself**, `boxPasses_iff_dominatedAlong`. -/
def DominatedAlong (C : WilsonFamily g) (Q : ℕ+) (B : ℝ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, Dominated g C.haar (C.beta N p) (Q * C.denominator N) B

theorem boxPasses_iff_dominatedAlong {C : WilsonFamily g} (reg : WilsonRegularity C) :
    C.BoxPasses ↔ ∃ Q : ℕ+, DominatedAlong C Q (Real.exp 0.058) := by
  haveI := C.probability; haveI := C.invariantHaar
  have key : ∀ Q : ℕ+, ∀ᶠ N : ℕ in atTop, ∀ p, Dominated g C.haar (C.beta N p) (Q * C.denominator N) (Real.exp 0.058) ↔
      BoxTest g C.haar (C.beta N p) (Q * C.denominator N) := fun Q => by
    filter_upwards [reg.eventually_beta_pos, C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 3] with N hβ hd p
    have hd : 3 ≤ (C.denominator N : ℕ) := hd
    rw [dominated_iff C.haar (hβ p).le (by rw [PNat.mul_coe]; exact hd.trans (Nat.le_mul_of_pos_left _ Q.pos)) (Real.exp_pos _),
      Real.log_exp, boxTest_iff_defectAt]
  exact exists_congr fun Q => eventually_congr (Eventually.of_forall fun p =>
    ⟨fun h => (h.and_eventually (key Q)).mono fun N h => (h.2 p).2 h.1, fun h => (h.and_eventually (key Q)).mono fun N h => (h.2 p).1 h.1⟩)

/-- **Domination with `log B ≤ 0.058` gives the box test along the couplings.** -/
theorem seedAlongCouplings_of_dominated {C : WilsonFamily g} (reg : WilsonRegularity C) {Q : ℕ+} {B : ℝ} (hB : 0 < B)
    (hB' : Real.log B ≤ 0.058) (dom : DominatedAlong C Q B) : C.SeedAlongCouplings := by
  haveI := C.probability; haveI := C.invariantHaar
  refine seedAlongCouplings_of_boxPasses ⟨Q, dom.mono fun p hp => (hp.and_eventually reg.eventually_beta_pos).mono ?_⟩
  rintro N ⟨h, hβ⟩
  exact (boxTest_iff_defectAt _ _ _ _).2 ((defectAt_le_of_dominated C.haar (hβ p).le hB h).trans hB')

/-- A seed at sides of bounded physical size gives the box test at one physical size. -/
theorem boxPasses_of_seedAlongCouplings {C : WilsonFamily g} (reg : WilsonRegularity C) (seed : C.SeedAlongCouplings) : C.BoxPasses := by
  haveI := C.probability; haveI := C.invariantHaar
  obtain ⟨K₀, seed⟩ := seed
  set K := max K₀ 1 with hK
  have K0 : 0 < K := one_pos.trans_le (le_max_right _ _)
  have lim : Tendsto (fun Q : ℕ => 30 * Real.exp (-((Q : ℝ) / (100 * K)))) atTop (nhds 0) := by
    have h1 : Tendsto (fun Q : ℕ => (Q : ℝ) / (100 * K)) atTop atTop := tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 30
    rwa [mul_zero] at h2
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := ((lim.eventually_le_const (show (0 : ℝ) < 0.058 by norm_num)).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * K)).and (eventually_gt_atTop 0))).exists
  refine ⟨⟨Q, hQ3⟩, seed.mono fun p hp => (hp.and_eventually reg.eventually_beta_pos).mono ?_⟩
  rintro N ⟨⟨L, h256, pass, hLK⟩, hβ⟩
  have d0 : (0 : ℝ) < (C.denominator N : ℕ) := by exact_mod_cast (C.denominator N).pos
  have L0 : (0 : ℝ) < (L : ℕ) := by exact_mod_cast L.pos
  have hLd : ((L : ℕ) : ℝ) ≤ K * (C.denominator N : ℕ) := hLK.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) d0.le)
  have en : ((⟨Q, hQ3⟩ * C.denominator N : ℕ+) : ℕ) = Q * C.denominator N := PNat.mul_coe _ _
  have hLq : 2 * (L : ℕ) ≤ (⟨Q, hQ3⟩ * C.denominator N : ℕ+) := by
    have : 2 * ((L : ℕ) : ℝ) ≤ (Q : ℝ) * (C.denominator N : ℕ) := by
      have := mul_le_mul_of_nonneg_right hQ2 d0.le
      linarith
    rw [en]; exact_mod_cast this
  rw [boxTest_iff_defectAt]
  refine (defectAt_le_cubeDefect g C.haar (hβ p).le (by omega)).trans
    ((cubeDefect_decay g C.haar (hβ p).le h256 pass hLq).trans (le_trans ?_ hQ1))
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by norm_num)
  rw [en, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have := mul_le_mul_of_nonneg_left hLd (show (0 : ℝ) ≤ 100 * Q by positivity)
  linarith

/-- **Domination at one physical size restates the box test along the couplings.** -/
theorem seedAlongCouplings_iff_dominated {C : WilsonFamily g} (reg : WilsonRegularity C) :
    C.SeedAlongCouplings ↔ ∃ Q : ℕ+, DominatedAlong C Q (Real.exp 0.058) :=
  ⟨fun h => (boxPasses_iff_dominatedAlong reg).1 (boxPasses_of_seedAlongCouplings reg h),
    fun h => seedAlongCouplings_of_boxPasses ((boxPasses_iff_dominatedAlong reg).2 h)⟩

/-! ## The strong goal -/

/-- **SU(2)** from the published theorem (not verified here) and domination at one physical size (**open**). -/
theorem su2_massGapStrong_of_dominated (published : UpstreamFullExistence)
    (openDom : ∀ (B : Strong.Maxwell.Reference Sanity.SU2) (C : WilsonFamily Sanity.SU2), Strong.Realizes B C →
      ∃ Q : ℕ+, DominatedAlong C Q (Real.exp 0.058)) : YangMillsMassGapStrongFor Sanity.SU2 :=
  su2_massGapStrong published fun B C hC => (seedAlongCouplings_iff_dominated hC.upstream.construction.1).2 (openDom B C hC)

/-- **All connected simple groups**: domination for the simply connected ones, local decay for the others. Both are **open**. -/
theorem yangMillsMassGapStrong_of_dominated_or_localDecay (published : UpstreamFullExistence)
    (openDom : ∀ g : GaugeGroup, g.IsSimple → SimplyConnectedSpace g.image →
      ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C → ∃ Q : ℕ+, DominatedAlong C Q (Real.exp 0.058))
    (openDecay : ∀ g : GaugeGroup, g.IsSimple → g.IsConnected → ¬ SimplyConnectedSpace g.image →
      ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
        ∃ m : ℝ, 0 < m ∧ C.LocalDecay m) : YangMillsMassGapStrong :=
  yangMillsMassGapStrong_of_seed_or_localDecay published (fun g hg hs B C hC =>
    (seedAlongCouplings_iff_dominated hC.upstream.construction.1).2 (openDom g hg hs B C hC)) openDecay

/-- **Any simple group** from the published theorem and the graded criterion for the whole torus (**open**). The proof does not use
that the group is simply connected, but for other groups the criterion is expected to fail, because of flux sectors. -/
theorem massGapStrongFor_of_graded_only (published : UpstreamFullExistence) {g : GaugeGroup} (hg : g.IsSimple)
    (openBox : ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
      LocalBox.GradedCondition C (LocalBox.whole C)) : YangMillsMassGapStrongFor g := by
  obtain ⟨B, C, hC⟩ := published g hg
  exact ⟨B, C, hC.withMassGap (localDecay_of_graded_only hC.upstream (openBox B C hC))⟩

end YangMills.UltraSlab

#print axioms YangMills.UltraSlab.dominated_iff
#print axioms YangMills.UltraSlab.seedAlongCouplings_iff_dominated
#print axioms YangMills.UltraSlab.su2_massGapStrong_of_dominated
#print axioms YangMills.UltraSlab.yangMillsMassGapStrong_of_dominated_or_localDecay
#print axioms YangMills.UltraSlab.massGapStrongFor_of_graded_only
