import MassGap.TransferSlabMoment
import MassGap.TransferSlabReflect
import YangMillsMassGap.G5C2_EigenTrace

/-! # Traces with an observable on every step

`f` is a bounded measurable function of one time step: two slices and the links between them. It is unchanged under reflection. The kernel `stepK β f` is the
transfer kernel with the weight `f`. Its operator is self-adjoint and Hilbert-Schmidt, hence compact.

* `hasSum_ring`: the powers of the eigenvalues sum up to the integral over the torus with the product of `f` over all steps;
* `exists_ring_family`: the square of the operator is positive. So for even time extent the integral is a sum of powers of numbers that are not negative.

No other property of `f` is used. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxBridge
open MeasureTheory Finset YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 YangMills.Transfer.Slab
open scoped InnerProductSpace

/-! ## Hilbert-Schmidt operators are compact -/

theorem compact_of_summable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ι : Type*} (b : HilbertBasis ι ℂ E)
    (T : E →L[ℂ] E) (hs : Summable fun i => ‖T (b i)‖ ^ 2) : IsCompactOperator T := by
  classical
  let A : Finset ι → E →L[ℂ] E := fun F => ∑ i ∈ F, (innerSL ℂ (b i)).smulRight (T (b i))
  have hA : ∀ F, IsCompactOperator (A F) := fun F => by
    refine Finset.sum_induction _ (fun B : E →L[ℂ] E => IsCompactOperator B) (fun B C hB hC => hB.add hC) isCompactOperator_zero fun i _ => ?_
    have h : IsCompactOperator (innerSL ℂ (b i) : E →L[ℂ] ℂ) := isCompactOperator_of_locallyCompactSpace_dom _
    exact h.clm_comp (ContinuousLinearMap.toSpanSingleton ℂ (T (b i)))
  have key : ∀ ε : ℝ, 0 < ε → ∃ F, ∀ F', F ⊆ F' → ‖A F' - T‖ ≤ ε := fun ε hε => by
    obtain ⟨F, hF⟩ := summable_iff_vanishing_norm.1 hs (ε ^ 2) (by positivity)
    refine ⟨F, fun F' hF' => ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun x => ?_
    have h1 : HasSum (fun i => ⟪b i, x⟫_ℂ • T (b i)) (T x) := by
      have := T.hasSum (b.hasSum_repr x)
      simpa only [map_smul, b.repr_apply_apply] using this
    have h2 : Filter.Tendsto (fun H : Finset ι => ‖∑ i ∈ F', ⟪b i, x⟫_ℂ • T (b i) - ∑ i ∈ H, ⟪b i, x⟫_ℂ • T (b i)‖) Filter.atTop
        (nhds ‖∑ i ∈ F', ⟪b i, x⟫_ℂ • T (b i) - T x‖) := (tendsto_const_nhds.sub h1).norm
    have e : (A F' - T) x = ∑ i ∈ F', ⟪b i, x⟫_ℂ • T (b i) - T x := by
      simp [A]
    rw [e]
    refine le_of_tendsto h2 (Filter.eventually_atTop.2 ⟨F', fun H hH => ?_⟩)
    rw [norm_sub_rev, ← sum_sdiff hH, add_sub_cancel_right]
    calc _ ≤ ∑ i ∈ H \ F', ‖⟪b i, x⟫_ℂ‖ * ‖T (b i)‖ := (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_smul _ _).le)
      _ ≤ √(∑ i ∈ H \ F', ‖⟪b i, x⟫_ℂ‖ ^ 2) * √(∑ i ∈ H \ F', ‖T (b i)‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ ‖x‖ * ε := by
        refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (norm_nonneg _)
        · exact Real.sqrt_le_iff.2 ⟨norm_nonneg _, b.orthonormal.sum_inner_products_le x⟩
        · refine Real.sqrt_le_iff.2 ⟨hε.le, ?_⟩
          have := hF (H \ F') (disjoint_sdiff_self_left.mono_right hF')
          rw [Real.norm_of_nonneg (sum_nonneg fun _ _ => by positivity)] at this
          exact this.le
      _ = ε * ‖x‖ := mul_comm _ _
  refine isCompactOperator_of_tendsto (F := A) (l := Filter.atTop) ?_ (Filter.Eventually.of_forall hA)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := key (ε / 2) (by positivity)
  exact ⟨F, fun F' h => by rw [dist_eq_norm]; exact (hF F' h).trans_lt (by linarith)⟩

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

local notation "SC" => YangMillsMassGap.R5.SConfigG G S
local notation "TC" => YangMillsMassGap.R5.TConfigG G S
local notation "sH" => YangMillsMassGap.R5.sHaarG G (S := S)
local notation "tH" => YangMillsMassGap.R5.tHaarG G (S := S)

/-! ## Powers of a bounded symmetric kernel -/

/-- The kernel of the power `n + 1`. -/
def kp (K : SC × SC → ℝ) : ℕ → SC × SC → ℝ
  | 0 => K
  | n + 1 => kcomp K (kp K n)

theorem measurable_kp {K : SC × SC → ℝ} (hK : Measurable K) : ∀ n, Measurable (kp K n)
  | 0 => hK
  | n + 1 => measurable_kcomp hK (measurable_kp hK n)

theorem abs_kp {K : SC × SC → ℝ} (h1 : ∀ p, |K p| ≤ 1) : ∀ n p, |kp K n p| ≤ 1
  | 0, p => h1 p
  | n + 1, p => (abs_kcomp_le h1 (abs_kp h1 n) p).trans (mul_one 1).le

theorem kOp_pow {K : SC × SC → ℝ} (hK : Measurable K) (h1 : ∀ p, |K p| ≤ 1) : ∀ n, kOp hK h1 ^ (n + 1) = kOp (measurable_kp hK n) (abs_kp h1 n)
  | 0 => pow_one _
  | n + 1 => by
    rw [pow_succ', kOp_pow hK h1 n]
    exact (kOp_comp hK (measurable_kp hK n) h1 (abs_kp h1 n)).trans (kOp_congr rfl _ _ _ _)

theorem path_cons {n : ℕ} (a c b : SC) (z : Fin n → SC) (t : Fin (n + 2)) : path a (Fin.cons c z) b t.succ = path c z b t := by
  show (Fin.snoc (Fin.cons c z : Fin (n + 1) → SC) b : Fin (n + 2) → SC) t = (Fin.cons c (Fin.snoc z b : Fin (n + 1) → SC) : Fin (n + 2) → SC) t
  rw [Fin.cons_snoc_eq_snoc_cons]

/-- The product of the kernel along a path. -/
def pp (K : SC × SC → ℝ) {n : ℕ} (a : SC) (z : Fin n → SC) (b : SC) : ℝ := ∏ t : Fin (n + 1), K (path a z b t.castSucc, path a z b t.succ)

theorem measurable_pp {K : SC × SC → ℝ} (hK : Measurable K) (n : ℕ) : Measurable fun q : SC × (Fin n → SC) × SC => pp K q.1 q.2.1 q.2.2 := by
  refine Finset.measurable_prod _ fun t _ => hK.comp ?_
  exact ((measurable_pi_apply _).comp (measurable_path n)).prodMk ((measurable_pi_apply _).comp (measurable_path n))

theorem abs_pp {K : SC × SC → ℝ} (h1 : ∀ p, |K p| ≤ 1) {n : ℕ} (a : SC) (z : Fin n → SC) (b : SC) : |pp K a z b| ≤ 1 := by
  unfold pp; rw [abs_prod]; exact prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => h1 _

theorem pp_cons (K : SC × SC → ℝ) {n : ℕ} (a c b : SC) (z : Fin n → SC) : pp K a (Fin.cons c z) b = K (a, c) * pp K c z b := by
  unfold pp
  rw [Fin.prod_univ_succ]
  congr 1
  exact prod_congr rfl fun t _ => by rw [path_cons, ← Fin.succ_castSucc, path_cons]

theorem integral_pp {K : SC × SC → ℝ} (hK : Measurable K) (h1 : ∀ p, |K p| ≤ 1) : ∀ (n : ℕ) (a b : SC),
    ∫ z, pp K a z b ∂(Measure.pi fun _ : Fin n => sH) = kp K n (a, b)
  | 0, a, b => by
    have : ∀ z : Fin 0 → SC, pp K a z b = K (a, b) := fun z => by
      unfold pp; rw [Fin.prod_univ_one]
      have e1 : path a z b (0 : Fin 1).succ = b := path_last a z b
      rw [e1]; rfl
    simp_rw [this]; simp [kp]
  | n + 1, a, b => by
    rw [integral_cons_split]
    simp_rw [pp_cons]
    have hm : Measurable fun p : SC × (Fin n → SC) => K (a, p.1) * pp K p.1 p.2 b :=
      (hK.comp (measurable_const.prodMk measurable_fst)).mul ((measurable_pp hK n).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
    rw [integral_prod _ (Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_one₀ (h1 _) (abs_nonneg _) (abs_pp h1 _ _ _)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    show ∫ z, K (a, c) * pp K c z b ∂_ = K (a, c) * kp K n (c, b)
    rw [integral_const_mul, integral_pp hK h1 n c b]

/-- The integral over a closed chain. -/
theorem integral_cycle {K : SC × SC → ℝ} (hK : Measurable K) (h1 : ∀ p, |K p| ≤ 1) (n : ℕ) :
    ∫ V, ∏ t : Fin (n + 2), K (V t, V (t + 1)) ∂(Measure.pi fun _ : Fin (n + 2) => sH) = ∫ a, ∫ c, K (a, c) * kp K n (c, a) ∂sH ∂sH := by
  rw [integral_cons_split]
  have e : ∀ p : SC × (Fin (n + 1) → SC), ∏ t : Fin (n + 2), K ((Fin.cons p.1 p.2 : Fin (n + 2) → SC) t, (Fin.cons p.1 p.2 : Fin (n + 2) → SC) (t + 1)) =
      pp K p.1 p.2 p.1 := fun p => by
    refine prod_congr rfl fun t _ => ?_
    have h1 : path p.1 p.2 p.1 t.castSucc = (Fin.cons p.1 p.2 : Fin (n + 2) → SC) t := by
      show (Fin.cons p.1 (Fin.snoc p.2 p.1 : Fin (n + 2) → SC) : Fin (n + 3) → SC) t.castSucc = _
      rw [Fin.cons_snoc_eq_snoc_cons, Fin.snoc_castSucc]
    have h2 : path p.1 p.2 p.1 t.succ = (Fin.cons p.1 p.2 : Fin (n + 2) → SC) (t + 1) := by
      show (Fin.snoc p.2 p.1 : Fin (n + 2) → SC) t = _
      induction t using Fin.lastCases with
      | last => rw [Fin.snoc_last, Fin.last_add_one]; rfl
      | cast j => rw [Fin.snoc_castSucc, Fin.coeSucc_eq_succ]; rfl
    rw [h1, h2]
  simp_rw [e]
  have hm : Measurable fun p : SC × (Fin (n + 1) → SC) => pp K p.1 p.2 p.1 :=
    (measurable_pp hK (n + 1)).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_fst))
  rw [integral_prod _ (Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => abs_pp h1 _ _ _))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun a => integral_pp hK h1 (n + 1) a a)

theorem kOp_adjoint {K : SC × SC → ℝ} (hK : Measurable K) (h1 : ∀ p, |K p| ≤ 1) (hs : ∀ a b, K (a, b) = K (b, a)) :
    ContinuousLinearMap.adjoint (kOp hK h1) = kOp hK h1 := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f h
  rw [inner_kOp_swap]
  exact congrArg (inner ℂ f) (congrArg (fun A => A h) (kOp_congr (funext fun p => hs p.2 p.1) _ _ _ _))

/-- **The trace of a power.** `b` is an eigenbasis of the power `m` of the operator. -/
theorem hasSum_cycle {K : SC × SC → ℝ} (hK : Measurable K) (h1 : ∀ p, |K p| ≤ 1) (hs : ∀ a b, K (a, b) = K (b, a)) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbertG G S)) {μ : ι → ℝ} {m : ℕ} (hb : ∀ i, (kOp hK h1 ^ m) (b i) = (μ i : ℂ) • b i) {j n : ℕ} (hj : m * j = n + 2) :
    HasSum (fun i => μ i ^ j) (∫ V, ∏ t : Fin (n + 2), K (V t, V (t + 1)) ∂(Measure.pi fun _ : Fin (n + 2) => sH)) := by
  have h := hasSum_inner_kOp b hK (measurable_kp hK n) h1 (abs_kp h1 n)
  refine Complex.hasSum_ofReal.1 ?_
  have e2 : (fun i => inner ℂ (kOp hK h1 (b i)) (kOp (measurable_kp hK n) (abs_kp h1 n) (b i))) = fun i => ((μ i ^ j : ℝ) : ℂ) := funext fun i => by
    rw [← kOp_pow hK h1 n]
    have e1 : inner ℂ (kOp hK h1 (b i)) ((kOp hK h1 ^ (n + 1)) (b i)) = inner ℂ (b i) (((kOp hK h1 ^ m) ^ j) (b i)) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, kOp_adjoint hK h1 hs, ← pow_mul, hj, pow_succ' _ (n + 1)]; rfl
    rw [e1, YangMillsMassGap.EigenBasis.pow_apply_eigen _ (hb i), inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  rw [e2] at h
  have e3 : ∫ x, ∫ y, K (x, y) * kp K n (x, y) ∂sH ∂sH = ∫ V, ∏ t : Fin (n + 2), K (V t, V (t + 1)) ∂(Measure.pi fun _ : Fin (n + 2) => sH) := by
    rw [integral_cycle hK h1 n]
    have hi : Integrable (Function.uncurry fun a c => K (a, c) * kp K n (c, a)) ((YangMillsMassGap.R5.sHaarG G (S := S)).prod (YangMillsMassGap.R5.sHaarG G (S := S))) :=
      Integrable.of_bound (hK.mul ((measurable_kp hK n).comp measurable_swap)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => by
        show ‖K (p.1, p.2) * kp K n (p.2, p.1)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_one₀ (h1 _) (abs_nonneg _) (abs_kp h1 _ _))
    rw [integral_integral_swap hi]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp only; rw [hs x y]))
  rw [e3] at h; exact h

theorem kOp_compact {K : SC × SC → ℝ} (hK : Measurable K) (h1 : ∀ p, |K p| ≤ 1) : IsCompactOperator (kOp hK h1) := by
  refine compact_of_summable (sliceBasis S) _ ?_
  have h := (Complex.hasSum_re (hasSum_inner_kOp (sliceBasis S) hK hK h1 h1)).summable
  refine h.congr fun i => ?_
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

/-! ## One step with an observable -/

/-- The kernel of one step with the weight `f`. -/
def stepK (β : ℝ) (f : SC × TC × SC → ℝ) (p : SC × SC) : ℝ := ∫ W, f (p.1, W, p.2) * rho β p.1 W p.2 ∂tH

theorem measurable_step {β : ℝ} {f : SC × TC × SC → ℝ} (hf : Measurable f) : Measurable fun q : (SC × SC) × TC => f (q.1.1, q.2, q.1.2) * rho β q.1.1 q.2 q.1.2 := by
  have h1 : Measurable fun q : (SC × SC) × TC => q.1.1 := measurable_fst.comp measurable_fst
  have h2 : Measurable fun q : (SC × SC) × TC => q.1.2 := measurable_snd.comp measurable_fst
  exact (hf.comp (h1.prodMk (measurable_snd.prodMk h2))).mul (measurable_rho_comp β h1 measurable_snd h2)

theorem measurable_stepK {β : ℝ} {f : SC × TC × SC → ℝ} (hf : Measurable f) : Measurable (stepK β f) :=
  ((measurable_step hf).stronglyMeasurable.integral_prod_right' (ν := tH)).measurable

theorem abs_step {β : ℝ} {f : SC × TC × SC → ℝ} (hβ : 0 ≤ β) (f1 : ∀ x, |f x| ≤ 1) (a : SC) (W : TC) (b : SC) : |f (a, W, b) * rho β a W b| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one₀ (f1 _) (abs_nonneg _) (abs_rho_le hβ _ _ _)

theorem abs_stepK {β : ℝ} {f : SC × TC × SC → ℝ} (hβ : 0 ≤ β) (f1 : ∀ x, |f x| ≤ 1) (p : SC × SC) : |stepK β f p| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := tH) (Filter.Eventually.of_forall fun W => (Real.norm_eq_abs _).le.trans (abs_step hβ f1 p.1 W p.2))
  rw [probReal_univ, mul_one] at h
  rw [← Real.norm_eq_abs]; exact h

theorem stepK_symm {β : ℝ} {f : SC × TC × SC → ℝ} (hf : Measurable f) (fs : ∀ a W b, f (b, fun y => (W y)⁻¹, a) = f (a, W, b)) (a b : SC) : stepK β f (a, b) = stepK β f (b, a) := by
  have hp : MeasurePreserving (fun W : TC => fun y => (W y)⁻¹) tH tH := ⟨measurable_pi_lambda _ fun y => (measurable_pi_apply y).inv, tHaar_map_inv⟩
  have hm : Measurable fun W : TC => f (b, W, a) * rho β b W a := (measurable_step hf).comp (measurable_const.prodMk measurable_id : Measurable fun W : TC => ((b, a), W))
  have h := integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hm.aestronglyMeasurable)
  rw [hp.map_eq] at h
  unfold stepK
  rw [h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun W => by dsimp only; rw [fs, rho_inv])

/-- **The torus as a closed chain.** -/
theorem integral_ring {β : ℝ} {f : SC × TC × SC → ℝ} (hβ : 0 ≤ β) (hf : Measurable f) (f1 : ∀ x, |f x| ≤ 1) (n : ℕ) [NeZero n] :
    ∫ U, (∏ t : ZMod n, f (sliceV U t, sliceW U t, sliceV U (t + 1))) * boltz β U ∂(haarConfigG G (Site := RTorus n S)) =
      ∫ V, ∏ t : ZMod n, stepK β f (V t, V (t + 1)) ∂(Measure.pi fun _ : ZMod n => sH) := by
  let g : (ZMod n → SC) × (ZMod n → TC) → ℝ := fun z => ∏ t, (f (z.1 t, z.2 t, z.1 (t + 1)) * rho β (z.1 t) (z.2 t) (z.1 (t + 1)))
  have hg : Measurable g := by
    refine Finset.measurable_prod _ fun t _ => ?_
    have a1 : Measurable fun z : (ZMod n → SC) × (ZMod n → TC) => z.1 t := (measurable_pi_apply t).comp measurable_fst
    have a2 : Measurable fun z : (ZMod n → SC) × (ZMod n → TC) => z.1 (t + 1) := (measurable_pi_apply (t + 1)).comp measurable_fst
    have a3 : Measurable fun z : (ZMod n → SC) × (ZMod n → TC) => z.2 t := (measurable_pi_apply t).comp measurable_snd
    exact (hf.comp (a1.prodMk (a3.prodMk a2))).mul (measurable_rho_comp β a1 a3 a2)
  have g1 : ∀ z, |g z| ≤ 1 := fun z => by
    show |∏ _, _| ≤ 1
    rw [abs_prod]; exact prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => abs_step hβ f1 _ _ _
  have h := integral_map (μ := haarConfigG G (Site := RTorus n S)) measurable_slices.aemeasurable hg.aestronglyMeasurable
  rw [haarConfig_map_slices] at h
  have e : ∀ U : GaugeConfig G (RTorus n S), (∏ t : ZMod n, f (sliceV U t, sliceW U t, sliceV U (t + 1))) * boltz β U = g (slicesG G U) := fun U => by
    rw [boltz_eq_sliceWeight]
    show _ * sliceWeightG G β (sliceV U, sliceW U) = _
    rw [sliceWeight_eq_prod, ← prod_mul_distrib]; rfl
  simp_rw [e]
  rw [← h, integral_prod _ (Integrable.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall g1))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  exact integral_fintype_prod_eq_prod (fun t W => f (V t, W, V (t + 1)) * rho β (V t) W (V (t + 1)))

/-- **The trace formula.** -/
theorem hasSum_ring {β : ℝ} {f : SC × TC × SC → ℝ} (hβ : 0 ≤ β) (hf : Measurable f) (f1 : ∀ x, |f x| ≤ 1) (fs : ∀ a W b, f (b, fun y => (W y)⁻¹, a) = f (a, W, b)) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbertG G S)) {μ : ι → ℝ} {m : ℕ} (hb : ∀ i, (kOp (measurable_stepK (β := β) hf) (abs_stepK hβ f1) ^ m) (b i) = (μ i : ℂ) • b i)
    {j n : ℕ} [NeZero n] (n2 : 2 ≤ n) (hj : m * j = n) :
    HasSum (fun i => μ i ^ j)
      (∫ U, (∏ t : ZMod n, f (sliceV U t, sliceW U t, sliceV U (t + 1))) * boltz β U ∂(haarConfigG G (Site := RTorus n S))) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [integral_ring hβ hf f1]
  exact hasSum_cycle (measurable_stepK hf) (abs_stepK hβ f1) (stepK_symm hf fs) b hb hj

/-- **Positivity for an even number of steps.** -/
theorem exists_ring_family {β : ℝ} {f : SC × TC × SC → ℝ} (hβ : 0 ≤ β) (hf : Measurable f) (f1 : ∀ x, |f x| ≤ 1) (fs : ∀ a W b, f (b, fun y => (W y)⁻¹, a) = f (a, W, b)) :
    ∃ (ι : Type) (μ : ι → ℝ), (∀ i, 0 ≤ μ i) ∧ ∀ (j n : ℕ) [NeZero n], 1 ≤ j → 2 * j = n → HasSum (fun i => μ i ^ j)
      (∫ U, (∏ t : ZMod n, f (sliceV U t, sliceW U t, sliceV U (t + 1))) * boltz β U ∂(haarConfigG G (Site := RTorus n S))) := by
  let T := kOp (measurable_stepK (β := β) hf) (abs_stepK hβ f1)
  have hT : ContinuousLinearMap.adjoint T = T := kOp_adjoint _ _ (stepK_symm hf fs)
  have e : T ^ 2 = ContinuousLinearMap.adjoint T ∘L T := by rw [hT, pow_two]; rfl
  have pos : (T ^ 2).IsPositive := by rw [e]; exact ContinuousLinearMap.isPositive_adjoint_comp_self T
  have cpt : IsCompactOperator (T ^ 2 : SliceHilbertG G S →L[ℂ] SliceHilbertG G S) := by
    have h : IsCompactOperator T := kOp_compact _ _
    have h2 := h.comp_clm T
    rw [pow_two]; exact h2
  obtain ⟨ι, b, μ, h0, -, hb⟩ := YangMillsMassGap.EigenBasis.exists_pos_eigen_hilbertBasis (T ^ 2) cpt pos
  exact ⟨ι, μ, h0, fun j n _ hj hn => hasSum_ring hβ hf f1 fs b hb (by omega) hn⟩

end YangMills.FluxBridge

#print axioms YangMills.FluxBridge.hasSum_ring
#print axioms YangMills.FluxBridge.exists_ring_family
