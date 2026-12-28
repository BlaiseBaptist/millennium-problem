import MassGap.FluxBridgeTrace
import MassGap.GradedDefectThermal
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # The step operator with shifts

**The mass gap is not proved.** `B` is a finite abelian group, for example `A³`. A strip rule is a measurable function `c` of one time step (two slices and the links between them) with values in `B`. It is
**odd**: reflection sends `c` to `-c`.

The step operator on `L²(slices × B)` with the kernel `K(x, y; β - α)` commutes with the shifts of `B`. Its part on the character `χ` is the operator on `L²(slices)` with the kernel `∑ c, χ c K(x, y; c)`, that
is, the transfer kernel with the weight `χ (c x W y)`. This file works with these parts. They are Hermitian because `c` is odd.

* `cOp`: operators with a bounded complex kernel; composition, adjoint, traces;
* `exists_cring_family`: for a Hermitian weight and an even number of steps, the torus integral is a sum of powers of nonnegative numbers;
* `exists_twist_family`: **the trace formula, exact**. `|B|` times the weight of `∑ c = k` is `∑ i, χᵢ k μᵢ ^ j`, with `μᵢ ≥ 0` and a character `χᵢ` for each state;
* `hasSum_block_ring`: the trace of any power of `block`, on a torus whose time side is not the side of the slice. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.BridgeOp
open MeasureTheory Finset YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 YangMills.Transfer.Slab
open YangMills.FluxBridge (kOp_compact path_cons)
open scoped InnerProductSpace ComplexConjugate

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

local notation "SC" => YangMillsMassGap.R5.SConfigG G S
local notation "TC" => YangMillsMassGap.R5.TConfigG G S
local notation "sH" => YangMillsMassGap.R5.sHaarG G (S := S)
local notation "tH" => YangMillsMassGap.R5.tHaarG G (S := S)

/-! ## Operators with a complex kernel -/

theorem re_le {X : Type*} {K : X → ℂ} (h1 : ∀ p, ‖K p‖ ≤ 1) (p : X) : |(Complex.re ∘ K) p| ≤ 1 := (Complex.abs_re_le_norm _).trans (h1 p)
theorem im_le {X : Type*} {K : X → ℂ} (h1 : ∀ p, ‖K p‖ ≤ 1) (p : X) : |(Complex.im ∘ K) p| ≤ 1 := (Complex.abs_im_le_norm _).trans (h1 p)

/-- The operator with the kernel `K`. -/
def cOp {K : SC × SC → ℂ} (hK : Measurable K) (h1 : ∀ p, ‖K p‖ ≤ 1) : SliceHilbertG G S →L[ℂ] SliceHilbertG G S :=
  kOp (Complex.measurable_re.comp hK) (re_le h1) + Complex.I • kOp (Complex.measurable_im.comp hK) (im_le h1)

theorem coeFn_cOp {K : SC × SC → ℂ} (hK : Measurable K) (h1 : ∀ p, ‖K p‖ ≤ 1) (f : SliceHilbertG G S) :
    ⇑(cOp hK h1 f) =ᵐ[sH] fun x => ∫ y, K (x, y) * f y ∂sH := by
  have a := Lp.coeFn_add (kOp (Complex.measurable_re.comp hK) (re_le h1) f) (Complex.I • kOp (Complex.measurable_im.comp hK) (im_le h1) f)
  have b := Lp.coeFn_smul Complex.I (kOp (Complex.measurable_im.comp hK) (im_le h1) f)
  filter_upwards [a, b, coeFn_kOp (Complex.measurable_re.comp hK) (re_le h1) f, coeFn_kOp (Complex.measurable_im.comp hK) (im_le h1) f] with x a b c e
  refine a.trans ?_
  rw [Pi.add_apply, b, Pi.smul_apply, c, e, smul_eq_mul]
  unfold applyK
  rw [← integral_const_mul, ← integral_add (integrable_applyK (Complex.measurable_re.comp hK) (re_le h1) x f)
    ((integrable_applyK (Complex.measurable_im.comp hK) (im_le h1) x f).const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show ((K (x, y)).re : ℂ) * f y + Complex.I * (((K (x, y)).im : ℂ) * f y) = K (x, y) * f y
  conv_rhs => rw [← Complex.re_add_im (K (x, y))]
  ring

theorem cOp_congr {K K' : SC × SC → ℂ} (h : K = K') (hK : Measurable K) (h1 : ∀ p, ‖K p‖ ≤ 1) (hK' : Measurable K') (h1' : ∀ p, ‖K' p‖ ≤ 1) :
    cOp hK h1 = cOp hK' h1' := by subst h; rfl

/-- The composition of two kernels. -/
def ccomp (K K' : SC × SC → ℂ) (p : SC × SC) : ℂ := ∫ c, K (p.1, c) * K' (c, p.2) ∂sH

theorem measurable_ccomp {K K' : SC × SC → ℂ} (hK : Measurable K) (hK' : Measurable K') : Measurable (ccomp K K') := by
  have hF : Measurable fun q : (SC × SC) × SC => K (q.1.1, q.2) * K' (q.2, q.1.2) :=
    (hK.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul (hK'.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := sH)).measurable

theorem norm_int_le {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {f : X → ℂ} (h : ∀ x, ‖f x‖ ≤ 1) : ‖∫ x, f x ∂ν‖ ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := ν) (Filter.Eventually.of_forall h)
  rwa [probReal_univ, mul_one] at this

theorem norm_mul_le_one' {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb

theorem norm_ccomp {K K' : SC × SC → ℂ} (h1 : ∀ p, ‖K p‖ ≤ 1) (h1' : ∀ p, ‖K' p‖ ≤ 1) (p : SC × SC) : ‖ccomp K K' p‖ ≤ 1 :=
  norm_int_le fun _ => norm_mul_le_one' (h1 _) (h1' _)

theorem cOp_comp {K K' : SC × SC → ℂ} (hK : Measurable K) (hK' : Measurable K') (h1 : ∀ p, ‖K p‖ ≤ 1) (h1' : ∀ p, ‖K' p‖ ≤ 1) :
    cOp hK h1 ∘L cOp hK' h1' = cOp (measurable_ccomp hK hK') (norm_ccomp h1 h1') := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [coeFn_cOp hK h1 (cOp hK' h1' f), coeFn_cOp (measurable_ccomp hK hK') (norm_ccomp h1 h1') f] with x a b
  refine a.trans (Eq.trans ?_ b.symm)
  have fi := integrable_slice (G := G) (S := S) f
  have e1 : ∫ y, K (x, y) * (cOp hK' h1' f) y ∂sH = ∫ y, ∫ z, K (x, y) * (K' (y, z) * f z) ∂sH ∂sH := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_cOp hK' h1' f] with y hy
    rw [hy, integral_const_mul]
  rw [e1, integral_integral_swap]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    show ∫ y, K (x, y) * (K' (y, z) * f z) ∂sH = ccomp K K' (x, z) * f z
    unfold ccomp
    rw [← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => (mul_assoc _ _ _).symm)
  · have hm : AEStronglyMeasurable (fun q : SC × SC => K (x, q.1) * (K' (q.1, q.2) * f q.2)) ((sH).prod (sH)) :=
      (hK.comp (measurable_const.prodMk measurable_fst)).aestronglyMeasurable.mul (hK'.aestronglyMeasurable.mul (fi.comp_snd sH).aestronglyMeasurable)
    refine Integrable.mono' (fi.comp_snd sH).norm hm (Filter.Eventually.of_forall fun q => ?_)
    show ‖K (x, q.1) * (K' (q.1, q.2) * f q.2)‖ ≤ ‖f q.2‖
    rw [norm_mul, norm_mul]
    exact (mul_le_of_le_one_left (by positivity) (h1 _)).trans (mul_le_of_le_one_left (norm_nonneg _) (h1' _))

theorem kOp_adj {k : SC × SC → ℝ} (hk : Measurable k) (h1 : ∀ p, |k p| ≤ 1) :
    ContinuousLinearMap.adjoint (kOp hk h1) = kOp (hk.comp measurable_swap) (fun p => h1 p.swap) := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f h
  rw [inner_kOp_swap]
  exact congrArg (inner ℂ f) (congrArg (fun A => A h) (kOp_congr (funext fun p => by simp) _ _ _ _))

/-- A Hermitian kernel gives a self-adjoint operator. -/
theorem cOp_adjoint {K : SC × SC → ℂ} (hK : Measurable K) (h1 : ∀ p, ‖K p‖ ≤ 1) (hs : ∀ a b, K (b, a) = conj (K (a, b))) :
    ContinuousLinearMap.adjoint (cOp hK h1) = cOp hK h1 := by
  unfold cOp
  rw [map_add, map_smulₛₗ, kOp_adj, kOp_adj]
  have e1 : kOp ((Complex.measurable_re.comp hK).comp measurable_swap) (fun p => re_le h1 p.swap) = kOp (Complex.measurable_re.comp hK) (re_le h1) :=
    kOp_congr (funext fun p => by show (K (p.2, p.1)).re = (K (p.1, p.2)).re; rw [hs, Complex.conj_re]) _ _ _ _
  have e2 : kOp ((Complex.measurable_im.comp hK).comp measurable_swap) (fun p => im_le h1 p.swap) = -kOp (Complex.measurable_im.comp hK) (im_le h1) := by
    rw [← kOp_neg]
    exact kOp_congr (funext fun p => by show (K (p.2, p.1)).im = -(K (p.1, p.2)).im; rw [hs, Complex.conj_im]) _ _ _ _
  rw [e1, e2]
  simp

theorem dbl {k s : SC × SC → ℝ} (hk : Measurable k) (hs : Measurable s) (h1 : ∀ p, |k p| ≤ 1) (h1' : ∀ p, |s p| ≤ 1) :
    Integrable (fun p => (k p : ℂ) * (s p : ℂ)) ((sH).prod (sH)) ∧
      ((∫ x, ∫ y, k (x, y) * s (x, y) ∂sH ∂sH : ℝ) : ℂ) = ∫ p, (k p : ℂ) * (s p : ℂ) ∂((sH).prod (sH)) := by
  have hi : Integrable (fun p => k p * s p) ((sH).prod (sH)) := Integrable.of_bound (hk.mul hs).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_one₀ (h1 p) (abs_nonneg _) (h1' p))
  refine ⟨by simpa using hi.ofReal (𝕜 := ℂ), ?_⟩
  rw [← integral_prod (fun p => k p * s p) hi, ← integral_complex_ofReal]
  push_cast; rfl

/-- **The trace of a product of two operators.** -/
theorem hasSum_cOp {ι : Type*} (b : HilbertBasis ι ℂ (SliceHilbertG G S)) {K K' : SC × SC → ℂ} (hK : Measurable K) (hK' : Measurable K') (h1 : ∀ p, ‖K p‖ ≤ 1)
    (h1' : ∀ p, ‖K' p‖ ≤ 1) : HasSum (fun i => ⟪cOp hK h1 (b i), cOp hK' h1' (b i)⟫_ℂ) (∫ p, conj (K p) * K' p ∂((sH).prod (sH))) := by
  have r := Complex.measurable_re.comp hK
  have m := Complex.measurable_im.comp hK
  have r' := Complex.measurable_re.comp hK'
  have m' := Complex.measurable_im.comp hK'
  obtain ⟨i1, e1⟩ := dbl r r' (re_le h1) (re_le h1')
  obtain ⟨i2, e2⟩ := dbl r m' (re_le h1) (im_le h1')
  obtain ⟨i3, e3⟩ := dbl m r' (im_le h1) (re_le h1')
  obtain ⟨i4, e4⟩ := dbl m m' (im_le h1) (im_le h1')
  have a1 := hasSum_inner_kOp b r r' (re_le h1) (re_le h1')
  have a2 := (hasSum_inner_kOp b r m' (re_le h1) (im_le h1')).mul_left Complex.I
  have a3 := (hasSum_inner_kOp b m r' (im_le h1) (re_le h1')).mul_left (-Complex.I)
  have a4 := hasSum_inner_kOp b m m' (im_le h1) (im_le h1')
  rw [e1] at a1; rw [e2] at a2; rw [e3] at a3; rw [e4] at a4
  have h := ((a1.add a2).add a3).add a4
  convert h using 1
  · funext i
    simp only [cOp, _root_.add_apply, _root_.smul_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_I]
    linear_combination (-⟪kOp m (im_le h1) (b i), kOp m' (im_le h1') (b i)⟫_ℂ) * Complex.I_mul_I
  · have j2 := i2.const_mul Complex.I
    have j3 := i3.const_mul (-Complex.I)
    have j12 : Integrable (fun p => (((Complex.re ∘ K) p : ℝ) : ℂ) * (((Complex.re ∘ K') p : ℝ) : ℂ) + Complex.I * ((((Complex.re ∘ K) p : ℝ) : ℂ) * (((Complex.im ∘ K') p : ℝ) : ℂ)))
      ((sH).prod (sH)) := i1.add j2
    have j123 : Integrable (fun p => (((Complex.re ∘ K) p : ℝ) : ℂ) * (((Complex.re ∘ K') p : ℝ) : ℂ) + Complex.I * ((((Complex.re ∘ K) p : ℝ) : ℂ) * (((Complex.im ∘ K') p : ℝ) : ℂ)) +
      -Complex.I * ((((Complex.im ∘ K) p : ℝ) : ℂ) * (((Complex.re ∘ K') p : ℝ) : ℂ))) ((sH).prod (sH)) := j12.add j3
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 j2, ← integral_add j12 j3, ← integral_add j123 i4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    show conj (K p) * K' p = _
    simp only [Function.comp_apply]
    apply Complex.ext <;> simp

/-! ## Powers -/

/-- The kernel of the power `n + 1`. -/
def cp (K : SC × SC → ℂ) : ℕ → SC × SC → ℂ
  | 0 => K
  | n + 1 => ccomp K (cp K n)

theorem measurable_cp {K : SC × SC → ℂ} (hK : Measurable K) : ∀ n, Measurable (cp K n)
  | 0 => hK
  | n + 1 => measurable_ccomp hK (measurable_cp hK n)

theorem norm_cp {K : SC × SC → ℂ} (h1 : ∀ p, ‖K p‖ ≤ 1) : ∀ n p, ‖cp K n p‖ ≤ 1
  | 0, p => h1 p
  | n + 1, p => norm_ccomp h1 (norm_cp h1 n) p

theorem cOp_pow {K : SC × SC → ℂ} (hK : Measurable K) (h1 : ∀ p, ‖K p‖ ≤ 1) : ∀ n, cOp hK h1 ^ (n + 1) = cOp (measurable_cp hK n) (norm_cp h1 n)
  | 0 => pow_one _
  | n + 1 => by
    rw [pow_succ', cOp_pow hK h1 n]
    exact cOp_comp hK (measurable_cp hK n) h1 (norm_cp h1 n)

/-- The product of the kernel along a path. -/
def cpp (K : SC × SC → ℂ) {n : ℕ} (a : SC) (z : Fin n → SC) (b : SC) : ℂ := ∏ t : Fin (n + 1), K (path a z b t.castSucc, path a z b t.succ)

theorem measurable_cpp {K : SC × SC → ℂ} (hK : Measurable K) (n : ℕ) : Measurable fun q : SC × (Fin n → SC) × SC => cpp K q.1 q.2.1 q.2.2 := by
  refine Finset.measurable_prod _ fun t _ => hK.comp ?_
  exact ((measurable_pi_apply _).comp (measurable_path n)).prodMk ((measurable_pi_apply _).comp (measurable_path n))

theorem norm_prod_le_one {X : Type*} (s : Finset X) {f : X → ℂ} (h : ∀ x, ‖f x‖ ≤ 1) : ‖∏ x ∈ s, f x‖ ≤ 1 := by
  rw [norm_prod]; exact prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => h _

theorem cpp_cons (K : SC × SC → ℂ) {n : ℕ} (a c b : SC) (z : Fin n → SC) : cpp K a (Fin.cons c z) b = K (a, c) * cpp K c z b := by
  unfold cpp
  rw [Fin.prod_univ_succ]
  congr 1
  exact prod_congr rfl fun t _ => by rw [path_cons, ← Fin.succ_castSucc, path_cons]

theorem cintegral_cons_split {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {k : ℕ} (f : (Fin (k + 1) → X) → ℂ) :
    ∫ z, f z ∂(Measure.pi fun _ => μ) = ∫ p : X × (Fin k → X), f (Fin.cons p.1 p.2) ∂(μ.prod (Measure.pi fun _ => μ)) := by
  rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0).symm).integral_comp']
  simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero', Equiv.coe_fn_mk]

theorem integral_cpp {K : SC × SC → ℂ} (hK : Measurable K) (h1 : ∀ p, ‖K p‖ ≤ 1) : ∀ (n : ℕ) (a b : SC),
    ∫ z, cpp K a z b ∂(Measure.pi fun _ : Fin n => sH) = cp K n (a, b)
  | 0, a, b => by
    have : ∀ z : Fin 0 → SC, cpp K a z b = K (a, b) := fun z => by
      unfold cpp; rw [Fin.prod_univ_one]
      have e1 : path a z b (0 : Fin 1).succ = b := path_last a z b
      rw [e1]; rfl
    simp_rw [this]; simp [cp]
  | n + 1, a, b => by
    rw [cintegral_cons_split]
    simp_rw [cpp_cons]
    have hm : Measurable fun p : SC × (Fin n → SC) => K (a, p.1) * cpp K p.1 p.2 b :=
      (hK.comp (measurable_const.prodMk measurable_fst)).mul ((measurable_cpp hK n).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
    rw [integral_prod _ (Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => norm_mul_le_one' (h1 _) (norm_prod_le_one _ fun _ => h1 _)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    show ∫ z, K (a, c) * cpp K c z b ∂_ = K (a, c) * cp K n (c, b)
    rw [integral_const_mul, integral_cpp hK h1 n c b]

/-- The integral over a closed chain. -/
theorem integral_ccycle {K : SC × SC → ℂ} (hK : Measurable K) (h1 : ∀ p, ‖K p‖ ≤ 1) (n : ℕ) :
    ∫ V, ∏ t : Fin (n + 2), K (V t, V (t + 1)) ∂(Measure.pi fun _ : Fin (n + 2) => sH) = ∫ p, K p * cp K n p.swap ∂((sH).prod (sH)) := by
  rw [cintegral_cons_split]
  have e : ∀ p : SC × (Fin (n + 1) → SC), ∏ t : Fin (n + 2), K ((Fin.cons p.1 p.2 : Fin (n + 2) → SC) t, (Fin.cons p.1 p.2 : Fin (n + 2) → SC) (t + 1)) =
      cpp K p.1 p.2 p.1 := fun p => by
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
  have hm : Measurable fun p : SC × (Fin (n + 1) → SC) => cpp K p.1 p.2 p.1 :=
    (measurable_cpp hK (n + 1)).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_fst))
  have hq : Measurable fun p : SC × SC => K p * cp K n p.swap := hK.mul ((measurable_cp hK n).comp measurable_swap)
  rw [integral_prod _ (Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => norm_prod_le_one _ fun _ => h1 _)),
    integral_prod _ (Integrable.of_bound hq.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => norm_mul_le_one' (h1 _) (norm_cp h1 n _)))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun a => integral_cpp hK h1 (n + 1) a a)

/-- **The trace of a power of a Hermitian kernel.** `b` is an eigenbasis of the power `m`. -/
theorem hasSum_ccycle {K : SC × SC → ℂ} (hK : Measurable K) (h1 : ∀ p, ‖K p‖ ≤ 1) (hs : ∀ a b, K (b, a) = conj (K (a, b))) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbertG G S)) {μ : ι → ℝ} {m : ℕ} (hb : ∀ i, (cOp hK h1 ^ m) (b i) = (μ i : ℂ) • b i) {j n : ℕ} (hj : m * j = n + 2) :
    HasSum (fun i => ((μ i ^ j : ℝ) : ℂ)) (∫ V, ∏ t : Fin (n + 2), K (V t, V (t + 1)) ∂(Measure.pi fun _ : Fin (n + 2) => sH)) := by
  have h := hasSum_cOp b hK (measurable_cp hK n) h1 (norm_cp h1 n)
  have e2 : (fun i => ⟪cOp hK h1 (b i), cOp (measurable_cp hK n) (norm_cp h1 n) (b i)⟫_ℂ) = fun i => ((μ i ^ j : ℝ) : ℂ) := funext fun i => by
    rw [← cOp_pow hK h1 n]
    have e1 : ⟪cOp hK h1 (b i), (cOp hK h1 ^ (n + 1)) (b i)⟫_ℂ = ⟪b i, ((cOp hK h1 ^ m) ^ j) (b i)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, cOp_adjoint hK h1 hs, ← pow_mul, hj, pow_succ' _ (n + 1)]; rfl
    rw [e1, YangMillsMassGap.EigenBasis.pow_apply_eigen _ (hb i), inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  rw [e2] at h
  rw [integral_ccycle hK h1 n, ← integral_prod_swap]
  convert h using 3 with p
  rw [Prod.swap_swap, show p.swap = (p.2, p.1) from rfl, hs p.1 p.2]

theorem cOp_compact {K : SC × SC → ℂ} (hK : Measurable K) (h1 : ∀ p, ‖K p‖ ≤ 1) : IsCompactOperator (cOp hK h1) :=
  (kOp_compact _ _).add ((kOp_compact _ _).smul Complex.I)

/-! ## One step with a complex weight -/

/-- The kernel of one step with the weight `f`. -/
def cstepK (β : ℝ) (f : SC × TC × SC → ℂ) (p : SC × SC) : ℂ := ∫ W, f (p.1, W, p.2) * (rho β p.1 W p.2 : ℂ) ∂tH

theorem measurable_cstep {β : ℝ} {f : SC × TC × SC → ℂ} (hf : Measurable f) :
    Measurable fun q : (SC × SC) × TC => f (q.1.1, q.2, q.1.2) * (rho β q.1.1 q.2 q.1.2 : ℂ) := by
  have h1 : Measurable fun q : (SC × SC) × TC => q.1.1 := measurable_fst.comp measurable_fst
  have h2 : Measurable fun q : (SC × SC) × TC => q.1.2 := measurable_snd.comp measurable_fst
  exact (hf.comp (h1.prodMk (measurable_snd.prodMk h2))).mul (Complex.measurable_ofReal.comp (measurable_rho_comp β h1 measurable_snd h2))

theorem measurable_cstepK {β : ℝ} {f : SC × TC × SC → ℂ} (hf : Measurable f) : Measurable (cstepK β f) :=
  ((measurable_cstep hf).stronglyMeasurable.integral_prod_right' (ν := tH)).measurable

theorem norm_cstep {β : ℝ} {f : SC × TC × SC → ℂ} (hβ : 0 ≤ β) (f1 : ∀ x, ‖f x‖ ≤ 1) (a : SC) (W : TC) (b : SC) : ‖f (a, W, b) * (rho β a W b : ℂ)‖ ≤ 1 :=
  norm_mul_le_one' (f1 _) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_rho_le hβ _ _ _)

theorem norm_cstepK {β : ℝ} {f : SC × TC × SC → ℂ} (hβ : 0 ≤ β) (f1 : ∀ x, ‖f x‖ ≤ 1) (p : SC × SC) : ‖cstepK β f p‖ ≤ 1 :=
  norm_int_le fun W => norm_cstep hβ f1 p.1 W p.2

/-- Reflection makes the kernel Hermitian. -/
theorem cstepK_symm {β : ℝ} {f : SC × TC × SC → ℂ} (hf : Measurable f) (fs : ∀ a W b, f (b, fun y => (W y)⁻¹, a) = conj (f (a, W, b))) (a b : SC) :
    cstepK β f (b, a) = conj (cstepK β f (a, b)) := by
  have hp : MeasurePreserving (fun W : TC => fun y => (W y)⁻¹) tH tH := ⟨measurable_pi_lambda _ fun y => (measurable_pi_apply y).inv, tHaar_map_inv⟩
  have hm : Measurable fun W : TC => f (b, W, a) * (rho β b W a : ℂ) := (measurable_cstep hf).comp (measurable_const.prodMk measurable_id : Measurable fun W : TC => ((b, a), W))
  have h := integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hm.aestronglyMeasurable)
  rw [hp.map_eq] at h
  unfold cstepK
  rw [h, ← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun W => by dsimp only; rw [fs, rho_inv, map_mul, Complex.conj_ofReal])

/-- **The torus as a closed chain.** -/
theorem integral_cring {β : ℝ} {f : SC × TC × SC → ℂ} (hβ : 0 ≤ β) (hf : Measurable f) (f1 : ∀ x, ‖f x‖ ≤ 1) (n : ℕ) [NeZero n] :
    ∫ U, (∏ t : ZMod n, f (sliceV U t, sliceW U t, sliceV U (t + 1))) * (boltz β U : ℂ) ∂(haarConfigG G (Site := RTorus n S)) =
      ∫ V, ∏ t : ZMod n, cstepK β f (V t, V (t + 1)) ∂(Measure.pi fun _ : ZMod n => sH) := by
  let g : (ZMod n → SC) × (ZMod n → TC) → ℂ := fun z => ∏ t, (f (z.1 t, z.2 t, z.1 (t + 1)) * (rho β (z.1 t) (z.2 t) (z.1 (t + 1)) : ℂ))
  have hg : Measurable g := by
    refine Finset.measurable_prod _ fun t _ => ?_
    have a1 : Measurable fun z : (ZMod n → SC) × (ZMod n → TC) => z.1 t := (measurable_pi_apply t).comp measurable_fst
    have a2 : Measurable fun z : (ZMod n → SC) × (ZMod n → TC) => z.1 (t + 1) := (measurable_pi_apply (t + 1)).comp measurable_fst
    have a3 : Measurable fun z : (ZMod n → SC) × (ZMod n → TC) => z.2 t := (measurable_pi_apply t).comp measurable_snd
    exact (hf.comp (a1.prodMk (a3.prodMk a2))).mul (Complex.measurable_ofReal.comp (measurable_rho_comp β a1 a3 a2))
  have g1 : ∀ z, ‖g z‖ ≤ 1 := fun z => norm_prod_le_one _ fun _ => norm_cstep hβ f1 _ _ _
  have h := integral_map (μ := haarConfigG G (Site := RTorus n S)) measurable_slices.aemeasurable hg.aestronglyMeasurable
  rw [haarConfig_map_slices] at h
  have e : ∀ U : GaugeConfig G (RTorus n S), (∏ t : ZMod n, f (sliceV U t, sliceW U t, sliceV U (t + 1))) * (boltz β U : ℂ) = g (slicesG G U) := fun U => by
    rw [boltz_eq_sliceWeight]
    show _ * ((sliceWeightG G β (sliceV U, sliceW U) : ℝ) : ℂ) = _
    rw [sliceWeight_eq_prod, Complex.ofReal_prod, ← prod_mul_distrib]; rfl
  simp_rw [e]
  rw [← h, integral_prod _ (Integrable.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall g1))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  exact integral_fintype_prod_eq_prod (fun t W => f (V t, W, V (t + 1)) * (rho β (V t) W (V (t + 1)) : ℂ))

/-- **Positivity for an even number of steps**, for a weight that reflection sends to its conjugate. -/
theorem exists_cring_family {β : ℝ} {f : SC × TC × SC → ℂ} (hβ : 0 ≤ β) (hf : Measurable f) (f1 : ∀ x, ‖f x‖ ≤ 1)
    (fs : ∀ a W b, f (b, fun y => (W y)⁻¹, a) = conj (f (a, W, b))) :
    ∃ (ι : Type) (μ : ι → ℝ), (∀ i, 0 ≤ μ i) ∧ ∀ (j n : ℕ) [NeZero n], 1 ≤ j → 2 * j = n → HasSum (fun i => ((μ i ^ j : ℝ) : ℂ))
      (∫ U, (∏ t : ZMod n, f (sliceV U t, sliceW U t, sliceV U (t + 1))) * (boltz β U : ℂ) ∂(haarConfigG G (Site := RTorus n S))) := by
  let T := cOp (measurable_cstepK (β := β) hf) (norm_cstepK hβ f1)
  have hT : ContinuousLinearMap.adjoint T = T := cOp_adjoint _ _ (cstepK_symm hf fs)
  have e : T ^ 2 = ContinuousLinearMap.adjoint T ∘L T := by rw [hT, pow_two]; rfl
  have pos : (T ^ 2).IsPositive := by rw [e]; exact ContinuousLinearMap.isPositive_adjoint_comp_self T
  have cpt : IsCompactOperator (T ^ 2 : SliceHilbertG G S →L[ℂ] SliceHilbertG G S) := by
    have h2 := (cOp_compact (measurable_cstepK (β := β) hf) (norm_cstepK hβ f1)).comp_clm T
    rw [pow_two]; exact h2
  obtain ⟨ι, b, μ, h0, -, hb⟩ := YangMillsMassGap.EigenBasis.exists_pos_eigen_hilbertBasis (T ^ 2) cpt pos
  refine ⟨ι, μ, h0, fun j n _ hj hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [integral_cring hβ hf f1]
  exact hasSum_ccycle (measurable_cstepK hf) (norm_cstepK hβ f1) (cstepK_symm hf fs) b hb hn

/-! ## The strip rule -/

section Twist
variable {B : Type} [AddCommGroup B] [Fintype B]

theorem char_sum {I : Type*} (ψ : AddChar B ℂ) (s : Finset I) (f : I → B) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi h => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, h]

/-- The weight of the configurations on the torus with `n` steps for which the strips add up to `k`; `w` is a further weight for each step. -/
def twistZ (β : ℝ) (w : SC × TC × SC → ℝ) (c : SC × TC × SC → B) (n : ℕ) [NeZero n] (k : B) : ℝ := open Classical in
  ∫ U, (∏ t : ZMod n, w (sliceV U t, sliceW U t, sliceV U (t + 1))) * (if ∑ t : ZMod n, c (sliceV U t, sliceW U t, sliceV U (t + 1)) = k then 1 else 0) * boltz β U
    ∂(haarConfigG G (Site := RTorus n S))

theorem measurable_of_fibres {X Y Q : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Finite Q] {c : X → Q} (hc : ∀ e, MeasurableSet {x | c x = e}) (F : Q → Y) :
    Measurable fun x => F (c x) := fun T _ => by
  have : (fun x => F (c x)) ⁻¹' T = ⋃ e ∈ {e | F e ∈ T}, {x | c x = e} := by ext x; simp
  rw [this]
  exact MeasurableSet.biUnion (Set.toFinite _).countable fun e _ => hc e

/-- **The trace formula with shifts, exact.** One family of numbers `μ i ≥ 0`, each with a character of `B`, gives the weights of all fluxes `k` and all even numbers of steps. -/
theorem exists_twist_family {β : ℝ} (hβ : 0 ≤ β) {w : SC × TC × SC → ℝ} (hw : Measurable w) (w1 : ∀ x, |w x| ≤ 1) (ws : ∀ a W b, w (b, fun y => (W y)⁻¹, a) = w (a, W, b))
    {c : SC × TC × SC → B} (hc : ∀ e, MeasurableSet {x | c x = e}) (cs : ∀ a W b, c (b, fun y => (W y)⁻¹, a) = -c (a, W, b)) :
    ∃ (ι : Type) (μ : ι → ℝ) (χ : ι → AddChar B ℂ), (∀ i, 0 ≤ μ i) ∧ (∀ j, 1 ≤ j → Summable fun i => μ i ^ j) ∧
      ∀ (k : B) (j n : ℕ) [NeZero n], 1 ≤ j → 2 * j = n → HasSum (fun i => χ i k * ((μ i ^ j : ℝ) : ℂ)) (((Fintype.card B : ℝ) * twistZ β w c n k : ℝ) : ℂ) := by
  classical
  let f : AddChar B ℂ → SC × TC × SC → ℂ := fun ψ x => (w x : ℂ) * ψ (c x)
  have hf : ∀ ψ, Measurable (f ψ) := fun ψ => (Complex.measurable_ofReal.comp hw).mul (measurable_of_fibres hc fun e => ψ e)
  have f1 : ∀ ψ x, ‖f ψ x‖ ≤ 1 := fun ψ x => norm_mul_le_one' (by rw [Complex.norm_real]; exact w1 x) (AddChar.norm_apply _ _).le
  have fs : ∀ ψ a W b, f ψ (b, fun y => (W y)⁻¹, a) = conj (f ψ (a, W, b)) := fun ψ a W b => by
    show (w _ : ℂ) * ψ (c _) = conj ((w _ : ℂ) * ψ (c _))
    rw [ws, cs, map_mul, Complex.conj_ofReal, AddChar.map_neg_eq_conj]
  choose ι μ m0 H using fun ψ => exists_cring_family (β := β) hβ (hf ψ) (f1 ψ) (fs ψ)
  have sm : ∀ j, 1 ≤ j → Summable fun i : Σ ψ, ι ψ => μ i.1 i.2 ^ j := fun j hj => by
    haveI : NeZero (2 * j) := ⟨by omega⟩
    refine (summable_sigma_of_nonneg fun i => pow_nonneg (m0 _ _) j).2 ⟨fun ψ => ?_, Summable.of_finite⟩
    exact Complex.summable_ofReal.1 (H ψ j (2 * j) hj rfl).summable
  refine ⟨Σ ψ, ι ψ, fun i => μ i.1 i.2, fun i => i.1⁻¹, fun i => m0 _ _, sm, fun k j n _ hj hn => ?_⟩
  have sC : Summable fun i : Σ ψ, ι ψ => (i.1⁻¹ : AddChar B ℂ) k * ((μ i.1 i.2 ^ j : ℝ) : ℂ) := by
    refine Summable.of_norm ((sm j hj).congr fun i => ?_)
    rw [norm_mul, AddChar.norm_apply, one_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (m0 _ _) j)]
  refine HasSum.sigma_of_hasSum ?_ (fun ψ => (H ψ j n hj hn).mul_left ((ψ⁻¹ : AddChar B ℂ) k)) sC
  convert hasSum_fintype _ using 1
  -- the sum over the characters under the integral
  let X : GaugeConfig G (RTorus n S) → ZMod n → SC × TC × SC := fun U t => (sliceV U t, sliceW U t, sliceV U (t + 1))
  have hX : ∀ t, Measurable fun U => X U t := fun t => by
    have a := measurable_slices (G := G) (n := n) (S := S)
    exact ((measurable_pi_apply t).comp (measurable_fst.comp a)).prodMk (((measurable_pi_apply t).comp (measurable_snd.comp a)).prodMk
      ((measurable_pi_apply (t + 1)).comp (measurable_fst.comp a)))
  have b1 : ∀ U : GaugeConfig G (RTorus n S), ‖(boltz β U : ℂ)‖ ≤ 1 := fun U => by
    rw [boltz_eq_sliceWeight]
    show ‖((sliceWeightG G β (sliceV U, sliceW U) : ℝ) : ℂ)‖ ≤ 1
    rw [sliceWeight_eq_prod, Complex.ofReal_prod]
    exact norm_prod_le_one _ fun t => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_rho_le hβ _ _ _
  have bm : Measurable fun U : GaugeConfig G (RTorus n S) => (boltz β U : ℂ) := by
    have : (fun U : GaugeConfig G (RTorus n S) => (boltz β U : ℂ)) = fun U => ((sliceWeightG G β (slicesG G U) : ℝ) : ℂ) := funext fun U => by rw [boltz_eq_sliceWeight]
    rw [this]
    exact Complex.measurable_ofReal.comp ((continuous_sliceWeight β).measurable.comp measurable_slices)
  have int : ∀ ψ : AddChar B ℂ, Integrable (fun U => (ψ⁻¹ : AddChar B ℂ) k * ((∏ t : ZMod n, f ψ (X U t)) * (boltz β U : ℂ))) (haarConfigG G (Site := RTorus n S)) := fun ψ => by
    refine (Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun U => norm_mul_le_one' (norm_prod_le_one _ fun t => f1 ψ _) (b1 U))).const_mul _
    exact ((Finset.measurable_prod _ fun t _ => (hf ψ).comp (hX t)).mul bm).aestronglyMeasurable
  show _ = ∑ ψ : AddChar B ℂ, (ψ⁻¹ : AddChar B ℂ) k * ∫ U, (∏ t : ZMod n, f ψ (X U t)) * (boltz β U : ℂ) ∂(haarConfigG G (Site := RTorus n S))
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun ψ _ => int ψ]
  unfold twistZ
  rw [← integral_const_mul, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show (((Fintype.card B : ℝ) * ((∏ t, w (X U t)) * (if ∑ t, c (X U t) = k then 1 else 0) * boltz β U) : ℝ) : ℂ) = ∑ ψ : AddChar B ℂ, (ψ⁻¹ : AddChar B ℂ) k * ((∏ t, f ψ (X U t)) * (boltz β U : ℂ))
  have e : ∀ ψ : AddChar B ℂ, (ψ⁻¹ : AddChar B ℂ) k * ((∏ t, f ψ (X U t)) * (boltz β U : ℂ)) = ((∏ t, (w (X U t) : ℂ)) * (boltz β U : ℂ)) * ψ (∑ t, c (X U t) - k) := fun ψ => by
    have : ∏ t, f ψ (X U t) = (∏ t, (w (X U t) : ℂ)) * ψ (∑ t, c (X U t)) := by
      show ∏ t, ((w (X U t) : ℂ) * ψ (c (X U t))) = _
      rw [prod_mul_distrib, char_sum]
    rw [this, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.inv_apply]; ring
  simp_rw [e]
  rw [← mul_sum, AddChar.sum_apply_eq_ite]
  simp only [sub_eq_zero]
  push_cast
  split_ifs <;> simp; ring

end Twist

/-! ## The block -/

/-- The indicator of a set of slices at both ends of a step. -/
def endsIn (E : Set SC) (x : SC × TC × SC) : ℝ := E.indicator (fun _ => 1) x.1 * E.indicator (fun _ => 1) x.2.2

theorem measurable_endsIn {E : Set SC} (hE : MeasurableSet E) : Measurable (endsIn (G := G) (S := S) E) :=
  ((measurable_const.indicator hE).comp measurable_fst).mul ((measurable_const.indicator hE).comp (measurable_snd.comp measurable_snd))

theorem abs_endsIn (E : Set SC) (x : SC × TC × SC) : |endsIn E x| ≤ 1 := by
  unfold endsIn
  by_cases h1 : x.1 ∈ E <;> by_cases h2 : x.2.2 ∈ E <;> simp [h1, h2]

theorem endsIn_symm (E : Set SC) (a : SC) (W : TC) (b : SC) : endsIn (G := G) (S := S) E (b, fun y => (W y)⁻¹, a) = endsIn E (a, W, b) := mul_comm _ _

theorem prod_endsIn (E : Set SC) {n : ℕ} [NeZero n] (V : ZMod n → SC) (W : ZMod n → TC) :
    ∏ t, endsIn E (V t, W t, V (t + 1)) = {V : ZMod n → SC | ∀ t, V t ∈ E}.indicator (fun _ => (1 : ℝ)) V := by
  by_cases h : ∀ t, V t ∈ E
  · rw [Set.indicator_of_mem (show V ∈ {V : ZMod n → SC | ∀ t, V t ∈ E} from h)]
    exact prod_eq_one fun t _ => by simp [endsIn, h t, h (t + 1)]
  · rw [Set.indicator_of_notMem (show V ∉ {V : ZMod n → SC | ∀ t, V t ∈ E} from h)]
    push Not at h
    obtain ⟨t, ht⟩ := h
    exact prod_eq_zero (mem_univ t) (by simp [endsIn, ht])

open YangMills.Defect YangMills.Ultra in
theorem block_eq_kOp {β : ℝ} (hβ : 0 ≤ β) {E : Set SC} (hE : MeasurableSet E) :
    block (G := G) hβ hE = kOp (FluxBridge.measurable_stepK (β := β) (measurable_endsIn hE)) (FluxBridge.abs_stepK hβ (abs_endsIn E)) := by
  rw [← pow_one (block (G := G) hβ hE), show (1 : ℕ) = 0 + 1 from rfl, block_pow_real hβ hE 0]
  unfold slabOp
  refine kOp_congr (funext fun p => ?_) _ _ _ _
  rw [show winR (G := G) E 0 = ends (m := 0) (fun q => E.indicator (fun _ => (1 : ℝ)) q.1 * E.indicator (fun _ => (1 : ℝ)) q.2) from funext winR_zero, slabKer_ends hβ]
  show _ = ∫ W, _ * rho β p.1 W p.2 ∂tH
  simp only [endsIn]
  rw [integral_const_mul, integral_rho]
  rfl

/-- **The trace of a power of the block**, on a torus with `n` steps, for any `n ≥ 2`. -/
theorem hasSum_block_ring {β : ℝ} (hβ : 0 ≤ β) {E : Set SC} (hE : MeasurableSet E) {ι : Type*} (b : HilbertBasis ι ℂ (SliceHilbertG G S)) {μ : ι → ℝ}
    (hb : ∀ i, YangMills.Defect.block (G := G) hβ hE (b i) = (μ i : ℂ) • b i) {n : ℕ} [NeZero n] (n2 : 2 ≤ n) :
    HasSum (fun i => μ i ^ n) (∫ U, {V : ZMod n → SC | ∀ t, V t ∈ E}.indicator (fun _ => (1 : ℝ)) (sliceV U) * boltz β U ∂(haarConfigG G (Site := RTorus n S))) := by
  have h := FluxBridge.hasSum_ring hβ (measurable_endsIn hE) (abs_endsIn E) (endsIn_symm E) b (m := 1) (μ := μ) (fun i => by rw [pow_one, ← block_eq_kOp]; exact hb i) n2 (one_mul n)
  simpa only [prod_endsIn] using h

end YangMills.BridgeOp

#print axioms YangMills.BridgeOp.exists_twist_family
#print axioms YangMills.BridgeOp.hasSum_block_ring
