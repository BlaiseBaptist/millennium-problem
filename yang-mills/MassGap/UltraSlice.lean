import MassGap.UltraCore
import MassGap.ClusterConvex
import MassGap.UVAlong

/-! # Slice observables on one torus, and the gap of the transfer operator from their decay

**The mass gap is not proved.** The torus has side `l = 2 h`. A slice observable is a bounded function `f` of the spatial links
at time `0`. If connected correlations of slice observables at distance `h` are at most `η` times the mean square, then every
eigenvalue of the transfer operator but the top one satisfies `μ i ^ h ≤ 4 η Z(h)`, with `Z(h)` the partition function at half
the period (`eigen_le`). With `defectAt` at half the side this is a `LatticeGap` (`latticeGap_of_decay`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.Ultra
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 BoxBridge
open YangMills.Transfer YangMills.Transfer.Slab YangMills.LocalBox
open scoped InnerProductSpace ComplexConjugate

/-! ## The operator of a slice observable -/

section Op
variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- `f` of the first slice. -/
def onSlice {E : Type*} (f : SConfigG G S → E) : SlabObs G S 0 → E := fun x => f (x.1 0)

theorem measurable_onSlice {E : Type*} [MeasurableSpace E] {f : SConfigG G S → E} (hf : Measurable f) :
    Measurable (onSlice f) := hf.comp ((measurable_pi_apply 0).comp measurable_fst)

theorem slabKer_onSlice (β : ℝ) (f : SConfigG G S → ℝ) (p : SConfigG G S × SConfigG G S) :
    slabKerG G β (onSlice f) p = f p.1 * slabKerG G β (fun _ : SlabObs G S 0 => (1 : ℝ)) p := by
  unfold slabKerG
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show f (path p.1 z.1 p.2 0) * _ = f p.1 * (1 * _)
  rw [path_zero, one_mul]

theorem slabOp_onSlice {β : ℝ} (hβ : 0 ≤ β) {f : SConfigG G S → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (u : SliceHilbertG G S) : ⇑(slabOp hβ (measurable_onSlice hf) (fun _ => hC _) u) =ᵐ[sHaarG G (S := S)]
      fun V => (f V : ℂ) * (transferOpG G hβ u) V := by
  have h1 := coeFn_kOp (measurable_slabKer β (measurable_onSlice hf))
    (abs_slabKer_le hβ (F := onSlice f) (C := C) fun x => hC _) u
  have h2 := coeFn_kOp (measurable_slabKer β (measurable_const : Measurable fun _ : SlabObs G S 0 => (1 : ℝ)))
    (abs_slabKer_le hβ (C := 1) fun _ => by simp) u
  have h3 := (slabOp_one (G := G) (S := S) hβ 0).trans (pow_one _)
  rw [← h3]
  filter_upwards [h1, h2] with V a b
  refine a.trans ?_
  refine Eq.trans ?_ (congrArg (fun z => (f V : ℂ) * z) b.symm)
  unfold applyK
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun V' => ?_)
  dsimp only
  rw [slabKer_onSlice]
  push_cast; ring

theorem slabOpC_onSlice {β : ℝ} (hβ : 0 ≤ β) {f : SConfigG G S → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (u : SliceHilbertG G S) : ⇑(slabOpC hβ (measurable_onSlice hf) (fun _ => hC _) u) =ᵐ[sHaarG G (S := S)]
      fun V => f V * (transferOpG G hβ u) V := by
  have h1 := slabOp_onSlice hβ (Complex.measurable_re.comp hf) (fun x => (Complex.abs_re_le_norm _).trans (hC x)) u
  have h2 := slabOp_onSlice hβ (Complex.measurable_im.comp hf) (fun x => (Complex.abs_im_le_norm _).trans (hC x)) u
  let A := slabOp hβ (measurable_onSlice (Complex.measurable_re.comp hf)) (fun x => (Complex.abs_re_le_norm _).trans (hC _)) u
  let B := slabOp hβ (measurable_onSlice (Complex.measurable_im.comp hf)) (fun x => (Complex.abs_im_le_norm _).trans (hC _)) u
  have e : slabOpC hβ (measurable_onSlice hf) (fun _ => hC _) u = A + Complex.I • B := rfl
  rw [e]
  filter_upwards [Lp.coeFn_add A (Complex.I • B), Lp.coeFn_smul Complex.I B, h1, h2] with V a b c d
  rw [a, Pi.add_apply, b, Pi.smul_apply]
  have c' : A V = _ := c
  have d' : B V = _ := d
  rw [c', d', smul_eq_mul]
  simp only [Function.comp_apply]
  conv_rhs => rw [← Complex.re_add_im (f V)]
  ring

/-- Matrix elements between an eigenvector and any vector. -/
theorem inner_onSlice {β : ℝ} (hβ : 0 ≤ β) {f : SConfigG G S → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    {u v : SliceHilbertG G S} {μ : ℝ} (hu : transferOpG G hβ u = (μ : ℂ) • u) :
    ⟪v, slabOpC hβ (measurable_onSlice hf) (fun _ => hC _) u⟫_ℂ =
      (μ : ℂ) * ∫ V, conj (v V) * f V * u V ∂(sHaarG G (S := S)) := by
  rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
  have h := slabOpC_onSlice hβ hf hC u
  rw [hu] at h
  refine integral_congr_ae ?_
  filter_upwards [h, Lp.coeFn_smul (μ : ℂ) u] with V a b
  rw [a, b, RCLike.inner_apply', Pi.smul_apply, smul_eq_mul]
  ring

end Op

/-! ## One torus -/

section Torus
variable {g : GaugeGroup} {l : ℕ+} (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

/-- The slice observable as a function of the configuration. -/
def sliceObs (f : SConfigG (toUGroup g) (Sl l) → ℂ) (V : Configuration g l) : ℂ := onSlice f (read 0 0 V)

theorem measurable_sliceObs {f : SConfigG (toUGroup g) (Sl l) → ℂ} (hf : Measurable f) : Measurable (sliceObs (g := g) f) :=
  (measurable_onSlice hf).comp (measurable_read 0 0)

/-- Decay of slice observables at distance `h`. -/
def SliceDecay (β η : ℝ) (h : ℕ) : Prop := ∀ f : SConfigG (toUGroup g) (Sl l) → ℂ, Measurable f → (∃ c : ℝ, ∀ x, ‖f x‖ ≤ c) →
  ‖mirrorMoment haar β (sliceObs f) h - conj (∫ V, sliceObs f V ∂wilsonLaw g l β haar) * ∫ V, sliceObs f V ∂wilsonLaw g l β haar‖
    ≤ η * ∫ V, ‖sliceObs f V‖ ^ 2 ∂wilsonLaw g l β haar

variable {ι : Type} {β : ℝ} (hβ : 0 ≤ β) (b : HilbertBasis ι ℂ (Slice g l)) {μ : ι → ℝ} (h0 : ∀ i, 0 ≤ μ i)
  (hb : ∀ i, Tr g l hβ (b i) = (μ i : ℂ) • b i)
include hb

/-- The mean of a slice observable. -/
theorem hasSum_mean (hl : 2 ≤ l.val) {f : SConfigG (toUGroup g) (Sl l) → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) : HasSum (fun i => ((μ i ^ l.val : ℝ) : ℂ) * ∫ V, f V * ((‖b i V‖ ^ 2 : ℝ) : ℂ)
      ∂(sHaarG (toUGroup g) (S := Sl l))) ((Zl g l haar β : ℂ) * ∫ V, sliceObs f V ∂wilsonLaw g l β haar) := by
  have h := hasSum_trace_read haar hβ (r := l.val - 2) (m := 0) (by omega) (measurable_onSlice hf) (fun _ => hC _) 0 b
  refine h.congr_fun fun i => ?_
  have sym : ∀ x y, ⟪Tr g l hβ x, y⟫_ℂ = ⟪x, Tr g l hβ y⟫_ℂ := fun x y => transferOp_isSymmetric hβ x y
  have hp : (Tr g l hβ ^ (l.val - 2 + 1)) (b i) = ((μ i ^ (l.val - 2 + 1) : ℝ) : ℂ) • b i := by
    rw [YangMillsMassGap.EigenBasis.pow_apply_eigen _ (hb i)]; push_cast; rfl
  rw [← inner_pow_comm sym, hp, inner_smul_left, inner_onSlice hβ hf hC (hb i), Complex.conj_ofReal, ← mul_assoc]
  congr 1
  · rw [← Complex.ofReal_mul, ← pow_succ]; congr 2; omega
  · refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    dsimp only
    rw [mul_comm (conj _), mul_assoc, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]

include h0

/-- One pair of eigenvectors bounds the correlation from below. -/
theorem pair_le {h : ℕ} (hh : 3 ≤ h) (hl : l.val = 2 * h) {f : SConfigG (toUGroup g) (Sl l) → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) (p q : ι) :
    μ p ^ h * μ q ^ h * ‖∫ V, conj (b q V) * f V * b p V ∂(sHaarG (toUGroup g) (S := Sl l))‖ ^ 2 ≤
      Zl g l haar β * (mirrorMoment haar β (sliceObs f) h).re := by
  have sym : ∀ x y, ⟪Tr g l hβ x, y⟫_ℂ = ⟪x, Tr g l hβ y⟫_ℂ := fun x y => transferOp_isSymmetric hβ x y
  have pos : ∀ x, 0 ≤ (⟪x, Tr g l hβ x⟫_ℂ).re := fun x => (transferOp_isPositive hβ).re_inner_nonneg_right x
  have t := trace_refl2 haar hβ (measurable_onSlice hf) (fun _ => hC _) (W := sliceObs f) (fun V => rfl) b (S := h) (u := h - 2)
    (by omega) (by omega) (by omega)
  set A := slabOpC hβ (measurable_onSlice hf) (fun _ => hC _) with hA
  simp_rw [fun i => entry_eq sym A (hb i) (h - 2) h] at t
  have t' := Complex.hasSum_re t
  simp only [Complex.ofReal_re, Complex.re_ofReal_mul] at t'
  refine le_trans ?_ (le_hasSum t' p fun i _ => mul_nonneg (pow_nonneg (h0 i) _) (inner_pow_nonneg sym pos h _))
  -- one coefficient of `A (b p)`
  have low : μ q ^ h * ‖⟪b q, A (b p)⟫_ℂ‖ ^ 2 ≤ (⟪A (b p), (Tr g l hβ ^ h) (A (b p))⟫_ℂ).re := by
    have s := Complex.hasSum_re (b.hasSum_inner_mul_inner (A (b p)) ((Tr g l hβ ^ h) (A (b p))))
    have e : ∀ i, (⟪A (b p), b i⟫_ℂ * ⟪b i, (Tr g l hβ ^ h) (A (b p))⟫_ℂ).re = μ i ^ h * ‖⟪b i, A (b p)⟫_ℂ‖ ^ 2 := fun i => by
      have hp : (Tr g l hβ ^ h) (b i) = ((μ i ^ h : ℝ) : ℂ) • b i := by
        rw [YangMillsMassGap.EigenBasis.pow_apply_eigen _ (hb i)]; push_cast; rfl
      rw [← inner_pow_comm sym, hp, inner_smul_left, Complex.conj_ofReal, ← inner_conj_symm (A (b p)) (b i), mul_left_comm,
        mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [e] at s
    exact le_hasSum s q fun i _ => mul_nonneg (pow_nonneg (h0 i) _) (sq_nonneg _)
  have h1 : ‖⟪b q, A (b p)⟫_ℂ‖ ^ 2 = μ p ^ 2 * ‖∫ V, conj (b q V) * f V * b p V ∂(sHaarG (toUGroup g) (S := Sl l))‖ ^ 2 := by
    rw [hA, inner_onSlice hβ hf hC (hb p), norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 p), mul_pow]
  rw [h1] at low
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left low (pow_nonneg (h0 p) (h - 2)))
  rw [show μ p ^ h = μ p ^ (h - 2) * μ p ^ 2 by rw [← pow_add]; congr 1; omega]
  ring

/-- **The gap from decay of slice observables.** `S` is the partition function at half the period. -/
theorem eigen_le {h : ℕ} (hh : 3 ≤ h) (hl : l.val = 2 * h) {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1 / 16)
    (dec : SliceDecay (g := g) (l := l) haar β η h) {S : ℝ} (hS : HasSum (fun i => μ i ^ h) S)
    (hZ : HasSum (fun i => μ i ^ l.val) (Zl g l haar β)) {p t : ι} (hpt : p ≠ t) (top : ∀ i, μ i ≤ μ t) :
    μ p ^ h ≤ 4 * η * S := by
  have S0 : 0 ≤ S := hS.nonneg fun i => pow_nonneg (h0 i) _
  rcases (h0 p).eq_or_lt with hp | hp
  · rw [← hp, zero_pow (by omega)]; positivity
  -- only the indices with positive eigenvalue
  let J := Function.support fun i => μ i ^ h
  haveI : Countable J := hS.summable.countable_support
  let w : J → ℝ := fun i => μ i ^ h
  have w0 : ∀ i, 0 ≤ w i := fun i => pow_nonneg (h0 i) _
  have sw : HasSum w S := (hasSum_subtype_iff_of_support_subset (f := fun i => μ i ^ h) (s := J) subset_rfl).2 hS
  have e2 : ∀ i : J, w i ^ 2 = μ i ^ l.val := fun i => by simp only [w]; rw [← pow_mul, hl, mul_comm]
  have sup : (Function.support fun i => μ i ^ l.val) ⊆ J := fun i hi => by
    simp only [Function.mem_support, J] at hi ⊢
    exact pow_ne_zero _ fun h => hi (by rw [h, zero_pow l.ne_zero])
  have sZ : HasSum (fun i : J => w i ^ 2) (Zl g l haar β) := by
    simp_rw [e2]
    exact (hasSum_subtype_iff_of_support_subset (f := fun i => μ i ^ l.val) (s := J) sup).2 hZ
  have Z0 : 0 < Zl g l haar β := partitionFunction_pos haar hβ _
  let ψ : J → SConfigG (toUGroup g) (Sl l) → ℂ := fun i => b i
  have mψ : ∀ i, Measurable (ψ i) := fun i => (Lp.stronglyMeasurable (b i)).measurable
  have orth : ∀ i, Integrable (fun x => ‖ψ i x‖ ^ 2) (sHaarG (toUGroup g) (S := Sl l)) ∧
      ∫ x, ‖ψ i x‖ ^ 2 ∂(sHaarG (toUGroup g) (S := Sl l)) = 1 := fun i => by
    refine ⟨(memLp_two_iff_integrable_sq_norm (Lp.memLp (b i)).1).1 (Lp.memLp (b i)), ?_⟩
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (b i)
    rw [b.orthonormal.1 i, MeasureTheory.L2.inner_def] at h1
    have h2 : ∀ x, ⟪b i x, b i x⟫_ℂ = ((‖ψ i x‖ ^ 2 : ℝ) : ℂ) := fun x => by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    simp_rw [h2] at h1
    rw [integral_complex_ofReal] at h1
    have h3 : ((∫ x, ‖ψ i x‖ ^ 2 ∂(sHaarG (toUGroup g) (S := Sl l)) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := h1.trans (by simp)
    exact Complex.ofReal_injective h3
  have cross : ∀ p q, p ≠ q → ∫ x, conj (ψ p x) * ψ q x ∂(sHaarG (toUGroup g) (S := Sl l)) = 0 := fun p q hpq => by
    have h1 : ⟪b p, b q⟫_ℂ = 0 := b.orthonormal.2 (fun h => hpq (Subtype.ext h) : (p : ι) ≠ q)
    rw [MeasureTheory.L2.inner_def] at h1
    simpa only [RCLike.inner_apply'] using h1
  have mean : ∀ f : SConfigG (toUGroup g) (Sl l) → ℂ, Measurable f → (∃ c : ℝ, ∀ x, ‖f x‖ ≤ c) →
      (Zl g l haar β : ℂ) * ∫ V, sliceObs f V ∂wilsonLaw g l β haar =
        ∫ x, f x * (dens w ψ x : ℂ) ∂(sHaarG (toUGroup g) (S := Sl l)) := fun f hf ⟨c, hc⟩ => by
    have h1 := hasSum_mean haar hβ b hb (by omega) hf hc
    have h2 := hasSum_integral_dens mψ orth sZ.summable hf hc
    simp_rw [e2] at h2
    have h3 := (hasSum_subtype_iff_of_support_subset (f := fun i => ((μ i ^ l.val : ℝ) : ℂ) *
      ∫ V, f V * ((‖b i V‖ ^ 2 : ℝ) : ℂ) ∂(sHaarG (toUGroup g) (S := Sl l))) (s := J) (fun i hi => sup (by
        simp only [Function.mem_support] at hi ⊢
        intro h; exact hi (by rw [h]; simp)))).2 h1
    exact h3.unique h2
  have key := weight_le_of_mixing (ν := sHaarG (toUGroup g) (S := Sl l)) mψ orth sZ.summable w0 sw.summable cross hη hη'
    (fun f hf hc p q => ?_) (p := ⟨p, pow_ne_zero _ hp.ne'⟩) (t := ⟨t, pow_ne_zero _ (hp.trans_le (top p)).ne'⟩)
    (fun h => hpt (congrArg Subtype.val h)) (pow_le_pow_left₀ hp.le (top p) h)
  · rwa [sw.tsum_eq] at key
  · obtain ⟨c, hc⟩ := hc
    rw [sZ.tsum_eq]
    set Z := Zl g l haar β
    refine (pair_le haar hβ b h0 hb hh hl hf hc p q).trans ?_
    set M := mirrorMoment haar β (sliceObs f) h
    set e := ∫ V, sliceObs f V ∂wilsonLaw g l β haar with he
    have d1 := dec f hf ⟨c, hc⟩
    have d2 : M.re ≤ ‖e‖ ^ 2 + η * ∫ V, ‖sliceObs f V‖ ^ 2 ∂wilsonLaw g l β haar := by
      have h1 := (Complex.re_le_norm _).trans d1
      rw [Complex.sub_re, mul_comm (conj _), Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h1
      linarith
    have m1 := mean f hf ⟨c, hc⟩
    have m2 := mean (fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ)) (Complex.measurable_ofReal.comp (hf.norm.pow_const 2)) ⟨c ^ 2, fun x => by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hc x) 2⟩
    have n1 : ‖e‖ ^ 2 * Z = ‖∫ x, f x * (dens w ψ x : ℂ) ∂(sHaarG (toUGroup g) (S := Sl l))‖ ^ 2 / Z := by
      rw [← m1, norm_mul, Complex.norm_real, Real.norm_of_nonneg Z0.le]
      rw [he]; field_simp
    have n2 : Z * ∫ V, ‖sliceObs f V‖ ^ 2 ∂wilsonLaw g l β haar =
        ∫ x, ‖f x‖ ^ 2 * dens w ψ x ∂(sHaarG (toUGroup g) (S := Sl l)) := by
      have a1 : ∫ V, sliceObs (fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ)) V ∂wilsonLaw g l β haar =
          ((∫ V, ‖sliceObs f V‖ ^ 2 ∂wilsonLaw g l β haar : ℝ) : ℂ) := integral_complex_ofReal
      have a2 : ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) * (dens w ψ x : ℂ) ∂(sHaarG (toUGroup g) (S := Sl l)) =
          ((∫ x, ‖f x‖ ^ 2 * dens w ψ x ∂(sHaarG (toUGroup g) (S := Sl l)) : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]; simp only [Complex.ofReal_mul]
      rw [a1, a2] at m2
      exact_mod_cast m2
    rw [← n1, ← n2]
    calc Z * M.re ≤ Z * (‖e‖ ^ 2 + η * ∫ V, ‖sliceObs f V‖ ^ 2 ∂wilsonLaw g l β haar) := mul_le_mul_of_nonneg_left d2 Z0.le
      _ = _ := by ring

end Torus
end YangMills.Ultra

#print axioms YangMills.Ultra.eigen_le
