import MassGap.UltraAffinity
import MassGap.UltraSlice

/-! # The thermal excess of one torus from the joint law of two slices

**The mass gap is not proved.** The torus has side `l = 2 h`. The joint law of the slices at times `0` and `h` has density
`K_h(x, y)² / Z`. If it is within `η` of the product of its marginals in total variation, then `Z ≤ ‖T‖ ^ l / (1 - η)²`
(`partition_le_of_near_product`). That gives the gap of the transfer operator and the thermal bound at time length `l`
(`periodGap_of_near_product`). No partition function of another torus occurs. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.Ultra
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 BoxBridge
open YangMills.Transfer YangMills.Transfer.Slab YangMills.LocalBox
open scoped InnerProductSpace ComplexConjugate

/-! ## Kernels -/

section Kernel
variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

theorem kpow_nonneg {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (q : SConfigG G S × SConfigG G S) : 0 ≤ kpowG G β m q := by
  rw [← slabKer_one hβ m]
  unfold slabKerG
  exact integral_nonneg fun z => mul_nonneg zero_le_one (slabWeight_nonneg β _ _)

/-- An observable of the first and the last slice. -/
def ends {m : ℕ} (F : SConfigG G S × SConfigG G S → ℝ) (x : SlabObs G S m) : ℝ := F (x.1 0, x.1 (Fin.last (m + 1)))

theorem measurable_ends {m : ℕ} {F : SConfigG G S × SConfigG G S → ℝ} (hF : Measurable F) :
    Measurable (ends (m := m) F) :=
  hF.comp (((measurable_pi_apply _).comp measurable_fst).prodMk ((measurable_pi_apply _).comp measurable_fst))

theorem slabKer_ends {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (F : SConfigG G S × SConfigG G S → ℝ) (q : SConfigG G S × SConfigG G S) :
    slabKerG G β (ends (m := m) F) q = F q * kpowG G β m q := by
  rw [← slabKer_one hβ m]
  unfold slabKerG
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show F (path q.1 z.1 q.2 0, path q.1 z.1 q.2 (Fin.last _)) * _ = F q * (1 * _)
  rw [path_zero, path_last, one_mul]

/-- The quadratic form of a power of the transfer operator. -/
theorem kpow_form {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) {u : SConfigG G S → ℝ} (mu : Measurable u) (u0 : ∀ x, 0 ≤ u x)
    (u1 : ∀ x, u x ≤ 1) :
    ∫ q, u q.1 * kpowG G β m q * u q.2 ∂((sHaarG G (S := S)).prod (sHaarG G (S := S))) ≤
      ‖transferOpG G (S := S) hβ‖ ^ (m + 1) * ∫ x, u x ^ 2 ∂(sHaarG G (S := S)) := by
  let uc : SConfigG G S → ℂ := fun x => (u x : ℂ)
  have nu : ∀ x, ‖uc x‖ ≤ 1 := fun x => by simp only [uc]; rw [Complex.norm_real, Real.norm_of_nonneg (u0 x)]; exact u1 x
  have hu : MemLp uc 2 (sHaarG G (S := S)) :=
    MemLp.of_bound (Complex.measurable_ofReal.comp mu).aestronglyMeasurable 1 (Eventually.of_forall nu)
  let v : SliceHilbertG G S := hu.toLp uc
  have hv : ⇑v =ᵐ[sHaarG G (S := S)] uc := hu.coeFn_toLp
  have mk := measurable_kpow (G := G) (S := S) β m
  have iT : Integrable (fun q : SConfigG G S × SConfigG G S => u q.1 * kpowG G β m q * u q.2)
      ((sHaarG G (S := S)).prod (sHaarG G (S := S))) :=
    Integrable.of_bound (((mu.comp measurable_fst).mul mk).mul (mu.comp measurable_snd)).aestronglyMeasurable 1
      (Eventually.of_forall fun q => by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (u0 _) (kpow_nonneg hβ m q)) (u0 _))]
        exact mul_le_one₀ (mul_le_one₀ (u1 _) (kpow_nonneg hβ m q) ((le_abs_self _).trans (abs_kpow_le hβ m q))) (u0 _) (u1 _))
  have e1 : ⟪v, (transferOpG G (S := S) hβ ^ (m + 1)) v⟫_ℂ =
      ((∫ q, u q.1 * kpowG G β m q * u q.2 ∂((sHaarG G (S := S)).prod (sHaarG G (S := S))) : ℝ) : ℂ) := by
    rw [integral_prod _ iT, MeasureTheory.L2.inner_def, ← integral_complex_ofReal, transferOp_pow hβ m]
    refine integral_congr_ae ?_
    filter_upwards [hv, coeFn_kOp mk (abs_kpow_le hβ m) v] with x a b
    rw [RCLike.inner_apply', a, b]
    unfold applyK
    have c : ∫ y, (kpowG G β m (x, y) : ℂ) * v y ∂(sHaarG G (S := S)) =
        ((∫ y, kpowG G β m (x, y) * u y ∂(sHaarG G (S := S)) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [hv] with y hy
      rw [hy]; simp only [uc]; push_cast; ring
    rw [c, show (starRingEnd ℂ) (uc x) = (u x : ℂ) from Complex.conj_ofReal _, ← Complex.ofReal_mul]
    congr 1
    rw [← integral_const_mul]
    congr 1; funext y; ring
  have e2 : ‖v‖ ^ 2 = ∫ x, u x ^ 2 ∂(sHaarG G (S := S)) := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
    rw [MeasureTheory.L2.inner_def] at h
    have h' : ∫ x, ⟪v x, v x⟫_ℂ ∂(sHaarG G (S := S)) = ((∫ x, u x ^ 2 ∂(sHaarG G (S := S)) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [hv] with x a
      rw [a, inner_self_eq_norm_sq_to_K]
      simp only [uc]
      rw [Complex.norm_real, Real.norm_of_nonneg (u0 x)]; push_cast; rfl
    rw [h'] at h
    apply Complex.ofReal_injective
    rw [h]; push_cast; rfl
  have h3 : ‖⟪v, (transferOpG G (S := S) hβ ^ (m + 1)) v⟫_ℂ‖ ≤ ‖transferOpG G (S := S) hβ‖ ^ (m + 1) * ‖v‖ ^ 2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    calc _ ≤ ‖v‖ * (‖transferOpG G (S := S) hβ‖ ^ (m + 1) * ‖v‖) := by
          refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right (norm_pow_le' _ (Nat.succ_pos m)) (norm_nonneg _)
      _ = _ := by ring
  rw [e1, Complex.norm_real, e2] at h3
  exact (le_abs_self _).trans h3

end Kernel

/-! ## One torus -/

section Torus
variable {g : GaugeGroup} {l : ℕ+} (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

/-- The spatial links at time `a`. -/
def slice (a : ZMod l.val) (V : Configuration g l) : SConfigG (toUGroup g) (Sl l) :=
  fun e => imageEquiv g (V (at' l a e.1, e.2.castSucc))

theorem measurable_slice (a : ZMod l.val) : Measurable (slice (g := g) a) :=
  measurable_pi_lambda _ fun _ => (continuous_imageEquiv g).measurable.comp (measurable_pi_apply _)

/-- **The joint law of two slices** at distance `h` on a torus of side `2 h`. -/
theorem integral_two_slices {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hl : l.val = 2 * (m + 1))
    {F : SConfigG (toUGroup g) (Sl l) × SConfigG (toUGroup g) (Sl l) → ℝ} (hF : Measurable F) (h1 : ∀ q, |F q| ≤ 1) :
    Zl g l haar β * ∫ V, F (slice 0 V, slice ((m + 1 : ℕ) : ZMod l.val) V) ∂wilsonLaw g l β haar =
      ∫ q, F q * kpowG (toUGroup g) β m q ^ 2
        ∂((sHaarG (toUGroup g) (S := Sl l)).prod (sHaarG (toUGroup g) (S := Sl l))) := by
  obtain ⟨ι, b, μ, -, -, -⟩ := YangMillsMassGap.EigenBasis.exists_pos_eigen_hilbertBasis
    (Tr g l hβ) (transferOp_isCompactOperator hβ) (transferOp_isPositive hβ)
  have mE : Measurable fun x : SlabObs (toUGroup g) (Sl l) m => (ends F x : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_ends hF)
  have bE : ∀ x : SlabObs (toUGroup g) (Sl l) m, ‖(ends F x : ℂ)‖ ≤ 1 := fun x => by rw [Complex.norm_real]; exact h1 _
  have t1 := hasSum_trace_read haar hβ (r := m) (m := m) (by omega) mE bE 0 b
  have t2 := hasSum_trace_slab (r := m) hβ (Complex.measurable_re.comp mE) (abs_re_le_of bE) b
  have t3 := hasSum_trace_slab (r := m) hβ (Complex.measurable_im.comp mE) (abs_im_le_of bE) b
  have t4 := t1.unique ((t2.add (t3.mul_left Complex.I)).congr_fun fun i => by
    show ⟪b i, (Tr g l hβ ^ (m + 1)) (slabOp hβ _ _ (b i) + Complex.I • slabOp hβ _ _ (b i))⟫_ℂ = _
    rw [map_add, map_smul, inner_add_right, inner_smul_right])
  have z : ∀ q, slabKerG (toUGroup g) β (Complex.im ∘ fun x : SlabObs (toUGroup g) (Sl l) m => (ends F x : ℂ)) q = 0 :=
    fun q => by
      have : (Complex.im ∘ fun x : SlabObs (toUGroup g) (Sl l) m => (ends F x : ℂ)) = fun _ => 0 :=
        funext fun x => Complex.ofReal_im _
      rw [this]; unfold slabKerG; simp
  have r : (Complex.re ∘ fun x : SlabObs (toUGroup g) (Sl l) m => (ends F x : ℂ)) = ends F :=
    funext fun x => Complex.ofReal_re _
  simp_rw [z] at t4
  rw [r] at t4
  simp only [zero_mul, integral_zero, Complex.ofReal_zero, mul_zero, add_zero] at t4
  have e : ∀ V : Configuration g l, ends F (read m 0 V) = F (slice 0 V, slice ((m + 1 : ℕ) : ZMod l.val) V) := fun V => by
    show F (_, _) = _
    congr 1
    refine Prod.ext ?_ ?_
    · funext e
      show imageEquiv g (V (at' l (0 + ((0 : ℕ) : ZMod l.val)) e.1, _)) = _
      rw [Nat.cast_zero, add_zero]; rfl
    · funext e
      show imageEquiv g (V (at' l (0 + ((m + 1 : ℕ) : ZMod l.val)) e.1, _)) = _
      rw [zero_add]; rfl
  simp_rw [e] at t4
  rw [integral_complex_ofReal, ← Complex.ofReal_mul] at t4
  rw [Complex.ofReal_injective t4]
  have mk := measurable_kpow (G := toUGroup g) (S := Sl l) β m
  have iF : Integrable (fun q => F q * kpowG (toUGroup g) β m q ^ 2)
      ((sHaarG (toUGroup g) (S := Sl l)).prod (sHaarG (toUGroup g) (S := Sl l))) :=
    Integrable.of_bound (hF.mul (mk.pow_const 2)).aestronglyMeasurable 1 (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_one₀ (h1 q) (by positivity) (pow_le_one₀ (abs_nonneg _) (abs_kpow_le hβ m q)))
  rw [integral_prod _ iF]
  congr 1; funext x; congr 1; funext y
  rw [slabKer_ends hβ, kpow_symm hβ m y x]; ring

/-- **The thermal excess from closeness to a product.** -/
theorem partition_le_of_near_product {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hl : l.val = 2 * (m + 1)) {η : ℝ} (hη : η ≤ 1)
    (tv : ∀ F : SConfigG (toUGroup g) (Sl l) × SConfigG (toUGroup g) (Sl l) → ℝ, Measurable F → (∀ q, |F q| ≤ 1) →
      |(∫ V, F (slice 0 V, slice ((m + 1 : ℕ) : ZMod l.val) V) ∂wilsonLaw g l β haar) -
        ∫ U, (∫ V, F (slice 0 U, slice ((m + 1 : ℕ) : ZMod l.val) V) ∂wilsonLaw g l β haar) ∂wilsonLaw g l β haar| ≤ η) :
    (1 - η) ^ 2 * Zl g l haar β ≤ ‖Tr g l hβ‖ ^ l.val := by
  have Z0 : 0 < Zl g l haar β := partitionFunction_pos haar hβ _
  set ν := sHaarG (toUGroup g) (S := Sl l) with hν
  have mk := measurable_kpow (G := toUGroup g) (S := Sl l) β m
  have k2 : ∀ q : SConfigG (toUGroup g) (Sl l) × SConfigG (toUGroup g) (Sl l), |kpowG (toUGroup g) β m q ^ 2| ≤ 1 := fun q => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_kpow_le hβ m q)
  let k : SConfigG (toUGroup g) (Sl l) → ℝ := fun x => ∫ y, kpowG (toUGroup g) β m (x, y) ^ 2 ∂ν
  have mk' : Measurable k := ((mk.pow_const 2).stronglyMeasurable.integral_prod_right').measurable
  have k1 : ∀ x, |k x| ≤ 1 := fun x => by
    have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun y => kpowG (toUGroup g) β m (x, y) ^ 2) (C := 1)
      (Eventually.of_forall fun y => k2 (x, y))
    simpa using this
  have iB : ∀ {F : SConfigG (toUGroup g) (Sl l) × SConfigG (toUGroup g) (Sl l) → ℝ}, Measurable F → (∀ q, |F q| ≤ 1) →
      Integrable F (ν.prod ν) := fun mF hF => Integrable.of_bound mF.aestronglyMeasurable 1 (Eventually.of_forall hF)
  have m1 : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun ha hb => by
    rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) hb
  have pair := fun F hF h1 => integral_two_slices haar hβ hl (F := F) hF h1
  -- the two marginals
  have left : ∀ f : SConfigG (toUGroup g) (Sl l) → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
      Zl g l haar β * ∫ V, f (slice 0 V) ∂wilsonLaw g l β haar = ∫ x, f x * k x ∂ν := fun f mf hf => by
    rw [pair (fun q => f q.1) (mf.comp measurable_fst) fun q => hf _,
      integral_prod _ (iB (F := fun q => f q.1 * kpowG (toUGroup g) β m q ^ 2) ((mf.comp measurable_fst).mul (mk.pow_const 2))
        fun q => m1 (hf _) (k2 q))]
    congr 1; funext x
    exact integral_const_mul (f x) fun y => kpowG (toUGroup g) β m (x, y) ^ 2
  have right : ∀ f : SConfigG (toUGroup g) (Sl l) → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
      Zl g l haar β * ∫ V, f (slice ((m + 1 : ℕ) : ZMod l.val) V) ∂wilsonLaw g l β haar = ∫ x, f x * k x ∂ν := fun f mf hf => by
    rw [pair (fun q => f q.2) (mf.comp measurable_snd) fun q => hf _,
      integral_prod_symm _ (iB (F := fun q => f q.2 * kpowG (toUGroup g) β m q ^ 2) ((mf.comp measurable_snd).mul (mk.pow_const 2))
        fun q => m1 (hf _) (k2 q))]
    congr 1; funext y
    dsimp only
    rw [integral_const_mul]
    congr 2; funext x; rw [kpow_symm hβ m]
  have hZ : Zl g l haar β = ∫ x, k x ∂ν := by
    haveI := YangMills.Sanity.wilsonLaw_isProbability l β haar
    have h1 := left (fun _ => 1) measurable_const fun _ => by simp
    simpa using h1
  have form : ∀ u : SConfigG (toUGroup g) (Sl l) → ℝ, Measurable u → (∀ x, 0 ≤ u x) → (∀ x, u x ≤ 1) →
      ∫ q, u q.1 * kpowG (toUGroup g) β m q * u q.2 ∂(ν.prod ν) ≤ ‖Tr g l hβ‖ ^ (m + 1) * ∫ x, u x ^ 2 ∂ν :=
    fun u mu u0 u1 => kpow_form hβ m mu u0 u1
  have key := trace_le_of_near_product (ν := ν) mk (kpow_nonneg hβ m) (fun q => (le_abs_self _).trans (abs_kpow_le hβ m q))
    (k := k) (fun _ => rfl) hZ Z0 form hη fun F mF hF => ?_
  · rwa [← pow_mul, mul_comm (m + 1) 2, ← hl] at key
  · have a := tv F mF hF
    have p1 : ∫ V, F (slice 0 V, slice ((m + 1 : ℕ) : ZMod l.val) V) ∂wilsonLaw g l β haar =
        (∫ q, F q * kpowG (toUGroup g) β m q ^ 2 ∂(ν.prod ν)) / Zl g l haar β := by
      rw [← pair F mF hF]; field_simp
    let G : SConfigG (toUGroup g) (Sl l) → ℝ := fun x =>
      ∫ V, F (x, slice ((m + 1 : ℕ) : ZMod l.val) V) ∂wilsonLaw g l β haar
    have hG : ∀ x, G x = (∫ y, F (x, y) * k y ∂ν) / Zl g l haar β := fun x => by
      rw [← right (fun y => F (x, y)) (mF.comp measurable_prodMk_left) fun y => hF _]; simp only [G]; field_simp
    haveI := YangMills.Sanity.wilsonLaw_isProbability l β haar
    have G1 : ∀ x, |G x| ≤ 1 := fun x => by
      have := norm_integral_le_of_norm_le_const (μ := wilsonLaw g l β haar)
        (f := fun V => F (x, slice ((m + 1 : ℕ) : ZMod l.val) V)) (C := 1) (Eventually.of_forall fun V => hF _)
      rw [Real.norm_eq_abs, probReal_univ, mul_one] at this
      exact this
    have mG : Measurable G := by
      have : G = fun x => (∫ y, F (x, y) * k y ∂ν) / Zl g l haar β := funext hG
      rw [this]
      exact ((mF.mul (mk'.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable.div_const _
    have p2 : ∫ U, G (slice 0 U) ∂wilsonLaw g l β haar = (∫ q, F q * (k q.1 * k q.2) ∂(ν.prod ν)) / Zl g l haar β ^ 2 := by
      have h := left G mG G1
      have e : ∫ q, F q * (k q.1 * k q.2) ∂(ν.prod ν) = Zl g l haar β * ∫ x, G x * k x ∂ν := by
        rw [integral_prod _ (iB (F := fun q => F q * (k q.1 * k q.2)) (mF.mul ((mk'.comp measurable_fst).mul (mk'.comp measurable_snd))) fun q =>
          m1 (hF q) (m1 (k1 _) (k1 _))), ← integral_const_mul]
        congr 1; funext x
        rw [hG]
        have : ∫ y, F (x, y) * (k x * k y) ∂ν = k x * ∫ y, F (x, y) * k y ∂ν := by
          rw [← integral_const_mul]; congr 1; funext y; ring
        dsimp only
        rw [this]; field_simp
      rw [e, ← h]; field_simp
    rw [p1] at a
    rw [← p2]
    exact a

end Torus
end YangMills.Ultra

#print axioms YangMills.Ultra.partition_le_of_near_product
