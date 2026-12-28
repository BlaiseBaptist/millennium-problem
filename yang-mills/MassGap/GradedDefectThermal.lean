import MassGap.GradedDefectBlock

/-! # The thermal excess of a block

**The mass gap is not proved.** `A` is a set of slices. Condition the Wilson law on "all slices lie in `A`". If the slices at times `a`
and `a + l / 2` are then independent up to `η` in total variation, the trace of `S ^ l` is at most `‖S‖ ^ l / (1 - η)²`, with `S` the block
operator (`block_trace_le`). So every block has one top state (`exists_gapped_block`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.Defect
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 BoxBridge
open YangMills.Transfer YangMills.Transfer.Slab YangMills.LocalBox YangMills.Ultra Clustering
open scoped InnerProductSpace ComplexConjugate

/-! ## The affinity bound for a pair of random slices -/

section Abstract
variable {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω] {ν : Measure Y} [IsProbabilityMeasure ν] {Q : Measure Ω}
  [IsProbabilityMeasure Q] {s t : Ω → Y}

/-- `partition_le_of_near_product`, for any pair with joint density `K² / Z`. -/
theorem pair_trace_le (ms : Measurable s) (mt : Measurable t) {K : Y × Y → ℝ} (mk : Measurable K) (K0 : ∀ q, 0 ≤ K q)
    (K1 : ∀ q, K q ≤ 1) (sym : ∀ x y, K (x, y) = K (y, x)) {Z : ℝ} (Z0 : 0 < Z)
    (pair : ∀ F : Y × Y → ℝ, Measurable F → (∀ q, |F q| ≤ 1) → Z * ∫ V, F (s V, t V) ∂Q = ∫ q, F q * K q ^ 2 ∂(ν.prod ν))
    {M η : ℝ} (form : ∀ u : Y → ℝ, Measurable u → (∀ x, 0 ≤ u x) → (∀ x, u x ≤ 1) →
      ∫ q, u q.1 * K q * u q.2 ∂(ν.prod ν) ≤ M * ∫ x, u x ^ 2 ∂ν) (hη : η ≤ 1)
    (tv : ∀ F : Y × Y → ℝ, Measurable F → (∀ q, |F q| ≤ 1) →
      |(∫ V, F (s V, t V) ∂Q) - ∫ U, (∫ V, F (s U, t V) ∂Q) ∂Q| ≤ η) : (1 - η) ^ 2 * Z ≤ M ^ 2 := by
  have k2 : ∀ q, |K q ^ 2| ≤ 1 := fun q => by
    rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (K0 q) (K1 q)
  let k : Y → ℝ := fun x => ∫ y, K (x, y) ^ 2 ∂ν
  have mk' : Measurable k := ((mk.pow_const 2).stronglyMeasurable.integral_prod_right').measurable
  have k1 : ∀ x, |k x| ≤ 1 := fun x => by
    have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun y => K (x, y) ^ 2) (C := 1)
      (Eventually.of_forall fun y => k2 (x, y))
    simpa using this
  have iB : ∀ {F : Y × Y → ℝ}, Measurable F → (∀ q, |F q| ≤ 1) → Integrable F (ν.prod ν) := fun mF hF =>
    Integrable.of_bound mF.aestronglyMeasurable 1 (Eventually.of_forall hF)
  have m1 : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun ha hb => by
    rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) hb
  have left : ∀ f : Y → ℝ, Measurable f → (∀ x, |f x| ≤ 1) → Z * ∫ V, f (s V) ∂Q = ∫ x, f x * k x ∂ν := fun f mf hf => by
    rw [pair (fun q => f q.1) (mf.comp measurable_fst) fun q => hf _,
      integral_prod _ (iB (F := fun q => f q.1 * K q ^ 2) ((mf.comp measurable_fst).mul (mk.pow_const 2)) fun q => m1 (hf _) (k2 q))]
    congr 1; funext x
    exact integral_const_mul (f x) fun y => K (x, y) ^ 2
  have right : ∀ f : Y → ℝ, Measurable f → (∀ x, |f x| ≤ 1) → Z * ∫ V, f (t V) ∂Q = ∫ x, f x * k x ∂ν := fun f mf hf => by
    rw [pair (fun q => f q.2) (mf.comp measurable_snd) fun q => hf _,
      integral_prod_symm _ (iB (F := fun q => f q.2 * K q ^ 2) ((mf.comp measurable_snd).mul (mk.pow_const 2)) fun q => m1 (hf _) (k2 q))]
    congr 1; funext y
    dsimp only
    rw [integral_const_mul]
    congr 2; funext x; rw [sym]
  have hZ : Z = ∫ x, k x ∂ν := by
    have h1 := left (fun _ => 1) measurable_const fun _ => by simp
    simpa using h1
  refine trace_le_of_near_product (ν := ν) mk K0 K1 (k := k) (fun _ => rfl) hZ Z0 form hη fun F mF hF => ?_
  have a := tv F mF hF
  have p1 : ∫ V, F (s V, t V) ∂Q = (∫ q, F q * K q ^ 2 ∂(ν.prod ν)) / Z := by
    rw [← pair F mF hF]; field_simp
  let G : Y → ℝ := fun x => ∫ V, F (x, t V) ∂Q
  have hG : ∀ x, G x = (∫ y, F (x, y) * k y ∂ν) / Z := fun x => by
    rw [← right (fun y => F (x, y)) (mF.comp measurable_prodMk_left) fun y => hF _]; simp only [G]; field_simp
  have G1 : ∀ x, |G x| ≤ 1 := fun x => by
    have := norm_integral_le_of_norm_le_const (μ := Q) (f := fun V => F (x, t V)) (C := 1) (Eventually.of_forall fun V => hF _)
    rw [Real.norm_eq_abs, probReal_univ, mul_one] at this
    exact this
  have mG : Measurable G := by
    have : G = fun x => (∫ y, F (x, y) * k y ∂ν) / Z := funext hG
    rw [this]
    exact ((mF.mul (mk'.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable.div_const _
  have p2 : ∫ U, G (s U) ∂Q = (∫ q, F q * (k q.1 * k q.2) ∂(ν.prod ν)) / Z ^ 2 := by
    have h := left G mG G1
    have e : ∫ q, F q * (k q.1 * k q.2) ∂(ν.prod ν) = Z * ∫ x, G x * k x ∂ν := by
      rw [integral_prod _ (iB (F := fun q => F q * (k q.1 * k q.2)) (mF.mul ((mk'.comp measurable_fst).mul (mk'.comp measurable_snd)))
        fun q => m1 (hF q) (m1 (k1 _) (k1 _))), ← integral_const_mul]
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

end Abstract

/-! ## Kernels of cut slabs -/

section Kernel
variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {A : Set (SConfigG G S)}

/-- The kernel of `S ^ (m + 1)`. -/
def cutKer (G : YangMillsMassGap.G5A.UGroup d) {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] (A : Set (SConfigG G S)) (β : ℝ) (m : ℕ) :
    SConfigG G S × SConfigG G S → ℝ := slabKerG G β (winR A m)

theorem cutKer_nonneg (β : ℝ) (m : ℕ) (q : SConfigG G S × SConfigG G S) : 0 ≤ cutKer G A β m q :=
  integral_nonneg fun _ => mul_nonneg (winR_nonneg _ _) (slabWeight_nonneg β _ _)

theorem cutKer_symm (hA : MeasurableSet A) (β : ℝ) (m : ℕ) (x y : SConfigG G S) : cutKer G A β m (x, y) = cutKer G A β m (y, x) := by
  unfold cutKer
  rw [← slabKer_reflect β (measurable_winR hA m)]
  congr 1; funext z; exact winR_theta z

/-- The quadratic form of a kernel operator. -/
theorem kernel_form {k : SConfigG G S × SConfigG G S → ℝ} (mk : Measurable k) (k0 : ∀ q, 0 ≤ k q) (k1 : ∀ q, |k q| ≤ 1)
    {u : SConfigG G S → ℝ} (mu : Measurable u) (u0 : ∀ x, 0 ≤ u x) (u1 : ∀ x, u x ≤ 1) :
    ∫ q, u q.1 * k q * u q.2 ∂((sHaarG G (S := S)).prod (sHaarG G (S := S))) ≤ ‖kOp mk k1‖ * ∫ x, u x ^ 2 ∂(sHaarG G (S := S)) := by
  let uc : SConfigG G S → ℂ := fun x => (u x : ℂ)
  have nu : ∀ x, ‖uc x‖ ≤ 1 := fun x => by simp only [uc]; rw [Complex.norm_real, Real.norm_of_nonneg (u0 x)]; exact u1 x
  have hu : MemLp uc 2 (sHaarG G (S := S)) :=
    MemLp.of_bound (Complex.measurable_ofReal.comp mu).aestronglyMeasurable 1 (Eventually.of_forall nu)
  let v : SliceHilbertG G S := hu.toLp uc
  have hv : ⇑v =ᵐ[sHaarG G (S := S)] uc := hu.coeFn_toLp
  have iT : Integrable (fun q : SConfigG G S × SConfigG G S => u q.1 * k q * u q.2)
      ((sHaarG G (S := S)).prod (sHaarG G (S := S))) :=
    Integrable.of_bound (((mu.comp measurable_fst).mul mk).mul (mu.comp measurable_snd)).aestronglyMeasurable 1
      (Eventually.of_forall fun q => by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (u0 _) (k0 q)) (u0 _))]
        exact mul_le_one₀ (mul_le_one₀ (u1 _) (k0 q) ((le_abs_self _).trans (k1 q))) (u0 _) (u1 _))
  have e1 : ⟪v, kOp mk k1 v⟫_ℂ = ((∫ q, u q.1 * k q * u q.2 ∂((sHaarG G (S := S)).prod (sHaarG G (S := S))) : ℝ) : ℂ) := by
    rw [integral_prod _ iT, MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hv, coeFn_kOp mk k1 v] with x a b
    rw [RCLike.inner_apply', a, b]
    unfold applyK
    have c : ∫ y, (k (x, y) : ℂ) * v y ∂(sHaarG G (S := S)) = ((∫ y, k (x, y) * u y ∂(sHaarG G (S := S)) : ℝ) : ℂ) := by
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
  have h3 : ‖⟪v, kOp mk k1 v⟫_ℂ‖ ≤ ‖kOp mk k1‖ * ‖v‖ ^ 2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    calc _ ≤ ‖v‖ * (‖kOp mk k1‖ * ‖v‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = _ := by ring
  rw [e1, Complex.norm_real, e2] at h3
  exact (le_abs_self _).trans h3

theorem slabKer_cut_ends {β : ℝ} (m : ℕ) (F : SConfigG G S × SConfigG G S → ℝ) (q : SConfigG G S × SConfigG G S) :
    slabKerG G β (fun x : SlabObs G S m => winR A m x * ends F x) q = F q * cutKer G A β m q := by
  unfold cutKer slabKerG
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show winR A m _ * F (path q.1 z.1 q.2 0, path q.1 z.1 q.2 (Fin.last _)) * _ = F q * (winR A m _ * _)
  rw [path_zero, path_last]; ring

end Kernel

/-! ## One torus -/

section Torus
variable {g : GaugeGroup} {l : ℕ+} (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
  {A : Set (SConfigG (toUGroup g) (Sl l))}

/-- **The joint law of two opposite slices in a block.** -/
theorem integral_two_slices_cut {β : ℝ} (hβ : 0 ≤ β) (hA : MeasurableSet A) {m : ℕ} (hm : 1 ≤ m) (hl : l.val = 2 * (m + 1))
    {F : SConfigG (toUGroup g) (Sl l) × SConfigG (toUGroup g) (Sl l) → ℝ} (hF : Measurable F) (h1 : ∀ q, |F q| ≤ 1) (a : ZMod l.val) :
    Zl g l haar β * ∫ V in allIn A, F (slice a V, slice (a + ((m + 1 : ℕ) : ZMod l.val)) V) ∂wilsonLaw g l β haar =
      ∫ q, F q * cutKer (toUGroup g) A β m q ^ 2 ∂((sHaarG (toUGroup g) (S := Sl l)).prod (sHaarG (toUGroup g) (S := Sl l))) := by
  obtain ⟨ι, b, μ, -, -, hb⟩ := YangMillsMassGap.EigenBasis.exists_pos_eigen_hilbertBasis
    (block (G := toUGroup g) hβ hA) (block_isCompact hβ hA) (block_isPositive hβ hA)
  have mE : Measurable fun x : SlabObs (toUGroup g) (Sl l) m => (ends F x : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_ends hF)
  have bE : ∀ x : SlabObs (toUGroup g) (Sl l) m, ‖(ends F x : ℂ)‖ ≤ 1 := fun x => by rw [Complex.norm_real]; exact h1 _
  have t1 := hasSum_trace_cut haar hβ hA (r := m) (m := m) hm (by omega) mE bE a b hb
  have mW := measurable_winR (G := toUGroup g) (S := Sl l) hA m
  have mG : Measurable fun x : SlabObs (toUGroup g) (Sl l) m => winR A m x * ends F x := mW.mul (measurable_ends hF)
  have bG : ∀ x : SlabObs (toUGroup g) (Sl l) m, |winR A m x * ends F x| ≤ 1 := fun x => by
    rw [abs_mul]; exact mul_le_one₀ (abs_winR_le m x) (abs_nonneg _) (h1 _)
  have e2 : cutOp hβ hA mE bE = slabOp hβ mG bG := slabOpC_ofReal hβ (fun x => by simp [cut]) _ _ _ _
  have t2 := hasSum_inner_kOp b (measurable_slabKer β mW) (measurable_slabKer β mG) (abs_slabKer_le hβ (abs_winR_le m))
    (abs_slabKer_le hβ bG)
  have sy : ∀ x y, ⟪(block (G := toUGroup g) hβ hA ^ (m + 1)) x, y⟫_ℂ = ⟪x, (block (G := toUGroup g) hβ hA ^ (m + 1)) y⟫_ℂ := fun x y =>
    isSymmetric_pow (block_isPositive hβ hA).isSymmetric (m + 1) x y
  have t4 := t1.unique (t2.congr_fun fun i => by
    show ⟪b i, (block (G := toUGroup g) hβ hA ^ (m + 1)) (cutOp hβ hA mE bE (b i))⟫_ℂ = _
    rw [← sy, e2, block_pow_real]; rfl)
  have e : ∀ V : Configuration g l, (allIn A).indicator (fun _ => (1 : ℂ)) V * (ends F (read m a V) : ℂ) =
      (((allIn A).indicator (fun V => F (slice a V, slice (a + ((m + 1 : ℕ) : ZMod l.val)) V)) V : ℝ) : ℂ) := fun V => by
    have : ends F (read m a V) = F (slice a V, slice (a + ((m + 1 : ℕ) : ZMod l.val)) V) := by
      show F (_, _) = _
      congr 1
      refine Prod.ext ?_ rfl
      funext e
      show imageEquiv g (V (at' l (a + ((0 : ℕ) : ZMod l.val)) e.1, _)) = _
      rw [Nat.cast_zero, add_zero]; rfl
    rw [this]
    by_cases hV : V ∈ allIn (g := g) (l := l) A <;> simp [hV]
  simp_rw [e] at t4
  rw [integral_complex_ofReal, ← Complex.ofReal_mul, integral_indicator (measurableSet_allIn hA)] at t4
  rw [Complex.ofReal_injective t4]
  have mk : Measurable (cutKer (toUGroup g) A β m) := measurable_slabKer β mW
  have kk : ∀ q, |cutKer (toUGroup g) A β m q| ≤ 1 := abs_slabKer_le hβ (abs_winR_le m)
  have iF : Integrable (fun q => F q * cutKer (toUGroup g) A β m q ^ 2)
      ((sHaarG (toUGroup g) (S := Sl l)).prod (sHaarG (toUGroup g) (S := Sl l))) :=
    Integrable.of_bound (hF.mul (mk.pow_const 2)).aestronglyMeasurable 1 (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_one₀ (h1 q) (by positivity) (pow_le_one₀ (abs_nonneg _) (kk q)))
  rw [integral_prod _ iF]
  congr 1; funext x; congr 1; funext y
  rw [slabKer_cut_ends]; show cutKer (toUGroup g) A β m (x, y) * _ = _; ring

/-- The probability of the block. -/
def mass (β : ℝ) (A : Set (SConfigG (toUGroup g) (Sl l))) : ℝ := (wilsonLaw g l β haar).real (allIn A)

/-- The law conditioned on the block. -/
def blockLaw (β : ℝ) (A : Set (SConfigG (toUGroup g) (Sl l))) : Measure (Configuration g l) :=
  ProbabilityTheory.cond (wilsonLaw g l β haar) (allIn A)

theorem integral_blockLaw (β : ℝ) (f : Configuration g l → ℝ) :
    ∫ V, f V ∂blockLaw haar β A = (mass haar β A)⁻¹ * ∫ V in allIn A, f V ∂wilsonLaw g l β haar := by
  unfold blockLaw ProbabilityTheory.cond mass
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]; rfl

/-- **The trace of a block**, from closeness to a product. -/
theorem block_trace_le {β : ℝ} (hβ : 0 ≤ β) (hA : MeasurableSet A) (pA : 0 < mass haar β A) {m : ℕ} (hm : 1 ≤ m)
    (hl : l.val = 2 * (m + 1)) (a : ZMod l.val) {η : ℝ} (hη : η ≤ 1)
    (tv : ∀ F : SConfigG (toUGroup g) (Sl l) × SConfigG (toUGroup g) (Sl l) → ℝ, Measurable F → (∀ q, |F q| ≤ 1) →
      |(∫ V, F (slice a V, slice (a + ((m + 1 : ℕ) : ZMod l.val)) V) ∂blockLaw haar β A) -
        ∫ U, (∫ V, F (slice a U, slice (a + ((m + 1 : ℕ) : ZMod l.val)) V) ∂blockLaw haar β A) ∂blockLaw haar β A| ≤ η) :
    (1 - η) ^ 2 * (Zl g l haar β * mass haar β A) ≤ ‖block (G := toUGroup g) hβ hA‖ ^ l.val := by
  haveI := YangMills.Sanity.wilsonLaw_isProbability l β haar
  have h0 : wilsonLaw g l β haar (allIn A) ≠ 0 := fun h => by
    simp [mass, Measure.real, h] at pA
  haveI : IsProbabilityMeasure (blockLaw haar β A) := ProbabilityTheory.cond_isProbabilityMeasure h0
  have Z0 : 0 < Zl g l haar β := partitionFunction_pos haar hβ _
  have mW := measurable_winR (G := toUGroup g) (S := Sl l) hA m
  have mk : Measurable (cutKer (toUGroup g) A β m) := measurable_slabKer β mW
  have kk : ∀ q, |cutKer (toUGroup g) A β m q| ≤ 1 := abs_slabKer_le hβ (abs_winR_le m)
  have nb : ‖kOp mk kk‖ ≤ ‖block (G := toUGroup g) hβ hA‖ ^ (m + 1) := by
    have : kOp mk kk = block (G := toUGroup g) hβ hA ^ (m + 1) := (block_pow_real hβ hA m).symm
    rw [this]; exact norm_pow_le' _ (Nat.succ_pos m)
  have key := pair_trace_le (Q := blockLaw haar β A) (ν := sHaarG (toUGroup g) (S := Sl l)) (measurable_slice a)
    (measurable_slice (a + ((m + 1 : ℕ) : ZMod l.val))) mk (cutKer_nonneg β m) (fun q => (le_abs_self _).trans (kk q))
    (cutKer_symm hA β m) (mul_pos Z0 pA) (fun F mF hF => by
      rw [integral_blockLaw, ← integral_two_slices_cut haar hβ hA hm hl mF hF a]
      field_simp)
    (M := ‖block (G := toUGroup g) hβ hA‖ ^ (m + 1))
    (fun u mu u0 u1 => (kernel_form mk (cutKer_nonneg β m) kk mu u0 u1).trans
      (mul_le_mul_of_nonneg_right nb (integral_nonneg fun x => sq_nonneg _))) hη tv
  rwa [← pow_mul, mul_comm (m + 1) 2, ← hl] at key

/-- The trace of a power of the block. -/
theorem hasSum_block_pow {β : ℝ} (hβ : 0 ≤ β) (hA : MeasurableSet A) (h3 : 3 ≤ l.val) {ι : Type} (b : HilbertBasis ι ℂ (Slice g l))
    {μ : ι → ℝ} (hb : ∀ i, block hβ hA (b i) = (μ i : ℂ) • b i) :
    HasSum (fun i => μ i ^ l.val) (Zl g l haar β * mass haar β A) := by
  have h := hasSum_trace_cut haar hβ hA (r := l.val - 2) (m := 0) (by omega) (by omega)
    (measurable_const : Measurable fun _ : SlabObs (toUGroup g) (Sl l) 0 => (1 : ℂ)) (K := 1) (fun _ => by simp) 0 b hb
  refine Complex.hasSum_ofReal.1 (h.cast' (fun i => ?_) ?_)
  · have e : block hβ hA ^ (l.val - 2 + 1) * cutOp hβ hA (measurable_const : Measurable fun _ : SlabObs (toUGroup g) (Sl l) 0 => (1 : ℂ))
        (C := 1) (fun _ => by simp) = block hβ hA ^ l.val := by
      show block hβ hA ^ (l.val - 2 + 1) * block hβ hA = _
      rw [← pow_succ]; congr 1; omega
    rw [e, YangMillsMassGap.EigenBasis.pow_apply_eigen _ (hb i), inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  · push_cast
    congr 1
    simp_rw [mul_one]
    rw [integral_indicator (measurableSet_allIn hA)]
    simp [mass]

/-- The norm of an operator with an eigenbasis. -/
theorem norm_le_of_eigen {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T : E →L[ℂ] E}
    (sym : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ) (b : HilbertBasis ι ℂ E) {μ : ι → ℝ} (h0 : ∀ i, 0 ≤ μ i)
    (hb : ∀ i, T (b i) = (μ i : ℂ) • b i) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, μ i ≤ c) : ‖T‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have par : ∀ y : E, HasSum (fun i => ‖⟪b i, y⟫_ℂ‖ ^ 2) (‖y‖ ^ 2) := fun y => by
    have := Complex.hasSum_re (b.hasSum_inner_mul_inner y y)
    rw [inner_self_eq_norm_sq_to_K] at this
    refine this.cast' (fun i => ?_) (by norm_cast)
    rw [← inner_conj_symm y (b i), mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have h1 := hasSum_le (fun i => ?_) (par (T x)) ((par x).mul_left (c ^ 2))
  · rw [← mul_pow] at h1
    exact le_of_sq_le_sq h1 (by positivity)
  · rw [← sym, hb, inner_smul_left, norm_mul, Complex.conj_ofReal, Complex.norm_real, Real.norm_of_nonneg (h0 i), mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 i) (h i) 2) (sq_nonneg _)

/-- **One top state in the block**, and the thermal excess at length `l`. -/
theorem exists_gapped_block {β : ℝ} (hβ : 0 ≤ β) (hA : MeasurableSet A) (pA : 0 < mass haar β A) (h3 : 3 ≤ l.val) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (tr : Zl g l haar β * mass haar β A ≤ (1 + r ^ l.val) * ‖block (G := toUGroup g) hβ hA‖ ^ l.val) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (Slice g l)) (w : ι → ℝ) (i₀ : ι) (μ : ℝ), 0 < μ ∧
      Gapped b (((μ⁻¹ : ℝ) : ℂ) • block (G := toUGroup g) hβ hA) w i₀ 1 r ∧
      (∀ i, block (G := toUGroup g) hβ hA (b i) = ((μ * w i : ℝ) : ℂ) • b i) ∧
      HasSum (fun i => w i ^ l.val) (Zl g l haar β * mass haar β A / μ ^ l.val) ∧
      Zl g l haar β * mass haar β A / μ ^ l.val ≤ 1 + r ^ l.val := by
  obtain ⟨ι, b, μ, h0, hle, hb⟩ := YangMillsMassGap.EigenBasis.exists_pos_eigen_hilbertBasis
    (block (G := toUGroup g) hβ hA) (block_isCompact hβ hA) (block_isPositive hβ hA)
  have Z0 : 0 < Zl g l haar β := partitionFunction_pos haar hβ _
  have hs := hasSum_block_pow haar hβ hA h3 b hb
  have hpos : 0 < Zl g l haar β * mass haar β A := mul_pos Z0 pA
  -- the largest eigenvalue
  obtain ⟨i₁, hi₁⟩ : ∃ i, 0 < μ i := by
    by_contra hn
    push Not at hn
    have : (fun i => μ i ^ l.val) = fun _ => 0 := funext fun i => by
      rw [le_antisymm (hn i) (h0 i), zero_pow l.ne_zero]
    rw [this] at hs
    exact hpos.ne' (hasSum_zero.unique hs).symm
  obtain ⟨j, hj⟩ : ∃ j, ∀ i, μ i ≤ μ j := by
    have fin : {i | μ i₁ ^ l.val ≤ μ i ^ l.val}.Finite := by
      have h2 := hs.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds (pow_pos hi₁ l.val))
      rw [Filter.eventually_cofinite] at h2
      simpa only [not_lt] using h2
    obtain ⟨j, hj1, hj2⟩ := Set.exists_max_image _ μ fin ⟨i₁, le_refl (μ i₁ ^ l.val)⟩
    refine ⟨j, fun i => ?_⟩
    by_cases hi : μ i₁ ^ l.val ≤ μ i ^ l.val
    · exact hj2 i hi
    · exact ((lt_of_pow_lt_pow_left₀ _ (h0 i₁) (not_le.1 hi)).le).trans (hj2 i₁ (le_refl (μ i₁ ^ l.val)))
  have hj0 : 0 < μ j := hi₁.trans_le (hj i₁)
  have hn : ‖block (G := toUGroup g) hβ hA‖ ≤ μ j :=
    norm_le_of_eigen (fun x y => (block_isPositive hβ hA).isSymmetric x y) b h0 hb hj0.le hj
  have hw : HasSum (fun i => (μ i / μ j) ^ l.val) (Zl g l haar β * mass haar β A / μ j ^ l.val) := by
    simp_rw [div_pow]; exact hs.div_const _
  have hbd : Zl g l haar β * mass haar β A / μ j ^ l.val ≤ 1 + r ^ l.val := by
    rw [div_le_iff₀ (by positivity)]
    exact tr.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn _) (by positivity))
  refine ⟨ι, b, fun i => μ i / μ j, j, μ j, hj0, ⟨fun i => ?_, fun i => div_nonneg (h0 i) hj0.le,
    div_self hj0.ne', one_pos, fun i hi => ?_, hr0, hr1⟩, fun i => ?_, hw, hbd⟩
  · show (((μ j)⁻¹ : ℝ) : ℂ) • (block (G := toUGroup g) hβ hA (b i)) = _
    rw [hb i, smul_smul]
    congr 1
    push_cast; ring
  · classical
    have h1 := (sum_le_hasSum {j, i} (fun k _ => pow_nonneg (div_nonneg (h0 k) hj0.le) _) hw).trans hbd
    rw [Finset.sum_pair (Ne.symm hi), div_self hj0.ne', one_pow] at h1
    rw [mul_one]
    exact le_of_pow_le_pow_left₀ l.ne_zero hr0 (by linarith)
  · rw [hb i, mul_div_cancel₀ _ hj0.ne']

end Torus
end YangMills.Defect

#print axioms YangMills.Defect.block_trace_le
#print axioms YangMills.Defect.exists_gapped_block
