import MassGap.UltraSlabCore
import MassGap.UltraThermal
import MassGap.RefereeDefect
import MassGap.Reference

/-! # One slab: the box test as near independence of two slices

**The mass gap is not proved.** Take the torus with time length `h = 2 q` and cross-section `(2 h)³`, with its Wilson law.
`SlabIndep` says that its two slices at distance `q` are independent up to `η`, tested on functions of absolute value at most `1`.

* `defectAt_le_of_boxIndep`: then the defect of the box test is at most `4 log (1 / (1 - η))`. No other number enters;
* `boxIndep_of_defectAt`: conversely a defect at most `δ² / 2`, `δ ≤ 1`, gives `η ≤ 11 δ`;
* `OneSlab C Q η`: this at one physical size `Q`, at every large period, for infinitely many spacings. **OPEN**;
* `seedAlongCouplings_iff_oneSlab`: for each `0 < η ≤ 0.0142`, `SeedAlongCouplings` holds exactly if `OneSlab C Q η` holds for some `Q`.
  So the clause **restates the known form of the gap**. It is not weaker;
* `su2_massGapStrong_of_oneSlab`, `yangMillsMassGapStrong_of_oneSlab_or_localDecay`: the strong goal from the published theorem. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.UltraSlab
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 BoxBridge
open YangMills.Transfer YangMills.Transfer.Slab YangMills.Ultra
open scoped InnerProductSpace ComplexConjugate

/-! ## The Wilson law of a torus with time length `2 (m + 1)` -/

section Kernel
variable {d : ℕ} (G : YangMillsMassGap.G5A.UGroup d) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)]

/-- Configurations on the torus with time length `2 (m + 1)` and cross-section `S`. -/
abbrev Conf (m : ℕ) := GaugeConfig G (RTorus (m + (m + 2)) S)

variable {G S}

/-- The mean in the Wilson law of that torus. -/
def slabMean (β : ℝ) {m : ℕ} (f : Conf G S m → ℝ) : ℝ :=
  (∫ U, f U * boltz β U ∂(haarConfigG G (Site := RTorus (m + (m + 2)) S))) /
    ∫ U, boltz β U ∂(haarConfigG G (Site := RTorus (m + (m + 2)) S))

/-- The slice at time `m`. -/
def sliceA {m : ℕ} (U : Conf G S m) : SConfigG G S := sliceV U ((m : ℕ) : ZMod (m + (m + 2)))

/-- The slice at time `m + (m + 1)`, half the time length later. -/
def sliceB {m : ℕ} (U : Conf G S m) : SConfigG G S := sliceV U ((m + (m + 1) : ℕ) : ZMod (m + (m + 2)))

variable (G S) in
/-- **Two slices at half the time length are independent up to `η`**. -/
def SlabIndep (β : ℝ) (m : ℕ) (η : ℝ) : Prop :=
  ∀ F : SConfigG G S × SConfigG G S → ℝ, Measurable F → (∀ q, |F q| ≤ 1) →
    |slabMean β (fun U : Conf G S m => F (sliceA U, sliceB U)) -
      slabMean β fun U : Conf G S m => slabMean β fun V : Conf G S m => F (sliceA U, sliceB V)| ≤ η

theorem place_ends {m : ℕ} (F : SConfigG G S × SConfigG G S → ℝ) (U : Conf G S m) :
    placeG G m (ends F) (slicesG G U) = F (sliceA U, sliceB U) := by
  have e1 : ((m : ℕ) : ZMod (m + (m + 2))) = (Fin.natAdd m (0 : Fin (m + 2)) : Fin (m + (m + 2))) := by
    apply Fin.ext
    exact ZMod.val_natCast_of_lt (n := m + (m + 2)) (by omega)
  have e2 : ((m + (m + 1) : ℕ) : ZMod (m + (m + 2))) = (Fin.natAdd m (Fin.last (m + 1)) : Fin (m + (m + 2))) := by
    apply Fin.ext
    exact ZMod.val_natCast_of_lt (n := m + (m + 2)) (by omega)
  unfold sliceA sliceB
  rw [e1, e2]; rfl

/-- The square of the kernel is the joint density of the two slices. -/
theorem integral_pair {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) {F : SConfigG G S × SConfigG G S → ℝ} (hF : Measurable F) (h1 : ∀ q, |F q| ≤ 1) :
    ∫ U : Conf G S m, F (sliceA U, sliceB U) * boltz β U ∂(haarConfigG G (Site := RTorus (m + (m + 2)) S)) =
      ∫ q, F q * kpowG G β m q ^ 2 ∂((sHaarG G (S := S)).prod (sHaarG G (S := S))) := by
  have h := integral_torus_slab (G := G) (S := S) hβ (m := m) (r := m) (measurable_ends hF) (C := 1) fun x => h1 _
  simp_rw [place_ends] at h
  rw [h]
  have mk := measurable_kpow (G := G) (S := S) β m
  have iF : Integrable (fun q => F q * kpowG G β m q ^ 2) ((sHaarG G (S := S)).prod (sHaarG G (S := S))) :=
    Integrable.of_bound (hF.mul (mk.pow_const 2)).aestronglyMeasurable 1 (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_one₀ (h1 q) (by positivity) (pow_le_one₀ (abs_nonneg _) (abs_kpow_le hβ m q)))
  rw [integral_prod _ iF]
  congr 1; funext x; congr 1; funext y
  rw [slabKer_ends hβ, kpow_symm hβ m y x]; ring

/-- The density of one slice, up to `1 / Z`. -/
def marg (β : ℝ) (m : ℕ) (x : SConfigG G S) : ℝ := ∫ y, kpowG G β m (x, y) ^ 2 ∂(sHaarG G (S := S))

theorem measurable_marg (β : ℝ) (m : ℕ) : Measurable (marg (G := G) (S := S) β m) :=
  (((measurable_kpow (G := G) (S := S) β m).pow_const 2).stronglyMeasurable.integral_prod_right').measurable

theorem kpow_sq_le {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (q : SConfigG G S × SConfigG G S) : |kpowG G β m q ^ 2| ≤ 1 := by
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_kpow_le hβ m q)

theorem abs_marg_le {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (x : SConfigG G S) : |marg β m x| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := sHaarG G (S := S)) (f := fun y => kpowG G β m (x, y) ^ 2) (C := 1)
    (Eventually.of_forall fun y => kpow_sq_le hβ m (x, y))
  simpa [marg] using this

theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) hb

theorem integral_left {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) {f : SConfigG G S → ℝ} (mf : Measurable f) (hf : ∀ x, |f x| ≤ 1) :
    ∫ U : Conf G S m, f (sliceA U) * boltz β U ∂(haarConfigG G (Site := RTorus (m + (m + 2)) S)) =
      ∫ x, f x * marg β m x ∂(sHaarG G (S := S)) := by
  have mk := measurable_kpow (G := G) (S := S) β m
  rw [integral_pair hβ m (F := fun q => f q.1) (mf.comp measurable_fst) fun q => hf _]
  have i : Integrable (fun q : SConfigG G S × SConfigG G S => f q.1 * kpowG G β m q ^ 2) ((sHaarG G (S := S)).prod (sHaarG G (S := S))) :=
    Integrable.of_bound ((mf.comp measurable_fst).mul (mk.pow_const 2)).aestronglyMeasurable 1
      (Eventually.of_forall fun q => abs_mul_le_one (hf _) (kpow_sq_le hβ m q))
  rw [integral_prod _ i]
  congr 1; funext x
  exact integral_const_mul (f x) fun y => kpowG G β m (x, y) ^ 2

theorem integral_right {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) {f : SConfigG G S → ℝ} (mf : Measurable f) (hf : ∀ x, |f x| ≤ 1) :
    ∫ U : Conf G S m, f (sliceB U) * boltz β U ∂(haarConfigG G (Site := RTorus (m + (m + 2)) S)) =
      ∫ x, f x * marg β m x ∂(sHaarG G (S := S)) := by
  have mk := measurable_kpow (G := G) (S := S) β m
  rw [integral_pair hβ m (F := fun q => f q.2) (mf.comp measurable_snd) fun q => hf _]
  have i : Integrable (fun q : SConfigG G S × SConfigG G S => f q.2 * kpowG G β m q ^ 2) ((sHaarG G (S := S)).prod (sHaarG G (S := S))) :=
    Integrable.of_bound ((mf.comp measurable_snd).mul (mk.pow_const 2)).aestronglyMeasurable 1
      (Eventually.of_forall fun q => abs_mul_le_one (hf _) (kpow_sq_le hβ m q))
  rw [integral_prod_symm _ i]
  congr 1; funext y
  dsimp only
  rw [integral_const_mul]
  unfold marg
  congr 2; funext x; rw [kpow_symm hβ m]

/-- The partition function of the torus. -/
theorem partition_eq_marg {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    ∫ U : Conf G S m, boltz β U ∂(haarConfigG G (Site := RTorus (m + (m + 2)) S)) = ∫ x, marg β m x ∂(sHaarG G (S := S)) := by
  have := integral_left (G := G) (S := S) hβ m (f := fun _ => 1) measurable_const fun _ => by simp
  simpa using this

theorem integral_product {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) {F : SConfigG G S × SConfigG G S → ℝ} (mF : Measurable F) (hF : ∀ q, |F q| ≤ 1) :
    ∫ U : Conf G S m, (∫ V : Conf G S m, F (sliceA U, sliceB V) * boltz β V ∂(haarConfigG G (Site := RTorus (m + (m + 2)) S))) *
        boltz β U ∂(haarConfigG G (Site := RTorus (m + (m + 2)) S)) =
      ∫ q, F q * (marg β m q.1 * marg β m q.2) ∂((sHaarG G (S := S)).prod (sHaarG G (S := S))) := by
  let H : SConfigG G S → ℝ := fun x => ∫ y, F (x, y) * marg β m y ∂(sHaarG G (S := S))
  have mm := measurable_marg (G := G) (S := S) β m
  have mH : Measurable H := ((mF.mul (mm.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
  have H1 : ∀ x, |H x| ≤ 1 := fun x => by
    have := norm_integral_le_of_norm_le_const (μ := sHaarG G (S := S)) (f := fun y => F (x, y) * marg β m y) (C := 1)
      (Eventually.of_forall fun y => abs_mul_le_one (hF _) (abs_marg_le hβ m y))
    simpa [H] using this
  have e : ∀ U : Conf G S m, ∫ V : Conf G S m, F (sliceA U, sliceB V) * boltz β V ∂(haarConfigG G (Site := RTorus (m + (m + 2)) S)) =
      H (sliceA U) := fun U =>
    integral_right hβ m (f := fun y => F (sliceA U, y)) (mF.comp measurable_prodMk_left) fun y => hF _
  simp_rw [e]
  rw [integral_left hβ m mH H1]
  have i : Integrable (fun q : SConfigG G S × SConfigG G S => F q * (marg β m q.1 * marg β m q.2))
      ((sHaarG G (S := S)).prod (sHaarG G (S := S))) :=
    Integrable.of_bound (mF.mul ((mm.comp measurable_fst).mul (mm.comp measurable_snd))).aestronglyMeasurable 1
      (Eventually.of_forall fun q => abs_mul_le_one (hF q) (abs_mul_le_one (abs_marg_le hβ m _) (abs_marg_le hβ m _)))
  rw [integral_prod _ i]
  congr 1; funext x
  simp only [H]
  rw [← integral_mul_const]
  congr 1; funext y; ring

/-- `SlabIndep` through the kernel. -/
theorem slabMean_sub {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) {F : SConfigG G S × SConfigG G S → ℝ} (mF : Measurable F) (hF : ∀ q, |F q| ≤ 1) :
    slabMean β (fun U : Conf G S m => F (sliceA U, sliceB U)) -
        slabMean β (fun U : Conf G S m => slabMean β fun V : Conf G S m => F (sliceA U, sliceB V)) =
      (∫ q, F q * kpowG G β m q ^ 2 ∂((sHaarG G (S := S)).prod (sHaarG G (S := S)))) / (∫ x, marg β m x ∂(sHaarG G (S := S))) -
        (∫ q, F q * (marg β m q.1 * marg β m q.2) ∂((sHaarG G (S := S)).prod (sHaarG G (S := S)))) /
          (∫ x, marg β m x ∂(sHaarG G (S := S))) ^ 2 := by
  unfold slabMean
  rw [integral_pair hβ m mF hF, partition_eq_marg hβ, ← integral_product hβ m mF hF]
  congr 1
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div, div_div, sq]

/-- **Near independence bounds the trace**, on any cross-section. -/
theorem trace_le_of_slabIndep {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) {η : ℝ} (hη : η ≤ 1) (ind : SlabIndep G S β m η)
    (Z0 : 0 < ∫ x, marg β m x ∂(sHaarG G (S := S))) :
    (1 - η) ^ 2 * ∫ x, marg β m x ∂(sHaarG G (S := S)) ≤ (‖transferOpG G (S := S) hβ‖ ^ (m + 1)) ^ 2 :=
  trace_le_of_near_product (ν := sHaarG G (S := S)) (measurable_kpow β m) (kpow_nonneg hβ m)
    (fun q => (le_abs_self _).trans (abs_kpow_le hβ m q)) (k := marg β m) (fun _ => rfl) rfl Z0
    (fun u mu u0 u1 => kpow_form hβ m mu u0 u1) hη fun F mF hF => by
      rw [← slabMean_sub hβ m mF hF]; exact ind F mF hF

/-- The modulus of the ground state. -/
theorem exists_ground {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) : ∃ φ : SConfigG G S → ℝ, Measurable φ ∧ (∀ x, 0 ≤ φ x) ∧
    Integrable (fun x => φ x ^ 2) (sHaarG G (S := S)) ∧ ∫ x, φ x ^ 2 ∂(sHaarG G (S := S)) = 1 ∧
    ‖transferOpG G (S := S) hβ‖ ^ (m + 1) ≤
      ∫ q, φ q.1 * kpowG G β m q * φ q.2 ∂((sHaarG G (S := S)).prod (sHaarG G (S := S))) := by
  obtain ⟨hlam, e, he1, he, -, -⟩ := transferOp_spectral_gap (G := G) (S := S) hβ
  set M := ‖transferOpG G (S := S) hβ‖ with hM
  have me : Measurable (e : SConfigG G S → ℂ) := (Lp.stronglyMeasurable e).measurable
  have Le : MemLp (e : SConfigG G S → ℂ) 2 (sHaarG G (S := S)) := Lp.memLp e
  have iφ : Integrable (fun x => ‖e x‖ ^ 2) (sHaarG G (S := S)) := (memLp_two_iff_integrable_sq_norm me.aestronglyMeasurable).1 Le
  have i1 : Integrable (fun x => ‖e x‖) (sHaarG G (S := S)) := (Le.integrable (by norm_num)).norm
  have mk := measurable_kpow (G := G) (S := S) β m
  have nφ : ∫ x, ‖e x‖ ^ 2 ∂(sHaarG G (S := S)) = 1 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) e
    rw [MeasureTheory.L2.inner_def, he1] at h
    have h' : ∫ x, ⟪e x, e x⟫_ℂ ∂(sHaarG G (S := S)) = ((∫ x, ‖e x‖ ^ 2 ∂(sHaarG G (S := S)) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      congr 1; funext x
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [h'] at h
    apply Complex.ofReal_injective
    rw [h]; simp
  refine ⟨fun x => ‖e x‖, me.norm, fun x => norm_nonneg _, iφ, nφ, ?_⟩
  have pw : (transferOpG G (S := S) hβ ^ (m + 1)) e = ((M ^ (m + 1) : ℝ) : ℂ) • e := by
    have := YangMillsMassGap.EigenBasis.pow_apply_eigen (transferOpG G (S := S) hβ) (x := e) (c := (M : ℂ)) he (m + 1)
    rw [this]; push_cast; rfl
  have ip : ⟪e, (transferOpG G (S := S) hβ ^ (m + 1)) e⟫_ℂ = ((M ^ (m + 1) : ℝ) : ℂ) := by
    rw [pw, inner_smul_right, inner_self_eq_norm_sq_to_K, he1]; simp
  have iT : Integrable (fun q : SConfigG G S × SConfigG G S => ‖e q.1‖ * kpowG G β m q * ‖e q.2‖)
      ((sHaarG G (S := S)).prod (sHaarG G (S := S))) :=
    ((i1.mul_prod i1).bdd_mul mk.aestronglyMeasurable (c := 1) (Eventually.of_forall fun q => abs_kpow_le hβ m q)).congr
      (Eventually.of_forall fun q => by dsimp only; ring)
  have e2 : ((M ^ (m + 1) : ℝ) : ℂ) = ∫ x, conj (e x) * ∫ y, (kpowG G β m (x, y) : ℂ) * e y ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S)) := by
    rw [← ip, MeasureTheory.L2.inner_def, transferOp_pow hβ m]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_kOp mk (abs_kpow_le hβ m) e] with x a
    rw [RCLike.inner_apply', a]; rfl
  have e3 : ‖((M ^ (m + 1) : ℝ) : ℂ)‖ = M ^ (m + 1) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hlam.le _)]
  rw [← e3, e2, integral_prod _ iT]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
    iT.integral_prod_left (Eventually.of_forall fun x => ?_))
  dsimp only
  rw [norm_mul, RCLike.norm_conj]
  have h1 : ‖∫ y, (kpowG G β m (x, y) : ℂ) * e y ∂(sHaarG G (S := S))‖ ≤ ∫ y, kpowG G β m (x, y) * ‖e y‖ ∂(sHaarG G (S := S)) := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; funext y
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (kpow_nonneg hβ m _)]
  refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans (le_of_eq ?_)
  rw [← integral_const_mul]
  congr 1; funext y; ring

/-- **A small trace gives near independence**, on any cross-section. -/
theorem slabIndep_of_trace {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1)
    (tr : ∫ x, marg β m x ∂(sHaarG G (S := S)) ≤ (1 + δ ^ 2) * (‖transferOpG G (S := S) hβ‖ ^ (m + 1)) ^ 2) :
    SlabIndep G S β m (11 * δ) := fun F mF hF => by
  obtain ⟨φ, mφ, φ0, iφ, nφ, form⟩ := exists_ground (G := G) (S := S) hβ m
  rw [slabMean_sub hβ m mF hF]
  exact near_product_of_trace (measurable_kpow β m) (kpow_nonneg hβ m) (fun q => (le_abs_self _).trans (abs_kpow_le hβ m q))
    (k := marg β m) (fun _ => rfl) rfl (pow_pos (transferOp_spectral_gap (G := G) (S := S) hβ).1 _) mφ φ0 iφ nφ form δ0 δ1 tr mF hF

end Kernel

/-! ## The defect of the box test -/

section Defect
variable {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

theorem partition_eq {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {n l : ℕ+} (hn : (n : ℕ) = 2 * (m + 1)) :
    partitionFunction g haar β (slab n l) = ∫ x, marg β m x ∂(sHaarG (toUGroup g) (S := Sl l)) := by
  rw [← partition_eq_marg hβ]
  have e : partitionFunction g haar β (slab n l) =
      YangMillsMassGap.R5.ZqG (toUGroup g) β (Fin.cons (m + (m + 2)) (Sl l) : Fin 4 → ℕ) := by
    rw [partitionFunction_eq_ZqG, ← YangMillsMassGap.R5.Zq_perm β _ (Equiv.swap 0 3)]
    congr 1
    funext i
    fin_cases i
    · show (n : ℕ) = m + (m + 2)
      omega
    all_goals rfl
  rw [e, ← partition_rtorus_eq_Zq]
  rfl

/-- The spectrum with its top value written as the norm. -/
theorem exists_spectrum {β : ℝ} (hβ : 0 ≤ β) (l : ℕ+) : ∃ (ι : Type) (μ : ι → ℝ) (j : ι), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j) ∧
    0 < μ j ∧ μ j = ‖Tr g l hβ‖ ∧
    ∀ n : ℕ+, 2 ≤ (n : ℕ) → HasSum (fun i => μ i ^ (n : ℕ)) (partitionFunction g haar β (slab n l)) := by
  obtain ⟨ι, b, μ, h0, hle, hb⟩ := YangMillsMassGap.EigenBasis.exists_pos_eigen_hilbertBasis
    (Tr g l hβ) (transferOp_isCompactOperator hβ) (transferOp_isPositive hβ)
  obtain ⟨hlam, e, he1, he, -, -⟩ := transferOp_spectral_gap (G := toUGroup g) (S := Sl l) hβ
  have he0 : e ≠ 0 := by
    intro h; rw [h, norm_zero] at he1; exact zero_ne_one he1
  obtain ⟨j, hj⟩ := YangMillsMassGap.EigenBasis.exists_index_of_eigen _ (transferOp_isSymmetric hβ) b μ hb he0 he
  refine ⟨ι, μ, j, h0, fun i => hj ▸ hle i, hj ▸ hlam, hj, fun n hn => ?_⟩
  refine Complex.hasSum_ofReal.1 ((hasSum_trace_pow haar hβ b n hn).congr_fun fun i => ?_)
  rw [YangMillsMassGap.EigenBasis.pow_apply_eigen _ (hb i), inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
  simp

/-- The box of the test of side `h = 2 q`: time length `2 q`, cross-section `(4 q)³`, slices at distance `q`. -/
def BoxIndep (g : GaugeGroup) (β : ℝ) (q : ℕ+) (η : ℝ) : Prop :=
  SlabIndep (toUGroup g) (Sl (2 * (2 * q))) β ((q : ℕ) - 1) η

/-- **One number gives the box test.** -/
theorem defectAt_le_of_boxIndep {β : ℝ} (hβ : 0 ≤ β) {q : ℕ+} {η : ℝ} (hη : η < 1) (ind : BoxIndep g β q η) :
    defectAt g haar β (2 * q) ≤ 4 * Real.log (1 / (1 - η)) := by
  have q0 := q.pos
  have e2 : ((2 * q : ℕ+) : ℕ) = 2 * q := PNat.mul_coe _ _
  have e4 : ((2 * (2 * q) : ℕ+) : ℕ) = 2 * (2 * q) := by rw [PNat.mul_coe, e2]; rfl
  obtain ⟨ι, μ, j, h0, top, hj0, hj, hs⟩ := exists_spectrum (g := g) haar hβ (2 * (2 * q))
  have eZ := partition_eq (g := g) haar hβ (m := (q : ℕ) - 1) (n := 2 * q) (l := 2 * (2 * q)) (by omega)
  have Z0 : 0 < partitionFunction g haar β (slab (2 * q) (2 * (2 * q))) := YangMills.partitionFunction_pos haar hβ _
  have t := trace_le_of_slabIndep hβ _ hη.le ind (eZ ▸ Z0)
  rw [← eZ, Nat.sub_add_cancel q0, show transferOpG (toUGroup g) (S := Sl (2 * (2 * q))) hβ = Tr g (2 * (2 * q)) hβ from rfl, ← hj] at t
  have low := le_hasSum (hs (2 * (2 * q)) (by omega)) j fun i _ => pow_nonneg (h0 i) _
  rw [e4] at low
  have u : 0 < 1 - η := by linarith
  have l1 := Real.log_le_log (by positivity) t
  have l2 := Real.log_le_log (by positivity) low
  rw [Real.log_mul (by positivity) Z0.ne', Real.log_pow, Real.log_pow, Real.log_pow] at l1
  rw [Real.log_pow] at l2
  push_cast at l1 l2
  rw [one_div, Real.log_inv]
  unfold defectAt
  linarith

/-- **The converse, with constants.** -/
theorem boxIndep_of_defectAt {β : ℝ} (hβ : 0 ≤ β) {q : ℕ+} {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1)
    (h : defectAt g haar β (2 * q) ≤ δ ^ 2 / 2) : BoxIndep g β q (11 * δ) := by
  have q0 := q.pos
  have e2 : ((2 * q : ℕ+) : ℕ) = 2 * q := PNat.mul_coe _ _
  obtain ⟨ι, μ, j, h0, top, hj0, hj, hs⟩ := exists_spectrum (g := g) haar hβ (2 * (2 * q))
  have eZ := partition_eq (g := g) haar hβ (m := (q : ℕ) - 1) (n := 2 * q) (l := 2 * (2 * q)) (by omega)
  have t := RefereeDefect.partition_le haar h0 top hj0 hs hβ (t := 2 * q) (by omega) h
  refine slabIndep_of_trace hβ _ δ0 δ1 ?_
  rw [← eZ, Nat.sub_add_cancel q0, show transferOpG (toUGroup g) (S := Sl (2 * (2 * q))) hβ = Tr g (2 * (2 * q)) hβ from rfl, ← hj,
    ← pow_mul, mul_comm (q : ℕ) 2, ← e2]
  refine t.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hj0.le _))
  have s1 : δ ^ 2 ≤ 1 := pow_le_one₀ δ0.le δ1
  have b := Real.abs_exp_sub_one_sub_id_le (x := δ ^ 2 / 2) (by rw [abs_of_nonneg (by positivity)]; linarith)
  have := (abs_le.1 b).2
  nlinarith [sq_nonneg δ]

end Defect

/-! ## One physical size -/

variable {g : GaugeGroup}

/-- **OPEN. One slab.** `Q` is a fixed physical length. At every large period, for infinitely many spacings, at the coupling of the
family: on the torus of physical size `2 Q × (4 Q)³` the two slices at distance `Q` are independent up to `η`. No boundary links and no
large period occur. It is **equivalent to the box test along the couplings**, `seedAlongCouplings_iff_oneSlab`. -/
def OneSlab (C : WilsonFamily g) (Q : ℕ+) (η : ℝ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, BoxIndep g (C.beta N p) (Q * C.denominator N) η

/-- **One slab gives the box test along the couplings.** -/
theorem seedAlongCouplings_of_oneSlab {C : WilsonFamily g} (reg : WilsonRegularity C) {Q : ℕ+} {η : ℝ} (hη : η ≤ 0.0142)
    (one : OneSlab C Q η) : C.SeedAlongCouplings := by
  haveI := C.probability; haveI := C.invariantHaar
  refine ⟨2 * (Q : ℕ), one.mono fun p hp => (hp.and_eventually (reg.eventually_beta_pos.and
    (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 256))).mono ?_⟩
  rintro N ⟨ind, hβ, hd⟩
  have hd : 256 ≤ (C.denominator N : ℕ) := hd
  have h1 : 256 ≤ ((Q * C.denominator N : ℕ+) : ℕ) := by
    rw [PNat.mul_coe]; exact hd.trans (Nat.le_mul_of_pos_left _ Q.pos)
  have e2 : ((2 * (Q * C.denominator N) : ℕ+) : ℕ) = 2 * (Q * C.denominator N : ℕ) := by rw [PNat.mul_coe, PNat.mul_coe]; rfl
  rw [PNat.mul_coe] at h1
  refine ⟨2 * (Q * C.denominator N), by omega, ?_, by rw [e2]; push_cast; linarith⟩
  rw [boxTest_iff_defectAt]
  refine (defectAt_le_of_boxIndep C.haar (hβ p).le (by linarith) ind).trans ?_
  have u : 0.9858 ≤ 1 - η := by linarith
  have l := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - η) by apply one_div_pos.2; linarith)
  have k : 1 / (1 - η) ≤ 1 / 0.9858 := one_div_le_one_div_of_le (by norm_num) u
  have k' : (1 : ℝ) / 0.9858 ≤ 1.0145 := by norm_num
  linarith

/-- **The box test along the couplings gives one slab**, for every `η > 0`. The size `Q` depends on `η`. -/
theorem oneSlab_of_seedAlongCouplings {C : WilsonFamily g} (reg : WilsonRegularity C) (seed : C.SeedAlongCouplings) {η : ℝ}
    (hη : 0 < η) : ∃ Q : ℕ+, OneSlab C Q η := by
  haveI := C.probability; haveI := C.invariantHaar
  obtain ⟨K₀, seed⟩ := seed
  set K := max K₀ 1 with hK
  have K0 : 0 < K := one_pos.trans_le (le_max_right _ _)
  set δ := min 1 (η / 11) with hδ
  have δ0 : 0 < δ := lt_min one_pos (by positivity)
  have lim : Tendsto (fun Q : ℕ => 30 * Real.exp (-((2 * (Q : ℝ)) / (100 * K)))) atTop (nhds 0) := by
    have h1 : Tendsto (fun Q : ℕ => (2 / (100 * K)) * (Q : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 30
    rw [mul_zero] at h2
    refine h2.congr fun Q => ?_
    simp only [Function.comp]
    congr 3; ring
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := ((lim.eventually_le_const (show 0 < δ ^ 2 / 2 by positivity)).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop K).and (eventually_gt_atTop 0))).exists
  refine ⟨⟨Q, hQ3⟩, seed.mono fun p hp => (hp.and_eventually reg.eventually_beta_pos).mono ?_⟩
  rintro N ⟨⟨L, h256, pass, hLK⟩, hβ⟩
  have d0 : (0 : ℝ) < (C.denominator N : ℕ) := by exact_mod_cast (C.denominator N).pos
  have L0 : (0 : ℝ) < (L : ℕ) := by exact_mod_cast L.pos
  have hLd : ((L : ℕ) : ℝ) ≤ K * (C.denominator N : ℕ) := hLK.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) d0.le)
  set q : ℕ+ := ⟨Q, hQ3⟩ * C.denominator N with hq
  have eq' : (q : ℕ) = Q * C.denominator N := PNat.mul_coe _ _
  have e2 : ((2 * q : ℕ+) : ℕ) = 2 * q := PNat.mul_coe _ _
  have hLq : (L : ℕ) ≤ q := by
    have : ((L : ℕ) : ℝ) ≤ (Q : ℝ) * (C.denominator N : ℕ) := hLd.trans (mul_le_mul_of_nonneg_right hQ2 d0.le)
    rw [eq']; exact_mod_cast this
  have dec := cubeDefect_decay g C.haar (hβ p).le (n := 2 * q) h256 pass (by omega)
  have def' : defectAt g C.haar (C.beta N p) (2 * q) ≤ δ ^ 2 / 2 := by
    refine (defectAt_le_cubeDefect g C.haar (hβ p).le (by omega)).trans (dec.trans (le_trans ?_ hQ1))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by norm_num)
    rw [e2, eq', div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have := mul_le_mul_of_nonneg_left hLd (show (0 : ℝ) ≤ 200 * Q by positivity)
    linarith
  have ind := boxIndep_of_defectAt C.haar (hβ p).le δ0 (min_le_left _ _) def'
  refine fun F mF hF => (ind F mF hF).trans ?_
  have := min_le_right 1 (η / 11)
  linarith

/-- **`OneSlab` restates the box test along the couplings.** -/
theorem seedAlongCouplings_iff_oneSlab {C : WilsonFamily g} (reg : WilsonRegularity C) {η : ℝ} (h0 : 0 < η) (hη : η ≤ 0.0142) :
    C.SeedAlongCouplings ↔ ∃ Q : ℕ+, OneSlab C Q η :=
  ⟨fun h => oneSlab_of_seedAlongCouplings reg h h0, fun ⟨_, h⟩ => seedAlongCouplings_of_oneSlab reg hη h⟩

/-- **SU(2)** from the published theorem (not verified here) and one slab in each published family. The slab is **open**. -/
theorem su2_massGapStrong_of_oneSlab (published : UpstreamFullExistence)
    (openSlab : ∀ (B : Strong.Maxwell.Reference Sanity.SU2) (C : WilsonFamily Sanity.SU2), Strong.Realizes B C →
      ∃ Q : ℕ+, OneSlab C Q 0.0142) : YangMillsMassGapStrongFor Sanity.SU2 :=
  su2_massGapStrong published fun B C hC => by
    obtain ⟨Q, h⟩ := openSlab B C hC
    exact seedAlongCouplings_of_oneSlab hC.upstream.construction.1 le_rfl h

/-- **All connected simple groups**: one slab for the simply connected ones, local decay for the others. Both are **open**. -/
theorem yangMillsMassGapStrong_of_oneSlab_or_localDecay (published : UpstreamFullExistence)
    (openSlab : ∀ g : GaugeGroup, g.IsSimple → SimplyConnectedSpace g.image →
      ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C → ∃ Q : ℕ+, OneSlab C Q 0.0142)
    (openDecay : ∀ g : GaugeGroup, g.IsSimple → g.IsConnected → ¬ SimplyConnectedSpace g.image →
      ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
        ∃ m : ℝ, 0 < m ∧ C.LocalDecay m) : YangMillsMassGapStrong :=
  yangMillsMassGapStrong_of_seed_or_localDecay published (fun g hg hs B C hC => by
    obtain ⟨Q, h⟩ := openSlab g hg hs B C hC
    exact seedAlongCouplings_of_oneSlab hC.upstream.construction.1 le_rfl h) openDecay

end YangMills.UltraSlab

#print axioms YangMills.UltraSlab.defectAt_le_of_boxIndep
#print axioms YangMills.UltraSlab.boxIndep_of_defectAt
#print axioms YangMills.UltraSlab.seedAlongCouplings_iff_oneSlab
#print axioms YangMills.UltraSlab.su2_massGapStrong_of_oneSlab
#print axioms YangMills.UltraSlab.yangMillsMassGapStrong_of_oneSlab_or_localDecay
