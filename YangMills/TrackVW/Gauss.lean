import YangMills.TrackVW.Det

/-!
# Track VW, part 3: the Gaussian integral around a flat connection

`cgauss`: complex Gaussian integrals. `QT_split`: the form is the scalar form of Track WC for the neutral part plus the charged
form of Track VL. `GG_eq`: the integral over all fluctuations is `gN t · (2π/t)³ · N₀⁴ / (V · 4 sin² θ_i · rho (2θ)²)`, exactly.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset Matrix MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.R5 YangMills.TrackE YangMills.TrackWC
  YangMills.TrackVL
open scoped ENNReal MatrixOrder ComplexOrder

namespace YangMills.TrackVW

/-! ## Complex Gaussian integrals -/

theorem cgauss1 {t : ℝ} (ht : 0 < t) : ∫⁻ z : ℂ, ex (-(t / 2 * ‖z‖ ^ 2)) = ENNReal.ofReal (2 * Real.pi / t) := by
  have hm : Measurable fun x : Fin 2 → ℝ => ex (-(t / 2 * ∑ i, x i ^ 2)) := measurable_ex.comp (by fun_prop)
  have h := Complex.volume_preserving_equiv_pi.lintegral_comp hm
  rw [gauss_pi (by positivity), Fintype.card_fin, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)] at h
  rw [show 2 * Real.pi / t = Real.pi / (t / 2) by field_simp, ← h]
  refine lintegral_congr fun z => ?_
  congr 3
  rw [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.measurableEquivPi]; ring

section
variable {R m : Type*} [Fintype R] [DecidableEq R] [Fintype m]

theorem cgauss_pi {t : ℝ} (ht : 0 < t) :
    ∫⁻ ζ : R → ℂ, ex (-(t / 2 * ∑ r, ‖ζ r‖ ^ 2)) = ENNReal.ofReal ((2 * Real.pi / t) ^ Fintype.card R) := by
  have h := lintegral_pi_prod (ι := R) (volume : Measure ℂ) (f := fun _ z => ex (-(t / 2 * ‖z‖ ^ 2)))
    fun _ => measurable_ex.comp (by fun_prop)
  simp only [cgauss1 ht, prod_const, card_univ] at h
  have hp := Real.pi_pos
  rw [ENNReal.ofReal_pow (by positivity), ← h]
  refine lintegral_congr fun x => ?_
  rw [← ex_sum]; congr 1; rw [mul_sum, ← sum_neg_distrib]

theorem lintegral_cdet (B : Matrix R R ℂ) (hB : B.det ≠ 0) {F : (R → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ζ, F (B *ᵥ ζ) = ENNReal.ofReal ((‖B.det‖ ^ 2)⁻¹) * ∫⁻ ζ, F ζ := by
  let l : (R → ℂ) →ₗ[ℝ] (R → ℂ) := (Matrix.toLin' B).restrictScalars ℝ
  have hdet : LinearMap.det l = ‖B.det‖ ^ 2 := by
    show LinearMap.det ((Matrix.toLin' B).restrictScalars ℝ) = _
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  have hd : LinearMap.det l ≠ 0 := by rw [hdet]; exact pow_ne_zero _ (norm_ne_zero_iff.2 hB)
  haveI : (volume : Measure (R → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure (fun _ : R => (volume : Measure ℂ))
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (R → ℂ)) hd
  have hm : Measurable l := l.continuous_of_finiteDimensional.measurable
  have h2 := lintegral_map (μ := volume) hF hm
  rw [h, lintegral_smul_measure, hdet, abs_of_nonneg (by positivity), smul_eq_mul] at h2
  rw [h2]; rfl

theorem sum_normSq_mulVec (A : Matrix m R ℂ) (ζ : R → ℂ) :
    ((∑ k, ‖(A *ᵥ ζ) k‖ ^ 2 : ℝ) : ℂ) = star ζ ⬝ᵥ (Aᴴ * A) *ᵥ ζ := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star, dotProduct]
  push_cast
  exact sum_congr rfl fun k _ => (Complex.conj_mul' _).symm

theorem cgauss (G : Matrix m R ℂ) {d t : ℝ} (hd : 0 < d) (h : ((1 / 2 : ℂ) • (Gᴴ * G)).det = (d : ℂ)) (ht : 0 < t) :
    ∫⁻ ζ : R → ℂ, ex (-(t / 2 * (1 / 2 * ∑ k, ‖(G *ᵥ ζ) k‖ ^ 2))) =
      ENNReal.ofReal ((2 * Real.pi / t) ^ Fintype.card R / d) := by
  have hs : ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  have hM : ((1 / 2 : ℂ) • (Gᴴ * G)) = (((1 / √2 : ℝ) : ℂ) • G)ᴴ * (((1 / √2 : ℝ) : ℂ) • G) := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal, hs]
  have hP : (((1 / 2 : ℂ) • (Gᴴ * G))).PosSemidef := by rw [hM]; exact posSemidef_conjTranspose_mul_self _
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  have hdB : ‖B.det‖ ^ 2 = d := by
    have h1 := congrArg det hB
    rw [h, det_mul, det_conjTranspose, Complex.star_def, Complex.conj_mul'] at h1
    exact_mod_cast h1.symm
  have hB0 : B.det ≠ 0 := fun h0 => by rw [h0] at hdB; simp at hdB; exact hd.ne hdB
  have e : ∀ ζ : R → ℂ, 1 / 2 * ∑ k, ‖(G *ᵥ ζ) k‖ ^ 2 = ∑ r, ‖(B *ᵥ ζ) r‖ ^ 2 := fun ζ => by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, sum_normSq_mulVec, sum_normSq_mulVec, ← hB, smul_mulVec, dotProduct_smul, smul_eq_mul]
    push_cast; ring
  simp only [e]
  have hm : Measurable fun ζ : R → ℂ => ex (-(t / 2 * ∑ r, ‖ζ r‖ ^ 2)) := measurable_ex.comp (by fun_prop)
  rw [lintegral_cdet B hB0 hm, cgauss_pi ht, hdB, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

end

/-! ## Neutral and charged coordinates -/

/-- The charged part. -/
def ch (q : V3) : ℂ := ⟨q 1, q 2⟩

theorem ch_mk3 (a : ℝ) (z : ℂ) : ch (mk3 a z) = z := by simp [ch, mk3]
theorem mk3_ch (q : V3) : mk3 (q 0) (ch q) = q := by funext i; fin_cases i <;> simp [ch, mk3]
theorem ch_zero : ch 0 = 0 := by simp [ch]; rfl
theorem nsq_ch (q : V3) : nsq q = q 0 ^ 2 + ‖ch q‖ ^ 2 := by rw [← nsq_mk3, mk3_ch]
theorem ch_add (p q : V3) : ch (p + q) = ch p + ch q := by apply Complex.ext <;> simp [ch]
theorem ch_sub (p q : V3) : ch (p - q) = ch p - ch q := by apply Complex.ext <;> simp [ch]
theorem ch_Rt (φ : ℝ) (q : V3) : ch (Rt φ q) = Complex.exp (φ * Complex.I) * ch q := by
  apply Complex.ext
  · simp [ch, Rt_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · simp [ch, Rt_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring

/-- The two parts, as a measurable bijection. -/
def e3 : V3 ≃ᵐ ℝ × ℂ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) Complex.measurableEquivPi.symm)

theorem e3_apply (q : V3) : e3 q = (q 0, ch q) := by
  refine Prod.ext rfl ?_
  show Complex.measurableEquivPi.symm (fun j : Fin 2 => q ((0 : Fin 3).succAbove j)) = _
  apply Complex.ext <;> simp [Complex.measurableEquivPi, ch]

theorem e3_vol : MeasurePreserving e3 volume volume :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod Complex.volume_preserving_equiv_pi.symm).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

section
variable {κ : Type*} [Fintype κ]

/-- All links in neutral and charged coordinates. -/
theorem lint_split {F : (κ → ℝ) → (Fin 3 ⊕ κ → ℂ) → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ z : Fin 3 → ℂ, ∫⁻ y : κ → V3, F (fun k => y k 0) (Sum.elim z fun k => ch (y k)) =
      ∫⁻ a : κ → ℝ, ∫⁻ ζ : Fin 3 ⊕ κ → ℂ, F a ζ := by
  have h1 : MeasurePreserving (fun y : κ → V3 => fun k => e3 (y k)) volume volume := volume_preserving_pi fun _ => e3_vol
  have h2 := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℂ κ
  have h3 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 3 ⊕ κ => ℂ)
  have hS : Measurable fun p : (Fin 3 → ℂ) × (κ → ℂ) => (Sum.elim p.1 p.2 : Fin 3 ⊕ κ → ℂ) := by
    refine measurable_pi_lambda _ fun r => ?_
    rcases r with j | k
    · exact (measurable_pi_apply j).comp measurable_fst
    · exact (measurable_pi_apply k).comp measurable_snd
  have e1 : ∀ z : Fin 3 → ℂ, ∫⁻ y : κ → V3, F (fun k => y k 0) (Sum.elim z fun k => ch (y k)) =
      ∫⁻ a : κ → ℝ, ∫⁻ c : κ → ℂ, F a (Sum.elim z c) := fun z => by
    have hm : Measurable fun p : (κ → ℝ) × (κ → ℂ) => F p.1 (Sum.elim z p.2) :=
      hF.comp (measurable_fst.prodMk (hS.comp (measurable_const.prodMk measurable_snd)))
    have h4 := (h2.comp h1).lintegral_comp hm
    rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable] at h4
    rw [← h4]
    refine lintegral_congr fun y => ?_
    simp only [Function.comp, MeasurableEquiv.arrowProdEquivProdArrow]
    show _ = F (fun k => (e3 (y k)).1) (Sum.elim z fun k => (e3 (y k)).2)
    simp only [e3_apply]
  simp only [e1]
  have hm3 : Measurable fun p : (Fin 3 → ℂ) × (κ → ℝ) => ∫⁻ c : κ → ℂ, F p.2 (Sum.elim p.1 c) := by
    refine Measurable.lintegral_prod_right' (f := fun q : ((Fin 3 → ℂ) × (κ → ℝ)) × (κ → ℂ) => F q.1.2 (Sum.elim q.1.1 q.2)) ?_
    exact hF.comp ((measurable_snd.comp measurable_fst).prodMk
      (hS.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  rw [lintegral_lintegral_swap hm3.aemeasurable]
  refine lintegral_congr fun a => ?_
  have hm : Measurable fun p : (Fin 3 → ℂ) × (κ → ℂ) => F a (Sum.elim p.1 p.2) :=
    hF.comp (measurable_const.prodMk hS)
  have h5 := h3.lintegral_comp hm
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable] at h5
  rw [← h5]
  refine lintegral_congr fun ζ => ?_
  congr 1
  funext r
  rcases r with j | k <;> rfl

end

/-! ## The form -/

theorem sum_pairs (S : Fin 4 → Fin 4 → ℝ) (hs : ∀ μ ν, S μ ν = S ν μ) (hd : ∀ μ, S μ μ = 0) :
    ∑ q : Fin 4 × Fin 4, S q.1 q.2 = 2 * ∑ q : {q : Fin 4 × Fin 4 // q.1 < q.2}, S q.1.1 q.1.2 := by
  rw [← Finset.sum_subtype (univ.filter fun q : Fin 4 × Fin 4 => q.1 < q.2) (by simp) fun q => S q.1 q.2,
    Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, hd]
  rw [hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2]
  norm_num [Fin.lt_def]
  ring

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

variable (N) in
/-- The charged form as a matrix on the free links. -/
def Gc (i : Fin 4) (φ : Fin 4 → ℝ) : Matrix (QTorus N × Fin 4 × Fin 4) (Rx N) ℂ :=
  (g1 (Dw N φ)).submatrix id (gE N i ∘ Sum.inr)

theorem Gc_gram (i : Fin 4) (φ : Fin 4 → ℝ) :
    (1 / 2 : ℂ) • ((Gc N i φ)ᴴ * Gc N i φ) = (Qg (Dw N φ)).submatrix (gE N i ∘ Sum.inr) (gE N i ∘ Sum.inr) := by
  ext r s
  simp [Gc, Qg, Matrix.mul_apply]

/-- The linearized charged plaquette for ordered directions. -/
def cl (φ : Fin 4 → ℝ) (A : QTorus N × Fin 4 → ℂ) (x : QTorus N) (μ ν : Fin 4) : ℂ :=
  (Vw φ x μ * A (qshift x μ, ν) - A (x, ν)) - (Vw φ x ν * A (qshift x ν, μ) - A (x, μ))

theorem g1_mulVec (φ : Fin 4 → ℝ) (A : QTorus N × Fin 4 → ℂ) (x : QTorus N) (μ ν : Fin 4) :
    (g1 (Dw N φ) *ᵥ A) (x, μ, ν) = cl φ A x μ ν := by
  have h : ∀ α β : Fin 4, ∑ y, Dw N φ α x y * A (y, β) = Vw φ x α * A (qshift x α, β) - A (x, β) := fun α β => by
    simp [Dw, sub_mul, sum_sub_distrib]
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [g1, of_apply, sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
  rw [h, h]; rfl

theorem Gc_mulVec (i : Fin 4) (φ : Fin 4 → ℝ) (A : QTorus N × Fin 4 → ℂ) (h0 : ∀ x, A (gE N i (Sum.inl x)) = 0) :
    (Gc N i φ *ᵥ fun r => A (gE N i (Sum.inr r))) = g1 (Dw N φ) *ᵥ A := by
  funext k
  have h : (g1 (Dw N φ) *ᵥ A) k = ∑ r, g1 (Dw N φ) k (gE N i (Sum.inr r)) * A (gE N i (Sum.inr r)) := by
    rw [mulVec, dotProduct, ← (gE N i).sum_comp, Fintype.sum_sum_type]
    simp only [h0, mul_zero, sum_const_zero, zero_add]
  rw [h]; rfl

/-- The charged part of all links. -/
def Ac (i : Fin 4) (z : Fin 3 → ℂ) (y : Off N → V3) (q : QTorus N × Fin 4) : ℂ := ch (Yc i z y ⟨q.1, q.2⟩)

theorem Ac_fixed (i : Fin 4) (z : Fin 3 → ℂ) (y : Off N → V3) (x : QTorus N) : Ac i z y (gE N i (Sum.inl x)) = 0 := by
  show ch (Yc i z y (fx i x)) = 0
  unfold fx Yc
  split_ifs with h
  · rw [cfg_spec _ _ _ (spec_sp i)]
    show ch (Zc i z i) = 0
    rw [Zc_same, ch_zero]
  · rw [cfg_tree _ _ _ ((tE N).symm ⟨x, h⟩).2, ch_zero]

theorem Ac_free (i : Fin 4) (z : Fin 3 → ℂ) (y : Off N → V3) :
    (fun r => Ac i z y (gE N i (Sum.inr r))) = Sum.elim z fun ℓ => ch (y ℓ) := by
  funext r
  rcases r with j | ℓ
  · show ch (Yc i z y (sp N (i.succAbove j))) = z j
    unfold Yc
    rw [cfg_spec _ _ _ (spec_sp _)]
    show ch (Zc i z (i.succAbove j)) = _
    rw [Zc_succ, ch_mk3]
  · show ch (Yc i z y ℓ.1) = _
    unfold Yc; rw [cfg_off]; rfl

theorem Yc_neutral (i : Fin 4) (z : Fin 3 → ℂ) (y : Off N → V3) (ℓ : Link (QTorus N)) :
    Yc i z y ℓ 0 = cfg (0 : ℝ) 0 (fun ℓ => y ℓ 0) ℓ := by
  have hZ : ∀ μ, Zc i z μ 0 = 0 := fun μ => by
    rcases Fin.eq_self_or_eq_succAbove i μ with rfl | ⟨j, rfl⟩
    · rw [Zc_same]; rfl
    · rw [Zc_succ]; rfl
  unfold Yc cfg
  split_ifs
  · rfl
  · exact hZ _
  · rfl

theorem ch_Flin (θ : Fin 4 → ℝ) (i : Fin 4) (z : Fin 3 → ℂ) (y : Off N → V3) (p : Plaquette (QTorus N)) :
    ch (Flin θ (Yc i z y) p) = cl (fun μ => 2 * θ μ) (Ac i z y) p.site p.dir1 p.dir2 := by
  have h : ∀ (ℓ : Link (QTorus N)) (q : V3), ch (Rt (2 * rf 0 θ ℓ) q) = Vw (fun μ => 2 * θ μ) ℓ.site ℓ.dir * ch q := fun ℓ q => by
    rw [ch_Rt]
    unfold rf Vw Wrap
    split_ifs
    · rfl
    · simp
  unfold Flin
  rw [ch_sub, ch_sub, ch_add, h, h]
  show ch (Yc i z y ⟨p.site, p.dir1⟩) + Vw _ p.site p.dir1 * ch (Yc i z y ⟨qshift p.site p.dir1, p.dir2⟩) -
    ch (Yc i z y ⟨p.site, p.dir2⟩) - Vw _ p.site p.dir2 * ch (Yc i z y ⟨qshift p.site p.dir2, p.dir1⟩) = _
  unfold cl Ac; ring

/-- **The form is neutral plus charged.** -/
theorem QT_split (θ : Fin 4 → ℝ) (i : Fin 4) (z : Fin 3 → ℂ) (y : Off N → V3) :
    QT θ (Yc i z y) = Q1 (fun ℓ => y ℓ 0) +
      1 / 2 * ∑ k, ‖(Gc N i (fun μ => 2 * θ μ) *ᵥ Sum.elim z fun ℓ => ch (y ℓ)) k‖ ^ 2 := by
  set φ : Fin 4 → ℝ := fun μ => 2 * θ μ with hφ
  have e1 : ∑ k, ‖(Gc N i φ *ᵥ Sum.elim z fun ℓ => ch (y ℓ)) k‖ ^ 2 =
      2 * ∑ p : Plaquette (QTorus N), ‖cl φ (Ac i z y) p.site p.dir1 p.dir2‖ ^ 2 := by
    rw [← Ac_free, Gc_mulVec i φ _ (Ac_fixed i z y), Fintype.sum_prod_type, sum_plaq, sum_comm (s := univ (α := {q : Fin 4 × Fin 4 // q.1 < q.2})),
      mul_sum]
    refine sum_congr rfl fun x _ => ?_
    refine (sum_congr rfl fun q _ => by rw [show (x, q) = (x, q.1, q.2) from rfl, g1_mulVec]).trans
      (sum_pairs (fun μ ν => ‖cl φ (Ac i z y) x μ ν‖ ^ 2) (fun μ ν => ?_) fun μ => ?_)
    · have : cl φ (Ac i z y) x μ ν = -cl φ (Ac i z y) x ν μ := by unfold cl; ring
      rw [this, norm_neg]
    · simp [cl]
  rw [e1, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
  unfold QT Q1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [nsq_ch, ch_Flin]
  congr 2
  unfold Flin dY
  simp only [Pi.sub_apply, Pi.add_apply]
  have h : ∀ (a : ℝ) (q : V3), Rt a q 0 = q 0 := fun a q => rfl
  rw [h, h, Yc_neutral, Yc_neutral, Yc_neutral, Yc_neutral]; ring

/-- The Gaussian integral around the flat connection. -/
def GG (i : Fin 4) (θ : Fin 4 → ℝ) (t : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : ℝ≥0∞ :=
  ∫⁻ z : Fin 3 → ℂ, ∫⁻ y : Off N → V3, ex (-(t / 2 * QT θ (Yc i z y)))

theorem Q1_smul (s : ℝ) (v : Off N → ℝ) : Q1 (s • v) = s ^ 2 * Q1 v := by
  have h : ∀ ℓ : Link (QTorus N), cfg (0 : ℝ) 0 (s • v) ℓ = s * cfg (0 : ℝ) 0 v ℓ := fun ℓ => by
    unfold cfg; split_ifs <;> simp
  unfold Q1 dY
  rw [mul_sum]
  exact sum_congr rfl fun p _ => by simp only [h]; ring

theorem q1_int {t : ℝ} (ht : 0 < t) :
    ∫⁻ v : Off N → ℝ, ex (-(t / 2 * Q1 v)) = ENNReal.ofReal ((√t ^ nO N)⁻¹) * AN1 N := by
  have hm : Measurable fun v : Off N → ℝ => ex (-(1 / 2 * Q1 v)) := measurable_ex.comp (measurable_Q1.const_mul _).neg
  have h := lintegral_scale (volume : Measure (Off N → ℝ)) hm (Real.sqrt_pos.2 ht)
  have hf : Module.finrank ℝ (Off N → ℝ) = nO N := by simp [nO]
  rw [hf] at h
  rw [AN1, ← h]
  refine lintegral_congr fun v => ?_
  rw [Q1_smul, Real.sq_sqrt ht.le]; congr 1; ring

/-- **The one-loop weight in the axial gauge, exactly.** -/
theorem GG_eq {L : ℕ} (hB : Bx L N) {θ : Fin 4 → ℝ} (hθ : ∀ μ, |2 * θ μ| ≤ Real.pi) (i : Fin 4) (hi : 0 < cw (2 * θ i))
    {t : ℝ} (ht : 0 < t) :
    GG i θ t N = gN N t * ENNReal.ofReal ((2 * Real.pi / t) ^ 3 * (N 0 : ℝ) ^ 4 /
      (nV N * cw (2 * θ i) * rho N (fun μ => 2 * θ μ) ^ 2)) := by
  set φ : Fin 4 → ℝ := fun μ => 2 * θ μ with hφ
  have h0 : φ ≠ 0 := fun h => by
    have : 2 * θ i = 0 := congrFun h i
    rw [this, cw_zero] at hi; exact lt_irrefl _ hi
  have hD := Dt_pos hB hθ h0
  have hd : 0 < cw (φ i) * Dt N φ ^ 2 := by positivity
  have hdet := det_ch hB hθ h0 i
  rw [← Gc_gram] at hdet
  have hg := cgauss (Gc N i φ) hd hdet ht
  have hcard : Fintype.card (Rx N) = nO N + 3 := by simp [nO, add_comm]
  rw [hcard] at hg
  have hF : Measurable (Function.uncurry fun (a : Off N → ℝ) (ζ : Rx N → ℂ) =>
      ex (-(t / 2 * Q1 a)) * ex (-(t / 2 * (1 / 2 * ∑ k, ‖(Gc N i φ *ᵥ ζ) k‖ ^ 2)))) := by
    refine ((measurable_ex.comp (measurable_Q1.const_mul _).neg).comp measurable_fst).mul
      (Measurable.comp (g := fun ζ : Rx N → ℂ => ex (-(t / 2 * (1 / 2 * ∑ k, ‖(Gc N i φ *ᵥ ζ) k‖ ^ 2)))) ?_ measurable_snd)
    refine measurable_ex.comp (Continuous.measurable ?_)
    unfold mulVec dotProduct
    fun_prop
  have h1 : GG i θ t N = (ENNReal.ofReal ((√t ^ nO N)⁻¹) * AN1 N) *
      ENNReal.ofReal ((2 * Real.pi / t) ^ (nO N + 3) / (cw (φ i) * Dt N φ ^ 2)) := by
    rw [← q1_int ht, ← hg]
    unfold GG
    simp only [QT_split, mul_add, neg_add, ex_add]
    rw [lint_split hF]
    simp only [lintegral_const_mul' _ _ (ex_ne_top _)]
    rw [lintegral_mul_const' _ _ (by rw [hg]; exact ENNReal.ofReal_ne_top)]
  -- the constants
  have hV := nV_pos (N := N)
  have hA := det_Am_pos (N := N)
  have htp := tp_pos
  have hp := Real.pi_pos
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hsV : 0 < √(nV N : ℝ) := Real.sqrt_pos.2 hV
  have hN0 : (0 : ℝ) < N 0 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have hnO : tp ^ (3 * nV N) / tp ^ 3 = tp ^ nO N := by
    rw [← nO_eq, pow_add]; field_simp
  have hA1 : AN1 N = ENNReal.ofReal (√(nV N) * (Am N).det⁻¹ * tp ^ nO N) := by rw [AN1_eq, hnO]
  rw [h1, gN, AN_eq_cube, hA1, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e1 : (2 * Real.pi / t) ^ (nO N + 3) = (tp ^ nO N) ^ 2 * ((√t ^ nO N)⁻¹) ^ 2 * (2 * Real.pi / t) ^ 3 := by
    have a1 : tp ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    have a2 : √t ^ 2 = t := Real.sq_sqrt ht.le
    have a3 : 2 * Real.pi / t = tp ^ 2 * (√t)⁻¹ ^ 2 := by rw [a1, inv_pow, a2]; rfl
    rw [pow_add]
    congr 1
    rw [a3, mul_pow, inv_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 2 (nO N)]
  have e2 : √(nV N : ℝ) ^ 3 = nV N * √(nV N : ℝ) := by
    rw [show √(nV N : ℝ) ^ 3 = √(nV N : ℝ) ^ 2 * √(nV N : ℝ) by ring, Real.sq_sqrt hV.le]
  have e3 : √t ^ (3 * nO N) = (√t ^ nO N) ^ 3 := by rw [← pow_mul]; congr 1; ring
  have hc : cw (φ i) ≠ 0 := hi.ne'
  have hD' : Dt N φ ≠ 0 := hD.ne'
  show _ = _ * (_ / (_ * cw (φ i) * rho N φ ^ 2))
  rw [e1, e3, mul_pow, mul_pow, e2, rho]
  field_simp

end YangMills.TrackVW
