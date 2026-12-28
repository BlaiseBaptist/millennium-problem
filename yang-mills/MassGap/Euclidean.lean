import Mathlib
import ChallengeSpec
import MassGap.Gap

/-! # Euclidean correlations and the Hamiltonian

One direction of Osterwalder-Schrader reconstruction for a `Hierarchy`: matrix elements of
`e^{-tH}` between Euclidean word vectors are integrals of the selected correlation, with the
right-hand group of points shifted by Euclidean time `t`.

Main results (namespace `YangMills`):
* `Euclid.poisson_formula`, `Euclid.tendsto_of_boundary`, `Euclid.tendsto_triple`: holomorphic
  functions on upper half planes are determined by, and converge with, their boundary values.
* `Euclid.translate_growth`: uniform boundedness for multilinear functionals on Schwartz space.
* `WightmanTheory.euclid`, `inner_euclid`, `euclid_add`: the semigroup `e^{-tH}` as a Poisson
  average of unitary time translations; its diagonal is the Laplace transform of the energy law.
* `Hierarchy.word_euclid_tendsto`: Wightman words, as a limit of the smeared continuation.
* `Hierarchy.inner_euclideanVector`, `Hierarchy.laplace_euclideanVector`: words of any length,
  in terms of the selected Euclidean correlation.
* `Hierarchy.laplace_twoPoint`, `Hierarchy.inner_twoPoint`: the two-point case.

Two inputs are not in `Reconstructed` and appear as named hypotheses:
`Hierarchy.PolynomialTube` and `WightmanTheory.TranslationTrivial`. -/

noncomputable section
namespace YangMills.Euclid
open MeasureTheory Filter Set Complex
open scoped Topology

/-! ### The weighted Poisson formula on the upper half plane -/

/-- The Poisson kernel of the upper half plane at `iτ`, times a power weight which makes
it reproduce holomorphic functions of polynomial growth. -/
def poissonWeight (L : ℕ) (τ y : ℝ) : ℂ :=
  ((τ / Real.pi / (y ^ 2 + τ ^ 2) : ℝ) : ℂ) * ((τ * I + I) / (y + I)) ^ L

theorem add_I_ne_zero {z : ℂ} (hz : 0 ≤ z.im) : z + I ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this; linarith

theorem integral_inv_sq_add_sq {τ : ℝ} (hτ : 0 < τ) :
    ∫ y : ℝ, (y ^ 2 + τ ^ 2)⁻¹ = Real.pi / τ := by
  have h := Measure.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹) τ⁻¹
  rw [integral_univ_inv_one_add_sq, inv_inv, abs_of_pos hτ] at h
  have h2 : (fun y : ℝ => (y ^ 2 + τ ^ 2)⁻¹) = fun y => τ⁻¹ ^ 2 * (1 + (τ⁻¹ * y) ^ 2)⁻¹ := by
    ext y; field_simp; ring
  rw [h2, integral_const_mul, h, smul_eq_mul]; field_simp

theorem integrable_inv_sq_add_sq {τ : ℝ} (hτ : 0 < τ) :
    Integrable fun y : ℝ => (y ^ 2 + τ ^ 2)⁻¹ := by
  by_contra h
  have := integral_undef h
  rw [integral_inv_sq_add_sq hτ] at this
  have : 0 < Real.pi / τ := by positivity
  linarith

/-- A bounded holomorphic function on the closed upper half plane has zero Poisson defect. -/
theorem poisson_defect {D : ℂ → ℂ} {ε C τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hD : DifferentiableOn ℂ D {z | -ε < z.im}) (hC : ∀ z : ℂ, 0 ≤ z.im → ‖D z‖ ≤ C) :
    ∫ y : ℝ, (D y - D (τ * I)) * (((y ^ 2 + τ ^ 2)⁻¹ : ℝ) : ℂ) = 0 := by
  set c : ℂ := τ * I with hc
  set Q : ℂ → ℂ := fun z => dslope D c z / (z + c) with hQ
  have hopen : IsOpen {z : ℂ | -ε < z.im} := isOpen_lt continuous_const continuous_im
  have hcim : c.im = τ := by simp [hc]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  have hne : ∀ z : ℂ, 0 ≤ z.im → z + c ≠ 0 := fun z hz h => by
    have := congrArg Complex.im h
    rw [add_im, hcim] at this; simp at this; linarith
  have hds : DifferentiableOn ℂ (dslope D c) {z | -ε < z.im} :=
    (differentiableOn_dslope (hopen.mem_nhds (by simp only [mem_setOf_eq, hcim]; linarith))).mpr hD
  have hQd : DifferentiableOn ℂ Q {z | 0 ≤ z.im} := by
    refine (hds.mono fun z hz => ?_).div (by fun_prop) hne
    simp only [mem_setOf_eq] at hz ⊢; linarith
  have hval : ∀ z : ℂ, z ≠ c → Q z = (D z - D c) / ((z - c) * (z + c)) := fun z hz => by
    simp only [hQ, dslope_of_ne _ hz, slope_def_field]; field_simp
  have hlow : ∀ z : ℂ, 0 ≤ z.im → ∀ R : ℝ, 2 * τ < R → R ≤ ‖z‖ →
      ‖Q z‖ ≤ 8 * C / R ^ 2 := by
    intro z hz R hR hzR
    have hcn : ‖c‖ = τ := by simp [hc, abs_of_pos hτ]
    have h1 : R / 2 ≤ ‖z - c‖ := by have := norm_sub_norm_le z c; linarith
    have h2 : R / 2 ≤ ‖z + c‖ := by
      have := norm_sub_norm_le z (-c); rw [norm_neg, sub_neg_eq_add] at this; linarith
    have hR0 : 0 < R := by linarith
    have hzc : z ≠ c := by rintro rfl; linarith
    rw [hval z hzc, norm_div, norm_mul]
    have h3 : ‖D z - D c‖ ≤ 2 * C := by
      have := norm_sub_le (D z) (D c)
      have := hC z hz; have := hC c (by rw [hcim]; exact hτ.le); linarith
    calc _ ≤ 2 * C / (R / 2 * (R / 2)) := by gcongr
      _ = _ := by field_simp; ring
  have hfun : (fun y : ℝ => (D y - D c) * (((y ^ 2 + τ ^ 2)⁻¹ : ℝ) : ℂ)) = fun y : ℝ => Q y := by
    ext y
    have hyc : (y : ℂ) ≠ c := fun h => by
      have := congrArg Complex.im h; rw [hcim] at this; simp at this; linarith
    rw [hval _ hyc, div_eq_mul_inv]
    congr 1
    rw [show ((y : ℂ) - c) * (y + c) = ((y ^ 2 + τ ^ 2 : ℝ) : ℂ) by
      rw [hc]; push_cast; ring_nf; rw [I_sq]; ring]
    push_cast; rfl
  rw [hfun]
  have hint : Integrable fun y : ℝ => Q y := by
    rw [← hfun]
    refine ((integrable_inv_sq_add_sq hτ).ofReal (𝕜 := ℂ)).bdd_mul (c := 2 * C) ?_ ?_
    · have : Continuous fun y : ℝ => D y := by
        refine hD.continuousOn.comp_continuous continuous_ofReal fun y => ?_
        simp [hε]
      exact (this.sub continuous_const).aestronglyMeasurable
    · refine ae_of_all _ fun y => ?_
      have := norm_sub_le (D y) (D c)
      have := hC y (by simp); have := hC c (by rw [hcim]; exact hτ.le); linarith
  have hlim := intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  refine tendsto_nhds_unique hlim ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hz : Tendsto (fun R : ℝ => 32 * C / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (2 * τ)] with R hR
  have hR0 : 0 < R := by linarith
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Q (-R : ℂ) (R + R * I)
    (hQd.mono fun z hz => by
      have := hz.2
      simp [uIcc_of_le hR0.le] at this
      exact this.1)
  simp only [neg_re, ofReal_re, add_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, neg_im, neg_zero, add_im, mul_im, zero_add, ofReal_zero, zero_mul, ofReal_neg] at hrect
  have e : (∫ x in (-R)..R, Q x) = (∫ x in (-R)..R, Q (x + R * I)) -
      I • (∫ y in (0:ℝ)..R, Q (R + y * I)) + I • (∫ y in (0:ℝ)..R, Q (-R + y * I)) := by
    linear_combination hrect
  have b1 : ‖∫ x in (-R)..R, Q (x + R * I)‖ ≤ 8 * C / R ^ 2 * |R - -R| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x _ =>
      hlow _ (by simp [hR0.le]) R hR (by
        refine le_trans ?_ (abs_im_le_norm _); simp [abs_of_pos hR0])
  have b2 : ‖∫ y in (0:ℝ)..R, Q (R + y * I)‖ ≤ 8 * C / R ^ 2 * |R - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
      rw [uIoc_of_le hR0.le] at hx
      exact hlow _ (by simp [hx.1.le]) R hR (by
        refine le_trans ?_ (abs_re_le_norm _); simp [abs_of_pos hR0])
  have b3 : ‖∫ y in (0:ℝ)..R, Q (-R + y * I)‖ ≤ 8 * C / R ^ 2 * |R - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
      rw [uIoc_of_le hR0.le] at hx
      exact hlow _ (by simp [hx.1.le]) R hR (by
        refine le_trans ?_ (abs_re_le_norm _); simp [abs_of_pos hR0])
  rw [show |R - -R| = 2 * R by rw [abs_of_pos] <;> linarith] at b1
  rw [sub_zero, abs_of_pos hR0] at b2 b3
  simp only [id_eq]
  rw [e]
  calc _ ≤ ‖∫ x in (-R)..R, Q (x + R * I)‖ + ‖I • ∫ y in (0:ℝ)..R, Q (R + y * I)‖ +
        ‖I • ∫ y in (0:ℝ)..R, Q (-R + y * I)‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ 8 * C / R ^ 2 * (2 * R) + 8 * C / R ^ 2 * R + 8 * C / R ^ 2 * R := by
        rw [norm_smul, norm_smul, norm_I, one_mul, one_mul]; gcongr
    _ = _ := by field_simp; ring

/-- **Weighted Poisson formula.** A holomorphic function of polynomial growth on the closed
upper half plane is reproduced on the imaginary axis from its real boundary values. -/
theorem poisson_formula {g : ℂ → ℂ} {ε C τ : ℝ} {L : ℕ} (hε : 0 < ε) (hτ : 0 < τ)
    (hg : DifferentiableOn ℂ g {z | -ε < z.im})
    (hC : ∀ z : ℂ, 0 ≤ z.im → ‖g z‖ ≤ C * ‖z + I‖ ^ L) :
    ∫ y : ℝ, poissonWeight L τ y * g y = g (τ * I) := by
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  have hne : ∀ z : ℂ, -(min ε 1) < z.im → z + I ≠ 0 := fun z hz h => by
    have := congrArg Complex.im h
    have h1 := min_le_right ε 1
    simp at this; linarith
  set D : ℂ → ℂ := fun z => g z / (z + I) ^ L with hDdef
  have hD : DifferentiableOn ℂ D {z | -(min ε 1) < z.im} := by
    refine (hg.mono fun z hz => ?_).div (by fun_prop) fun z hz => pow_ne_zero _ (hne z hz)
    have := min_le_left ε 1
    simp only [mem_setOf_eq] at hz ⊢; linarith
  have hDC : ∀ z : ℂ, 0 ≤ z.im → ‖D z‖ ≤ C := fun z hz => by
    have : 0 < ‖z + I‖ := norm_pos_iff.mpr (add_I_ne_zero hz)
    rw [hDdef]; simp only [norm_div, norm_pow]
    rw [div_le_iff₀ (by positivity)]; exact hC z hz
  have h := poisson_defect hε' hτ hD hDC
  have hi : Integrable fun y : ℝ => (((y ^ 2 + τ ^ 2)⁻¹ : ℝ) : ℂ) :=
    (integrable_inv_sq_add_sq hτ).ofReal (𝕜 := ℂ)
  have hDi : Integrable fun y : ℝ => D y * (((y ^ 2 + τ ^ 2)⁻¹ : ℝ) : ℂ) := by
    refine hi.bdd_mul (c := C) ?_ (ae_of_all _ fun y => hDC y (by simp))
    refine (hD.continuousOn.comp_continuous continuous_ofReal fun y => ?_).aestronglyMeasurable
    simp [hε]
  simp_rw [sub_mul] at h
  rw [integral_sub hDi (hi.const_mul _), integral_const_mul] at h
  have hr : ∫ y : ℝ, (((y ^ 2 + τ ^ 2)⁻¹ : ℝ) : ℂ) = ((Real.pi / τ : ℝ) : ℂ) := by
    rw [← integral_inv_sq_add_sq hτ]; exact integral_ofReal
  rw [hr, sub_eq_zero] at h
  have hτi : (τ : ℂ) * I + I ≠ 0 := add_I_ne_zero (by simp [hτ.le])
  have e : (fun y : ℝ => poissonWeight L τ y * g y) = fun y : ℝ =>
      ((τ / Real.pi : ℝ) : ℂ) * (τ * I + I) ^ L * (D y * (((y ^ 2 + τ ^ 2)⁻¹ : ℝ) : ℂ)) := by
    ext y
    simp only [poissonWeight, hDdef, div_pow]; push_cast; ring
  rw [e, integral_const_mul, h, hDdef]
  have : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp := pow_ne_zero L hτi
  push_cast
  calc _ = ((τ : ℂ) * I + I) ^ L / (τ * I + I) ^ L * g (τ * I) * (τ / τ) * (Real.pi / Real.pi) := by
        ring
    _ = _ := by rw [div_self hp, div_self ‹(τ:ℂ) ≠ 0›, div_self ‹(Real.pi:ℂ) ≠ 0›]; ring

theorem continuous_poissonWeight (L : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (poissonWeight L τ) := by
  unfold poissonWeight
  refine Continuous.mul (continuous_ofReal.comp ?_) (Continuous.pow ?_ _)
  · exact continuous_const.div (by fun_prop) fun y => by positivity
  · exact continuous_const.div (by fun_prop) fun y => add_I_ne_zero (by simp)

/-- The conjugate kernel is the reflected kernel. -/
theorem conj_poissonWeight (L : ℕ) (τ y : ℝ) :
    (starRingEnd ℂ) (poissonWeight L τ y) = poissonWeight L τ (-y) := by
  simp only [poissonWeight, map_mul, map_pow, map_div₀, map_add, conj_ofReal, conj_I]
  congr 2
  · norm_num
  · push_cast
    rw [show (τ : ℂ) * -I + -I = -(τ * I + I) by ring, show (y : ℂ) + -I = -(-y + I) by ring,
      neg_div_neg_eq]

/-- `poissonWeight L` integrates every function of growth `‖y + i‖ ^ L`. -/
theorem norm_poissonWeight_mul_le (L : ℕ) {τ y : ℝ} (hτ : 0 < τ) :
    ‖poissonWeight L τ y‖ * ‖(y : ℂ) + I‖ ^ L =
      τ / Real.pi * ‖(τ : ℂ) * I + I‖ ^ L * (y ^ 2 + τ ^ 2)⁻¹ := by
  have h : ‖(y : ℂ) + I‖ ≠ 0 := norm_ne_zero_iff.mpr (add_I_ne_zero (by simp))
  have h0 : (0:ℝ) ≤ τ / Real.pi / (y ^ 2 + τ ^ 2) := by positivity
  simp only [poissonWeight, norm_mul, norm_pow, norm_div, norm_real, Real.norm_of_nonneg h0, div_pow]
  have h' := pow_ne_zero L h
  rw [div_eq_mul_inv, mul_assoc, div_mul_cancel₀ _ h']; ring

theorem integrable_poissonWeight_norm (L : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Integrable fun y : ℝ => ‖poissonWeight L τ y‖ * ‖(y : ℂ) + I‖ ^ L := by
  simp_rw [norm_poissonWeight_mul_le L hτ]
  exact (integrable_inv_sq_add_sq hτ).const_mul _

theorem integrable_poissonWeight_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {L : ℕ} {τ C : ℝ} (hτ : 0 < τ) {g : ℝ → E} (hg : AEStronglyMeasurable g)
    (hC : ∀ y, ‖g y‖ ≤ C * ‖(y : ℂ) + I‖ ^ L) :
    Integrable fun y => poissonWeight L τ y • g y := by
  refine ((integrable_poissonWeight_norm L hτ).const_mul C).mono'
    ((continuous_poissonWeight L hτ).aestronglyMeasurable.smul hg) (ae_of_all _ fun y => ?_)
  rw [norm_smul]
  calc _ ≤ ‖poissonWeight L τ y‖ * (C * ‖(y : ℂ) + I‖ ^ L) := by gcongr; exact hC y
    _ = _ := by ring

/-- Dominated convergence against the weighted kernel. -/
theorem tendsto_poissonWeight {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {L : ℕ}
    {τ C : ℝ} (hτ : 0 < τ) {g : ι → ℝ → ℂ} {G : ℝ → ℂ}
    (hg : ∀ᶠ i in l, AEStronglyMeasurable (g i))
    (hC : ∀ᶠ i in l, ∀ y, ‖g i y‖ ≤ C * ‖(y : ℂ) + I‖ ^ L)
    (hG : ∀ y, Tendsto (fun i => g i y) l (𝓝 (G y))) :
    Tendsto (fun i => ∫ y, poissonWeight L τ y * g i y) l
      (𝓝 (∫ y, poissonWeight L τ y * G y)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => C * (‖poissonWeight L τ y‖ * ‖(y : ℂ) + I‖ ^ L))
    (hg.mono fun i hi => (continuous_poissonWeight L hτ).aestronglyMeasurable.mul hi)
    (hC.mono fun i hi => ae_of_all _ fun y => ?_)
    ((integrable_poissonWeight_norm L hτ).const_mul C)
    (ae_of_all _ fun y => (hG y).const_mul _)
  rw [norm_mul]
  calc _ ≤ ‖poissonWeight L τ y‖ * (C * ‖(y : ℂ) + I‖ ^ L) := by gcongr; exact hi y
    _ = _ := by ring

/-- **Uniqueness from boundary values, with convergence.** Let `u i` be holomorphic of
polynomial growth on the closed upper half plane, uniformly tempered on the real axis, and
converge pointwise there to the values of `m`, of the same class. Then `u i` converges to
`m` on the imaginary axis. -/
theorem tendsto_of_boundary {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → ℂ → ℂ} {m : ℂ → ℂ} {L : ℕ} {ε C K τ : ℝ} (hτ : 0 < τ)
    (hu : ∀ᶠ i in l, ∃ ε > 0, ∃ C, DifferentiableOn ℂ (u i) {z | -ε < z.im} ∧
      ∀ z : ℂ, 0 ≤ z.im → ‖u i z‖ ≤ C * ‖z + I‖ ^ L)
    (hK : ∀ᶠ i in l, ∀ y : ℝ, ‖u i y‖ ≤ K * ‖(y : ℂ) + I‖ ^ L)
    (hε : 0 < ε) (hm : DifferentiableOn ℂ m {z | -ε < z.im})
    (hmC : ∀ z : ℂ, 0 ≤ z.im → ‖m z‖ ≤ C * ‖z + I‖ ^ L)
    (hlim : ∀ y : ℝ, Tendsto (fun i => u i y) l (𝓝 (m y))) :
    Tendsto (fun i => u i (τ * I)) l (𝓝 (m (τ * I))) := by
  rw [← poisson_formula hε hτ hm hmC]
  refine (tendsto_poissonWeight hτ (hu.mono ?_) hK hlim).congr' (hu.mono ?_)
  · rintro i ⟨ε, hε, C, hd, -⟩
    refine (hd.continuousOn.comp_continuous continuous_ofReal fun y => ?_).aestronglyMeasurable
    simpa using hε
  · rintro i ⟨ε, hε, C, hd, hC⟩
    exact poisson_formula hε hτ hd hC

end YangMills.Euclid
end

noncomputable section
namespace YangMills.Euclid
open MeasureTheory Filter Set
open scoped Topology SchwartzMap ContDiff

/-! ### Uniform boundedness on Schwartz space, for multilinear functionals -/
section Bounded
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A sequence of Schwartz functions bounded in every seminorm. -/
def BoundedSeq (e : ℕ → 𝓢(E, ℂ)) : Prop :=
  ∀ k n : ℕ, ∃ C : ℝ, ∀ j, SchwartzMap.seminorm ℂ k n (e j) ≤ C

theorem summable_smul_of_bounded {e : ℕ → 𝓢(E, ℂ)} {C : ℝ} {k n : ℕ}
    (_ : ∀ j, SchwartzMap.seminorm ℂ k n (e j) ≤ C) (c : lp (fun _ : ℕ => ℂ) 1) :
    (Summable fun j => ‖c j‖ * C) ∧ ∑' j, ‖c j‖ * C = ‖c‖ * C := by
  have h := lp.hasSum_norm (p := 1) (by simp) c
  simp only [ENNReal.toReal_one, Real.rpow_one] at h
  exact ⟨(h.mul_right C).summable, (h.mul_right C).tsum_eq⟩

theorem norm_iteratedFDeriv_smul_le {e : ℕ → 𝓢(E, ℂ)} {C : ℝ} {n : ℕ}
    (hC : ∀ j, SchwartzMap.seminorm ℂ 0 n (e j) ≤ C) (c : ℕ → ℂ) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => (c j • e j) y) x‖ ≤ ‖c j‖ * C := by
  calc _ ≤ SchwartzMap.seminorm ℂ 0 n (c j • e j) :=
        SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (c j • e j) n x
    _ = ‖c j‖ * SchwartzMap.seminorm ℂ 0 n (e j) := map_smul_eq_mul _ _ _
    _ ≤ _ := by gcongr; exact hC j

theorem iter_synth {e : ℕ → 𝓢(E, ℂ)} {C : ℕ → ℝ}
    (hC : ∀ n j, SchwartzMap.seminorm ℂ 0 n (e j) ≤ C n) (c : lp (fun _ : ℕ => ℂ) 1) (n : ℕ)
    (x : E) : iteratedFDeriv ℝ n (fun y => ∑' j, (c j • e j) y) x =
      ∑' j, iteratedFDeriv ℝ n (fun y => (c j • e j) y) x :=
  iteratedFDeriv_tsum_apply (N := ⊤) (f := fun j y => (c j • e j) y)
    (v := fun n j => ‖c j‖ * C n)
    (fun j => (c j • e j).smooth') (fun n _ => (summable_smul_of_bounded (hC n) c).1)
    (fun n j x _ => norm_iteratedFDeriv_smul_le (hC n) c j x) le_top x

/-- The sum of an absolutely summable combination of a bounded sequence. -/
def synth (e : ℕ → 𝓢(E, ℂ)) (he : BoundedSeq e) (c : lp (fun _ : ℕ => ℂ) 1) : 𝓢(E, ℂ) where
  toFun x := ∑' j, (c j • e j) x
  smooth' := by
    choose C hC using fun n => he 0 n
    exact contDiff_tsum (N := ⊤) (v := fun n j => ‖c j‖ * C n) (fun j => (c j • e j).smooth')
      (fun n _ => (summable_smul_of_bounded (hC n) c).1)
      (fun n j x _ => norm_iteratedFDeriv_smul_le (hC n) c j x)
  decay' k n := by
    choose C hC using fun n => he 0 n
    obtain ⟨D, hD⟩ := he k n
    refine ⟨‖c‖ * D, fun x => ?_⟩
    rw [iter_synth hC c n x]
    have hs := summable_smul_of_bounded hD c
    have hb : ∀ j, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => (c j • e j) y) x‖ ≤ ‖c j‖ * D :=
      fun j => by
      calc _ ≤ SchwartzMap.seminorm ℂ k n (c j • e j) :=
            SchwartzMap.le_seminorm ℂ k n (c j • e j) x
        _ = ‖c j‖ * SchwartzMap.seminorm ℂ k n (e j) := map_smul_eq_mul _ _ _
        _ ≤ _ := by gcongr; exact hD j
    have h0 : Summable fun j => ‖iteratedFDeriv ℝ n (fun y => (c j • e j) y) x‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun j => norm_iteratedFDeriv_smul_le (hC n) c j x) (summable_smul_of_bounded (hC n) c).1
    calc _ ≤ ‖x‖ ^ k * ∑' j, ‖iteratedFDeriv ℝ n (fun y => (c j • e j) y) x‖ := by
          gcongr; exact norm_tsum_le_tsum_norm h0
      _ = ∑' j, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => (c j • e j) y) x‖ := tsum_mul_left.symm
      _ ≤ ∑' j, ‖c j‖ * D := (h0.mul_left _).tsum_le_tsum hb hs.1
      _ = _ := hs.2

theorem seminorm_synth_le {e : ℕ → 𝓢(E, ℂ)} (he : BoundedSeq e) {k n : ℕ} {D : ℝ}
    (hD : ∀ j, SchwartzMap.seminorm ℂ k n (e j) ≤ D) (c : lp (fun _ : ℕ => ℂ) 1) :
    SchwartzMap.seminorm ℂ k n (synth e he c) ≤ ‖c‖ * D := by
  have hD0 : 0 ≤ D := (apply_nonneg _ _).trans (hD 0)
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun x => ?_
  choose C hC using fun n => he 0 n
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => ∑' j, (c j • e j) y) x‖ ≤ _
  rw [iter_synth hC c n x]
  have hs := summable_smul_of_bounded hD c
  have hb : ∀ j, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => (c j • e j) y) x‖ ≤ ‖c j‖ * D :=
    fun j => by
    calc _ ≤ SchwartzMap.seminorm ℂ k n (c j • e j) :=
          SchwartzMap.le_seminorm ℂ k n (c j • e j) x
      _ = ‖c j‖ * SchwartzMap.seminorm ℂ k n (e j) := map_smul_eq_mul _ _ _
      _ ≤ _ := by gcongr; exact hD j
  have h0 : Summable fun j => ‖iteratedFDeriv ℝ n (fun y => (c j • e j) y) x‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => norm_iteratedFDeriv_smul_le (hC n) c j x) (summable_smul_of_bounded (hC n) c).1
  calc _ ≤ ‖x‖ ^ k * ∑' j, ‖iteratedFDeriv ℝ n (fun y => (c j • e j) y) x‖ := by
        gcongr; exact norm_tsum_le_tsum_norm h0
    _ = ∑' j, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => (c j • e j) y) x‖ := tsum_mul_left.symm
    _ ≤ ∑' j, ‖c j‖ * D := (h0.mul_left _).tsum_le_tsum hb hs.1
    _ = _ := hs.2

theorem summable_synth {e : ℕ → 𝓢(E, ℂ)} (he : BoundedSeq e) (c : lp (fun _ : ℕ => ℂ) 1) (x : E) :
    Summable fun j => (c j • e j) x := by
  obtain ⟨C, hC⟩ := he 0 0
  refine Summable.of_norm_bounded (summable_smul_of_bounded hC c).1 fun j => ?_
  simpa using norm_iteratedFDeriv_smul_le hC c j x

/-- `synth` as a linear map on `ℓ¹`. -/
def synthLM (e : ℕ → 𝓢(E, ℂ)) (he : BoundedSeq e) : lp (fun _ : ℕ => ℂ) 1 →ₗ[ℂ] 𝓢(E, ℂ) where
  toFun := synth e he
  map_add' c d := by
    ext x
    change ∑' j, ((c + d) j • e j) x = ∑' j, (c j • e j) x + ∑' j, (d j • e j) x
    rw [← (summable_synth he c x).tsum_add (summable_synth he d x)]
    exact tsum_congr fun j => by simp [add_mul]
  map_smul' a c := by
    ext x
    change ∑' j, ((a • c) j • e j) x = a • ∑' j, (c j • e j) x
    rw [smul_eq_mul, ← tsum_mul_left]
    exact tsum_congr fun j => by simp [mul_assoc]

theorem synth_single {e : ℕ → 𝓢(E, ℂ)} (he : BoundedSeq e) (j : ℕ) :
    synth e he (lp.single 1 j (1:ℂ)) = e j := by
  ext x
  change ∑' i, ((lp.single 1 j (1:ℂ) : lp (fun _ : ℕ => ℂ) 1) i • e i) x = _
  rw [tsum_eq_single j]
  · simp
  · intro i hi; simp [lp.single_apply, Pi.single_eq_of_ne hi]

/-- **Uniform boundedness on Schwartz space.** A pointwise bounded family of continuous
functionals is bounded along every bounded sequence. -/
theorem uniform_bound_seq {ι : Type*} (T : ι → 𝓢(E, ℂ) →L[ℂ] ℂ)
    (hT : ∀ f, ∃ C, ∀ i, ‖T i f‖ ≤ C) {e : ℕ → 𝓢(E, ℂ)} (he : BoundedSeq e) :
    ∃ C, ∀ i j, ‖T i (e j)‖ ≤ C := by
  haveI : Fact ((1:ENNReal) ≤ 1) := ⟨le_rfl⟩
  have hb : ∀ i, ∃ M : ℝ, ∀ c, ‖(T i).toLinearMap.comp (synthLM e he) c‖ ≤ M * ‖c‖ := fun i => by
    obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E ℂ)
      ((normSeminorm ℂ ℂ).comp (T i).toLinearMap) (by
        change Continuous fun f => ‖T i f‖
        exact (T i).continuous.norm)
    choose D hD using fun kn : ℕ × ℕ => he kn.1 kn.2
    have hD0 : ∀ kn, 0 ≤ D kn := fun kn => (apply_nonneg _ _).trans (hD kn 0)
    refine ⟨C * ∑ kn ∈ s, D kn, fun c => ?_⟩
    have h1 : ‖T i (synth e he c)‖ ≤ (C • s.sup (schwartzSeminormFamily ℂ E ℂ)) (synth e he c) :=
      hC (synth e he c)
    refine h1.trans ?_
    change (C : ℝ) * (s.sup (schwartzSeminormFamily ℂ E ℂ)) (synth e he c) ≤ _
    rw [mul_assoc]
    gcongr
    refine Seminorm.finset_sup_apply_le
      (mul_nonneg (Finset.sum_nonneg fun _ _ => hD0 _) (norm_nonneg _)) fun kn hkn => ?_
    refine (seminorm_synth_le he (hD kn) c).trans ?_
    rw [mul_comm]
    gcongr
    exact Finset.single_le_sum (f := D) (fun _ _ => hD0 _) hkn
  choose M hM using hb
  let g : ι → lp (fun _ : ℕ => ℂ) 1 →L[ℂ] ℂ := fun i => LinearMap.mkContinuous _ (M i) (hM i)
  obtain ⟨C, hC⟩ := banach_steinhaus (g := g) fun c => hT (synth e he c)
  refine ⟨C, fun i j => ?_⟩
  have h := (g i).le_opNorm (lp.single 1 j (1:ℂ))
  have h2 : g i (lp.single 1 j (1:ℂ)) = T i (e j) := by
    change T i (synth e he _) = _
    rw [synth_single]
  rw [h2, lp.norm_single (by simp), norm_one, mul_one] at h
  exact h.trans (hC i)

/-- Separate continuity of a multilinear functional. -/
def SepCont {n : ℕ} (T : MultilinearMap ℂ (fun _ : Fin n => 𝓢(E, ℂ)) ℂ) : Prop :=
  ∀ f j, Continuous fun g => T (Function.update f j g)

open Classical in
/-- A pointwise bounded family of separately continuous multilinear functionals is bounded
along bounded sequences, independently chosen in each slot. -/
theorem uniform_bound_multi {ι : Type*} {n : ℕ}
    (T : ι → MultilinearMap ℂ (fun _ : Fin n => 𝓢(E, ℂ)) ℂ) (hc : ∀ i, SepCont (T i))
    (hT : ∀ f, ∃ C, ∀ i, ‖T i f‖ ≤ C) {e : Fin n → ℕ → 𝓢(E, ℂ)} (he : ∀ j, BoundedSeq (e j)) :
    ∃ C, ∀ i (κ : Fin n → ℕ), ‖T i fun j => e j (κ j)‖ ≤ C := by
  have key : ∀ s : Finset (Fin n), ∀ f : Fin n → 𝓢(E, ℂ), ∃ C, ∀ i (κ : Fin n → ℕ),
      ‖T i (s.piecewise (fun j => e j (κ j)) f)‖ ≤ C := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro f; obtain ⟨C, hC⟩ := hT f; exact ⟨C, fun i κ => by simpa using hC i⟩
    | insert a s ha ih =>
      intro f
      let S : ι × (Fin n → ℕ) → 𝓢(E, ℂ) →L[ℂ] ℂ := fun p =>
        ⟨(T p.1).toLinearMap (s.piecewise (fun j => e j (p.2 j)) f) a, hc p.1 _ a⟩
      obtain ⟨C, hC⟩ := uniform_bound_seq S (fun g => by
        obtain ⟨C, hC⟩ := ih (Function.update f a g)
        refine ⟨C, fun p => ?_⟩
        convert hC p.1 p.2 using 2
        change T p.1 _ = _
        congr 1
        ext1 j
        by_cases hj : j = a
        · subst hj; simp [ha]
        · by_cases hs : j ∈ s <;> simp [hj, hs]) (he a)
      refine ⟨C, fun i κ => ?_⟩
      convert hC (i, κ) (κ a) using 2
      change _ = T i _
      congr 1
      ext1 j
      by_cases hj : j = a
      · subst hj; simp
      · by_cases hs : j ∈ s <;> simp [hj, hs]
  obtain ⟨C, hC⟩ := key Finset.univ 0
  exact ⟨C, fun i κ => by simpa using hC i κ⟩

/-! ### Translates -/

abbrev shift (a : E) (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) := f.compSubConstCLM ℂ a

theorem iteratedFDeriv_shift (a : E) (f : 𝓢(E, ℂ)) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (shift a f) x = iteratedFDeriv ℝ n f (x - a) :=
  iteratedFDeriv_comp_sub (f := f) n a x

omit [NormedSpace ℝ E] in
theorem pow_norm_le (x a : E) (k : ℕ) : ‖x‖ ^ k ≤ (1 + ‖a‖) ^ k * (1 + ‖x - a‖) ^ k := by
  rw [← mul_pow]
  gcongr
  have := norm_add_le (x - a) a
  rw [sub_add_cancel] at this
  nlinarith [norm_nonneg a, norm_nonneg (x - a)]

theorem one_add_pow_mul_le (f : 𝓢(E, ℂ)) (k n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x, (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ C :=
  ⟨_, by positivity, fun x => SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, n))
    le_rfl le_rfl f x⟩

theorem seminorm_shift_le (f : 𝓢(E, ℂ)) (k n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ a, SchwartzMap.seminorm ℂ k n (shift a f) ≤ C * (1 + ‖a‖) ^ k := by
  obtain ⟨C, hC0, hC⟩ := one_add_pow_mul_le f k n
  refine ⟨C, hC0, fun a => SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun x => ?_⟩
  rw [iteratedFDeriv_shift]
  calc _ ≤ ((1 + ‖a‖) ^ k * (1 + ‖x - a‖) ^ k) * ‖iteratedFDeriv ℝ n f (x - a)‖ := by
        gcongr; exact pow_norm_le x a k
    _ = (1 + ‖a‖) ^ k * ((1 + ‖x - a‖) ^ k * ‖iteratedFDeriv ℝ n f (x - a)‖) := by ring
    _ ≤ (1 + ‖a‖) ^ k * C := by gcongr; exact hC _
    _ = _ := mul_comm _ _

theorem seminorm_shift_sub_le (f : 𝓢(E, ℂ)) (k n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ a b, SchwartzMap.seminorm ℂ k n (shift a f - shift b f) ≤
      C * (1 + max ‖a‖ ‖b‖) ^ k * ‖a - b‖ := by
  obtain ⟨C, hC0, hC⟩ := one_add_pow_mul_le f k (n + 1)
  refine ⟨C, hC0, fun a b => SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun x => ?_⟩
  set R := max ‖a‖ ‖b‖
  have e : iteratedFDeriv ℝ n (⇑(shift a f - shift b f)) x =
      iteratedFDeriv ℝ n f (x - a) - iteratedFDeriv ℝ n f (x - b) := by
    rw [← iteratedFDeriv_shift, ← iteratedFDeriv_shift]
    exact congrFun (iteratedFDeriv_sub ((shift a f).smooth n) ((shift b f).smooth n)) x
  rw [e]
  have hd : ∀ y ∈ segment ℝ (x - b) (x - a), ‖x‖ ^ k * ‖fderiv ℝ (iteratedFDeriv ℝ n f) y‖ ≤
      C * (1 + R) ^ k := fun y hy => by
    rw [norm_fderiv_iteratedFDeriv]
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hy
    have h1 : x - (s • (x - b) + t • (x - a)) = s • b + t • a := by
      have : x = (s + t) • x := by rw [hst, one_smul]
      nth_rw 1 [this]; module
    have h2 : ‖s • b + t • a‖ ≤ R := by
      calc _ ≤ s * ‖b‖ + t * ‖a‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
        _ ≤ s * R + t * R := by gcongr; exacts [le_max_right _ _, le_max_left _ _]
        _ = R := by rw [← add_mul, hst, one_mul]
    set y := s • (x - b) + t • (x - a)
    have h3 : ‖x‖ ≤ (1 + R) * (1 + ‖y‖) := by
      have := norm_add_le (x - y) y
      rw [sub_add_cancel, h1] at this
      nlinarith [norm_nonneg y, norm_nonneg (s • b + t • a)]
    calc _ ≤ ((1 + R) * (1 + ‖y‖)) ^ k * ‖iteratedFDeriv ℝ (n + 1) f y‖ := by gcongr
      _ = (1 + R) ^ k * ((1 + ‖y‖) ^ k * ‖iteratedFDeriv ℝ (n + 1) f y‖) := by rw [mul_pow]; ring
      _ ≤ (1 + R) ^ k * C := by gcongr; exact hC y
      _ = _ := mul_comm _ _
  have hdiff : Differentiable ℝ (iteratedFDeriv ℝ n f) :=
    (f.smooth (n + 1 : ℕ)).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
  rcases eq_or_ne (‖x‖ ^ k) 0 with h0 | h0
  · rw [h0, zero_mul]; positivity
  · have hpos : 0 < ‖x‖ ^ k := lt_of_le_of_ne (by positivity) h0.symm
    have := (convex_segment (x - b) (x - a)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (C := C * (1 + R) ^ k / ‖x‖ ^ k) (fun y _ => hdiff y)
      (fun y hy => by rw [le_div_iff₀ hpos, mul_comm]; exact hd y hy)
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [show x - a - (x - b) = b - a by abel, norm_sub_rev b a] at this
    calc _ ≤ ‖x‖ ^ k * (C * (1 + R) ^ k / ‖x‖ ^ k * ‖a - b‖) := by gcongr
      _ = _ := by field_simp

theorem boundedSeq_shift (f : 𝓢(E, ℂ)) (a : ℕ → E) (w : ℕ → ℝ) (hw : ∀ k, ‖a k‖ ≤ w k) :
    BoundedSeq fun k => (((1 + w k) ^ k)⁻¹ : ℂ) • shift (a k) f := by
  intro p n
  obtain ⟨C, hC0, hC⟩ := seminorm_shift_le f p n
  have hw0 : ∀ k, 0 ≤ w k := fun k => (norm_nonneg _).trans (hw k)
  refine ⟨C * ∑ i ∈ Finset.range (p + 1), (1 + w i) ^ p, fun k => ?_⟩
  have hS : 1 ≤ ∑ i ∈ Finset.range (p + 1), (1 + w i) ^ p := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => (1 + w i) ^ p)
      (fun i _ => by have := hw0 i; positivity) (Finset.mem_range.mpr (Nat.succ_pos p)))
    exact one_le_pow₀ (by have := hw0 0; linarith)
  have hk := hw0 k
  have h1 : (1:ℝ) ≤ 1 + w k := by linarith
  rw [map_smul_eq_mul]
  have hn : ‖(((1 + w k : ℂ) ^ k)⁻¹)‖ = ((1 + w k) ^ k)⁻¹ := by
    rw [norm_inv, norm_pow]; congr 2
    rw [show (1 + (w k : ℂ)) = ((1 + w k : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  rw [hn]
  have h2 : ((1 + w k) ^ k)⁻¹ * (C * (1 + ‖a k‖) ^ p) ≤ C * (((1 + w k) ^ k)⁻¹ * (1 + w k) ^ p) := by
    calc _ ≤ ((1 + w k) ^ k)⁻¹ * (C * (1 + w k) ^ p) := by gcongr; exact hw k
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left (hC (a k)) (by positivity)).trans (h2.trans ?_)
  gcongr
  rcases le_or_gt p k with h | h
  · refine le_trans ?_ hS
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact pow_le_pow_right₀ h1 h
  · calc _ ≤ 1 * (1 + w k) ^ p := by gcongr; exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)
      _ ≤ _ := by
        rw [one_mul]
        exact Finset.single_le_sum (f := fun i => (1 + w i) ^ p)
          (fun i _ => by have := hw0 i; positivity) (Finset.mem_range.mpr (by omega))

/-- **Uniform polynomial growth under translation.** -/
theorem translate_growth {ι : Type*} {n : ℕ}
    (T : ι → MultilinearMap ℂ (fun _ : Fin n => 𝓢(E, ℂ)) ℂ) (hc : ∀ i, SepCont (T i))
    (hT : ∀ f, ∃ C, ∀ i, ‖T i f‖ ≤ C) (f : Fin n → 𝓢(E, ℂ)) :
    ∃ (C : ℝ) (L : ℕ), 0 ≤ C ∧ ∀ i (a : Fin n → E),
      ‖T i fun j => shift (a j) (f j)‖ ≤ C * (1 + ‖a‖) ^ L := by
  by_contra hcon
  push Not at hcon
  choose i a hia using fun k : ℕ => hcon k (k * n) (Nat.cast_nonneg k)
  have he := fun j => boundedSeq_shift (f j) (fun k => a k j) (fun k => ‖a k‖)
    fun k => norm_le_pi_norm (a k) j
  obtain ⟨C, hC⟩ := uniform_bound_multi T hc hT he
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have h1 := hC (i k) fun _ => k
  rw [(T (i k)).map_smul_univ (fun _ => (((1 + ‖a k‖ : ℂ)) ^ k)⁻¹)] at h1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_smul, norm_pow,
    norm_inv] at h1
  have hn : ‖(1 + (‖a k‖ : ℂ))‖ = 1 + ‖a k‖ := by
    rw [show (1 + (‖a k‖ : ℂ)) = ((1 + ‖a k‖ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hn, inv_pow, ← pow_mul, inv_mul_le_iff₀ (by positivity)] at h1
  have h2 := hia k
  have : (k:ℝ) * (1 + ‖a k‖) ^ (k * n) < (1 + ‖a k‖) ^ (k * n) * C := h2.trans_le h1
  rw [mul_comm, mul_lt_mul_iff_right₀ (by positivity)] at this
  linarith

open Classical in
/-- Translates move continuously, jointly in all slots. -/
theorem continuous_translate {n : ℕ} (T : MultilinearMap ℂ (fun _ : Fin n => 𝓢(E, ℂ)) ℂ)
    (hc : SepCont T) (f : Fin n → 𝓢(E, ℂ)) :
    Continuous fun a : Fin n → E => T fun j => shift (a j) (f j) := by
  rw [continuous_iff_seqContinuous]
  intro a b hab
  have haj : ∀ j, Tendsto (fun k => a k j) atTop (𝓝 (b j)) := fun j =>
    (tendsto_pi_nhds.mp hab) j
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ k, ‖a k‖ ≤ M := by
    obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto a hab).exists_norm_le
    exact ⟨M, fun k => hM _ ⟨k, rfl⟩⟩
  have hbM : ‖b‖ ≤ M := le_of_tendsto hab.norm (Eventually.of_forall hM)
  -- three bounded families: moving translates, the fixed translate, normalized differences
  have b1 : ∀ j, BoundedSeq fun k => shift (a k j) (f j) := fun j p n => by
    obtain ⟨C, hC0, hC⟩ := seminorm_shift_le (f j) p n
    refine ⟨C * (1 + M) ^ p, fun k => (hC _).trans ?_⟩
    gcongr; exact (norm_le_pi_norm (a k) j).trans (hM k)
  have b3 : ∀ j, BoundedSeq fun k => ((‖a k j - b j‖ : ℂ))⁻¹ •
      (shift (a k j) (f j) - shift (b j) (f j)) := fun j p n => by
    obtain ⟨C, hC0, hC⟩ := seminorm_shift_sub_le (f j) p n
    refine ⟨C * (1 + M) ^ p, fun k => ?_⟩
    rw [map_smul_eq_mul, norm_inv, Complex.norm_real, norm_norm]
    have h0 : 0 ≤ M := (norm_nonneg _).trans hbM
    have h1 : max ‖a k j‖ ‖b j‖ ≤ M := max_le ((norm_le_pi_norm (a k) j).trans (hM k))
      ((norm_le_pi_norm b j).trans hbM)
    rcases eq_or_ne ‖a k j - b j‖ 0 with h | h
    · rw [h, inv_zero, zero_mul]; positivity
    · rw [inv_mul_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) h.symm), mul_comm (‖a k j - b j‖)]
      refine (hC _ _).trans ?_; gcongr
  have key : ∀ s : Finset (Fin n), Tendsto (fun k => T (s.piecewise
      (fun j => shift (a k j) (f j)) fun j => shift (b j) (f j))) atTop
      (𝓝 (T fun j => shift (b j) (f j))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have hbd := uniform_bound_multi (fun _ : Unit => T) (fun _ => hc) (fun g => ⟨_, fun _ => le_rfl⟩)
        (e := fun j => if j = i then (fun k => ((‖a k j - b j‖ : ℂ))⁻¹ •
          (shift (a k j) (f j) - shift (b j) (f j))) else if j ∈ s then
          (fun k => shift (a k j) (f j)) else fun _ => shift (b j) (f j)) (fun j => by
            by_cases h : j = i
            · simp only [h, if_true]; exact b3 i
            · by_cases h' : j ∈ s
              · simp only [h, h', if_true, if_false]; exact b1 j
              · simp only [h, h', if_false]; exact fun p n => ⟨_, fun _ => le_rfl⟩)
      obtain ⟨C, hC⟩ := hbd
      have hdiff : Tendsto (fun k => T ((insert i s).piecewise
          (fun j => shift (a k j) (f j)) fun j => shift (b j) (f j)) -
          T (s.piecewise (fun j => shift (a k j) (f j)) fun j => shift (b j) (f j))) atTop (𝓝 0) := by
        have hz : Tendsto (fun k => ‖a k i - b i‖ * C) atTop (𝓝 0) := by
          have := (tendsto_iff_norm_sub_tendsto_zero.mp (haj i)).mul_const C
          rwa [zero_mul] at this
        refine squeeze_zero_norm (fun k => ?_) hz
        set u := s.piecewise (fun j => shift (a k j) (f j)) fun j => shift (b j) (f j) with hu
        have e1 : (insert i s).piecewise (fun j => shift (a k j) (f j))
            (fun j => shift (b j) (f j)) = Function.update u i (shift (a k i) (f i)) := by
          rw [Finset.piecewise_insert]
        have e2 : u = Function.update u i (shift (b i) (f i)) := by
          rw [eq_comm, Function.update_eq_self_iff]; simp [hu, hi]
        have e4 : shift (a k i) (f i) - shift (b i) (f i) = (‖a k i - b i‖ : ℂ) •
            ((‖a k i - b i‖ : ℂ)⁻¹ • (shift (a k i) (f i) - shift (b i) (f i))) := by
          rcases eq_or_ne (a k i) (b i) with h | h
          · simp [h]
          · rw [smul_inv_smul₀]
            exact_mod_cast (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
        rw [e1]
        nth_rw 2 [e2]
        rw [← T.map_update_sub, e4, T.map_update_smul, norm_smul, Complex.norm_real, norm_norm]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine le_of_eq_of_le (congrArg (fun v => ‖T v‖) ?_) (hC () fun _ => k)
        ext1 j
        by_cases h : j = i
        · subst h; simp
        · by_cases h' : j ∈ s <;> simp [h, h', hu]
      simpa using hdiff.add ih
  have := key Finset.univ
  simp only [Finset.piecewise_univ] at this
  exact this

end Bounded
end YangMills.Euclid
end

noncomputable section
namespace YangMills
open MeasureTheory Filter Set Complex
open scoped Topology InnerProductSpace SchwartzMap

/-- The spacetime vector with time coordinate `t` and zero spatial part. -/
def timeVec (t : ℝ) : Spacetime := EuclideanSpace.single timeAxis t

theorem time_timeVec (t : ℝ) : time (timeVec t) = t := by simp [time, timeVec]
theorem spatial_timeVec (t : ℝ) : spatial (timeVec t) = 0 := by
  ext i
  have : i.castSucc ≠ Fin.last 3 := (Fin.castSucc_lt_last i).ne
  change (EuclideanSpace.single (Fin.last 3) t : Spacetime) i.castSucc = 0
  rw [PiLp.single_apply, if_neg this]
theorem norm_timeVec (t : ℝ) : ‖timeVec t‖ = |t| := by simp [timeVec]
theorem timeVec_add (s t : ℝ) : timeVec (s + t) = timeVec s + timeVec t := by
  ext i; by_cases h : i = timeAxis <;> simp [timeVec, h]
theorem timeVec_zero : timeVec 0 = 0 := by simp [timeVec]
theorem inner_timeVec (p : Spacetime) (t : ℝ) : ⟪p, timeVec t⟫_ℝ = t * time p := by
  simp [timeVec, time, EuclideanSpace.inner_single_right]
theorem continuous_timeVec : Continuous timeVec := by
  have : timeVec = fun t : ℝ => t • timeVec 1 := by
    ext t i; simp [timeVec]
  rw [this]; fun_prop

namespace WightmanTheory
open Euclid
variable {H : HilbertSpace} {Lb : FieldLabels} (W : WightmanTheory H Lb)

/-- Unitary time translation. -/
def evolve (t : ℝ) : H.Operator := W.translations.operator (timeVec t)

variable {W}

theorem norm_evolve (t : ℝ) (ψ : H.carrier) : ‖W.evolve t ψ‖ = ‖ψ‖ := W.translations.unitary _ _

theorem continuous_evolve (ψ : H.carrier) : Continuous fun t => W.evolve t ψ :=
  (W.translations.stronglyContinuous ψ).comp continuous_timeVec

theorem evolve_add (s t : ℝ) (ψ : H.carrier) : W.evolve s (W.evolve t ψ) = W.evolve (s + t) ψ := by
  unfold evolve; rw [timeVec_add, ← W.translations.add]; rfl

theorem inner_evolve (w : W.W0) (ψ : H.carrier) (t : ℝ) :
    ⟪ψ, W.evolve t ψ⟫_ℂ = ∫ p, cexp (I * t * time p) ∂W.energyMomentum.diagonal ψ := by
  unfold evolve
  rw [← w.spectralRepresentation, charFun_apply]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [inner_timeVec]; push_cast; ring_nf

theorem time_nonneg_ae (w : W.W0) (ψ : H.carrier) :
    ∀ᵐ p ∂W.energyMomentum.diagonal ψ, 0 ≤ time p := by
  refine measure_mono_null (fun p hp => ?_)
    (W.energyMomentum.diagonal_eq_zero measurableSet_forwardCone.compl w.positiveEnergy ψ)
  exact fun h => hp ((norm_nonneg _).trans h)

theorem one_le_norm_add_I {z : ℂ} (hz : 0 ≤ z.im) : 1 ≤ ‖z + I‖ := by
  refine le_trans ?_ (abs_im_le_norm _)
  rw [add_im, I_im, abs_of_nonneg (by linarith)]; linarith

/-- The scalar Laplace transform hidden in the weighted Poisson formula. -/
theorem poisson_exp (L : ℕ) {τ E : ℝ} (hτ : 0 < τ) (hE : 0 ≤ E) :
    ∫ y : ℝ, poissonWeight L τ y * cexp (I * y * E) = cexp (-(τ * E : ℝ)) := by
  have := poisson_formula (g := fun z => cexp (I * z * E)) (ε := 1) (C := 1) (L := L) one_pos hτ
    (by fun_prop) (fun z hz => by
      rw [one_mul, norm_exp]
      refine le_trans ?_ (one_le_pow₀ (one_le_norm_add_I hz))
      rw [Real.exp_le_one_iff]
      simp; positivity)
  rw [this]; congr 1; push_cast
  linear_combination (τ * E : ℂ) * I_sq

theorem integrable_poisson_evolve (L : ℕ) {τ : ℝ} (hτ : 0 < τ) (ψ : H.carrier) :
    Integrable fun s => poissonWeight L τ s • W.evolve s ψ :=
  integrable_poissonWeight_smul (C := ‖ψ‖) hτ (continuous_evolve ψ).aestronglyMeasurable
    fun y => by
      rw [norm_evolve]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (one_le_norm_add_I (by simp)))

theorem poisson_fubini (w : W.W0) (L : ℕ) {τ : ℝ} (hτ : 0 < τ) (ψ : H.carrier)
    {h : Spacetime → ℂ} (hc : Continuous h)
    (h1 : ∀ᵐ p ∂W.energyMomentum.diagonal ψ, ‖h p‖ ≤ 1) :
    ∫ s : ℝ, poissonWeight L τ s *
        ∫ p, h p * cexp (I * s * time p) ∂W.energyMomentum.diagonal ψ =
      ∫ p, h p * cexp (-(τ * time p : ℝ)) ∂W.energyMomentum.diagonal ψ := by
  simp_rw [← integral_const_mul]
  have ht := continuous_time
  have hp := integrable_poissonWeight_smul (L := L) (τ := τ) (C := 1) (g := fun _ => (1:ℂ)) hτ
    aestronglyMeasurable_const (fun y => by
      rw [norm_one, one_mul]; exact one_le_pow₀ (one_le_norm_add_I (by simp)))
  have hh : Integrable h (W.energyMomentum.diagonal ψ) :=
    (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable h1
  have hd := hp.mul_prod hh
  have hi : Integrable (fun q : ℝ × Spacetime =>
      poissonWeight L τ q.1 * (h q.2 * cexp (I * q.1 * time q.2)))
      (volume.prod (W.energyMomentum.diagonal ψ)) := by
    refine hd.mono (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun q => ?_)
    · exact ((continuous_poissonWeight L hτ).comp continuous_fst).mul
        ((hc.comp continuous_snd).mul (by fun_prop))
    · have : ‖cexp (I * q.1 * time q.2)‖ = 1 := by rw [norm_exp]; simp
      simp [this]
  rw [integral_integral_swap hi]
  refine integral_congr_ae ((time_nonneg_ae w ψ).mono fun p hp => ?_)
  simp only
  rw [← poisson_exp L hτ hp, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun s => by ring)

theorem integral_poisson_diag (w : W.W0) (L : ℕ) {τ : ℝ} (hτ : 0 < τ) (ψ : H.carrier) :
    ⟪ψ, ∫ s, poissonWeight L τ s • W.evolve s ψ⟫_ℂ =
      ((∫ p, Real.exp (-τ * time p) ∂W.energyMomentum.diagonal ψ : ℝ) : ℂ) := by
  rw [← integral_inner (integrable_poisson_evolve L hτ ψ)]
  simp_rw [inner_smul_right, inner_evolve w]
  have := poisson_fubini w L hτ ψ (h := fun _ => 1) continuous_const (ae_of_all _ fun _ => by simp)
  simp only [one_mul] at this
  rw [this, ← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ fun p => by push_cast; ring_nf)

variable (W) in
/-- The Euclidean evolution `e^{-tH}` for `t > 0` (and the identity for `t ≤ 0`), as the
Poisson average of the unitary time translations. `inner_euclid` identifies it. -/
def euclid (t : ℝ) : H.Operator :=
  if h : 0 < t then
    LinearMap.mkContinuous
      { toFun := fun ψ => ∫ s, poissonWeight 0 t s • W.evolve s ψ
        map_add' := fun ψ χ => by
          simp_rw [map_add, smul_add]
          exact integral_add (integrable_poisson_evolve 0 h ψ) (integrable_poisson_evolve 0 h χ)
        map_smul' := fun c ψ => by
          simp_rw [map_smul, RingHom.id_apply, smul_comm _ c]
          exact integral_smul c _ }
      (∫ s, ‖poissonWeight 0 t s‖) (fun ψ => by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        simp_rw [norm_smul, norm_evolve]
        exact integral_mul_const _ _)
  else ContinuousLinearMap.id ℂ _

theorem euclid_of_pos (w : W.W0) (L : ℕ) {t : ℝ} (ht : 0 < t) (ψ : H.carrier) :
    W.euclid t ψ = ∫ s, poissonWeight L t s • W.evolve s ψ := by
  let S : ℕ → H.carrier →ₗ[ℂ] H.carrier := fun L =>
      { toFun := fun ψ => ∫ s, poissonWeight L t s • W.evolve s ψ
        map_add' := fun ψ χ => by
          simp_rw [map_add, smul_add]
          exact integral_add (integrable_poisson_evolve L ht ψ) (integrable_poisson_evolve L ht χ)
        map_smul' := fun c ψ => by
          simp_rw [map_smul, RingHom.id_apply, smul_comm _ c]
          exact integral_smul c _ }
  have h : S 0 = S L := (ext_inner_map _ _).mp fun x => by
    rw [← inner_conj_symm, ← inner_conj_symm (S L x)]
    congr 1
    exact (integral_poisson_diag w 0 ht x).trans (integral_poisson_diag w L ht x).symm
  have h2 : W.euclid t ψ = S 0 ψ := by simp only [euclid, dif_pos ht]; rfl
  rw [h2, h]; rfl

theorem euclid_zero : W.euclid 0 = ContinuousLinearMap.id ℂ _ := by simp [euclid]

/-- **Laplace transform of the energy measure.** `euclid t` is `e^{-tH}`: its diagonal matrix
elements are the Laplace transforms of the energy distributions. -/
theorem inner_euclid (w : W.W0) {t : ℝ} (ht : 0 ≤ t) (ψ : H.carrier) :
    ⟪ψ, W.euclid t ψ⟫_ℂ =
      ((∫ p, Real.exp (-t * time p) ∂W.energyMomentum.diagonal ψ : ℝ) : ℂ) := by
  rcases ht.eq_or_lt with rfl | h
  · rw [euclid_zero]
    have := W.energyMomentum.diagonalIdentity MeasurableSet.univ ψ
    rw [W.energyMomentum.univ] at this
    simpa using this.symm
  · rw [euclid_of_pos w 0 h, integral_poisson_diag w 0 h]

/-- The energy distribution of `U(s) e^{-tH} ψ` against `ψ`. -/
theorem inner_evolve_euclid (w : W.W0) {t : ℝ} (ht : 0 < t) (s : ℝ) (ψ : H.carrier) :
    ⟪ψ, W.evolve s (W.euclid t ψ)⟫_ℂ =
      ∫ p, cexp (-(t * time p : ℝ)) * cexp (I * s * time p) ∂W.energyMomentum.diagonal ψ := by
  have hi := integrable_poisson_evolve (W := W) 0 ht ψ
  rw [euclid_of_pos w 0 ht, ← ContinuousLinearMap.integral_comp_comm _ hi,
    ← integral_inner ((W.evolve s).integrable_comp hi)]
  simp_rw [map_smul, inner_smul_right, evolve_add, inner_evolve w]
  have hc : Continuous fun p => cexp (I * s * time p) := by have := continuous_time; fun_prop
  have := poisson_fubini w 0 ht ψ hc (ae_of_all _ fun p => by rw [norm_exp]; simp)
  refine Eq.trans ?_ (this.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  · exact integral_congr_ae (ae_of_all _ fun p => mul_comm _ _)

/-- `euclid` is a one-parameter semigroup. -/
theorem euclid_add (w : W.W0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    W.euclid (s + t) = (W.euclid s).comp (W.euclid t) := by
  rcases hs.eq_or_lt with rfl | hs'
  · rw [zero_add, euclid_zero]; rfl
  rcases ht.eq_or_lt with rfl | ht'
  · rw [add_zero, euclid_zero]; rfl
  have : (W.euclid (s + t)).toLinearMap = ((W.euclid s).comp (W.euclid t)).toLinearMap := by
    refine (ext_inner_map _ _).mp fun x => ?_
    rw [← inner_conj_symm, ← inner_conj_symm ((((W.euclid s).comp (W.euclid t))).toLinearMap x)]
    congr 1
    change ⟪x, W.euclid (s + t) x⟫_ℂ = ⟪x, W.euclid s (W.euclid t x)⟫_ℂ
    rw [inner_euclid w (by positivity), euclid_of_pos w 0 hs',
      ← integral_inner (integrable_poisson_evolve 0 hs' _)]
    simp_rw [inner_smul_right, inner_evolve_euclid w ht']
    have hc : Continuous fun p => cexp (-(t * time p : ℝ)) := by have := continuous_time; fun_prop
    rw [poisson_fubini w 0 hs' x hc ((time_nonneg_ae w x).mono fun p hp => by
      rw [norm_exp, Real.exp_le_one_iff]
      have := mul_nonneg ht hp
      simp only [neg_re, ofReal_re]; linarith), ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    rw [← Complex.exp_add]; push_cast; ring_nf
  ext x; exact LinearMap.congr_fun this x

/-- Weak continuity of the Euclidean evolution at time zero. -/
theorem tendsto_euclid_zero (w : W.W0) (ψ χ : H.carrier) :
    Tendsto (fun t => ⟪ψ, W.euclid t χ⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪ψ, χ⟫_ℂ) := by
  have diag : ∀ φ : H.carrier, Tendsto (fun t => ⟪W.euclid t φ, φ⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪φ, φ⟫_ℂ) := by
    intro φ
    have h : Tendsto (fun t => ⟪φ, W.euclid t φ⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪φ, φ⟫_ℂ) := by
      have h0 := inner_euclid w le_rfl φ
      rw [euclid_zero] at h0
      change ⟪φ, φ⟫_ℂ = _ at h0
      rw [h0]
      refine Tendsto.congr' (f₁ := fun t =>
        ((∫ p, Real.exp (-t * time p) ∂W.energyMomentum.diagonal φ : ℝ) : ℂ)) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht using (inner_euclid w (le_of_lt ht) φ).symm
      · refine (continuous_ofReal.tendsto _).comp ?_
        refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
          (Eventually.of_forall fun t => ?_) ?_ (integrable_const _) (ae_of_all _ fun p => ?_)
        · have := continuous_time
          exact (by fun_prop : Continuous fun p => Real.exp (-t * time p)).aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin] with t ht
          filter_upwards [time_nonneg_ae w φ] with p hp
          rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
          have : 0 < t := ht
          nlinarith [mul_nonneg this.le hp]
        · exact ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t * time p)).tendsto 0).mono_left
            nhdsWithin_le_nhds
    have := (continuous_conj.tendsto _).comp h
    simpa [Function.comp_def, inner_conj_symm] using this
  have h : Tendsto (fun t => ⟪W.euclid t χ, ψ⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪χ, ψ⟫_ℂ) := by
    have e := fun t => inner_map_polarization' (W.euclid t).toLinearMap χ ψ
    have e0 := inner_map_polarization' (LinearMap.id : H.carrier →ₗ[ℂ] H.carrier) χ ψ
    simp only [ContinuousLinearMap.coe_coe, LinearMap.id_coe, id_eq] at e e0
    simp_rw [e]; rw [e0]
    exact ((((diag _).sub (diag _)).sub ((diag _).const_mul I)).add
      ((diag _).const_mul I)).div_const 4
  have := (continuous_conj.tendsto _).comp h
  simpa [Function.comp_def, inner_conj_symm] using this

end WightmanTheory
end YangMills
end

noncomputable section
namespace YangMills
open MeasureTheory Filter Set Complex
open scoped Topology InnerProductSpace SchwartzMap

theorem conjugateTest_apply (f : TestFunction) (x : Spacetime) :
    conjugateTest f x = (starRingEnd ℂ) (f x) := rfl

theorem conjugateTest_shift (a : Spacetime) (f : TestFunction) :
    conjugateTest (Euclid.shift a f) = Euclid.shift a (conjugateTest f) := rfl

namespace WightmanTheory
open Euclid
variable {H : HilbertSpace} {Lb : FieldLabels} (W : WightmanTheory H Lb)

/-- NAMED INPUT. Translations do not mix the field labels: `U(a) φ_v(f) U(a)⁻¹ = φ_v(f(· - a))`.
The published axioms only say that *some* representation of the Poincaré group acts on labels.
Fields such as `x_μ φ(x)` next to `φ(x)` form a multiplet on which translations act
unipotently, and `W2` allows that. -/
def TranslationTrivial : Prop :=
  ∀ (a : Spacetime) (v : Lb.carrier), W.poincare.onLabels (W.poincare.pureTranslation a) v = v

/-- The vector obtained by applying smeared fields, each translated in time, to the vacuum. -/
def wordVec {n : ℕ} (v : Fin n → Lb.carrier) (f : Fin n → TestFunction) (a : Fin n → ℝ) :
    H.carrier :=
  (W.fields.vector (List.ofFn fun i => (v i, shift (timeVec (a i)) (f i)))).1

variable {W}

theorem onTests_translation (a : Spacetime) (f : TestFunction) :
    W.poincare.onTests (W.poincare.pureTranslation a) f = shift a f := by
  ext x
  rw [W.poincare.pullback, (W.poincare.translationCoordinates a).1,
    (W.poincare.translationCoordinates a).2]
  simp

theorem translate_vector (A : W.Axioms) (hL : W.TranslationTrivial) (a : Spacetime)
    (l : List (Lb.carrier × TestFunction)) :
    W.translations.operator a (W.fields.vector l).1 =
      (W.fields.vector (l.map fun q => (q.1, shift a q.2))).1 := by
  rw [← W.translationCompatibility]
  induction l with
  | nil => exact A.w2.vacuumInvariant _
  | cons q l ih =>
    change W.poincare.onStates _ (W.fields.field q.1 q.2 (W.fields.vector l)).1 = _
    rw [A.w2.fieldCovariance, hL, onTests_translation]
    change _ = (W.fields.field q.1 (shift a q.2) _).1
    congr 2
    exact Subtype.ext ih

theorem evolve_wordVec (A : W.Axioms) (hL : W.TranslationTrivial) (s : ℝ) {n : ℕ}
    (v : Fin n → Lb.carrier) (f : Fin n → TestFunction) (a : Fin n → ℝ) :
    W.evolve s (W.wordVec v f a) = W.wordVec v f fun i => s + a i := by
  unfold evolve wordVec
  rw [translate_vector A hL, List.map_ofFn]
  congr 4
  ext1 i
  simp only [Function.comp_apply, Prod.mk.injEq, true_and]
  unfold shift
  rw [SchwartzMap.compSubConstCLM_comp, ← timeVec_add, add_comm]

/-- The adjoint letter. -/
def adjLetter (W : WightmanTheory H Lb) (q : Lb.carrier × TestFunction) :
    Lb.carrier × TestFunction := (W.adjointLabel q.1, conjugateTest q.2)

theorem inner_vector_vector (A : W.Axioms) (l r : List (Lb.carrier × TestFunction)) :
    ⟪(W.fields.vector l).1, (W.fields.vector r).1⟫_ℂ =
      ⟪W.fields.vacuum.1, (W.fields.vector ((l.map W.adjLetter).reverse ++ r)).1⟫_ℂ := by
  induction l generalizing r with
  | nil => rfl
  | cons q l ih =>
    change ⟪(W.fields.field q.1 q.2 (W.fields.vector l)).1, _⟫_ℂ = _
    rw [A.w1.adjoint]
    have := ih (W.adjLetter q :: r)
    rw [List.map_cons, List.reverse_cons, List.append_assoc]
    exact this

theorem inner_wordVec (A : W.Axioms) {k m : ℕ} (v : Fin k → Lb.carrier) (f : Fin k → TestFunction)
    (a : Fin k → ℝ) (v' : Fin m → Lb.carrier) (g : Fin m → TestFunction) (b : Fin m → ℝ) :
    ⟪W.wordVec v f a, W.wordVec v' g b⟫_ℂ =
      W.fields.vacuumExpectation (Fin.append (fun i => W.adjointLabel (v i.rev)) v')
        (fun j => shift (timeVec (Fin.append (fun i => a i.rev) b j))
          (Fin.append (fun i => conjugateTest (f i.rev)) g j)) := by
  unfold wordVec FieldSystem.vacuumExpectation
  rw [inner_vector_vector A]
  congr 4
  have h1 : ((List.ofFn fun i => (v i, shift (timeVec (a i)) (f i))).map W.adjLetter).reverse =
      List.ofFn fun i : Fin k => (W.adjointLabel (v i.rev),
        shift (timeVec (a i.rev)) (conjugateTest (f i.rev))) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_ofFn, List.length_map,
      List.length_ofFn, adjLetter, conjugateTest_shift]
    simp only [List.length_ofFn] at h2
    have : (⟨k - 1 - i, by omega⟩ : Fin k) = Fin.rev ⟨i, h2⟩ := by ext; simp [Fin.rev]; omega
    rw [this]
  rw [h1, ← List.ofFn_fin_append]
  congr 1
  ext1 j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp

open Classical in
theorem slot (A : W.Axioms) {n : ℕ} (v : Fin n → Lb.carrier) (f : Fin n → TestFunction) (j : Fin n)
    (u : W.fields.domain) : ∃ S : TestFunction →L[ℂ] ℂ, ∀ g, S g =
      ⟪u.1, (W.fields.vector (List.ofFn fun i => (v i, Function.update f j g i))).1⟫_ℂ := by
  induction n generalizing u with
  | zero => exact j.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · let X := W.fields.vector (List.ofFn fun i : Fin n => (v i.succ, f i.succ))
      refine ⟨⟨{ toFun := fun g => ⟪u.1, (W.fields.field (v 0) g X).1⟫_ℂ
                 map_add' := fun g h => by simp
                 map_smul' := fun c g => by simp },
        continuous_const.inner (A.w1.domain.tempered (v 0) X)⟩, fun g => ?_⟩
      rw [List.ofFn_succ]
      simp only [Function.update_self, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
        Function.update_of_ne]
      rfl
    · obtain ⟨S, hS⟩ := ih (fun i => v i.succ) (fun i => f i.succ) j
        (W.fields.field (W.adjointLabel (v 0)) (conjugateTest (f 0)) u)
      refine ⟨S, fun g => ?_⟩
      rw [hS, ← inner_conj_symm, ← A.w1.adjoint, inner_conj_symm, List.ofFn_succ]
      rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]
      have : (fun i : Fin n => (v i.succ, Function.update f j.succ g i.succ)) =
          fun i => (v i.succ, Function.update (fun i => f i.succ) j g i) := by
        ext1 i
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      rw [this]; rfl

/-- The vacuum expectation as a multilinear functional of the tests. -/
def vev (A : W.Axioms) {n : ℕ} (v : Fin n → Lb.carrier) :
    MultilinearMap ℂ (fun _ : Fin n => TestFunction) ℂ where
  toFun f := W.fields.vacuumExpectation v f
  map_update_add' f j g h := by
    obtain ⟨S, hS⟩ := slot A v f j W.fields.vacuum
    have := S.map_add g h
    rw [hS, hS, hS] at this
    unfold FieldSystem.vacuumExpectation
    convert this
  map_update_smul' f j c g := by
    obtain ⟨S, hS⟩ := slot A v f j W.fields.vacuum
    have := S.map_smul c g
    rw [hS, hS] at this
    unfold FieldSystem.vacuumExpectation
    convert this

theorem vev_sepCont (A : W.Axioms) {n : ℕ} (v : Fin n → Lb.carrier) : SepCont (vev A v) := by
  intro f j
  obtain ⟨S, hS⟩ := slot A v f j W.fields.vacuum
  refine S.continuous.congr fun g => ?_
  rw [hS]
  change _ = W.fields.vacuumExpectation v _
  unfold FieldSystem.vacuumExpectation
  congr!

theorem continuous_of_inner {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {F : X → E} (h : Continuous fun p : X × X => ⟪F p.1, F p.2⟫_ℂ) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun y => ‖F y - F x‖ ^ 2) (𝓝 x) (𝓝 0) := by
    have e : ∀ y, ‖F y - F x‖ ^ 2 =
        (⟪F y, F y⟫_ℂ - ⟪F y, F x⟫_ℂ - ⟪F x, F y⟫_ℂ + ⟪F x, F x⟫_ℂ).re := fun y => by
      have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (F y - F x)
      rw [inner_sub_sub_self] at this
      rw [this]; norm_cast
    simp_rw [e]
    have c : Continuous fun y => (⟪F y, F y⟫_ℂ - ⟪F y, F x⟫_ℂ - ⟪F x, F y⟫_ℂ + ⟪F x, F x⟫_ℂ).re :=
      continuous_re.comp ((((h.comp (continuous_id.prodMk continuous_id)).sub
        (h.comp (continuous_id.prodMk continuous_const))).sub
        (h.comp (continuous_const.prodMk continuous_id))).add continuous_const)
    have := c.tendsto x
    simpa using this
  have := h2.sqrt
  simpa [Real.sqrt_sq] using this

theorem continuous_wordVec (A : W.Axioms) {n : ℕ} (v : Fin n → Lb.carrier)
    (f : Fin n → TestFunction) : Continuous (W.wordVec v f) := by
  refine continuous_of_inner ?_
  simp_rw [inner_wordVec A]
  refine (continuous_translate (vev A _) (vev_sepCont A _) _).comp
    (f := fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun j =>
      timeVec (Fin.append (fun i => p.1 i.rev) p.2 j)) ?_
  refine continuous_pi fun j => continuous_timeVec.comp ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left]; fun_prop
  · simp only [Fin.append_right]; fun_prop

theorem growth_wordVec (A : W.Axioms) {n : ℕ} (v : Fin n → Lb.carrier) (f : Fin n → TestFunction) :
    ∃ (C : ℝ) (L : ℕ), 0 ≤ C ∧ ∀ a, ‖W.wordVec v f a‖ ≤ C * (1 + ‖a‖) ^ L := by
  obtain ⟨C, L, hC, h⟩ := translate_growth
    (fun _ : Unit => vev A (Fin.append (fun i => W.adjointLabel (v i.rev)) v))
    (fun _ => vev_sepCont A _) (fun g => ⟨_, fun _ => le_rfl⟩)
    (Fin.append (fun i => conjugateTest (f i.rev)) f)
  refine ⟨C + 1, L, by positivity, fun a => ?_⟩
  have h1 := h () fun j => timeVec (Fin.append (fun i => a i.rev) a j)
  have h2 : ‖W.wordVec v f a‖ ^ 2 ≤ C * (1 + ‖a‖) ^ L := by
    have e := inner_wordVec A v f a v f a
    have e2 : ‖⟪W.wordVec v f a, W.wordVec v f a⟫_ℂ‖ = ‖W.wordVec v f a‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [← e2, e]
    refine h1.trans ?_
    gcongr
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    rw [norm_timeVec]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using norm_le_pi_norm a i.rev
    · rw [Fin.append_right]; exact norm_le_pi_norm a i
  have h3 : (1:ℝ) ≤ (1 + ‖a‖) ^ L := one_le_pow₀ (by linarith [norm_nonneg a])
  have h4 : ‖W.wordVec v f a‖ ^ 2 ≤ ((C + 1) * (1 + ‖a‖) ^ L) ^ 2 := by
    refine h2.trans ?_
    rw [mul_pow]
    have : C ≤ (C + 1) ^ 2 := by nlinarith
    have h5 : (1 + ‖a‖) ^ L ≤ ((1 + ‖a‖) ^ L) ^ 2 := by nlinarith
    gcongr
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h4

end WightmanTheory
end YangMills
end

noncomputable section
namespace YangMills
open MeasureTheory Filter Set Complex
open scoped Topology InnerProductSpace SchwartzMap

namespace Euclid

/-- Differentiation under the integral sign for holomorphic families: a locally uniform
integrable bound on the function alone is enough. -/
theorem differentiableAt_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : ℂ → X → ℂ} {w₀ : ℂ} {r : ℝ} (hr : 0 < r) {b : X → ℝ} (hb : Integrable b μ)
    (hm : ∀ w ∈ Metric.ball w₀ r, AEStronglyMeasurable (G w) μ)
    (hd : ∀ x, DifferentiableOn ℂ (fun w => G w x) (Metric.ball w₀ r))
    (hbd : ∀ w ∈ Metric.ball w₀ r, ∀ x, ‖G w x‖ ≤ b x) :
    DifferentiableAt ℂ (fun w => ∫ x, G w x ∂μ) w₀ := by
  have hr2 : 0 < r / 2 := by positivity
  have hd' : ∀ x, ∀ w ∈ Metric.ball w₀ r, HasDerivAt (fun w => G w x) (deriv (fun w => G w x) w) w :=
    fun x w hw => ((hd x).differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
  have hsub : ∀ w ∈ Metric.ball w₀ (r / 2), Metric.closedBall w (r / 4) ⊆ Metric.ball w₀ r :=
    fun w hw y hy => by
      rw [Metric.mem_ball] at hw ⊢; rw [Metric.mem_closedBall] at hy
      linarith [dist_triangle y w w₀]
  have hder : AEStronglyMeasurable (fun x => deriv (fun w => G w x) w₀) μ := by
    let s : ℕ → ℂ := fun k => w₀ + (r / 2 / (k + 1) : ℝ)
    have hs : Tendsto s atTop (𝓝[≠] w₀) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => ?_⟩
      · have h0 : Tendsto (fun k : ℕ => r / 2 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        have := ((continuous_ofReal.tendsto _).comp h0).const_add w₀
        simpa [s, Function.comp_def] using this
      · have : (r / 2 / ((k : ℝ) + 1)) ≠ 0 := by positivity
        simp only [s, mem_compl_iff, mem_singleton_iff, add_eq_left]
        exact_mod_cast this
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop) (f := fun k x => slope (fun w => G w x) w₀ (s k))
      (fun k => ?_) (ae_of_all _ fun x =>
        (hd' x w₀ (Metric.mem_ball_self hr)).tendsto_slope.comp hs)
    have hsk : s k ∈ Metric.ball w₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [s, add_sub_cancel_left, norm_real]
      rw [Real.norm_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    simp only [slope_def_field]
    simp_rw [div_eq_mul_inv]
    exact AEStronglyMeasurable.mul_const (AEStronglyMeasurable.sub (hm _ hsk) (hm _ (Metric.mem_ball_self hr))) _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun x => b x / (r / 4))
    (F' := fun w x => deriv (fun w => G w x) w) (Metric.ball_mem_nhds w₀ hr2) ?_ ?_ hder ?_
    (hb.div_const _) ?_).2.differentiableAt
  · filter_upwards [Metric.ball_mem_nhds w₀ hr] with w hw using hm w hw
  · exact hb.mono' (hm _ (Metric.mem_ball_self hr))
      (ae_of_all _ (hbd _ (Metric.mem_ball_self hr)))
  · refine ae_of_all _ fun x w hw => ?_
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ fun z hz =>
      hbd z (hsub w hw (Metric.sphere_subset_closedBall hz)) x
    exact ((hd x).mono (by
      rw [closure_ball _ (by positivity)]; exact hsub w hw)).diffContOnCl
  · exact ae_of_all _ fun x w hw => hd' x w (Metric.ball_subset_ball (by linarith) hw)

/-- A holomorphic family on the unit disc which is measurable on the imaginary diameter is
measurable everywhere. -/
theorem measurable_disc {X : Type*} [MeasurableSpace X] {G : ℂ → X → ℂ}
    (hd : ∀ x, DifferentiableOn ℂ (fun w => G w x) (Metric.ball 0 1))
    (hm : ∀ u : ℝ, |u| < 1 → Measurable (G (u * I))) {w : ℂ} (hw : ‖w‖ < 1) :
    Measurable (G w) := by
  have hn : Metric.ball (0:ℂ) 1 ∈ 𝓝 (0:ℂ) := Metric.ball_mem_nhds 0 one_pos
  have key : ∀ n : ℕ, (∀ x, DifferentiableOn ℂ ((Function.swap dslope (0:ℂ))^[n] fun w => G w x)
      (Metric.ball 0 1)) ∧ ∀ u : ℝ, |u| < 1 →
      Measurable fun x => ((Function.swap dslope (0:ℂ))^[n] fun w => G w x) (u * I) := by
    intro n
    induction n with
    | zero => exact ⟨hd, hm⟩
    | succ n ih =>
      have h1 : ∀ x, DifferentiableOn ℂ ((Function.swap dslope (0:ℂ))^[n+1] fun w => G w x)
          (Metric.ball 0 1) := fun x => by
        rw [Function.iterate_succ_apply']
        exact (differentiableOn_dslope hn).mpr (ih.1 x)
      have h2 : ∀ u : ℝ, |u| < 1 → u ≠ 0 →
          Measurable fun x => ((Function.swap dslope (0:ℂ))^[n+1] fun w => G w x) (u * I) := by
        intro u hu hu0
        have hne : (u * I : ℂ) ≠ 0 := by simp [hu0]
        simp_rw [Function.iterate_succ_apply', Function.swap, dslope_of_ne _ hne,
          slope_def_field]
        have h0 := ih.2 0 (by simp)
        simp only [ofReal_zero, zero_mul] at h0
        exact ((ih.2 u hu).sub h0).div_const _
      refine ⟨h1, fun u hu => ?_⟩
      rcases eq_or_ne u 0 with rfl | hu0
      · let s : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
        have hs0 : ∀ k, 0 < s k := fun k => by positivity
        have hs1 : ∀ k, |s k| < 1 := fun k => by
          rw [abs_of_pos (hs0 k)]
          rw [div_lt_one (by positivity)]
          linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
        have hs : Tendsto s atTop (𝓝 0) := tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        refine measurable_of_tendsto_metrizable (fun k => h2 (s k) (hs1 k) (hs0 k).ne')
          (tendsto_pi_nhds.mpr fun x => ?_)
        have hc : ContinuousAt ((Function.swap dslope (0:ℂ))^[n+1] fun w => G w x) ((0:ℝ) * I) := by
          simp only [ofReal_zero, zero_mul]
          exact ((h1 x).differentiableAt hn).continuousAt
        exact hc.tendsto.comp (((continuous_ofReal.tendsto 0).comp hs).mul_const I)
      · exact h2 u hu hu0
  obtain ⟨r, hr1, hr2⟩ := exists_between hw
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hr1
  lift r to NNReal using hr0.le
  have hp : ∀ x, HasFPowerSeriesOnBall (fun w => G w x) (cauchyPowerSeries (fun w => G w x) 0 r) 0 r :=
    fun x => ((hd x).mono (Metric.closedBall_subset_ball hr2)).hasFPowerSeriesOnBall
      (by exact_mod_cast hr0)
  have hc : ∀ n x, (cauchyPowerSeries (fun w => G w x) 0 r).coeff n =
      ((Function.swap dslope (0:ℂ))^[n] fun w => G w x) 0 := fun n x => by
    have := (hp x).hasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope n
    rw [← this.coeff_zero (fun _ => 1)]
    have h2 := FormalMultilinearSeries.coeff_iterate_fslope (p := cauchyPowerSeries (fun w => G w x) 0 r)
      n 0
    rw [zero_add] at h2
    rw [← h2]; rfl
  have hsum : ∀ x, HasSum (fun n : ℕ => w ^ n * ((Function.swap dslope (0:ℂ))^[n] fun w => G w x) 0)
      (G w x) := fun x => by
    have := (hp x).hasSum (y := w) (by
      simp only [Metric.mem_eball, edist_zero_right]
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_lt_coe_iff (norm_nonneg _)).mpr hr1)
    rw [zero_add] at this
    simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, hc, smul_eq_mul] using this
  refine measurable_of_tendsto_metrizable (f := fun N x => ∑ n ∈ Finset.range N,
    w ^ n * ((Function.swap dslope (0:ℂ))^[n] fun w => G w x) 0) (fun N => ?_)
    (tendsto_pi_nhds.mpr fun x => (hsum x).tendsto_sum_nat)
  refine Finset.measurable_sum _ fun n _ => ?_
  have := (key n).2 0 (by simp)
  simp only [ofReal_zero, zero_mul] at this
  exact this.const_mul _

/-- The same in a strip around the real axis, for the point `1`. -/
theorem measurable_strip {X : Type*} [MeasurableSpace X] {G : ℂ → X → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hd : ∀ x, DifferentiableOn ℂ (fun w => G w x) {w | |w.im| < ρ})
    (hm : ∀ u : ℝ, |u| < ρ → Measurable (G (u * I))) : Measurable (G 1) := by
  have hpi := Real.pi_pos
  let q : ℂ → ℂ := fun w => (1 + w) / (1 - w)
  let φ : ℂ → ℂ := fun w => ((2 * ρ / Real.pi : ℝ) : ℂ) * Complex.log (q w)
  have hne : ∀ w ∈ Metric.ball (0:ℂ) 1, 1 - w ≠ 0 := fun w hw h => by
    rw [mem_ball_zero_iff, ← sub_eq_zero.mp h] at hw; simp at hw
  have hq : ∀ w ∈ Metric.ball (0:ℂ) 1, 0 < (q w).re := fun w hw => by
    have h1 := hne w hw
    rw [mem_ball_zero_iff] at hw
    have h2 : normSq w < 1 := by
      rw [normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg _) hw two_ne_zero
    have h3 : 0 < normSq (1 - w) := normSq_pos.mpr h1
    simp only [q]
    rw [div_re, ← add_div]
    refine div_pos ?_ h3
    rw [normSq_apply] at h2
    simp; nlinarith
  have him : ∀ w ∈ Metric.ball (0:ℂ) 1, |(φ w).im| < ρ := fun w hw => by
    simp only [φ, im_ofReal_mul, log_im]
    rw [abs_mul, abs_of_pos (by positivity)]
    have := abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hq w hw))
    calc _ < 2 * ρ / Real.pi * (Real.pi / 2) := by gcongr
      _ = ρ := by field_simp
  have hφd : DifferentiableOn ℂ φ (Metric.ball 0 1) := by
    refine DifferentiableOn.const_mul ?_ _
    refine DifferentiableOn.clog ?_ fun w hw => Or.inl (hq w hw)
    exact DifferentiableOn.div (by fun_prop) (by fun_prop) hne
  set c : ℝ := Real.pi / (2 * ρ)
  have hc : 0 < c := by positivity
  have hec : 1 < Real.exp c := Real.one_lt_exp_iff.mpr hc
  let w₁ : ℝ := (Real.exp c - 1) / (Real.exp c + 1)
  have hw₁ : ‖(w₁ : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
      div_lt_one (by linarith)]
    linarith
  have hφ1 : φ w₁ = 1 := by
    have : q w₁ = ((Real.exp c : ℝ) : ℂ) := by
      simp only [q, w₁]
      rw [← ofReal_one, ← ofReal_add, ← ofReal_sub, ← ofReal_div]
      congr 1
      have : Real.exp c + 1 ≠ 0 := by linarith
      field_simp; ring
    simp only [φ]
    rw [this, ← ofReal_log (by linarith), Real.log_exp, ← ofReal_mul]
    rw [show 2 * ρ / Real.pi * c = 1 by simp only [c]; field_simp, ofReal_one]
  have := measurable_disc (G := fun w x => G (φ w) x) (fun x => (hd x).comp hφd him)
    (fun u hu => ?_) hw₁
  · simpa only [hφ1] using this
  · have hu' : (u * I : ℂ) ∈ Metric.ball (0:ℂ) 1 := by simpa using hu
    have hre : (φ (u * I)).re = 0 := by
      simp only [φ, re_ofReal_mul, log_re]
      have : ‖q (u * I)‖ = 1 := by
        simp only [q]
        have h := norm_conj (1 + u * I)
        have e : (starRingEnd ℂ) (1 + u * I) = 1 - u * I := by simp [sub_eq_add_neg]
        rw [e] at h
        rw [norm_div, h, div_self]
        rw [← h]; exact norm_ne_zero_iff.mpr (hne _ hu')
      rw [this]; simp
    have e : φ (u * I) = ((φ (u * I)).im : ℂ) * I := by
      apply Complex.ext <;> simp [hre]
    rw [e]
    exact hm _ (him _ hu')

/-! ### Decay of product tests -/

/-- The Schwartz norm controlling decay of order `M`. -/
def decayNorm (M : ℕ) (f : TestFunction) : ℝ :=
  2 ^ M * (Finset.Iic (M, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) f

theorem decayNorm_nonneg (M : ℕ) (f : TestFunction) : 0 ≤ decayNorm M f := by
  unfold decayNorm; positivity

theorem decay_le (M : ℕ) (f : TestFunction) (x : Spacetime) :
    (1 + ‖x‖) ^ M * ‖f x‖ ≤ decayNorm M f := by
  have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (M, 0)) le_rfl le_rfl f x
  rwa [norm_iteratedFDeriv_zero] at this

theorem one_add_sum_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h1 := Finset.sum_nonneg fun j (_ : j ∈ s) => ha j
    nlinarith [ha i, mul_nonneg (ha i) h1]

theorem norm_points_le {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : PiLp 2 fun _ : Fin n => E) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
  rw [PiLp.norm_eq_of_L2]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _⟩

theorem norm_time_le (x : Spacetime) : |time x| ≤ ‖x‖ := PiLp.norm_apply_le x _

theorem norm_spatial_le (x : Spacetime) : ‖spatial x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_castSucc (n := 3)]
  exact le_add_of_nonneg_right (by positivity)

open Hierarchy in
theorem tensor_decay {n : ℕ} (M : ℕ) (f : Fin n → TestFunction) (x : Points n) :
    (1 + ‖x‖) ^ M * ‖tensorTest f x‖ ≤ ∏ i, decayNorm M (f i) := by
  have h : 1 + ‖x‖ ≤ ∏ i, (1 + ‖x i‖) :=
    (by linarith [norm_points_le x] : 1 + ‖x‖ ≤ 1 + ∑ i, ‖x i‖).trans
      (one_add_sum_le_prod _ _ fun i => norm_nonneg _)
  unfold tensorTest
  rw [norm_prod]
  calc _ ≤ (∏ i, (1 + ‖x i‖)) ^ M * ∏ i, ‖f i (x i)‖ := by gcongr
    _ = ∏ i, (1 + ‖x i‖) ^ M * ‖f i (x i)‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow]
    _ ≤ _ := Finset.prod_le_prod (fun i _ => by positivity) fun i _ => decay_le M (f i) (x i)

end Euclid

namespace Hierarchy
open Euclid
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- NAMED INPUT. The analytic continuation grows at most polynomially, uniformly on sets of
complex times whose successive imaginary parts differ by at least `δ`. The standard growth bound
for Laplace transforms of tempered distributions supported in a cone (Vladimirov) is stronger.
`Reconstructed` does not state any bound, not even local integrability in space, so this is a
hypothesis here. Measurability is not assumed: see `measurable_continuation`. -/
def PolynomialTube : Prop := ∀ (n : ℕ) (v : Fin n → T.Tag), ∃ N : ℕ, ∀ δ : ℝ, 0 < δ → ∃ B : ℝ,
  ∀ (z : Fin n → ℂ) (s : Fin n → Space), (∀ i j, i < j → δ ≤ (z j).im - (z i).im) →
    ‖T.continuation v z s‖ ≤ B * (1 + ‖z‖ + ‖s‖) ^ N

variable {T}

theorem mem_tube_of_gap {n : ℕ} {ζ : Fin n → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ i j, i < j → δ ≤ (ζ j).im - (ζ i).im) : ζ ∈ orderedTube n := fun i j hij => by
  have := h i j hij
  simp only; linarith

theorem gap_of_mem_tube {n : ℕ} {ζ : Fin n → ℂ} (h : ζ ∈ orderedTube n) :
    ∃ δ > 0, ∀ i j, i < j → δ ≤ (ζ j).im - (ζ i).im := by
  classical
  let s : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  rcases s.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun i j hij => ?_⟩
    have : (i, j) ∈ s := by simp [s, hij]
    simp [he] at this
  · obtain ⟨p, hp, hm⟩ := s.exists_min_image (fun p => (ζ p.2).im - (ζ p.1).im) hne
    refine ⟨(ζ p.2).im - (ζ p.1).im, ?_, fun i j hij => hm (i, j) (by simp [s, hij])⟩
    have := h (Finset.mem_filter.mp hp).2
    exact sub_pos.mpr this

/-- The continuation is measurable in the spatial variables, at every point of the tube. -/
theorem measurable_continuation (R : T.Reconstructed) {n : ℕ} (v : Fin n → T.Tag)
    {z : Fin n → ℂ} (hz : z ∈ orderedTube n) : Measurable (T.continuation v z) := by
  obtain ⟨δ, hδ, hg⟩ := gap_of_mem_tube hz
  -- the complex line `w ↦ i Im z + w Re z`
  let G : ℂ → (Fin n → Space) → ℂ := fun w s =>
    T.continuation v (fun i => (z i).im * I + w * (z i).re) s
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ i, |(z i).re| ≤ M :=
    ⟨1 + ‖z‖, by positivity, fun i =>
      ((abs_re_le_norm _).trans (norm_le_pi_norm z i)).trans (by linarith)⟩
  have hmem : ∀ w : ℂ, |w.im| < δ / (4 * M) → ∀ i j, i < j →
      (z i).im + w.im * (z i).re < (z j).im + w.im * (z j).re := fun w hw i j hij => by
    have hk : ∀ k, |w.im * (z k).re| ≤ δ / 4 := fun k => by
      rw [abs_mul]
      calc _ ≤ δ / (4 * M) * M := by gcongr; exact hM k
        _ = _ := by field_simp
    have := hg i j hij
    have := abs_le.mp (hk i); have := abs_le.mp (hk j)
    linarith
  have h1 := measurable_strip (G := G) (ρ := δ / (4 * M)) (by positivity) (fun s => ?_) fun u hu => ?_
  · have e : (fun i => ((z i).im : ℂ) * I + 1 * ((z i).re : ℂ)) = z := by
      ext1 i; rw [one_mul, add_comm]; exact re_add_im _
    simpa only [G, e] using h1
  · refine (R.analytic v s).comp (by fun_prop) fun w hw i j hij => ?_
    simpa using hmem w hw i j hij
  · let τ : Fin n → ℝ := fun i => (z i).im + u * (z i).re
    have hτ : StrictMono τ := fun i j hij => by simpa [τ] using hmem (u * I) (by simpa using hu) i j hij
    let P : (Fin n → Space) → Points n := fun s => WithLp.toLp 2 fun i =>
      WithLp.toLp 2 (Fin.snoc (fun k => s i k) (τ i) : Fin 4 → ℝ)
    have hPt : ∀ s i, time (P s i) = τ i := fun s i => by
      change (Fin.snoc (fun k => s i k) (τ i) : Fin 4 → ℝ) (Fin.last 3) = _
      exact Fin.snoc_last (α := fun _ => ℝ) _ _
    have hPs : ∀ s, spatialPoints (P s) = s := fun s => by
      ext i k
      change (Fin.snoc (fun k => s i k) (τ i) : Fin 4 → ℝ) k.castSucc = _; simp
    have hPc : Continuous P := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_))
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp only [Fin.snoc_last]; exact continuous_const
      · simp only [Fin.snoc_castSucc]; fun_prop
    have hsep : ∀ s, P s ∈ WilsonFamily.separated n := fun s i j hij =>
      hτ.injective (by rw [← hPt s i, ← hPt s j]; exact congrArg time hij)
    have e : G (u * I) = fun s => T.correlation (some T.selected) v (P s) := by
      ext1 s
      rw [← R.root v (P s) (by simpa only [hPt] using hτ), hPs]
      simp only [G]
      congr 1; ext1 i
      change _ = ((time (P s i) : ℝ) : ℂ) * I
      rw [hPt]; simp only [τ]; push_cast; ring
    rw [e]
    exact ((R.smooth (some T.selected) v).continuousOn.comp_continuous hPc hsep).measurable

variable (T) in
/-- The continuation at complex time shift `ζ`, paired with a product test. -/
def pair {n : ℕ} (v : Fin n → T.Tag) (f : Fin n → TestFunction) (ζ : Fin n → ℂ) : ℂ :=
  ∫ x : Points n, T.continuation v (fun i => (time (x i) : ℂ) + ζ i) (spatialPoints x) *
    tensorTest f x

theorem measurable_integrand (R : T.Reconstructed) {n : ℕ} (v : Fin n → T.Tag)
    {ζ : Fin n → ℂ} (hζ : ζ ∈ orderedTube n) (f : Fin n → TestFunction) :
    Measurable fun x : Points n => T.continuation v (fun i => (time (x i) : ℂ) + ζ i)
      (spatialPoints x) * tensorTest f x := by
  have ht : ∀ τ : Fin n → ℝ, (fun i => (τ i : ℂ) + ζ i) ∈ orderedTube n := fun τ i j hij => by
    simpa using hζ hij
  have h1 : Measurable (Function.uncurry fun (τ : Fin n → ℝ) (s : Fin n → Space) =>
      T.continuation v (fun i => (τ i : ℂ) + ζ i) s) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun s => ?_) fun τ =>
      measurable_continuation R v (ht τ)
    exact (R.analytic v s).continuousOn.comp_continuous (by fun_prop) ht
  have h2 : Measurable fun x : Points n => ((fun i => time (x i)), spatialPoints x) := by
    refine Continuous.measurable ?_
    have := continuous_time; have := continuous_spatial
    unfold spatialPoints
    fun_prop
  have h3 : Continuous fun x : Points n => tensorTest f x := by
    unfold tensorTest
    exact continuous_finsetProd _ fun i _ => (f i).continuous.comp (by fun_prop)
  exact (h1.comp h2).mul h3.measurable

theorem integrable_weight (n : ℕ) :
    Integrable fun x : Points n => ((1 + ‖x‖) ^ (Module.finrank ℝ (Points n) + 1))⁻¹ := by
  have := integrable_one_add_norm (E := Points n) (μ := volume)
    (r := (Module.finrank ℝ (Points n) + 1 : ℕ)) (by push_cast; linarith)
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

/-- The bound for the integrand of `pair`. -/
theorem integrand_bound {n N : ℕ} {v : Fin n → T.Tag} {δ B : ℝ}
    (hB : ∀ (z : Fin n → ℂ) (s : Fin n → Space), (∀ i j, i < j → δ ≤ (z j).im - (z i).im) →
      ‖T.continuation v z s‖ ≤ B * (1 + ‖z‖ + ‖s‖) ^ N) {ζ : Fin n → ℂ}
    (hζ : ∀ i j, i < j → δ ≤ (ζ j).im - (ζ i).im) (f : Fin n → TestFunction) (x : Points n) :
    ‖T.continuation v (fun i => (time (x i) : ℂ) + ζ i) (spatialPoints x) * tensorTest f x‖ ≤
      |B| * 2 ^ N * (1 + ‖ζ‖) ^ N *
        (∏ i, decayNorm (N + (Module.finrank ℝ (Points n) + 1)) (f i)) *
        ((1 + ‖x‖) ^ (Module.finrank ℝ (Points n) + 1))⁻¹ := by
  set D := Module.finrank ℝ (Points n) + 1
  have h1 := hB (fun i => (time (x i) : ℂ) + ζ i) (spatialPoints x) (fun i j hij => by
    simpa using hζ i j hij)
  have h2 : ‖fun i => (time (x i) : ℂ) + ζ i‖ ≤ ‖x‖ + ‖ζ‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (norm_add_le _ _).trans (by
      gcongr
      · rw [norm_real]; exact (norm_time_le _).trans (PiLp.norm_apply_le x i)
      · exact norm_le_pi_norm ζ i)
  have h3 : ‖spatialPoints x‖ ≤ ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      (norm_spatial_le _).trans (PiLp.norm_apply_le x i)
  have h4 : 1 + ‖fun i => (time (x i) : ℂ) + ζ i‖ + ‖spatialPoints x‖ ≤
      2 * (1 + ‖ζ‖) * (1 + ‖x‖) := by
    nlinarith [norm_nonneg x, norm_nonneg ζ, mul_nonneg (norm_nonneg x) (norm_nonneg ζ)]
  have h5 := tensor_decay (N + D) f x
  have h6 : ‖T.continuation v (fun i => (time (x i) : ℂ) + ζ i) (spatialPoints x)‖ ≤
      |B| * (2 * (1 + ‖ζ‖) * (1 + ‖x‖)) ^ N :=
    h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)).trans (by gcongr))
  rw [norm_mul]
  calc _ ≤ |B| * (2 * (1 + ‖ζ‖) * (1 + ‖x‖)) ^ N * ‖tensorTest f x‖ := by gcongr
    _ = |B| * 2 ^ N * (1 + ‖ζ‖) ^ N * ((1 + ‖x‖) ^ (N + D) * ‖tensorTest f x‖) *
        ((1 + ‖x‖) ^ D)⁻¹ := by
        rw [mul_pow, mul_pow, pow_add]; field_simp
    _ ≤ _ := by gcongr

theorem integrable_integrand (R : T.Reconstructed) (hP : T.PolynomialTube) {n : ℕ}
    (v : Fin n → T.Tag) (f : Fin n → TestFunction) {ζ : Fin n → ℂ} (hζ : ζ ∈ orderedTube n) :
    Integrable fun x : Points n => T.continuation v (fun i => (time (x i) : ℂ) + ζ i)
      (spatialPoints x) * tensorTest f x := by
  obtain ⟨δ, hδ, hg⟩ := gap_of_mem_tube hζ
  obtain ⟨N, hN⟩ := hP n v
  obtain ⟨B, hB⟩ := hN δ hδ
  exact ((integrable_weight n).const_mul _).mono' (measurable_integrand R v hζ f).aestronglyMeasurable
    (ae_of_all _ (integrand_bound hB hg f))

/-- Polynomial growth of the smeared continuation. -/
theorem pair_bound (hP : T.PolynomialTube) {n : ℕ}
    (v : Fin n → T.Tag) (f : Fin n → TestFunction) : ∃ N : ℕ, ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧
      ∀ ζ : Fin n → ℂ, (∀ i j, i < j → δ ≤ (ζ j).im - (ζ i).im) →
        ‖T.pair v f ζ‖ ≤ B * (1 + ‖ζ‖) ^ N := by
  obtain ⟨N, hN⟩ := hP n v
  refine ⟨N, fun δ hδ => ?_⟩
  obtain ⟨B, hB⟩ := hN δ hδ
  refine ⟨|B| * 2 ^ N * (∏ i, decayNorm (N + (Module.finrank ℝ (Points n) + 1)) (f i)) *
    ∫ x : Points n, ((1 + ‖x‖) ^ (Module.finrank ℝ (Points n) + 1))⁻¹, ?_, fun ζ hζ => ?_⟩
  · have := Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) =>
      decayNorm_nonneg (N + (Module.finrank ℝ (Points n) + 1)) (f i)
    have : 0 ≤ ∫ x : Points n, ((1 + ‖x‖) ^ (Module.finrank ℝ (Points n) + 1))⁻¹ :=
      integral_nonneg fun x => by positivity
    positivity
  · refine (norm_integral_le_of_norm_le ((integrable_weight n).const_mul _)
      (ae_of_all _ (integrand_bound hB hζ f))).trans_eq ?_
    rw [integral_const_mul]; ring

/-- Translating the tests in real time translates the continuation. -/
theorem pair_shift {n : ℕ} (v : Fin n → T.Tag) (f : Fin n → TestFunction) (ζ : Fin n → ℂ)
    (a : Fin n → ℝ) : T.pair v (fun j => shift (timeVec (a j)) (f j)) ζ =
      T.pair v f fun j => ζ j + a j := by
  unfold pair
  rw [← integral_add_right_eq_self _ (WithLp.toLp 2 fun j => timeVec (a j) : Points n)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [tensorTest, PiLp.add_apply]
  congr 1
  · congr 1
    · ext1 i
      have : time (x i + timeVec (a i)) = time (x i) + a i := by
        change time (x i) + time (timeVec (a i)) = _; rw [time_timeVec]
      rw [this]; push_cast; ring
    · ext1 i
      change spatial (x i) + spatial (timeVec (a i)) = spatial (x i)
      rw [spatial_timeVec, add_zero]
  · exact Finset.prod_congr rfl fun i _ => by simp

/-- The smeared continuation is holomorphic along every complex line in the tube. -/
theorem pair_differentiableAt (R : T.Reconstructed) (hP : T.PolynomialTube) {n : ℕ}
    (v : Fin n → T.Tag) (f : Fin n → TestFunction) (ζ d : Fin n → ℂ) {w₀ : ℂ}
    (h : (fun j => ζ j + w₀ * d j) ∈ orderedTube n) :
    DifferentiableAt ℂ (fun w => T.pair v f fun j => ζ j + w * d j) w₀ := by
  obtain ⟨δ, hδ, hg⟩ := gap_of_mem_tube h
  obtain ⟨N, hN⟩ := hP n v
  obtain ⟨B, hB⟩ := hN (δ / 2) (by positivity)
  set r : ℝ := min 1 (δ / (4 * (1 + ‖d‖))) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hdr : r * ‖d‖ ≤ δ / 4 := by
    calc r * ‖d‖ ≤ δ / (4 * (1 + ‖d‖)) * (1 + ‖d‖) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = δ / 4 := by field_simp
  have hgap : ∀ w ∈ Metric.ball w₀ r, ∀ i j, i < j →
      δ / 2 ≤ (ζ j + w * d j).im - (ζ i + w * d i).im := fun w hw i j hij => by
    have hk : ∀ k, |((w - w₀) * d k).im| ≤ δ / 4 := fun k => by
      refine (abs_im_le_norm _).trans ?_
      rw [norm_mul]
      rw [Metric.mem_ball, dist_eq_norm] at hw
      exact (mul_le_mul hw.le (norm_le_pi_norm d k) (norm_nonneg _) hr0.le).trans hdr
    have e : ∀ k, (ζ k + w * d k).im = (ζ k + w₀ * d k).im + ((w - w₀) * d k).im := fun k => by
      rw [← add_im]; congr 1; ring
    have := hg i j hij
    rw [e, e]
    have := abs_le.mp (hk i); have := abs_le.mp (hk j)
    linarith
  unfold pair
  refine differentiableAt_integral hr0 (b := fun x => |B| * 2 ^ N *
    (1 + (‖ζ‖ + (‖w₀‖ + 1) * ‖d‖)) ^ N *
        (∏ i, decayNorm (N + (Module.finrank ℝ (Points n) + 1)) (f i)) *
        ((1 + ‖x‖) ^ (Module.finrank ℝ (Points n) + 1))⁻¹) ((integrable_weight n).const_mul _)
    (fun w hw => (measurable_integrand R v (mem_tube_of_gap (by positivity) (hgap w hw))
      f).aestronglyMeasurable) (fun x => ?_) fun w hw x => ?_
  · refine DifferentiableOn.mul_const ?_ _
    refine (R.analytic v (spatialPoints x)).comp (by fun_prop) fun w hw => ?_
    exact mem_tube_of_gap (δ := δ / 2) (by positivity) fun i j hij => by simpa using hgap w hw i j hij
  · refine (integrand_bound hB (hgap w hw) f x).trans ?_
    have hw1 : ‖w‖ ≤ ‖w₀‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have := norm_sub_norm_le w w₀
      have := min_le_left 1 (δ / (4 * (1 + ‖d‖)))
      linarith
    have : ‖fun j => ζ j + w * d j‖ ≤ ‖ζ‖ + (‖w₀‖ + 1) * ‖d‖ :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (norm_add_le _ _).trans (by
        rw [norm_mul]; gcongr
        · exact norm_le_pi_norm ζ i
        · exact norm_le_pi_norm d i)
    have := Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) =>
      decayNorm_nonneg (N + (Module.finrank ℝ (Points n) + 1)) (f i)
    gcongr

theorem tensorTest_update {n : ℕ} [DecidableEq (Fin n)] (f : Fin n → TestFunction) (j : Fin n)
    (u : TestFunction) (x : Points n) : tensorTest (Function.update f j u) x =
      u (x j) * ∏ i ∈ Finset.univ \ {j}, f i (x i) := by
  unfold tensorTest
  have := Finset.prod_update_of_mem (Finset.mem_univ j) (fun i => f i (x i)) (u (x j))
  rw [← this]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- The smeared continuation as a multilinear functional of the tests. -/
def pairML (R : T.Reconstructed) (hP : T.PolynomialTube) {n : ℕ} (v : Fin n → T.Tag)
    {ζ : Fin n → ℂ} (hζ : ζ ∈ orderedTube n) :
    MultilinearMap ℂ (fun _ : Fin n => TestFunction) ℂ where
  toFun f := T.pair v f ζ
  map_update_add' f j a b := by
    unfold pair
    rw [← integral_add (integrable_integrand R hP v _ hζ) (integrable_integrand R hP v _ hζ)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [tensorTest_update, _root_.add_apply]; ring
  map_update_smul' f j c a := by
    unfold pair
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [tensorTest_update, _root_.smul_apply, smul_eq_mul]; ring

theorem pairML_sepCont (R : T.Reconstructed) (hP : T.PolynomialTube) {n : ℕ} (v : Fin n → T.Tag)
    {ζ : Fin n → ℂ} (hζ : ζ ∈ orderedTube n) : SepCont (pairML R hP v hζ) := by
  classical
  intro f j
  obtain ⟨δ, hδ, hg⟩ := gap_of_mem_tube hζ
  obtain ⟨N, hN⟩ := hP n v
  obtain ⟨B, hB⟩ := hN δ hδ
  set M := N + (Module.finrank ℝ (Points n) + 1) with hM
  let K : ℝ := |B| * 2 ^ N * (1 + ‖ζ‖) ^ N * (∏ i ∈ Finset.univ \ {j}, decayNorm M (f i)) *
    ∫ x : Points n, ((1 + ‖x‖) ^ (Module.finrank ℝ (Points n) + 1))⁻¹
  have hK : 0 ≤ K := by
    have := Finset.prod_nonneg fun i (_ : i ∈ Finset.univ \ {j}) => decayNorm_nonneg M (f i)
    have : 0 ≤ ∫ x : Points n, ((1 + ‖x‖) ^ (Module.finrank ℝ (Points n) + 1))⁻¹ :=
      integral_nonneg fun x => by positivity
    positivity
  have hbd : ∀ u : TestFunction, ‖pairML R hP v hζ (Function.update f j u)‖ ≤ K * decayNorm M u :=
    fun u => by
    refine (norm_integral_le_of_norm_le ((integrable_weight n).const_mul _)
      (ae_of_all _ (integrand_bound hB hg _))).trans_eq ?_
    rw [integral_const_mul]
    have e : ∏ i, decayNorm M (Function.update f j u i) =
        decayNorm M u * ∏ i ∈ Finset.univ \ {j}, decayNorm M (f i) := by
      rw [← Finset.prod_update_of_mem (Finset.mem_univ j) (fun i => decayNorm M (f i))]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [e]; ring
  exact (SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℂ) (σ := RingHom.id ℂ)
    (fun u : TestFunction => pairML R hP v hζ (Function.update f j u))
    (fun a b => (pairML R hP v hζ).map_update_add f j a b)
    (fun c a => (pairML R hP v hζ).map_update_smul f j c a)
    ⟨Finset.Iic (M, 0), K * 2 ^ M, by positivity, fun u => (hbd u).trans_eq (by
      change K * (2 ^ M * _) = _; rw [← mul_assoc]; rfl)⟩).continuous

end Hierarchy
end YangMills
end

noncomputable section
namespace YangMills
open MeasureTheory Filter Set Complex
open scoped Topology InnerProductSpace SchwartzMap

namespace Euclid

theorem norm_poisson_integral_le {L : ℕ} {τ K : ℝ} (hτ : 0 < τ) {g : ℝ → ℂ}
    (h : ∀ y, ‖g y‖ ≤ K * ‖(y : ℂ) + I‖ ^ L) :
    ‖∫ y, poissonWeight L τ y * g y‖ ≤ K * ∫ y : ℝ, ‖poissonWeight L τ y‖ * ‖(y : ℂ) + I‖ ^ L := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_poissonWeight_norm L hτ).const_mul K)
    (ae_of_all _ fun y => ?_)
  rw [norm_mul]
  calc _ ≤ ‖poissonWeight L τ y‖ * (K * ‖(y : ℂ) + I‖ ^ L) := by gcongr; exact h y
    _ = _ := by ring

theorem measurable_real_line {g : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hg : DifferentiableOn ℂ g {z | -ε < z.im}) : AEStronglyMeasurable fun y : ℝ => g y :=
  (hg.continuousOn.comp_continuous continuous_ofReal fun y => by simpa using hε).aestronglyMeasurable

/-- **Three-variable boundary-value theorem.** Functions holomorphic in three upper half
planes, tempered, and converging boundedly on the real edge converge at imaginary points to
the iterated weighted Poisson integral of the edge limit. -/
theorem tendsto_triple {u : ℕ → ℂ → ℂ → ℂ → ℂ} {W : ℝ → ℝ → ℝ → ℂ} {L₁ L₂ L₃ : ℕ} {K τ₁ τ₂ τ₃ : ℝ}
    (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) (h₃ : 0 < τ₃)
    (d₁ : ∀ k (w₂ w₃ : ℂ), 0 ≤ w₂.im → 0 ≤ w₃.im →
      ∃ ε > 0, DifferentiableOn ℂ (fun w => u k w w₂ w₃) {z | -ε < z.im})
    (d₂ : ∀ k (w₁ w₃ : ℂ), 0 ≤ w₁.im → 0 ≤ w₃.im →
      ∃ ε > 0, DifferentiableOn ℂ (fun w => u k w₁ w w₃) {z | -ε < z.im})
    (d₃ : ∀ k (w₁ w₂ : ℂ), 0 ≤ w₁.im → 0 ≤ w₂.im →
      ∃ ε > 0, DifferentiableOn ℂ (fun w => u k w₁ w₂ w) {z | -ε < z.im})
    (hg : ∀ k, ∃ B : ℝ, ∀ w₁ w₂ w₃ : ℂ, 0 ≤ w₁.im → 0 ≤ w₂.im → 0 ≤ w₃.im →
      ‖u k w₁ w₂ w₃‖ ≤ B * ‖w₁ + I‖ ^ L₁ * ‖w₂ + I‖ ^ L₂ * ‖w₃ + I‖ ^ L₃)
    (hK : ∀ k (y₁ y₂ y₃ : ℝ), ‖u k y₁ y₂ y₃‖ ≤
      K * ‖(y₁ : ℂ) + I‖ ^ L₁ * ‖(y₂ : ℂ) + I‖ ^ L₂ * ‖(y₃ : ℂ) + I‖ ^ L₃)
    (hlim : ∀ y₁ y₂ y₃ : ℝ, Tendsto (fun k => u k y₁ y₂ y₃) atTop (𝓝 (W y₁ y₂ y₃))) :
    Tendsto (fun k => u k (τ₁ * I) (τ₂ * I) (τ₃ * I)) atTop
      (𝓝 (∫ y₁, poissonWeight L₁ τ₁ y₁ * ∫ y₂, poissonWeight L₂ τ₂ y₂ *
        ∫ y₃, poissonWeight L₃ τ₃ y₃ * W y₁ y₂ y₃)) := by
  have im0 : ∀ y : ℝ, 0 ≤ (y : ℂ).im := fun y => by simp
  have i2 : 0 ≤ (τ₂ * I : ℂ).im := by simp [h₂.le]
  have i3 : 0 ≤ (τ₃ * I : ℂ).im := by simp [h₃.le]
  have p3 : ∀ k (w₁ w₂ : ℂ), 0 ≤ w₁.im → 0 ≤ w₂.im →
      ∫ y₃ : ℝ, poissonWeight L₃ τ₃ y₃ * u k w₁ w₂ y₃ = u k w₁ w₂ (τ₃ * I) := fun k w₁ w₂ a b => by
    obtain ⟨ε, hε, hd⟩ := d₃ k w₁ w₂ a b
    obtain ⟨B, hB⟩ := hg k
    exact poisson_formula hε h₃ hd fun z hz => hB w₁ w₂ z a b hz
  have p2 : ∀ k (w₁ : ℂ), 0 ≤ w₁.im →
      ∫ y₂ : ℝ, poissonWeight L₂ τ₂ y₂ * u k w₁ y₂ (τ₃ * I) = u k w₁ (τ₂ * I) (τ₃ * I) :=
    fun k w₁ a => by
    obtain ⟨ε, hε, hd⟩ := d₂ k w₁ (τ₃ * I) a i3
    obtain ⟨B, hB⟩ := hg k
    exact poisson_formula (C := B * ‖w₁ + I‖ ^ L₁ * ‖τ₃ * I + I‖ ^ L₃) hε h₂ hd fun z hz =>
      (hB w₁ z _ a hz i3).trans_eq (by ring)
  have p1 : ∀ k, ∫ y₁ : ℝ, poissonWeight L₁ τ₁ y₁ * u k y₁ (τ₂ * I) (τ₃ * I) =
      u k (τ₁ * I) (τ₂ * I) (τ₃ * I) := fun k => by
    obtain ⟨ε, hε, hd⟩ := d₁ k (τ₂ * I) (τ₃ * I) i2 i3
    obtain ⟨B, hB⟩ := hg k
    exact poisson_formula (C := B * ‖τ₂ * I + I‖ ^ L₂ * ‖τ₃ * I + I‖ ^ L₃) hε h₁ hd fun z hz =>
      (hB z _ _ hz i2 i3).trans_eq (by ring)
  set J₃ := ∫ y : ℝ, ‖poissonWeight L₃ τ₃ y‖ * ‖(y : ℂ) + I‖ ^ L₃
  set J₂ := ∫ y : ℝ, ‖poissonWeight L₂ τ₂ y‖ * ‖(y : ℂ) + I‖ ^ L₂
  have b3 : ∀ k (y₁ y₂ : ℝ), ‖u k y₁ y₂ (τ₃ * I)‖ ≤
      K * ‖(y₁ : ℂ) + I‖ ^ L₁ * J₃ * ‖(y₂ : ℂ) + I‖ ^ L₂ := fun k y₁ y₂ => by
    rw [← p3 k y₁ y₂ (im0 _) (im0 _)]
    exact (norm_poisson_integral_le h₃ (hK k y₁ y₂)).trans_eq (by ring)
  have b2 : ∀ k (y₁ : ℝ), ‖u k y₁ (τ₂ * I) (τ₃ * I)‖ ≤ K * J₃ * J₂ * ‖(y₁ : ℂ) + I‖ ^ L₁ :=
    fun k y₁ => by
    rw [← p2 k y₁ (im0 _)]
    exact (norm_poisson_integral_le h₂ (b3 k y₁)).trans_eq (by ring)
  have l3 : ∀ y₁ y₂ : ℝ, Tendsto (fun k => u k y₁ y₂ (τ₃ * I)) atTop
      (𝓝 (∫ y₃, poissonWeight L₃ τ₃ y₃ * W y₁ y₂ y₃)) := fun y₁ y₂ => by
    simp_rw [← p3 _ (y₁ : ℂ) (y₂ : ℂ) (im0 _) (im0 _)]
    refine tendsto_poissonWeight h₃ (Eventually.of_forall fun k => ?_)
      (Eventually.of_forall fun k => hK k y₁ y₂) (hlim y₁ y₂)
    obtain ⟨ε, hε, hd⟩ := d₃ k y₁ y₂ (im0 _) (im0 _)
    exact measurable_real_line hε hd
  have l2 : ∀ y₁ : ℝ, Tendsto (fun k => u k y₁ (τ₂ * I) (τ₃ * I)) atTop
      (𝓝 (∫ y₂, poissonWeight L₂ τ₂ y₂ * ∫ y₃, poissonWeight L₃ τ₃ y₃ * W y₁ y₂ y₃)) := fun y₁ => by
    simp_rw [← p2 _ (y₁ : ℂ) (im0 _)]
    refine tendsto_poissonWeight h₂ (Eventually.of_forall fun k => ?_)
      (Eventually.of_forall fun k => b3 k y₁) (l3 y₁)
    obtain ⟨ε, hε, hd⟩ := d₂ k y₁ (τ₃ * I) (im0 _) i3
    exact measurable_real_line hε hd
  simp_rw [← p1]
  refine tendsto_poissonWeight h₁ (Eventually.of_forall fun k => ?_)
    (Eventually.of_forall fun k => b2 k) l2
  obtain ⟨ε, hε, hd⟩ := d₁ k (τ₂ * I) (τ₃ * I) i2 i3
  exact measurable_real_line hε hd

theorem one_add_norm_le {w : ℂ} (hw : 0 ≤ w.im) : 1 + ‖w‖ ≤ 3 * ‖w + I‖ := by
  have h1 := WightmanTheory.one_le_norm_add_I hw
  have h2 := norm_sub_le (w + I) I
  rw [add_sub_cancel_right, norm_I] at h2
  linarith

/-- The three-direction shift. -/
def mix {n : ℕ} (ζ : Fin n → ℂ) (d₁ d₂ d₃ : Fin n → ℝ) (w₁ w₂ w₃ : ℂ) : Fin n → ℂ :=
  fun j => ζ j + w₁ * d₁ j + w₂ * d₂ j + w₃ * d₃ j

theorem mix_growth {n : ℕ} (ζ : Fin n → ℂ) (d₁ d₂ d₃ : Fin n → ℝ) {w₁ w₂ w₃ : ℂ}
    (h₁ : 0 ≤ w₁.im) (h₂ : 0 ≤ w₂.im) (h₃ : 0 ≤ w₃.im) :
    1 + ‖mix ζ d₁ d₂ d₃ w₁ w₂ w₃‖ ≤ (1 + ‖ζ‖ + ‖d₁‖ + ‖d₂‖ + ‖d₃‖) * 27 *
      (‖w₁ + I‖ * ‖w₂ + I‖ * ‖w₃ + I‖) := by
  have hm : ‖mix ζ d₁ d₂ d₃ w₁ w₂ w₃‖ ≤ ‖ζ‖ + ‖w₁‖ * ‖d₁‖ + ‖w₂‖ * ‖d₂‖ + ‖w₃‖ * ‖d₃‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    unfold mix
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_le_pi_norm ζ j) ?_)) ?_)) ?_) <;>
    · rw [norm_mul, norm_real]; gcongr; exact norm_le_pi_norm _ j
  have e : (1 + ‖w₁‖) * (1 + ‖w₂‖) * (1 + ‖w₃‖) ≤
      27 * (‖w₁ + I‖ * ‖w₂ + I‖ * ‖w₃ + I‖) := by
    calc _ ≤ (3 * ‖w₁ + I‖) * (3 * ‖w₂ + I‖) * (3 * ‖w₃ + I‖) := by
          gcongr <;> exact one_add_norm_le ‹_›
      _ = _ := by ring
  set a := ‖w₁‖; set b := ‖w₂‖; set c := ‖w₃‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hc : 0 ≤ c := norm_nonneg _
  have hab := mul_nonneg ha hb
  have hbc := mul_nonneg hb hc
  have hac := mul_nonneg ha hc
  have habc := mul_nonneg hab hc
  have P : (1 + a) * (1 + b) * (1 + c) = 1 + a + b + c + a * b + b * c + a * c + a * b * c := by ring
  have hP1 : 1 ≤ (1 + a) * (1 + b) * (1 + c) := by rw [P]; linarith
  have hPa : a ≤ (1 + a) * (1 + b) * (1 + c) := by rw [P]; linarith
  have hPb : b ≤ (1 + a) * (1 + b) * (1 + c) := by rw [P]; linarith
  have hPc : c ≤ (1 + a) * (1 + b) * (1 + c) := by rw [P]; linarith
  calc _ ≤ 1 + (‖ζ‖ + a * ‖d₁‖ + b * ‖d₂‖ + c * ‖d₃‖) := by linarith
    _ ≤ 1 * ((1 + a) * (1 + b) * (1 + c)) + (‖ζ‖ * ((1 + a) * (1 + b) * (1 + c)) +
        ((1 + a) * (1 + b) * (1 + c)) * ‖d₁‖ + ((1 + a) * (1 + b) * (1 + c)) * ‖d₂‖ +
        ((1 + a) * (1 + b) * (1 + c)) * ‖d₃‖) := by
        have := mul_le_mul_of_nonneg_left hP1 (norm_nonneg ζ)
        have := mul_le_mul_of_nonneg_right hPa (norm_nonneg d₁)
        have := mul_le_mul_of_nonneg_right hPb (norm_nonneg d₂)
        have := mul_le_mul_of_nonneg_right hPc (norm_nonneg d₃)
        linarith
    _ = (1 + ‖ζ‖ + ‖d₁‖ + ‖d₂‖ + ‖d₃‖) * ((1 + a) * (1 + b) * (1 + c)) := by ring
    _ ≤ (1 + ‖ζ‖ + ‖d₁‖ + ‖d₂‖ + ‖d₃‖) * (27 * (‖w₁ + I‖ * ‖w₂ + I‖ * ‖w₃ + I‖)) := by gcongr
    _ = _ := by ring

theorem pow_growth {a b c D X B : ℝ} {N L₁ L₂ L₃ : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hX0 : 0 ≤ X) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hX : X ≤ D * (a * b * c)) (h₁ : N ≤ L₁) (h₂ : N ≤ L₂) (h₃ : N ≤ L₃) :
    B * X ^ N ≤ B * D ^ N * a ^ L₁ * b ^ L₂ * c ^ L₃ := by
  calc _ ≤ B * (D * (a * b * c)) ^ N := by gcongr
    _ = B * D ^ N * a ^ N * b ^ N * c ^ N := by ring
    _ ≤ _ := by gcongr

end Euclid

namespace Hierarchy
open Euclid WightmanTheory
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

theorem complexShift_eq {n : ℕ} (r : ℝ) (h : Fin n → ℝ) (x : Points n) :
    complexShift r h x = fun i => (time (x i) : ℂ) + (r * h i : ℝ) * I := rfl

/-- The boundary field, rephrased for `pair`. -/
theorem pair_boundary (R : T.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) {h : Fin n → ℝ}
    (hh : StrictMono h) (f : Fin n → TestFunction) :
    Tendsto (fun r : ℝ => T.pair v f fun i => ((r * h i : ℝ) : ℂ) * I) (𝓝[>] 0)
      (𝓝 (T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) f)) :=
  R.boundary v h hh f

/-- Vacuum expectation of time-translated fields. -/
def vevShift (T : Hierarchy C) {n : ℕ} (v : Fin n → T.Tag) (f : Fin n → TestFunction)
    (a : Fin n → ℝ) : ℂ :=
  T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2)
    fun j => shift (timeVec (a j)) (f j)

/-- Along any sequence of heights shrinking to zero, the smeared continuation is bounded on
the real edge by one polynomial. This is where uniform boundedness on Schwartz space enters. -/
theorem edge_bound (R : T.Reconstructed) (hP : T.PolynomialTube) {n : ℕ} (v : Fin n → T.Tag)
    (f : Fin n → TestFunction) {h : Fin n → ℝ} (hh : StrictMono h) {r : ℕ → ℝ}
    (hr0 : ∀ k, 0 < r k) (hr : Tendsto r atTop (𝓝 0)) :
    ∃ (B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ k (a : Fin n → ℝ),
      ‖T.pair v f fun i => ((r k * h i : ℝ) : ℂ) * I + a i‖ ≤ B * (1 + ‖a‖) ^ L := by
  have hmem : ∀ k, (fun i => ((r k * h i : ℝ) : ℂ) * I) ∈ orderedTube n := fun k i j hij => by
    simpa using mul_lt_mul_of_pos_left (hh hij) (hr0 k)
  have hr' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall hr0⟩
  obtain ⟨B, L, hB, hBL⟩ := translate_growth (fun k => pairML R hP v (hmem k))
    (fun k => pairML_sepCont R hP v (hmem k)) (fun f => by
      obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _
        ((pair_boundary R v hh f).comp hr')).exists_norm_le
      exact ⟨B, fun k => hB _ ⟨k, rfl⟩⟩) f
  refine ⟨B, L, hB, fun k a => ?_⟩
  have h1 := hBL k fun j => timeVec (a j)
  change ‖T.pair v (fun j => shift (timeVec (a j)) (f j)) _‖ ≤ _ at h1
  rw [pair_shift] at h1
  refine h1.trans ?_
  gcongr
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => by
    rw [norm_timeVec]; exact norm_le_pi_norm a j

theorem edge_limit (R : T.Reconstructed) {n : ℕ} (v : Fin n → T.Tag)
    (f : Fin n → TestFunction) {h : Fin n → ℝ} (hh : StrictMono h) (a : Fin n → ℝ) :
    Tendsto (fun r : ℝ => T.pair v f fun i => ((r * h i : ℝ) : ℂ) * I + a i) (𝓝[>] 0)
      (𝓝 (T.vevShift v f a)) := by
  have := pair_boundary R v hh fun j => shift (timeVec (a j)) (f j)
  simp_rw [pair_shift] at this
  exact this

/-- Small negative excursions keep a strictly ordered configuration in the tube. -/
theorem excursion {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a) {d : Fin n → ℝ} (hd : Monotone d) :
    ∃ ε > 0, ∀ t : ℝ, -ε < t → StrictMono fun j => a j + t * d j := by
  have h0 : (fun j => (a j : ℂ) * I) ∈ orderedTube n := fun i j hij => by simpa using ha hij
  obtain ⟨δ, hδ, hg⟩ := gap_of_mem_tube h0
  refine ⟨δ / (2 * (1 + ‖d‖) + 1), by positivity, fun t ht i j hij => ?_⟩
  have h1 : δ ≤ a j - a i := by simpa using hg i j hij
  have h2 : 0 ≤ d j - d i := sub_nonneg.mpr (hd hij.le)
  have h3 : d j - d i ≤ 2 * (1 + ‖d‖) := by
    have := (abs_le.mp ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm d i))).1
    have := (abs_le.mp ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm d j))).2
    linarith
  have h4 : δ / (2 * (1 + ‖d‖) + 1) * (d j - d i) < δ := by
    calc _ ≤ δ / (2 * (1 + ‖d‖) + 1) * (2 * (1 + ‖d‖)) := by gcongr
      _ < δ / (2 * (1 + ‖d‖) + 1) * (2 * (1 + ‖d‖) + 1) := by gcongr; linarith
      _ = δ := by field_simp
  have h5 : -(δ / (2 * (1 + ‖d‖) + 1)) * (d j - d i) ≤ t * (d j - d i) := by gcongr
  simp only; nlinarith

/-- **Iterated Poisson representation of the smeared continuation.** At purely imaginary
shifts the continuation is an integral of time-translated vacuum expectations. -/
theorem pair_eq_poisson (R : T.Reconstructed) (hP : T.PolynomialTube) {n : ℕ}
    (v : Fin n → T.Tag) (f : Fin n → TestFunction) {d₁ d₂ d₃ : Fin n → ℝ} (m₁ : Monotone d₁)
    (m₂ : Monotone d₂) (m₃ : Monotone d₃) :
    ∃ L₀ : ℕ, ∀ L₁ L₂ L₃, L₀ ≤ L₁ → L₀ ≤ L₂ → L₀ ≤ L₃ → ∀ τ₁ τ₂ τ₃ : ℝ, 0 < τ₁ → 0 < τ₂ → 0 < τ₃ →
      StrictMono (fun j => τ₁ * d₁ j + τ₂ * d₂ j + τ₃ * d₃ j) →
      ∫ y₁, poissonWeight L₁ τ₁ y₁ * ∫ y₂, poissonWeight L₂ τ₂ y₂ * ∫ y₃, poissonWeight L₃ τ₃ y₃ *
          T.vevShift v f (fun j => y₁ * d₁ j + y₂ * d₂ j + y₃ * d₃ j) =
        T.pair v f fun j => ((τ₁ * d₁ j + τ₂ * d₂ j + τ₃ * d₃ j : ℝ) : ℂ) * I := by
  let h : Fin n → ℝ := fun j => (j : ℕ)
  have hh : StrictMono h := fun i j hij => by simpa [h] using hij
  let r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hr0 : ∀ k, 0 < r k := fun k => by positivity
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hr' : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall hr0⟩
  obtain ⟨K, LK, hK0, hK⟩ := edge_bound R hP v f hh hr0 hr
  obtain ⟨N, hN⟩ := pair_bound hP v f
  refine ⟨max LK N, fun L₁ L₂ L₃ l₁ l₂ l₃ τ₁ τ₂ τ₃ t₁ t₂ t₃ hmono => ?_⟩
  let ζ : ℕ → Fin n → ℂ := fun k i => ((r k * h i : ℝ) : ℂ) * I
  let u : ℕ → ℂ → ℂ → ℂ → ℂ := fun k w₁ w₂ w₃ => T.pair v f (mix (ζ k) d₁ d₂ d₃ w₁ w₂ w₃)
  have him : ∀ k w₁ w₂ w₃ j, (mix (ζ k) d₁ d₂ d₃ w₁ w₂ w₃ j).im =
      r k * h j + w₁.im * d₁ j + w₂.im * d₂ j + w₃.im * d₃ j := fun k w₁ w₂ w₃ j => by
    simp [mix, ζ]
  have hsm : ∀ k (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c →
      StrictMono fun j => r k * h j + a * d₁ j + b * d₂ j + c * d₃ j := fun k a b c ha hb hc =>
    (((hh.const_mul (hr0 k)).add_monotone (m₁.const_mul ha)).add_monotone
      (m₂.const_mul hb)).add_monotone (m₃.const_mul hc)
  have key : Tendsto (fun k => u k (τ₁ * I) (τ₂ * I) (τ₃ * I)) atTop
      (𝓝 (∫ y₁, poissonWeight L₁ τ₁ y₁ * ∫ y₂, poissonWeight L₂ τ₂ y₂ *
        ∫ y₃, poissonWeight L₃ τ₃ y₃ *
          T.vevShift v f (fun j => y₁ * d₁ j + y₂ * d₂ j + y₃ * d₃ j))) := by
    refine tendsto_triple (K := K * ((1 + ‖(0 : Fin n → ℂ)‖ + ‖d₁‖ + ‖d₂‖ + ‖d₃‖) * 27) ^ LK)
      t₁ t₂ t₃ ?_ ?_ ?_ ?_ ?_ ?_
    · intro k w₂ w₃ i₂ i₃
      obtain ⟨ε, hε, hx⟩ := excursion (hsm k 0 w₂.im w₃.im le_rfl i₂ i₃) m₁
      refine ⟨ε, hε, fun w hw => DifferentiableAt.differentiableWithinAt ?_⟩
      have := pair_differentiableAt R hP v f (mix (ζ k) d₁ d₂ d₃ 0 w₂ w₃) (fun j => (d₁ j : ℂ))
        (w₀ := w) (fun i j hij => by
          have := hx _ hw hij
          simp only [add_im, him, mul_im, ofReal_re, ofReal_im, zero_im, mul_zero, zero_mul,
            zero_add, add_zero] at this ⊢; exact this)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      simp only [u]; congr 1; ext1 j; simp only [mix]; ring
    · intro k w₁ w₃ i₁ i₃
      obtain ⟨ε, hε, hx⟩ := excursion (hsm k w₁.im 0 w₃.im i₁ le_rfl i₃) m₂
      refine ⟨ε, hε, fun w hw => DifferentiableAt.differentiableWithinAt ?_⟩
      have := pair_differentiableAt R hP v f (mix (ζ k) d₁ d₂ d₃ w₁ 0 w₃) (fun j => (d₂ j : ℂ))
        (w₀ := w) (fun i j hij => by
          have := hx _ hw hij
          simp only [add_im, him, mul_im, ofReal_re, ofReal_im, zero_im, mul_zero, zero_mul,
            zero_add, add_zero] at this ⊢; exact this)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      simp only [u]; congr 1; ext1 j; simp only [mix]; ring
    · intro k w₁ w₂ i₁ i₂
      obtain ⟨ε, hε, hx⟩ := excursion (hsm k w₁.im w₂.im 0 i₁ i₂ le_rfl) m₃
      refine ⟨ε, hε, fun w hw => DifferentiableAt.differentiableWithinAt ?_⟩
      have := pair_differentiableAt R hP v f (mix (ζ k) d₁ d₂ d₃ w₁ w₂ 0) (fun j => (d₃ j : ℂ))
        (w₀ := w) (fun i j hij => by
          have := hx _ hw hij
          simp only [add_im, him, mul_im, ofReal_re, ofReal_im, zero_im, mul_zero, zero_mul,
            zero_add, add_zero] at this ⊢; exact this)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      simp only [u]; congr 1; ext1 j; simp only [mix]; ring
    · intro k
      obtain ⟨δ, hδ, hgap⟩ := gap_of_mem_tube (ζ := ζ k) (fun i j hij => by
        simpa [ζ] using mul_lt_mul_of_pos_left (hh hij) (hr0 k))
      obtain ⟨B, hB0, hB⟩ := hN δ hδ
      refine ⟨B * ((1 + ‖ζ k‖ + ‖d₁‖ + ‖d₂‖ + ‖d₃‖) * 27) ^ N, fun w₁ w₂ w₃ i₁ i₂ i₃ => ?_⟩
      refine (hB _ fun i j hij => ?_).trans (pow_growth (one_le_norm_add_I i₁) (one_le_norm_add_I i₂)
        (one_le_norm_add_I i₃) (by positivity) (by positivity) hB0
        (mix_growth (ζ k) d₁ d₂ d₃ i₁ i₂ i₃)
        ((le_max_right _ _).trans l₁) ((le_max_right _ _).trans l₂) ((le_max_right _ _).trans l₃))
      have h1 := hgap i j hij
      have h2 := mul_le_mul_of_nonneg_left (m₁ hij.le) i₁
      have h3 := mul_le_mul_of_nonneg_left (m₂ hij.le) i₂
      have h4 := mul_le_mul_of_nonneg_left (m₃ hij.le) i₃
      rw [him, him]
      simp only [ζ, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero] at h1
      linarith
    · intro k y₁ y₂ y₃
      have h1 := hK k fun j => y₁ * d₁ j + y₂ * d₂ j + y₃ * d₃ j
      have h2 := mix_growth (0 : Fin n → ℂ) d₁ d₂ d₃ (w₁ := y₁) (w₂ := y₂) (w₃ := y₃)
        (by simp) (by simp) (by simp)
      have h3 : ‖fun j => y₁ * d₁ j + y₂ * d₂ j + y₃ * d₃ j‖ ≤
          ‖mix (0 : Fin n → ℂ) d₁ d₂ d₃ y₁ y₂ y₃‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => by
          refine le_of_eq_of_le ?_ (norm_le_pi_norm _ j)
          rw [← norm_real]; congr 1; simp [mix]
      have h4 : u k y₁ y₂ y₃ = T.pair v f fun i => ((r k * h i : ℝ) : ℂ) * I +
          ((y₁ * d₁ i + y₂ * d₂ i + y₃ * d₃ i : ℝ) : ℂ) := by
        simp only [u]; congr 1; ext1 j; simp only [mix, ζ]; push_cast; ring
      rw [h4]
      refine h1.trans (pow_growth (one_le_norm_add_I (by simp)) (one_le_norm_add_I (by simp))
        (one_le_norm_add_I (by simp)) (by positivity) (by positivity) hK0
        ((add_le_add_right h3 1).trans h2)
        ((le_max_left _ _).trans l₁) ((le_max_left _ _).trans l₂) ((le_max_left _ _).trans l₃))
    · intro y₁ y₂ y₃
      refine ((edge_limit R v f hh fun j => y₁ * d₁ j + y₂ * d₂ j + y₃ * d₃ j).comp hr').congr
        fun k => ?_
      simp only [Function.comp_apply, u]; congr 1; ext1 j; simp only [mix, ζ]; push_cast; ring
  refine tendsto_nhds_unique key ?_
  have hc := (pair_differentiableAt R hP v f
    (fun j => ((τ₁ * d₁ j + τ₂ * d₂ j + τ₃ * d₃ j : ℝ) : ℂ) * I) (fun j => h j * I) (w₀ := 0)
    (fun i j hij => by simpa using hmono hij)).continuousAt.tendsto
  have := hc.comp (((continuous_ofReal.tendsto 0).comp hr))
  simp only [zero_mul, add_zero] at this
  refine this.congr fun k => ?_
  simp only [Function.comp_apply, u]; congr 1; ext1 j; simp only [mix, ζ]; push_cast; ring

end Hierarchy
end YangMills
end

noncomputable section
namespace YangMills
open MeasureTheory Filter Set Complex
open scoped Topology InnerProductSpace SchwartzMap

namespace WightmanTheory
open Euclid
variable {H : HilbertSpace} {Lb : FieldLabels} (W : WightmanTheory H Lb)

/-- The word `φ(v₁,f₁)⋯φ(vₙ,fₙ)Ω` continued to Euclidean times `η₁ < ⋯ < ηₙ`, computed by the
weight-`L` Poisson formula along the ray `y ↦ y η`. -/
def euclidWordAt (L : ℕ) {n : ℕ} (v : Fin n → Lb.carrier) (f : Fin n → TestFunction)
    (η : Fin n → ℝ) : H.carrier :=
  ∫ y : ℝ, poissonWeight L 1 y • W.wordVec v f fun j => y * η j

/-- The Euclidean word vector: the common value of `euclidWordAt L` for all large `L`. -/
def euclidWord {n : ℕ} (v : Fin n → Lb.carrier) (f : Fin n → TestFunction)
    (η : Fin n → ℝ) : H.carrier :=
  limUnder atTop fun L => W.euclidWordAt L v f η

variable {W}

theorem wordVec_ray (A : W.Axioms) {n : ℕ} (v : Fin n → Lb.carrier) (f : Fin n → TestFunction)
    (η : Fin n → ℝ) : ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ s : ℝ,
      Integrable fun y : ℝ => poissonWeight L 1 y • W.wordVec v f fun j => s + y * η j := by
  obtain ⟨B, L₀, hB, h⟩ := growth_wordVec A v f
  refine ⟨L₀, fun L hL s => ?_⟩
  refine integrable_poissonWeight_smul (C := B * ((1 + |s| + ‖η‖) * 3) ^ L) one_pos
    ((continuous_wordVec A v f).comp (by fun_prop)).aestronglyMeasurable fun y => (h _).trans ?_
  have h1 : ‖fun j => s + y * η j‖ ≤ |s| + |y| * ‖η‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => (norm_add_le _ _).trans (by
      rw [norm_mul]; gcongr
      · exact le_rfl
      · exact le_rfl
      · exact norm_le_pi_norm η j)
  have h2 : 1 + |y| ≤ 3 * ‖(y : ℂ) + I‖ := by
    have := one_add_norm_le (w := y) (by simp)
    rwa [norm_real] at this
  have h3 : 1 + ‖fun j => s + y * η j‖ ≤ (1 + |s| + ‖η‖) * 3 * ‖(y : ℂ) + I‖ := by
    calc _ ≤ (1 + |s| + ‖η‖) * (1 + |y|) := by
          nlinarith [abs_nonneg s, abs_nonneg y, norm_nonneg η, mul_nonneg (abs_nonneg s) (abs_nonneg y)]
      _ ≤ (1 + |s| + ‖η‖) * (3 * ‖(y : ℂ) + I‖) := by gcongr
      _ = _ := by ring
  rw [mul_assoc, ← mul_pow]
  gcongr B * ?_
  calc _ ≤ (1 + ‖fun j => s + y * η j‖) ^ L :=
        pow_le_pow_right₀ (by linarith [norm_nonneg fun j => s + y * η j]) hL
    _ ≤ _ := by gcongr

/-- Matrix elements of the Euclidean evolution between continued words, as iterated integrals
of vacuum expectations. -/
theorem inner_euclidWordAt (A : W.Axioms) (hL : W.TranslationTrivial) {k m : ℕ}
    (v : Fin k → Lb.carrier) (f : Fin k → TestFunction) (η : Fin k → ℝ)
    (v' : Fin m → Lb.carrier) (g : Fin m → TestFunction) (η' : Fin m → ℝ) :
    ∃ L₀ : ℕ, ∀ L₁ L₂ L₃, L₀ ≤ L₁ → L₀ ≤ L₃ → ∀ t : ℝ, 0 < t →
      ⟪W.euclidWordAt L₁ v f η, W.euclid t (W.euclidWordAt L₃ v' g η')⟫_ℂ =
        ∫ y₁, poissonWeight L₁ 1 y₁ * ∫ y₂, poissonWeight L₂ t y₂ * ∫ y₃, poissonWeight L₃ 1 y₃ *
          ⟪W.wordVec v f fun j => -y₁ * η j, W.wordVec v' g fun j => y₂ + y₃ * η' j⟫_ℂ := by
  obtain ⟨La, ha⟩ := wordVec_ray A v f η
  obtain ⟨Lb', hb⟩ := wordVec_ray A v' g η'
  refine ⟨max La Lb', fun L₁ L₂ L₃ l₁ l₃ t ht => ?_⟩
  have ia := ha L₁ ((le_max_left _ _).trans l₁) 0
  have ib := hb L₃ ((le_max_right _ _).trans l₃)
  simp only [zero_add] at ia
  have ib0 := ib 0
  simp only [zero_add] at ib0
  have hs : ∀ s, W.evolve s (W.euclidWordAt L₃ v' g η') =
      ∫ y₃ : ℝ, poissonWeight L₃ 1 y₃ • W.wordVec v' g fun j => s + y₃ * η' j := fun s => by
    unfold euclidWordAt
    rw [← ContinuousLinearMap.integral_comp_comm _ ib0]
    simp_rw [map_smul, evolve_wordVec A hL]
  have hin : ∀ χ : H.carrier, ⟪χ, W.euclid t (W.euclidWordAt L₃ v' g η')⟫_ℂ =
      ∫ y₂, poissonWeight L₂ t y₂ * ∫ y₃, poissonWeight L₃ 1 y₃ *
        ⟪χ, W.wordVec v' g fun j => y₂ + y₃ * η' j⟫_ℂ := fun χ => by
    rw [euclid_of_pos A.w0 L₂ ht, ← integral_inner (integrable_poisson_evolve L₂ ht _)]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only
    rw [inner_smul_right, hs, ← integral_inner (ib s)]
    simp_rw [inner_smul_right]
  set X := W.euclid t (W.euclidWordAt L₃ v' g η') with hX
  have e1 : ⟪W.euclidWordAt L₁ v f η, X⟫_ℂ =
      ∫ y₁ : ℝ, poissonWeight L₁ 1 (-y₁) * ⟪W.wordVec v f fun j => y₁ * η j, X⟫_ℂ := by
    rw [← inner_conj_symm]
    unfold euclidWordAt
    rw [← integral_inner ia, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    rw [inner_conj_symm, inner_smul_left, conj_poissonWeight]
  rw [e1, ← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [neg_neg]
  rw [hin]

end WightmanTheory

namespace Hierarchy
open Euclid WightmanTheory
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

/-- The label of a tag. -/
def lab (T : Hierarchy C) (a : T.Tag) : T.labels.carrier := T.toLabel a.1 a.2

/-- `b` lists tags adjoint to those of `a`. -/
def AdjointTags (T : Hierarchy C) {k : ℕ} (a b : Fin k → T.Tag) : Prop :=
  ∀ i, T.lab (b i) = T.theory.adjointLabel (T.lab (a i))

/-- Every list of tags has an adjoint list. -/
theorem exists_adjointTags (R : T.Reconstructed) {k : ℕ} (a : Fin k → T.Tag) :
    ∃ b, T.AdjointTags a b := by
  choose b hb using fun i => R.covers (T.theory.adjointLabel (T.lab (a i)))
  exact ⟨b, hb⟩

/-- Tags of `⟨A Ω, B Ω⟩`: the adjoint left word in reverse order, then the right word. -/
def joinTags {k m : ℕ} (a' : Fin k → T.Tag) (b : Fin m → T.Tag) : Fin (k + m) → T.Tag :=
  Fin.append (fun i => a' i.rev) b

/-- Tests of `⟨A Ω, B Ω⟩`. -/
def joinTests {k m : ℕ} (f : Fin k → TestFunction) (g : Fin m → TestFunction) :
    Fin (k + m) → TestFunction := Fin.append (fun i => conjugateTest (f i.rev)) g

/-- Reflected left times, then right times shifted by `t`. -/
def joinTimes {k m : ℕ} (η : Fin k → ℝ) (t : ℝ) (η' : Fin m → ℝ) : Fin (k + m) → ℝ :=
  Fin.append (fun i => -η i.rev) fun j => t + η' j

/-- Positive, strictly increasing Euclidean times. -/
def PosTimes {k : ℕ} (η : Fin k → ℝ) : Prop := StrictMono η ∧ ∀ i, 0 < η i

theorem joinTimes_strictMono {k m : ℕ} {η : Fin k → ℝ} (hη : PosTimes η) {t : ℝ} (ht : 0 ≤ t)
    {η' : Fin m → ℝ} (hη' : PosTimes η') : StrictMono (joinTimes η t η') := by
  intro i j hij
  unfold joinTimes
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left, Fin.append_left]
      exact neg_lt_neg (hη.1 (Fin.rev_lt_rev.mpr hij))
    | right j =>
      rw [Fin.append_left, Fin.append_right]
      linarith [hη.2 i.rev, hη'.2 j]
  | right i =>
    induction j using Fin.addCases with
    | left j => exact absurd (Fin.lt_def.mp hij) (by rw [Fin.val_natAdd, Fin.val_castAdd]; omega)
    | right j =>
      rw [Fin.append_right, Fin.append_right]
      have := hη'.1 (show i < j by
        have h := Fin.lt_def.mp hij
        rw [Fin.val_natAdd, Fin.val_natAdd] at h; exact Fin.lt_def.mpr (by omega))
      linarith

theorem append_monotone {k m : ℕ} {a : Fin k → ℝ} {b : Fin m → ℝ} (ha : Monotone a)
    (hb : Monotone b) (hab : ∀ i j, a i ≤ b j) : Monotone (Fin.append a b) := by
  intro i j hij
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => rw [Fin.append_left, Fin.append_left]; exact ha hij
    | right j => rw [Fin.append_left, Fin.append_right]; exact hab i j
  | right i =>
    induction j using Fin.addCases with
    | left j => exact absurd (Fin.le_def.mp hij) (by rw [Fin.val_natAdd, Fin.val_castAdd]; omega)
    | right j =>
      rw [Fin.append_right, Fin.append_right]
      exact hb (show i ≤ j by
        have h := Fin.le_def.mp hij
        rw [Fin.val_natAdd, Fin.val_natAdd] at h; exact Fin.le_def.mpr (by omega))

theorem inner_eq_vevShift (R : T.Reconstructed) {k m : ℕ} {a a' : Fin k → T.Tag}
    (ha : T.AdjointTags a a') (f : Fin k → TestFunction) (x : Fin k → ℝ) (b : Fin m → T.Tag)
    (g : Fin m → TestFunction) (y : Fin m → ℝ) :
    ⟪T.theory.wordVec (T.lab ∘ a) f x, T.theory.wordVec (T.lab ∘ b) g y⟫_ℂ =
      T.vevShift (joinTags a' b) (joinTests f g) (Fin.append (fun i => x i.rev) y) := by
  rw [inner_wordVec R.axioms]
  unfold vevShift joinTags joinTests
  congr 1
  ext1 j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left, Fin.append_left]; exact (ha i.rev).symm
  · rw [Fin.append_right, Fin.append_right]; rfl

/-- The formula at positive separation, before identifying the weights. -/
theorem inner_euclidWordAt_eq_pair (R : T.Reconstructed) (hP : T.PolynomialTube)
    (hL : T.theory.TranslationTrivial) {k m : ℕ} {a a' : Fin k → T.Tag}
    (ha : T.AdjointTags a a') (f : Fin k → TestFunction) {η : Fin k → ℝ} (hη : PosTimes η)
    (b : Fin m → T.Tag) (g : Fin m → TestFunction) {η' : Fin m → ℝ} (hη' : PosTimes η') :
    ∃ L₀ : ℕ, ∀ L₁ L₃, L₀ ≤ L₁ → L₀ ≤ L₃ → ∀ t : ℝ, 0 ≤ t →
      ⟪T.theory.euclidWordAt L₁ (T.lab ∘ a) f η,
          T.theory.euclid t (T.theory.euclidWordAt L₃ (T.lab ∘ b) g η')⟫_ℂ =
        T.pair (joinTags a' b) (joinTests f g) fun j => (joinTimes η t η' j : ℂ) * I := by
  let d₁ : Fin (k + m) → ℝ := Fin.append (fun i => -η i.rev) fun _ => 0
  let d₂ : Fin (k + m) → ℝ := Fin.append (fun _ => 0) fun _ => 1
  let d₃ : Fin (k + m) → ℝ := Fin.append (fun _ => 0) η'
  have m₁ : Monotone d₁ := append_monotone
    (fun i j h => neg_le_neg (hη.1.monotone (Fin.rev_le_rev.mpr h))) monotone_const
    fun i _ => neg_nonpos.mpr (hη.2 _).le
  have m₂ : Monotone d₂ := append_monotone monotone_const monotone_const fun _ _ => zero_le_one
  have m₃ : Monotone d₃ := append_monotone monotone_const hη'.1.monotone fun _ j => (hη'.2 j).le
  obtain ⟨La, h1⟩ := pair_eq_poisson R hP (joinTags a' b) (joinTests f g) m₁ m₂ m₃
  obtain ⟨Lb, h2⟩ := inner_euclidWordAt R.axioms hL (T.lab ∘ a) f η (T.lab ∘ b) g η'
  have ej : ∀ t : ℝ, (fun j => (1:ℝ) * d₁ j + t * d₂ j + 1 * d₃ j) = joinTimes η t η' := fun t => by
    ext1 j
    unfold joinTimes
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [d₁, d₂, d₃, Fin.append_left]; ring
    · simp only [d₁, d₂, d₃, Fin.append_right]; ring
  refine ⟨max La Lb, fun L₁ L₃ l₁ l₃ => ?_⟩
  have pos : ∀ t : ℝ, 0 < t →
      ⟪T.theory.euclidWordAt L₁ (T.lab ∘ a) f η,
          T.theory.euclid t (T.theory.euclidWordAt L₃ (T.lab ∘ b) g η')⟫_ℂ =
        T.pair (joinTags a' b) (joinTests f g) fun j => (joinTimes η t η' j : ℂ) * I := by
    intro t ht
    have h3 := h1 L₁ La L₃ ((le_max_left _ _).trans l₁) le_rfl ((le_max_left _ _).trans l₃)
      1 t 1 one_pos ht one_pos (by rw [ej]; exact joinTimes_strictMono hη ht.le hη')
    have e2 : (fun j => ((1 * d₁ j + t * d₂ j + 1 * d₃ j : ℝ) : ℂ) * I) =
        fun j => (joinTimes η t η' j : ℂ) * I := by
      ext1 j; rw [← ej t]
    rw [e2] at h3
    rw [h2 L₁ La L₃ ((le_max_right _ _).trans l₁) ((le_max_right _ _).trans l₃) t ht, ← h3]
    simp_rw [inner_eq_vevShift R ha]
    have e3 : ∀ y₁ y₂ y₃ : ℝ, (Fin.append (fun i : Fin k => -y₁ * η i.rev) fun j => y₂ + y₃ * η' j) =
        fun j => y₁ * d₁ j + y₂ * d₂ j + y₃ * d₃ j := fun y₁ y₂ y₃ => by
      ext1 j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [d₁, d₂, d₃, Fin.append_left]; ring
      · simp only [d₁, d₂, d₃, Fin.append_right]; ring
    simp_rw [e3]
  intro t ht
  rcases ht.eq_or_lt with rfl | ht
  · have l1 := tendsto_euclid_zero R.axioms.w0 (T.theory.euclidWordAt L₁ (T.lab ∘ a) f η)
      (T.theory.euclidWordAt L₃ (T.lab ∘ b) g η')
    rw [euclid_zero]
    refine tendsto_nhds_unique l1 ?_
    have hc := (pair_differentiableAt R hP (joinTags a' b) (joinTests f g)
      (fun j => (joinTimes η 0 η' j : ℂ) * I) (fun j => d₂ j * I) (w₀ := 0)
      (fun i j hij => by simpa using joinTimes_strictMono hη le_rfl hη' hij)).continuousAt.tendsto
    have h0 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have := hc.comp h0
    simp only [zero_mul, add_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [pos t ht]
    simp only [Function.comp_apply]
    congr 1
    ext1 j
    rw [← ej t, ← ej 0]; push_cast; ring
  · exact pos t ht

theorem eq_of_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {x y : E} {s : ℂ}
    (h1 : ⟪x, x⟫_ℂ = s) (h2 : ⟪x, y⟫_ℂ = s) (h3 : ⟪y, x⟫_ℂ = s) (h4 : ⟪y, y⟫_ℂ = s) : x = y := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_sub_self, h1, h2, h3, h4]; ring

/-- The weight does not matter once it is large. -/
theorem euclidWord_eq (R : T.Reconstructed) (hP : T.PolynomialTube)
    (hL : T.theory.TranslationTrivial) {k : ℕ} (a : Fin k → T.Tag) (f : Fin k → TestFunction)
    {η : Fin k → ℝ} (hη : PosTimes η) : ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
      T.theory.euclidWordAt L (T.lab ∘ a) f η = T.theory.euclidWord (T.lab ∘ a) f η := by
  obtain ⟨a', ha⟩ := exists_adjointTags R a
  obtain ⟨L₀, h⟩ := inner_euclidWordAt_eq_pair R hP hL ha f hη a f hη
  have h' : ∀ L L', L₀ ≤ L → L₀ ≤ L' → ⟪T.theory.euclidWordAt L (T.lab ∘ a) f η,
      T.theory.euclidWordAt L' (T.lab ∘ a) f η⟫_ℂ =
        T.pair (joinTags a' a) (joinTests f f) fun j => (joinTimes η 0 η j : ℂ) * I := fun L L' l l' => by
    have := h L L' l l' 0 le_rfl
    rw [euclid_zero] at this; exact this
  have hc : ∀ L, L₀ ≤ L → T.theory.euclidWordAt L (T.lab ∘ a) f η =
      T.theory.euclidWordAt L₀ (T.lab ∘ a) f η := fun L l =>
    eq_of_inner (h' L L l l) (h' L L₀ l le_rfl) (h' L₀ L le_rfl l) (h' L₀ L₀ le_rfl le_rfl)
  have ht : Tendsto (fun L => T.theory.euclidWordAt L (T.lab ∘ a) f η) atTop
      (𝓝 (T.theory.euclidWordAt L₀ (T.lab ∘ a) f η)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop L₀).mono fun L l => (hc L l).symm)
  exact ⟨L₀, fun L l => by rw [hc L l]; exact ht.limUnder_eq.symm⟩

/-- **Osterwalder-Schrader formula, smeared in real time.** Matrix elements of `e^{-tH}` between
continued words are the smeared continuation at the reflected and `t`-shifted heights. -/
theorem inner_euclidWord (R : T.Reconstructed) (hP : T.PolynomialTube)
    (hL : T.theory.TranslationTrivial) {k m : ℕ} {a a' : Fin k → T.Tag}
    (ha : T.AdjointTags a a') (f : Fin k → TestFunction) {η : Fin k → ℝ} (hη : PosTimes η)
    (b : Fin m → T.Tag) (g : Fin m → TestFunction) {η' : Fin m → ℝ} (hη' : PosTimes η')
    {t : ℝ} (ht : 0 ≤ t) :
    ⟪T.theory.euclidWord (T.lab ∘ a) f η,
        T.theory.euclid t (T.theory.euclidWord (T.lab ∘ b) g η')⟫_ℂ =
      T.pair (joinTags a' b) (joinTests f g) fun j => (joinTimes η t η' j : ℂ) * I := by
  obtain ⟨La, h1⟩ := inner_euclidWordAt_eq_pair R hP hL ha f hη b g hη'
  obtain ⟨Lb, h2⟩ := euclidWord_eq R hP hL a f hη
  obtain ⟨Lc, h3⟩ := euclidWord_eq R hP hL b g hη'
  have := h1 (max La (max Lb Lc)) (max La (max Lb Lc)) (le_max_left _ _) (le_max_left _ _) t ht
  rwa [h2 _ ((le_max_left _ _).trans (le_max_right _ _)),
    h3 _ ((le_max_right _ _).trans (le_max_right _ _))] at this

/-- **Wightman words.** For vectors obtained by applying smeared fields to the vacuum, the matrix
element of `e^{-tH}` is the limit of the smeared continuation with the right-hand group of
points shifted by Euclidean time `t`, as the auxiliary heights `r h` shrink to zero. -/
theorem word_euclid_tendsto (R : T.Reconstructed) (hP : T.PolynomialTube)
    (hL : T.theory.TranslationTrivial) {k m : ℕ} {a a' : Fin k → T.Tag}
    (ha : T.AdjointTags a a') (f : Fin k → TestFunction) (b : Fin m → T.Tag)
    (g : Fin m → TestFunction) {h : Fin (k + m) → ℝ} (hh : StrictMono h) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r : ℝ => T.pair (joinTags a' b) (joinTests f g) fun j =>
        ((r * h j + t * (Fin.append (fun _ : Fin k => (0:ℝ)) (fun _ : Fin m => 1) j) : ℝ) : ℂ) * I)
      (𝓝[>] 0)
      (𝓝 ⟪(T.theory.fields.vector (List.ofFn fun i => (T.lab (a i), f i))).1,
        T.theory.euclid t (T.theory.fields.vector (List.ofFn fun i => (T.lab (b i), g i))).1⟫_ℂ) := by
  set d : Fin (k + m) → ℝ := Fin.append (fun _ : Fin k => (0:ℝ)) (fun _ : Fin m => 1)
  have md : Monotone d := append_monotone monotone_const monotone_const fun _ _ => zero_le_one
  set c := joinTags a' b
  set F := joinTests f g
  have hvec : ∀ {n : ℕ} (v : Fin n → T.Tag) (f : Fin n → TestFunction),
      (T.theory.fields.vector (List.ofFn fun i => (T.lab (v i), f i))).1 =
        T.theory.wordVec (T.lab ∘ v) f fun _ => 0 := fun v f => by
    unfold wordVec
    simp [timeVec_zero, shift]
  have key : ∀ r : ℕ → ℝ, (∀ k, 0 < r k) → Tendsto r atTop (𝓝 0) →
      Tendsto (fun k => T.pair c F fun j => ((r k * h j + t * d j : ℝ) : ℂ) * I) atTop
        (𝓝 ⟪(T.theory.fields.vector (List.ofFn fun i => (T.lab (a i), f i))).1,
          T.theory.euclid t
            (T.theory.fields.vector (List.ofFn fun i => (T.lab (b i), g i))).1⟫_ℂ) := by
    intro r hr0 hr
    have hr' : Tendsto r atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall hr0⟩
    obtain ⟨K, LK, hK0, hK⟩ := edge_bound R hP c F hh hr0 hr
    obtain ⟨N, hN⟩ := pair_bound hP c F
    set L := max LK N
    let ζ : ℕ → Fin (k + m) → ℂ := fun k i => ((r k * h i : ℝ) : ℂ) * I
    have e0 : ⟪(T.theory.fields.vector (List.ofFn fun i => (T.lab (a i), f i))).1,
          T.theory.euclid t (T.theory.fields.vector (List.ofFn fun i => (T.lab (b i), g i))).1⟫_ℂ =
        ∫ y : ℝ, poissonWeight L t y * T.vevShift c F fun j => y * d j := by
      rw [hvec, hvec, euclid_of_pos R.axioms.w0 L ht,
        ← integral_inner (integrable_poisson_evolve L ht _)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only
      rw [inner_smul_right, evolve_wordVec R.axioms hL, inner_eq_vevShift R ha]
      congr 2
      ext1 j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [d, Fin.append_left]; ring
      · simp only [d, Fin.append_right]; ring
    rw [e0]
    have g1 : ∀ w : ℂ, 0 ≤ w.im → 1 + ‖mix (0 : Fin (k+m) → ℂ) d 0 0 w 0 0‖ ≤
        (1 + ‖d‖) * 27 * ‖w + I‖ := fun w hw => by
      have := mix_growth (0 : Fin (k+m) → ℂ) d 0 0 hw (w₂ := 0) (w₃ := 0) (by simp) (by simp)
      simpa using this
    have hd : ∀ k, ∃ ε > 0, DifferentiableOn ℂ (fun w => T.pair c F fun j => ζ k j + w * d j)
        {z | -ε < z.im} := fun k => by
      obtain ⟨ε, hε, hx⟩ := excursion (hh.const_mul (hr0 k)) md
      refine ⟨ε, hε, fun w hw => (pair_differentiableAt R hP c F (ζ k) (fun j => (d j : ℂ))
        fun i j hij => ?_).differentiableWithinAt⟩
      simpa [ζ] using hx _ hw hij
    have hform : ∀ k, ∫ y : ℝ, poissonWeight L t y * T.pair c F (fun j => ζ k j + (y : ℂ) * d j) =
        T.pair c F fun j => ((r k * h j + t * d j : ℝ) : ℂ) * I := fun k => by
      obtain ⟨ε, hε, hd⟩ := hd k
      obtain ⟨δ, hδ, hgap⟩ := gap_of_mem_tube (ζ := ζ k) (fun i j hij => by
        simpa [ζ] using mul_lt_mul_of_pos_left (hh hij) (hr0 k))
      obtain ⟨B, hB0, hB⟩ := hN δ hδ
      have := poisson_formula (L := L) (C := B * ((1 + ‖ζ k‖ + ‖d‖) * 27) ^ N) hε ht hd fun z hz => ?_
      · rw [this]; congr 1; ext1 j; simp only [ζ]; push_cast; ring
      · have h1 := mix_growth (ζ k) d 0 0 hz (w₂ := 0) (w₃ := 0) (by simp) (by simp)
        have e : mix (ζ k) d 0 0 z 0 0 = fun j => ζ k j + z * d j := by ext1 j; simp [mix]
        rw [e] at h1
        have h2 := hB (fun j => ζ k j + z * d j) fun i j hij => by
          have h3 := hgap i j hij
          have h4 := mul_le_mul_of_nonneg_left (md hij.le) hz
          simp only [add_im, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add] at h3 h4 ⊢
          linarith
        refine h2.trans ?_
        have := pow_growth (a := ‖z + I‖) (b := 1) (c := 1) (one_le_norm_add_I hz) le_rfl le_rfl
          (by positivity) (D := (1 + ‖ζ k‖ + ‖d‖) * 27)
          (by positivity) hB0 (N := N) (L₁ := L) (L₂ := N) (L₃ := N)
          (X := 1 + ‖fun j => ζ k j + z * d j‖) (by simpa using h1) (le_max_right _ _) le_rfl le_rfl
        simpa using this
    simp_rw [← hform]
    refine tendsto_poissonWeight (C := K * ((1 + ‖d‖) * 27) ^ LK) ht (Eventually.of_forall fun k => ?_)
      (Eventually.of_forall fun q y => ?_) fun y => ?_
    · obtain ⟨ε, hε, hd⟩ := hd k
      exact measurable_real_line hε hd
    · have h1 := hK q fun j => y * d j
      have h2 := g1 y (by simp)
      have h3 : ‖fun j => y * d j‖ ≤ ‖mix (0 : Fin (k + m) → ℂ) d 0 0 y 0 0‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => by
          refine le_of_eq_of_le ?_ (norm_le_pi_norm _ j)
          rw [← norm_real]; congr 1; simp [mix]
      have h4 : (fun j => ζ q j + (y : ℂ) * d j) = fun i => ((r q * h i : ℝ) : ℂ) * I +
          ((y * d i : ℝ) : ℂ) := by ext1 j; simp only [ζ]; push_cast; ring
      rw [h4]
      have := pow_growth (a := ‖(y:ℂ) + I‖) (b := 1) (c := 1) (one_le_norm_add_I (by simp)) le_rfl
        le_rfl (by positivity) (D := (1 + ‖d‖) * 27) (by positivity) hK0 (N := LK) (L₁ := L)
        (L₂ := LK) (L₃ := LK) (X := 1 + ‖fun j => y * d j‖)
        (by simpa using (add_le_add_right h3 1).trans h2) (le_max_left _ _) le_rfl le_rfl
      exact h1.trans (by simpa using this)
    · refine ((edge_limit R c F hh fun j => y * d j).comp hr').congr fun k => ?_
      simp only [Function.comp_apply]; congr 1; ext1 j; simp only [ζ]; push_cast; ring
  refine tendsto_of_seq_tendsto fun r hr => ?_
  obtain ⟨hr1, hr2⟩ := tendsto_nhdsWithin_iff.mp hr
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hr2
  rw [← tendsto_add_atTop_iff_nat k₀]
  exact key (fun k => r (k + k₀)) (fun k => hk₀ _ (Nat.le_add_left _ _))
    ((tendsto_add_atTop_iff_nat k₀).mpr hr1)

end Hierarchy
end YangMills
end

noncomputable section
namespace YangMills
open MeasureTheory Filter Set Complex
open scoped Topology InnerProductSpace SchwartzMap

namespace Euclid

/-- Spatial configurations. -/
abbrev SpacePoints (n : ℕ) := PiLp 2 fun _ : Fin n => Space

/-- The spacetime point with given time and spatial part. -/
def eventAt (t : ℝ) (s : Space) : Spacetime :=
  WithLp.toLp 2 (Fin.snoc (fun k => s k) t : Fin 4 → ℝ)

/-- The configuration with times `τ` and spatial parts `σ`. -/
def pointsAt {n : ℕ} (τ : Fin n → ℝ) (σ : SpacePoints n) : Points n :=
  WithLp.toLp 2 fun i => eventAt (τ i) (σ i)

theorem time_eventAt (t : ℝ) (s : Space) : time (eventAt t s) = t := by
  change (Fin.snoc (fun k => s k) t : Fin 4 → ℝ) (Fin.last 3) = t
  exact Fin.snoc_last (α := fun _ => ℝ) _ _

theorem eventAt_castSucc (t : ℝ) (s : Space) (k : Fin 3) : eventAt t s k.castSucc = s k :=
  Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _

theorem eventAt_last (t : ℝ) (s : Space) : eventAt t s (Fin.last 3) = t := by
  change (Fin.snoc (fun k => s k) t : Fin 4 → ℝ) (Fin.last 3) = t
  exact Fin.snoc_last (α := fun _ => ℝ) _ _

theorem spatial_eventAt (t : ℝ) (s : Space) : spatial (eventAt t s) = s := by
  ext k; exact eventAt_castSucc t s k

theorem eventAt_time_spatial (x : Spacetime) : eventAt (time x) (spatial x) = x := by
  ext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · exact eventAt_last _ _
  · exact eventAt_castSucc _ _ _

theorem norm_sq_eventAt (t : ℝ) (s : Space) : ‖eventAt t s‖ ^ 2 = t ^ 2 + ‖s‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc (n := 3)]
  simp only [eventAt_castSucc, eventAt_last, Real.norm_eq_abs, sq_abs]; ring

theorem eventAt_add (t t' : ℝ) (s s' : Space) :
    eventAt (t + t') (s + s') = eventAt t s + eventAt t' s' := by
  ext k
  rw [PiLp.add_apply]
  refine Fin.lastCases ?_ (fun k => ?_) k
  · rw [eventAt_last, eventAt_last, eventAt_last]
  · rw [eventAt_castSucc, eventAt_castSucc, eventAt_castSucc]; rfl

theorem eventAt_smul (c t : ℝ) (s : Space) : eventAt (c * t) (c • s) = c • eventAt t s := by
  ext k
  rw [PiLp.smul_apply]
  refine Fin.lastCases ?_ (fun k => ?_) k
  · rw [eventAt_last, eventAt_last]; rfl
  · rw [eventAt_castSucc, eventAt_castSucc]; rfl

/-- Splitting configurations into times and spatial parts, isometrically. -/
def splitIso (n : ℕ) : WithLp 2 (EuclideanSpace ℝ (Fin n) × SpacePoints n) ≃ₗᵢ[ℝ] Points n where
  toFun p := pointsAt p.fst.ofLp p.snd
  invFun x := WithLp.toLp 2 (WithLp.toLp 2 fun i => time (x i), WithLp.toLp 2 fun i => spatial (x i))
  map_add' p q := PiLp.ext fun i => eventAt_add _ _ _ _
  map_smul' c p := PiLp.ext fun i => eventAt_smul _ _ _
  left_inv p := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · ext i; exact time_eventAt (p.fst.ofLp i) (p.snd i)
    · refine PiLp.ext fun i => ?_; exact spatial_eventAt (p.fst.ofLp i) (p.snd i)
  right_inv x := by
    refine PiLp.ext fun i => ?_; exact eventAt_time_spatial _
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (norm_sq_eventAt _ _).trans ?_
    rw [Real.norm_eq_abs, sq_abs]

theorem measurePreserving_pointsAt (n : ℕ) :
    MeasurePreserving fun p : (Fin n → ℝ) × SpacePoints n => pointsAt p.1 p.2 :=
  ((splitIso n).measurePreserving.comp (WithLp.volume_preserving_toLp _ _)).comp
    ((PiLp.volume_preserving_toLp (Fin n)).prod (MeasurePreserving.id volume))

theorem continuous_pointsAt (n : ℕ) :
    Continuous fun p : (Fin n → ℝ) × SpacePoints n => pointsAt p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_))
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp only [Fin.snoc_last]; fun_prop
  · simp only [Fin.snoc_castSucc]; fun_prop

/-- Integration over configurations, with rescaled times. -/
theorem integral_points_scaled {n : ℕ} {ε : Fin n → ℝ} (hε : ∀ j, 0 < ε j) {f : Points n → ℂ}
    (hf : Measurable f) : ∫ x, f x = ((∏ j, ε j : ℝ) : ℂ) *
      ∫ p : (Fin n → ℝ) × SpacePoints n, f (pointsAt (fun j => ε j * p.1 j) p.2) := by
  have hpos : 0 < ∏ j, ε j := Finset.prod_pos fun j _ => hε j
  have hmp := measurePreserving_pointsAt n
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]
  set D : (Fin n → ℝ) → (Fin n → ℝ) := fun τ j => ε j * τ j with hDdef
  have hD : Measurable D := by fun_prop
  have hvol : (volume : Measure (Fin n → ℝ)) =
      ENNReal.ofReal (∏ j, ε j) • Measure.map D volume := by
    have h := Real.smul_map_diagonal_volume_pi (D := ε) (by
      rw [Matrix.det_diagonal]; exact hpos.ne')
    rw [Matrix.det_diagonal, abs_of_pos hpos] at h
    rw [← h]
    congr 2
    · ext τ j; simp [hDdef, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    · exact h.symm
  have hprod : (volume : Measure ((Fin n → ℝ) × SpacePoints n)) =
      ENNReal.ofReal (∏ j, ε j) • Measure.map (Prod.map D id) volume := by
    rw [Measure.volume_eq_prod, ← Measure.map_prod_map _ _ hD measurable_id, Measure.map_id,
      ← Measure.prod_smul_left, ← hvol]
  nth_rw 1 [hprod]
  have h2 := integral_map (μ := (volume : Measure ((Fin n → ℝ) × SpacePoints n)))
    (φ := Prod.map D id) (hD.prodMap measurable_id).aemeasurable
    (f := fun x => f (pointsAt x.1 x.2)) (hf.comp hmp.measurable).aestronglyMeasurable
  rw [integral_smul_measure, ENNReal.toReal_ofReal hpos.le, h2, Complex.real_smul]
  rfl

/-! ### Approximate delta functions in time -/

/-- A fixed smooth bump on the line, of integral one, supported in `[-2, 2]`. -/
def timeBump : ℝ → ℝ := (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0:ℝ)).normed volume

theorem integral_timeBump : ∫ t, timeBump t = 1 := ContDiffBump.integral_normed _

theorem continuous_timeBump : Continuous timeBump := ContDiffBump.continuous_normed _

theorem timeBump_compact : HasCompactSupport timeBump := ContDiffBump.hasCompactSupport_normed _

theorem timeBump_eq_zero {t : ℝ} (h : 2 ≤ |t|) : timeBump t = 0 := by
  by_contra h0
  have : t ∈ Function.support timeBump := h0
  rw [timeBump, ContDiffBump.support_normed_eq] at this
  simp at this; linarith

theorem timeBump_growth (ε : ℝ) :
    Function.HasTemperateGrowth fun x : Spacetime => ((ε⁻¹ * timeBump (ε⁻¹ * time x) : ℝ) : ℂ) := by
  have h1 : timeBump.HasTemperateGrowth :=
    timeBump_compact.hasTemperateGrowth (ContDiffBump.contDiff_normed _)
  let Λ : Spacetime →L[ℝ] ℝ := ε⁻¹ • EuclideanSpace.proj timeAxis
  have h2 := h1.comp Λ.hasTemperateGrowth
  exact Function.HasTemperateGrowth.comp Function.Complex.hasTemperateGrowth_ofReal ((Function.HasTemperateGrowth.const ε⁻¹).mul h2)

/-- The test `ε⁻¹ χ(x₀/ε) G(x)`, which concentrates at time zero as `ε → 0`. -/
def sharp (ε : ℝ) (G : TestFunction) : TestFunction :=
  SchwartzMap.smulLeftCLM ℂ (fun x : Spacetime => ((ε⁻¹ * timeBump (ε⁻¹ * time x) : ℝ) : ℂ)) G

theorem sharp_apply (ε : ℝ) (G : TestFunction) (x : Spacetime) :
    sharp ε G x = ((ε⁻¹ * timeBump (ε⁻¹ * time x) : ℝ) : ℂ) * G x := by
  unfold sharp
  rw [SchwartzMap.smulLeftCLM_apply_apply (timeBump_growth ε), smul_eq_mul]

theorem conjugateTest_sharp (ε : ℝ) (G : TestFunction) :
    conjugateTest (sharp ε G) = sharp ε (conjugateTest G) := by
  ext x
  rw [conjugateTest_apply, sharp_apply, sharp_apply, map_mul, conj_ofReal, conjugateTest_apply]

end Euclid

namespace Hierarchy
open Euclid WightmanTheory
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

/-- The selected correlation at Euclidean times `η`, smeared in space only by `G j (0, ·)`. -/
def sharpCorrelation (T : Hierarchy C) {n : ℕ} (c : Fin n → T.Tag) (G : Fin n → TestFunction)
    (η : Fin n → ℝ) : ℂ :=
  ∫ σ : SpacePoints n, T.correlation (some T.selected) c (pointsAt η σ) *
    ∏ j, G j (eventAt 0 (σ j))

/-- **Localization at sharp times.** When every test concentrates at time zero, the smeared
continuation at purely imaginary shift tends to the selected Euclidean correlation. -/
theorem pair_sharp_tendsto (R : T.Reconstructed) (hP : T.PolynomialTube) {n : ℕ}
    (c : Fin n → T.Tag) (G : Fin n → TestFunction) {η : Fin n → ℝ} (hη : StrictMono η)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ε : ι → Fin n → ℝ}
    (hε0 : ∀ i j, 0 < ε i j) (hε1 : ∀ i j, ε i j ≤ 1)
    (hε : ∀ j, Tendsto (fun i => ε i j) l (𝓝 0)) :
    Tendsto (fun i => T.pair c (fun j => sharp (ε i j) (G j)) fun j => (η j : ℂ) * I) l
      (𝓝 (T.sharpCorrelation c G η)) := by
  have hmem : (fun j => (η j : ℂ) * I) ∈ orderedTube n := fun i j hij => by simpa using hη hij
  obtain ⟨δ, hδ, hgap⟩ := gap_of_mem_tube hmem
  obtain ⟨N, hN⟩ := hP n c
  obtain ⟨B, hB⟩ := hN δ hδ
  let F : (Fin n → ℝ) → SpacePoints n → ℂ := fun τ σ =>
    T.continuation c (fun j => (τ j : ℂ) + (η j : ℂ) * I) (fun j => σ j)
  let K : ι → (Fin n → ℝ) × SpacePoints n → ℂ := fun i p =>
    (∏ j, (timeBump (p.1 j) : ℂ)) *
      (F (fun j => ε i j * p.1 j) p.2 * ∏ j, G j (eventAt (ε i j * p.1 j) (p.2 j)))
  have hspat : ∀ (τ : Fin n → ℝ) (σ : SpacePoints n), spatialPoints (pointsAt τ σ) = fun j => σ j :=
    fun τ σ => funext fun j => spatial_eventAt _ _
  have htime : ∀ (τ : Fin n → ℝ) (σ : SpacePoints n) j, time (pointsAt τ σ j) = τ j :=
    fun τ σ j => time_eventAt _ _
  -- rewrite the pairing with rescaled times
  have e1 : ∀ i, T.pair c (fun j => sharp (ε i j) (G j)) (fun j => (η j : ℂ) * I) = ∫ p, K i p := by
    intro i
    unfold pair
    rw [integral_points_scaled (hε0 i) (measurable_integrand R c hmem _), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [htime, hspat, tensorTest, sharp_apply, K, F]
    rw [Finset.prod_mul_distrib]
    have h2 : (((∏ j, ε i j : ℝ)) : ℂ) * ∏ j, (((ε i j)⁻¹ *
        timeBump ((ε i j)⁻¹ * (ε i j * p.1 j)) : ℝ) : ℂ) =
        ∏ j, (timeBump (p.1 j) : ℂ) := by
      rw [ofReal_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hne := (hε0 i j).ne'
      rw [inv_mul_cancel_left₀ hne, ← ofReal_mul, mul_inv_cancel_left₀ hne]
    rw [← h2]
    change _ = _ * (_ * ∏ j, G j ((pointsAt (fun j => ε i j * p.1 j) p.2).ofLp j))
    ring
  simp_rw [e1]
  -- identify the limit
  have e2 : T.sharpCorrelation c G η = ∫ p : (Fin n → ℝ) × SpacePoints n,
      (∏ j, (timeBump (p.1 j) : ℂ)) * (F 0 p.2 * ∏ j, G j (eventAt 0 (p.2 j))) := by
    rw [Measure.volume_eq_prod, integral_prod_mul (fun τ : Fin n → ℝ => ∏ j, (timeBump (τ j) : ℂ))
      (fun σ : SpacePoints n => F 0 σ * ∏ j, G j (eventAt 0 (σ j))),
      integral_fintype_prod_volume_eq_prod (fun _ (t : ℝ) => (timeBump t : ℂ))]
    have : ∫ t, (timeBump t : ℂ) = 1 := by
      rw [integral_complex_ofReal, integral_timeBump, ofReal_one]
    simp only [this, Finset.prod_const_one, one_mul]
    unfold sharpCorrelation
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only
    rw [← R.root c (pointsAt η σ) (by simpa only [htime] using hη), hspat]
    congr 2
    ext1 j
    change ((time (pointsAt η σ j) : ℝ) : ℂ) * I = _
    rw [htime]; simp
  rw [e2]
  set D := Module.finrank ℝ (SpacePoints n) + 1 with hD
  set P := ∏ j, decayNorm (N + D) (G j) with hPdef
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun j _ => decayNorm_nonneg _ _
  have hbase : ∀ (τ : Fin n → ℝ) (σ : SpacePoints n),
      (1 + ‖σ‖) ^ (N + D) * ‖∏ j, G j (eventAt (τ j) (σ j))‖ ≤ P := fun τ σ => by
    have h : 1 + ‖σ‖ ≤ ∏ j, (1 + ‖σ j‖) :=
      (by linarith [norm_points_le σ] : 1 + ‖σ‖ ≤ 1 + ∑ j, ‖σ j‖).trans
        (one_add_sum_le_prod _ _ fun j => norm_nonneg _)
    rw [norm_prod]
    calc _ ≤ (∏ j, (1 + ‖σ j‖)) ^ (N + D) * ∏ j, ‖G j (eventAt (τ j) (σ j))‖ := by gcongr
      _ = ∏ j, (1 + ‖σ j‖) ^ (N + D) * ‖G j (eventAt (τ j) (σ j))‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow]
      _ ≤ _ := Finset.prod_le_prod (fun j _ => by positivity) fun j _ => by
          refine le_trans ?_ (decay_le (N + D) (G j) (eventAt (τ j) (σ j)))
          gcongr
          have := norm_spatial_le (eventAt (τ j) (σ j))
          rwa [spatial_eventAt] at this
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p => (∏ j, ‖timeBump (p.1 j)‖) * (|B| * (3 + ‖η‖) ^ N * P * ((1 + ‖p.2‖) ^ D)⁻¹))
    (Eventually.of_forall fun i => ?_) (Eventually.of_forall fun i => ae_of_all _ fun p => ?_) ?_
    (ae_of_all _ fun p => ?_)
  · -- measurability
    have h1 := (measurable_integrand R c hmem G).comp
      ((continuous_pointsAt n).comp (f := fun p : (Fin n → ℝ) × SpacePoints n =>
        ((fun j => ε i j * p.1 j), p.2)) (by fun_prop)).measurable
    have h2 : Continuous fun p : (Fin n → ℝ) × SpacePoints n => ∏ j, (timeBump (p.1 j) : ℂ) :=
      continuous_finsetProd _ fun j _ => continuous_ofReal.comp
        (continuous_timeBump.comp (by fun_prop))
    refine (h2.measurable.mul h1).aestronglyMeasurable.congr (ae_of_all _ fun p => ?_)
    simp only [Pi.mul_apply, Function.comp_apply, htime, hspat, tensorTest, K, F]
    rfl
  · -- domination
    simp only [K]
    rw [norm_mul, norm_prod]
    simp_rw [norm_real]
    by_cases hz : ∃ j, 2 ≤ |p.1 j|
    · obtain ⟨j, hj⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [timeBump_eq_zero hj, norm_zero])]
      simp
    · push Not at hz
      gcongr
      have hz1 : ‖fun j => ((ε i j * p.1 j : ℝ) : ℂ) + (η j : ℂ) * I‖ ≤ 2 + ‖η‖ :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => (norm_add_le _ _).trans (by
          rw [norm_mul, norm_I, mul_one, norm_real, norm_real]
          gcongr
          · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hε0 i j)]
            nlinarith [hz j, hε1 i j, hε0 i j, abs_nonneg (p.1 j)]
          · exact norm_le_pi_norm η j)
      have hz2 : ‖fun j => p.2 j‖ ≤ ‖p.2‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => PiLp.norm_apply_le p.2 j
      have h1 : ‖F (fun j => ε i j * p.1 j) p.2‖ ≤ |B| * ((3 + ‖η‖) * (1 + ‖p.2‖)) ^ N := by
        refine (hB _ _ fun a b hab => by simpa using hgap a b hab).trans ?_
        refine (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)).trans ?_
        gcongr
        nlinarith [norm_nonneg η, norm_nonneg p.2, mul_nonneg (norm_nonneg η) (norm_nonneg p.2)]
      rw [norm_mul]
      calc _ ≤ |B| * ((3 + ‖η‖) * (1 + ‖p.2‖)) ^ N *
            ‖∏ j, G j (eventAt (ε i j * p.1 j) (p.2 j))‖ := by gcongr
        _ = |B| * (3 + ‖η‖) ^ N * ((1 + ‖p.2‖) ^ (N + D) *
            ‖∏ j, G j (eventAt (ε i j * p.1 j) (p.2 j))‖) * ((1 + ‖p.2‖) ^ D)⁻¹ := by
            rw [mul_pow, pow_add]; field_simp
        _ ≤ _ := by gcongr; exact hbase (fun j => ε i j * p.1 j) p.2
  · -- integrability of the bound
    rw [Measure.volume_eq_prod]
    refine Integrable.mul_prod (f := fun τ : Fin n → ℝ => ∏ j, ‖timeBump (τ j)‖)
      (g := fun σ : SpacePoints n => |B| * (3 + ‖η‖) ^ N * P * ((1 + ‖σ‖) ^ D)⁻¹) ?_ ?_
    · refine Integrable.fintype_prod (f := fun _ t => ‖timeBump t‖) fun j => ?_
      exact (continuous_timeBump.integrable_of_hasCompactSupport timeBump_compact).norm
    · refine Integrable.const_mul ?_ _
      have := integrable_one_add_norm (E := SpacePoints n) (μ := volume) (r := (D : ℕ))
        (by rw [hD]; push_cast; linarith)
      refine this.congr (ae_of_all _ fun x => ?_)
      simp only
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  · -- pointwise convergence
    have hτ : ∀ j, Tendsto (fun i => ε i j * p.1 j) l (𝓝 0) := fun j => by
      simpa using (hε j).mul_const (p.1 j)
    refine Tendsto.const_mul _ (Tendsto.mul ?_ ?_)
    · have hc : Continuous fun τ : Fin n → ℝ => F τ p.2 :=
        (R.analytic c _).continuousOn.comp_continuous (by fun_prop) fun τ a b hab => by
          simpa using hη hab
      exact (hc.tendsto 0).comp (tendsto_pi_nhds.mpr hτ)
    · refine tendsto_finsetProd _ fun j _ => ?_
      have hc : Continuous fun t : ℝ => G j (eventAt t (p.2 j)) := by
        refine (G j).continuous.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_))
        refine Fin.lastCases ?_ (fun k => ?_) k
        · simp only [Fin.snoc_last]; fun_prop
        · simp only [Fin.snoc_castSucc]; fun_prop
      exact (hc.tendsto 0).comp (hτ j)

/-! ### Sharp-time Euclidean vectors and the reconstruction formula -/

/-- The time-zero-concentrating tests along `ε = 1/(k+1)`. -/
def sharpTests (k : ℕ) {n : ℕ} (G : Fin n → TestFunction) : Fin n → TestFunction :=
  fun j => sharp (1 / ((k : ℝ) + 1)) (G j)

/-- The Euclidean vector `φ(η₁, G₁) ⋯ φ(ηₙ, Gₙ) Ω` with fields at sharp imaginary times and
smeared in space by `G j (0, ·)`: a limit of continued Wightman words. -/
def euclideanVector (T : Hierarchy C) {n : ℕ} (a : Fin n → T.Tag) (G : Fin n → TestFunction)
    (η : Fin n → ℝ) : T.H.carrier :=
  limUnder atTop fun k => T.theory.euclidWord (T.lab ∘ a) (sharpTests k G) η

theorem inner_sharp_tendsto (R : T.Reconstructed) (hP : T.PolynomialTube)
    (hL : T.theory.TranslationTrivial) {k m : ℕ} {a a' : Fin k → T.Tag}
    (ha : T.AdjointTags a a') (F : Fin k → TestFunction) {η : Fin k → ℝ} (hη : PosTimes η)
    (b : Fin m → T.Tag) (G : Fin m → TestFunction) {η' : Fin m → ℝ} (hη' : PosTimes η')
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun p : ℕ × ℕ => ⟪T.theory.euclidWord (T.lab ∘ a) (sharpTests p.1 F) η,
        T.theory.euclid t (T.theory.euclidWord (T.lab ∘ b) (sharpTests p.2 G) η')⟫_ℂ) atTop
      (𝓝 (T.sharpCorrelation (joinTags a' b) (joinTests F G) (joinTimes η t η'))) := by
  simp_rw [inner_euclidWord R hP hL ha _ hη b _ hη' ht]
  let ε : ℕ × ℕ → Fin (k + m) → ℝ := fun p =>
    Fin.append (fun _ => 1 / ((p.1 : ℝ) + 1)) fun _ => 1 / ((p.2 : ℝ) + 1)
  have e : ∀ p : ℕ × ℕ, joinTests (sharpTests p.1 F) (sharpTests p.2 G) =
      fun j => sharp (ε p j) (joinTests F G j) := fun p => by
    ext1 j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [joinTests, ε, Fin.append_left, sharpTests, conjugateTest_sharp]
    · simp only [joinTests, ε, Fin.append_right, sharpTests]
  simp_rw [e]
  have h1 : ∀ k : ℕ, (1:ℝ) / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have h2 : Tendsto (fun k : ℕ => (1:ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine pair_sharp_tendsto R hP _ _ (joinTimes_strictMono hη ht hη') (fun p j => ?_) (fun p j => ?_)
    fun j => ?_
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [ε, Fin.append_left]; positivity
    · simp only [ε, Fin.append_right]; positivity
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [ε, Fin.append_left]; exact h1 _
    · simp only [ε, Fin.append_right]; exact h1 _
  · rw [← prod_atTop_atTop_eq]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [ε, Fin.append_left]; exact h2.comp tendsto_fst
    · simp only [ε, Fin.append_right]; exact h2.comp tendsto_snd

/-- A sequence whose Gram matrix converges is Cauchy. -/
theorem cauchySeq_of_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {E : ℕ → V} {S : ℂ} (h : Tendsto (fun p : ℕ × ℕ => ⟪E p.1, E p.2⟫_ℂ) atTop (𝓝 S)) :
    CauchySeq E := by
  have hf : Tendsto (fun p : ℕ × ℕ => p.1) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have hs : Tendsto (fun p : ℕ × ℕ => p.2) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have hpr : ∀ {u v : ℕ × ℕ → ℕ}, Tendsto u atTop atTop → Tendsto v atTop atTop →
      Tendsto (fun p => ⟪E (u p), E (v p)⟫_ℂ) atTop (𝓝 S) := fun {u v} hu hv => by
    have hj : Tendsto (fun p => (u p, v p)) atTop (atTop : Filter (ℕ × ℕ)) := by
      have := hu.prodMk hv; rwa [prod_atTop_atTop_eq] at this
    exact h.comp hj
  rw [cauchySeq_iff_tendsto, tendsto_uniformity_iff_dist_tendsto_zero]
  have h2 : Tendsto (fun p : ℕ × ℕ => ‖E p.1 - E p.2‖ ^ 2) atTop (𝓝 0) := by
    have h3 := (((hpr hf hf).sub (hpr hf hs)).sub (hpr hs hf)).add (hpr hs hs)
    have h4 := (continuous_re.tendsto _).comp h3
    rw [show (S - S - S + S).re = 0 by simp] at h4
    refine h4.congr fun p => ?_
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (E p.1 - E p.2)
    rw [inner_sub_sub_self] at this
    simp only [Function.comp_apply]
    rw [this]; norm_cast
  have := h2.sqrt
  simpa [Real.sqrt_sq, dist_eq_norm, Prod.map] using this

/-- The defining limit of `euclideanVector` exists. -/
theorem tendsto_euclideanVector (R : T.Reconstructed) (hP : T.PolynomialTube)
    (hL : T.theory.TranslationTrivial) {n : ℕ} (a : Fin n → T.Tag) (G : Fin n → TestFunction)
    {η : Fin n → ℝ} (hη : PosTimes η) :
    Tendsto (fun k => T.theory.euclidWord (T.lab ∘ a) (sharpTests k G) η) atTop
      (𝓝 (T.euclideanVector a G η)) := by
  obtain ⟨a', ha⟩ := exists_adjointTags R a
  have h := inner_sharp_tendsto R hP hL ha G hη a G hη le_rfl
  simp only [euclid_zero, ContinuousLinearMap.id_apply] at h
  exact (cauchySeq_of_inner h).tendsto_limUnder

/-- **Euclidean correlations are matrix elements of `e^{-tH}`** (one direction of
Osterwalder-Schrader reconstruction, for words of any length). -/
theorem inner_euclideanVector (R : T.Reconstructed) (hP : T.PolynomialTube)
    (hL : T.theory.TranslationTrivial) {k m : ℕ} {a a' : Fin k → T.Tag}
    (ha : T.AdjointTags a a') (F : Fin k → TestFunction) {η : Fin k → ℝ} (hη : PosTimes η)
    (b : Fin m → T.Tag) (G : Fin m → TestFunction) {η' : Fin m → ℝ} (hη' : PosTimes η')
    {t : ℝ} (ht : 0 ≤ t) :
    ⟪T.euclideanVector a F η, T.theory.euclid t (T.euclideanVector b G η')⟫_ℂ =
      ∫ σ : SpacePoints (k + m), T.correlation (some T.selected) (joinTags a' b)
        (pointsAt (joinTimes η t η') σ) * ∏ j, joinTests F G j (eventAt 0 (σ j)) := by
  refine tendsto_nhds_unique ?_ (inner_sharp_tendsto R hP hL ha F hη b G hη' ht)
  rw [← prod_atTop_atTop_eq]
  exact ((tendsto_euclideanVector R hP hL a F hη).comp tendsto_fst).inner
    (((T.theory.euclid t).continuous.tendsto _).comp
      ((tendsto_euclideanVector R hP hL b G hη').comp tendsto_snd))

/-- **Laplace transform of the energy distribution as a Euclidean correlation.** -/
theorem laplace_euclideanVector (R : T.Reconstructed) (hP : T.PolynomialTube)
    (hL : T.theory.TranslationTrivial) {k : ℕ} {a a' : Fin k → T.Tag}
    (ha : T.AdjointTags a a') (F : Fin k → TestFunction) {η : Fin k → ℝ} (hη : PosTimes η)
    {t : ℝ} (ht : 0 ≤ t) :
    ((∫ p, Real.exp (-t * time p) ∂T.theory.energyMomentum.diagonal (T.euclideanVector a F η) : ℝ)
        : ℂ) =
      ∫ σ : SpacePoints (k + k), T.correlation (some T.selected) (joinTags a' a)
        (pointsAt (joinTimes η t η) σ) * ∏ j, joinTests F F j (eventAt 0 (σ j)) := by
  rw [← inner_euclid R.axioms.w0 ht, inner_euclideanVector R hP hL ha F hη a F hη ht]

/-- The two-point case, written out: one field at Euclidean time `s > 0`. -/
theorem laplace_twoPoint (R : T.Reconstructed) (hP : T.PolynomialTube)
    (hL : T.theory.TranslationTrivial) {a a' : T.Tag}
    (ha : T.lab a' = T.theory.adjointLabel (T.lab a)) (F : TestFunction) {s t : ℝ} (hs : 0 < s)
    (ht : 0 ≤ t) :
    ((∫ p, Real.exp (-t * time p) ∂T.theory.energyMomentum.diagonal
        (T.euclideanVector ![a] ![F] ![s]) : ℝ) : ℂ) =
      ∫ σ : SpacePoints 2, T.correlation (some T.selected) ![a', a]
        (pointsAt ![-s, t + s] σ) *
          ((starRingEnd ℂ) (F (eventAt 0 (σ 0))) * F (eventAt 0 (σ 1))) := by
  have hη : PosTimes ![s] := ⟨Subsingleton.strictMono _, fun i => by fin_cases i; exact hs⟩
  have ha' : T.AdjointTags ![a] ![a'] := fun i => by fin_cases i; exact ha
  rw [laplace_euclideanVector R hP hL ha' ![F] hη ht]
  have e1 : joinTags ![a'] ![a] = ![a', a] := by ext1 i; fin_cases i <;> rfl
  have e2 : joinTimes ![s] t ![s] = ![-s, t + s] := by ext1 i; fin_cases i <;> rfl
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only
  rw [e1, e2]
  congr 1
  exact Fin.prod_univ_two _

/-- The same for two different one-field vectors. -/
theorem inner_twoPoint (R : T.Reconstructed) (hP : T.PolynomialTube)
    (hL : T.theory.TranslationTrivial) {a a' : T.Tag}
    (ha : T.lab a' = T.theory.adjointLabel (T.lab a)) (F : TestFunction) (b : T.Tag)
    (G : TestFunction) {s s' t : ℝ} (hs : 0 < s) (hs' : 0 < s') (ht : 0 ≤ t) :
    ⟪T.euclideanVector ![a] ![F] ![s], T.theory.euclid t (T.euclideanVector ![b] ![G] ![s'])⟫_ℂ =
      ∫ σ : SpacePoints 2, T.correlation (some T.selected) ![a', b]
        (pointsAt ![-s, t + s'] σ) *
          ((starRingEnd ℂ) (F (eventAt 0 (σ 0))) * G (eventAt 0 (σ 1))) := by
  have hη : PosTimes ![s] := ⟨Subsingleton.strictMono _, fun i => by fin_cases i; exact hs⟩
  have hη' : PosTimes ![s'] := ⟨Subsingleton.strictMono _, fun i => by fin_cases i; exact hs'⟩
  have ha' : T.AdjointTags ![a] ![a'] := fun i => by fin_cases i; exact ha
  rw [inner_euclideanVector R hP hL ha' ![F] hη ![b] ![G] hη' ht]
  have e1 : joinTags ![a'] ![b] = ![a', b] := by ext1 i; fin_cases i <;> rfl
  have e2 : joinTimes ![s] t ![s'] = ![-s, t + s'] := by ext1 i; fin_cases i <;> rfl
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only
  rw [e1, e2]
  congr 1
  exact Fin.prod_univ_two _

end Hierarchy
end YangMills
end

/-! ### Axiom audit -/
#print axioms YangMills.Euclid.tendsto_of_boundary
#print axioms YangMills.Euclid.translate_growth
#print axioms YangMills.WightmanTheory.inner_euclid
#print axioms YangMills.WightmanTheory.euclid_add
#print axioms YangMills.Hierarchy.measurable_continuation
#print axioms YangMills.Hierarchy.word_euclid_tendsto
#print axioms YangMills.Hierarchy.inner_euclidWord
#print axioms YangMills.Hierarchy.tendsto_euclideanVector
#print axioms YangMills.Hierarchy.inner_euclideanVector
#print axioms YangMills.Hierarchy.laplace_euclideanVector
#print axioms YangMills.Hierarchy.laplace_twoPoint
#print axioms YangMills.Hierarchy.inner_twoPoint
