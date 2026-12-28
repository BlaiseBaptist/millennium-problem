import Mathlib

/-! # A small trace excess makes the pair law close to a product

Converse of `trace_le_of_near_product` (`UltraAffinity.lean`). `K ≥ 0` is a kernel, `Z = ∫∫ K²`, `k` its marginal, and `φ ≥ 0` a unit
vector with `M ≤ ⟨φ, K φ⟩`. If `Z ≤ (1 + δ²) M²` then the law `K² / Z` is within `11 δ` of the product of its marginals, tested on
functions of absolute value at most `1`. The proof compares `K / M` with `φ ⊗ φ` in `L²`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.UltraSlab
open MeasureTheory

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]

set_option maxHeartbeats 1600000 in
theorem near_product_of_trace {K : Y × Y → ℝ} (mK : Measurable K) (K0 : ∀ q, 0 ≤ K q) (K1 : ∀ q, K q ≤ 1)
    {k : Y → ℝ} (hk : ∀ x, k x = ∫ y, K (x, y) ^ 2 ∂ν) {Z M δ : ℝ} (hZ : Z = ∫ x, k x ∂ν) (M0 : 0 < M)
    {φ : Y → ℝ} (mφ : Measurable φ) (φ0 : ∀ x, 0 ≤ φ x) (iφ : Integrable (fun x => φ x ^ 2) ν) (nφ : ∫ x, φ x ^ 2 ∂ν = 1)
    (form : M ≤ ∫ q, φ q.1 * K q * φ q.2 ∂(ν.prod ν)) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (tr : Z ≤ (1 + δ ^ 2) * M ^ 2)
    {F : Y × Y → ℝ} (mF : Measurable F) (hF : ∀ q, |F q| ≤ 1) :
    |(∫ q, F q * K q ^ 2 ∂(ν.prod ν)) / Z - (∫ q, F q * (k q.1 * k q.2) ∂(ν.prod ν)) / Z ^ 2| ≤ 11 * δ := by
  have mk : Measurable k := by
    have : k = fun x => ∫ y, K (x, y) ^ 2 ∂ν := funext hk
    rw [this]
    exact ((mK.pow_const 2).stronglyMeasurable.integral_prod_right').measurable
  have K2 : ∀ q, K q ^ 2 ≤ 1 := fun q => pow_le_one₀ (K0 q) (K1 q)
  have k0 : ∀ x, 0 ≤ k x := fun x => by rw [hk]; exact integral_nonneg fun y => sq_nonneg _
  have k1 : ∀ x, k x ≤ 1 := fun x => by
    rw [hk]
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => sq_nonneg _) (integrable_const 1)
      (Filter.Eventually.of_forall fun y => K2 (x, y))).trans (by simp)
  have iK : Integrable (fun q => K q ^ 2) (ν.prod ν) := Integrable.of_bound (mK.pow_const 2).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun q => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact K2 q)
  have ik : Integrable k ν := Integrable.of_bound mk.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (k0 x)]; exact k1 x)
  have eK : ∫ q, K q ^ 2 ∂(ν.prod ν) = Z := by rw [integral_prod _ iK, hZ]; simp_rw [← hk]
  have iφ1 : Integrable φ ν := (memLp_two_iff_integrable_sq mφ.aestronglyMeasurable).2 iφ |>.integrable (by norm_num)
  -- the comparison function `φ ⊗ φ`
  let b : Y × Y → ℝ := fun q => φ q.1 * φ q.2
  have b0 : ∀ q, 0 ≤ b q := fun q => mul_nonneg (φ0 _) (φ0 _)
  have eb : ∀ q, b q ^ 2 = φ q.1 ^ 2 * φ q.2 ^ 2 := fun q => mul_pow _ _ _
  have ib : Integrable (fun q => b q ^ 2) (ν.prod ν) := by simp_rw [eb]; exact iφ.mul_prod iφ
  have ob : ∫ q, b q ^ 2 ∂(ν.prod ν) = 1 := by
    simp_rw [eb]
    rw [integral_prod_mul (fun x => φ x ^ 2) fun x => φ x ^ 2, nφ, one_mul]
  have iKb : Integrable (fun q => K q * b q) (ν.prod ν) :=
    (iφ1.mul_prod iφ1).bdd_mul mK.aestronglyMeasurable (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_of_nonneg (K0 q)]; exact K1 q)
  have form' : M ≤ ∫ q, K q * b q ∂(ν.prod ν) := form.trans (le_of_eq (by congr 1; funext q; simp only [b]; ring))
  let a : Y × Y → ℝ := fun q => K q / M
  have a0 : ∀ q, 0 ≤ a q := fun q => div_nonneg (K0 q) M0.le
  have ia : Integrable (fun q => a q ^ 2) (ν.prod ν) := by simp_rw [a, div_pow]; exact iK.div_const _
  set T := Z / M ^ 2 with hT
  have ea : ∫ q, a q ^ 2 ∂(ν.prod ν) = T := by simp_rw [a, div_pow]; rw [integral_div, eK]
  have iab : Integrable (fun q => a q * b q) (ν.prod ν) := (iKb.div_const M).congr (Filter.Eventually.of_forall fun q => by
    simp only [a]; ring)
  have eab : 1 ≤ ∫ q, a q * b q ∂(ν.prod ν) := by
    have : ∫ q, a q * b q ∂(ν.prod ν) = (∫ q, K q * b q ∂(ν.prod ν)) / M := by
      rw [← integral_div]; congr 1; funext q; simp only [a]; ring
    rw [this, le_div_iff₀ M0, one_mul]; exact form'
  have T1 : T ≤ 1 + δ ^ 2 := by rw [hT, div_le_iff₀ (by positivity)]; exact tr
  have idiff : Integrable (fun q => (a q - b q) ^ 2) (ν.prod ν) :=
    ((ia.add ib).sub (iab.const_mul 2)).congr (Filter.Eventually.of_forall fun q => by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have ediff : ∫ q, (a q - b q) ^ 2 ∂(ν.prod ν) = T + 1 - 2 * ∫ q, a q * b q ∂(ν.prod ν) := by
    have h1 := integral_sub (ia.add ib) (iab.const_mul 2)
    have h2 := integral_add ia ib
    simp only [Pi.add_apply] at h1 h2
    rw [h2, ea, ob, integral_const_mul] at h1
    rw [← h1]; congr 1; funext q; ring
  have Tone : 1 ≤ T := by
    have : 0 ≤ ∫ q, (a q - b q) ^ 2 ∂(ν.prod ν) := integral_nonneg fun q => sq_nonneg _
    rw [ediff] at this; linarith
  have T0 : 0 < T := by linarith
  have Z0 : 0 < Z := by
    have : Z = T * M ^ 2 := by rw [hT]; field_simp
    rw [this]; positivity
  let P : Y × Y → ℝ := fun q => K q ^ 2 / Z
  have P0 : ∀ q, 0 ≤ P q := fun q => by positivity
  have iP : Integrable P (ν.prod ν) := iK.div_const _
  have Pa : ∀ q, a q ^ 2 - P q = (T - 1) * P q := fun q => by
    simp only [a, P]; rw [hT]; field_simp
  have oP : ∫ q, P q ∂(ν.prod ν) = 1 := by rw [integral_div, eK, div_self Z0.ne']
  -- distance of the pair law from `φ² ⊗ φ²`
  set κ := ∫ q, |P q - b q ^ 2| ∂(ν.prod ν) with hκ
  have iPb : Integrable (fun q => |P q - b q ^ 2|) (ν.prod ν) := (iP.sub ib).abs
  have κle : κ ≤ 7 / 2 * δ := by
    have ptw : ∀ q, |P q - b q ^ 2| ≤ (T - 1) * P q + (δ⁻¹ * (a q - b q) ^ 2 + δ / 2 * (a q ^ 2 + b q ^ 2)) := fun q => by
      have h1 : |P q - b q ^ 2| ≤ (T - 1) * P q + |a q ^ 2 - b q ^ 2| := by
        have e : P q - b q ^ 2 = -((T - 1) * P q) + (a q ^ 2 - b q ^ 2) := by rw [← Pa]; ring
        rw [e]
        refine (abs_add_le _ _).trans (add_le_add_left (le_of_eq ?_) _)
        rw [abs_neg, abs_of_nonneg (mul_nonneg (by linarith) (P0 q))]
      have h2 : |a q ^ 2 - b q ^ 2| ≤ δ⁻¹ * (a q - b q) ^ 2 + δ / 2 * (a q ^ 2 + b q ^ 2) := by
        have s0 : 0 ≤ a q + b q := add_nonneg (a0 q) (b0 q)
        have e : |a q ^ 2 - b q ^ 2| = |a q - b q| * (a q + b q) := by
          rw [show a q ^ 2 - b q ^ 2 = (a q - b q) * (a q + b q) by ring, abs_mul, abs_of_nonneg s0]
        set u := |a q - b q|
        have eu : (a q - b q) ^ 2 = u ^ 2 := (sq_abs _).symm
        have y := sq_nonneg (2 * u - δ * (a q + b q))
        have y2 : (a q + b q) ^ 2 ≤ 2 * (a q ^ 2 + b q ^ 2) := by nlinarith [sq_nonneg (a q - b q)]
        have y3 : u * (a q + b q) * δ ≤ u ^ 2 + δ ^ 2 / 4 * (a q + b q) ^ 2 := by nlinarith
        have y4 : u * (a q + b q) * δ ≤ u ^ 2 + δ ^ 2 / 2 * (a q ^ 2 + b q ^ 2) := by nlinarith [sq_nonneg δ]
        rw [e, eu, ← mul_le_mul_iff_left₀ δ0]
        refine y4.trans (le_of_eq ?_)
        field_simp
      linarith
    have i1 := iP.const_mul (T - 1)
    have i2 := idiff.const_mul δ⁻¹
    have i3 := (ia.add ib).const_mul (δ / 2)
    have h := integral_mono iPb (i1.add (i2.add i3)) ptw
    have e1 := integral_add i1 (i2.add i3)
    have e2 := integral_add i2 i3
    have e3 := integral_add ia ib
    simp only [Pi.add_apply] at e1 e2 e3 h
    rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul, e3, oP, ea, ob, ediff] at h
    have h4 : δ⁻¹ * (T + 1 - 2 * ∫ q, a q * b q ∂(ν.prod ν)) ≤ δ := by
      rw [inv_mul_le_iff₀ δ0]; nlinarith
    have h5 : δ / 2 * (T + 1) ≤ δ / 2 * (1 + δ ^ 2 + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h6 : δ ^ 2 ≤ δ := by rw [sq]; exact mul_le_of_le_one_left δ0.le δ1
    have h7 : δ * δ ^ 2 ≤ δ * 1 := mul_le_mul_of_nonneg_left (h6.trans δ1) δ0.le
    linarith
  -- the marginals
  let n : Y → ℝ := fun x => k x / Z
  have n0 : ∀ x, 0 ≤ n x := fun x => div_nonneg (k0 x) Z0.le
  have inn : Integrable n ν := ik.div_const _
  have on : ∫ x, n x ∂ν = 1 := by rw [integral_div, ← hZ, div_self Z0.ne']
  have marg : ∫ x, |φ x ^ 2 - n x| ∂ν ≤ κ := by
    rw [hκ, integral_prod _ iPb]
    refine integral_mono_ae (iφ.sub inn).abs iPb.integral_prod_left ?_
    filter_upwards [iP.prod_right_ae, ib.prod_right_ae] with x h1 h2
    have e : φ x ^ 2 - n x = -∫ y, (P (x, y) - b (x, y) ^ 2) ∂ν := by
      rw [integral_sub h1 h2]
      have e1 : ∫ y, P (x, y) ∂ν = n x := by simp only [P, n]; rw [integral_div, hk]
      have e2 : ∫ y, b (x, y) ^ 2 ∂ν = φ x ^ 2 := by simp_rw [eb]; rw [integral_const_mul, nφ, mul_one]
      rw [e1, e2]; ring
    show |φ x ^ 2 - n x| ≤ _
    rw [e, abs_neg]
    exact abs_integral_le_integral_abs
  -- the product of the marginals
  let Q : Y × Y → ℝ := fun q => n q.1 * n q.2
  have iQ : Integrable Q (ν.prod ν) := inn.mul_prod inn
  have id0 : Integrable (fun x => |φ x ^ 2 - n x|) ν := (iφ.sub inn).abs
  have j1 : Integrable (fun q : Y × Y => |φ q.1 ^ 2 - n q.1| * φ q.2 ^ 2) (ν.prod ν) := id0.mul_prod iφ
  have j2 : Integrable (fun q : Y × Y => n q.1 * |φ q.2 ^ 2 - n q.2|) (ν.prod ν) := inn.mul_prod id0
  have prodle : ∫ q, |b q ^ 2 - Q q| ∂(ν.prod ν) ≤ 2 * κ := by
    have h := integral_mono (ib.sub iQ).abs (j1.add j2) fun q => by
      show |b q ^ 2 - Q q| ≤ |φ q.1 ^ 2 - n q.1| * φ q.2 ^ 2 + n q.1 * |φ q.2 ^ 2 - n q.2|
      have e : b q ^ 2 - Q q = (φ q.1 ^ 2 - n q.1) * φ q.2 ^ 2 + n q.1 * (φ q.2 ^ 2 - n q.2) := by rw [eb]; simp only [Q]; ring
      rw [e]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (φ q.2)), abs_of_nonneg (n0 q.1)]
    have e1 := integral_add j1 j2
    simp only [Pi.add_apply, Pi.sub_apply] at e1 h
    rw [e1, integral_prod_mul (fun x => |φ x ^ 2 - n x|) fun x => φ x ^ 2, integral_prod_mul n fun x => |φ x ^ 2 - n x|, nφ, on] at h
    linarith
  -- the test function
  have bF : ∀ {G : Y × Y → ℝ}, Integrable G (ν.prod ν) → Integrable (fun q => F q * G q) (ν.prod ν) := fun hG =>
    hG.bdd_mul mF.aestronglyMeasurable (Filter.Eventually.of_forall hF)
  have e1 : (∫ q, F q * K q ^ 2 ∂(ν.prod ν)) / Z = ∫ q, F q * P q ∂(ν.prod ν) := by
    rw [← integral_div]; congr 1; funext q; simp only [P]; ring
  have e2 : (∫ q, F q * (k q.1 * k q.2) ∂(ν.prod ν)) / Z ^ 2 = ∫ q, F q * Q q ∂(ν.prod ν) := by
    rw [← integral_div]; congr 1; funext q; simp only [Q, n]; field_simp
  rw [e1, e2, ← integral_sub (bF iP) (bF iQ)]
  refine abs_integral_le_integral_abs.trans ?_
  have h := integral_mono ((bF iP).sub (bF iQ)).abs (iPb.add (ib.sub iQ).abs) fun q => by
    show |F q * P q - F q * Q q| ≤ |P q - b q ^ 2| + |b q ^ 2 - Q q|
    rw [← mul_sub, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hF q)).trans ?_
    exact abs_sub_le _ _ _
  have e3 := integral_add iPb (ib.sub iQ).abs
  simp only [Pi.add_apply, Pi.sub_apply] at e3 h
  rw [e3] at h
  linarith

end YangMills.UltraSlab

#print axioms YangMills.UltraSlab.near_product_of_trace
