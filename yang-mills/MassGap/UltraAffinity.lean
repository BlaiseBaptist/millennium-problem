import Mathlib

/-! # Closeness to a product bounds the trace

`K` is a symmetric kernel with values in `[0, 1]`, `Z = ∫∫ K²`, and `k x = ∫ K(x, y)² dy`. If the law `K² / Z` is close in total
variation to the product of its marginals `k / Z`, then `Z` is at most `(M / (1 - η))²`, with `M` a bound for the quadratic form of
`K`. For `K` a kernel of the power `T ^ h` this says `Tr T ^ (2 h) ≤ ‖T‖ ^ (2 h) / (1 - η)²`. The proof is one line: the affinity of the
two laws is `⟨√k, K √k⟩ / Z ^ (3/2)`. No spectrum is used. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Ultra
open MeasureTheory

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]

/-- **Total variation bounds the trace.** -/
theorem trace_le_of_near_product {K : Y × Y → ℝ} (mK : Measurable K) (K0 : ∀ q, 0 ≤ K q) (K1 : ∀ q, K q ≤ 1)
    {k : Y → ℝ} (hk : ∀ x, k x = ∫ y, K (x, y) ^ 2 ∂ν) {Z : ℝ} (hZ : Z = ∫ x, k x ∂ν) (Z0 : 0 < Z) {M η : ℝ}
    (form : ∀ u : Y → ℝ, Measurable u → (∀ x, 0 ≤ u x) → (∀ x, u x ≤ 1) →
      ∫ q, u q.1 * K q * u q.2 ∂(ν.prod ν) ≤ M * ∫ x, u x ^ 2 ∂ν) (hη : η ≤ 1)
    (tv : ∀ F : Y × Y → ℝ, Measurable F → (∀ q, |F q| ≤ 1) →
      |(∫ q, F q * K q ^ 2 ∂(ν.prod ν)) / Z - (∫ q, F q * (k q.1 * k q.2) ∂(ν.prod ν)) / Z ^ 2| ≤ η) :
    (1 - η) ^ 2 * Z ≤ M ^ 2 := by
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
  have iB : ∀ {F : Y × Y → ℝ}, Measurable F → (∃ C, ∀ q, |F q| ≤ C) → Integrable F (ν.prod ν) := fun mF ⟨C, hC⟩ =>
    Integrable.of_bound mF.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  let r := Real.sqrt Z
  have r0 : 0 < r := Real.sqrt_pos.2 Z0
  have rr : r ^ 2 = Z := Real.sq_sqrt Z0.le
  let P : Y × Y → ℝ := fun q => K q ^ 2 / Z
  let Q : Y × Y → ℝ := fun q => k q.1 * k q.2 / Z ^ 2
  have mP : Measurable P := (mK.pow_const 2).div_const _
  have mQ : Measurable Q := ((mk.comp measurable_fst).mul (mk.comp measurable_snd)).div_const _
  have P0 : ∀ q, 0 ≤ P q := fun q => by positivity
  have Q0 : ∀ q, 0 ≤ Q q := fun q => div_nonneg (mul_nonneg (k0 _) (k0 _)) (by positivity)
  have iP : Integrable P (ν.prod ν) := iB mP ⟨1 / Z, fun q => by
    rw [abs_of_nonneg (P0 q)]; exact div_le_div_of_nonneg_right (K2 q) Z0.le⟩
  have iQ : Integrable Q (ν.prod ν) := iB mQ ⟨1 / Z ^ 2, fun q => by
    rw [abs_of_nonneg (Q0 q)]
    exact div_le_div_of_nonneg_right (mul_le_one₀ (k1 _) (k0 _) (k1 _)) (by positivity)⟩
  -- masses one
  have oP : ∫ q, P q ∂(ν.prod ν) = 1 := by
    rw [integral_div, integral_prod _ (iB (mK.pow_const 2) ⟨1, fun q => by rw [abs_of_nonneg (sq_nonneg _)]; exact K2 q⟩)]
    simp_rw [← hk]
    rw [← hZ, div_self Z0.ne']
  have oQ : ∫ q, Q q ∂(ν.prod ν) = 1 := by
    rw [integral_div, integral_prod_mul k k, ← hZ, ← sq, div_self (by positivity)]
  -- the distance in total variation
  let F : Y × Y → ℝ := fun q => if Q q ≤ P q then 1 else -1
  have mF : Measurable F := Measurable.ite (measurableSet_le mQ mP) measurable_const measurable_const
  have aF : ∀ q, |F q| ≤ 1 := fun q => by dsimp only [F]; split_ifs <;> simp
  have d : ∫ q, |P q - Q q| ∂(ν.prod ν) ≤ η := by
    have h := (le_abs_self _).trans (tv F mF aF)
    have e1 : (∫ q, F q * K q ^ 2 ∂(ν.prod ν)) / Z = ∫ q, F q * P q ∂(ν.prod ν) := by
      rw [← integral_div]; congr 1; funext q; simp only [P]; ring
    have e2 : (∫ q, F q * (k q.1 * k q.2) ∂(ν.prod ν)) / Z ^ 2 = ∫ q, F q * Q q ∂(ν.prod ν) := by
      rw [← integral_div]; congr 1; funext q; simp only [Q]; ring
    have b : ∀ {G : Y × Y → ℝ}, Integrable G (ν.prod ν) → Integrable (fun q => F q * G q) (ν.prod ν) := fun hG =>
      hG.bdd_mul mF.aestronglyMeasurable (Filter.Eventually.of_forall aF)
    rw [e1, e2, ← integral_sub (b iP) (b iQ)] at h
    refine (le_of_eq ?_).trans h
    congr 1; funext q
    by_cases hq : Q q ≤ P q
    · simp only [F, if_pos hq]; rw [abs_of_nonneg (by linarith)]; ring
    · simp only [F, if_neg hq]; rw [abs_of_neg (by linarith)]; ring
  -- the affinity
  let u : Y → ℝ := fun x => Real.sqrt (k x)
  have mu : Measurable u := mk.sqrt
  have u1 : ∀ x, u x ≤ 1 := fun x => Real.sqrt_le_one.2 (k1 x)
  have u0 : ∀ x, 0 ≤ u x := fun x => Real.sqrt_nonneg _
  have uu : ∀ x, u x ^ 2 = k x := fun x => Real.sq_sqrt (k0 x)
  let A : Y × Y → ℝ := fun q => u q.1 * K q * u q.2
  have A0 : ∀ q, 0 ≤ A q := fun q => mul_nonneg (mul_nonneg (u0 _) (K0 q)) (u0 _)
  have iA : Integrable A (ν.prod ν) := iB (((mu.comp measurable_fst).mul mK).mul (mu.comp measurable_snd)) ⟨1, fun q => by
    rw [abs_of_nonneg (A0 q)]
    exact mul_le_one₀ (mul_le_one₀ (u1 _) (K0 q) (K1 q)) (u0 _) (u1 _)⟩
  have low : ∀ q, (P q + Q q - |P q - Q q|) / 2 ≤ A q / (Z * r) := fun q => by
    have hA : 0 ≤ A q / (Z * r) := div_nonneg (A0 q) (by positivity)
    have sq' : (A q / (Z * r)) ^ 2 = P q * Q q := by
      simp only [A, P, Q]
      rw [div_pow, mul_pow, mul_pow, mul_pow, uu, uu, rr]; field_simp
    have m : ∀ a b : ℝ, 0 ≤ a → a ≤ b → a ^ 2 ≤ a * b := fun a b h0 h => by nlinarith
    rcases le_total (Q q) (P q) with h | h
    · rw [abs_of_nonneg (by linarith)]
      refine le_of_sq_le_sq ?_ hA
      rw [sq', mul_comm]
      refine le_trans (le_of_eq (by ring)) (m _ _ (Q0 q) h)
    · rw [abs_of_nonpos (by linarith)]
      refine le_of_sq_le_sq ?_ hA
      rw [sq']
      refine le_trans (le_of_eq (by ring)) (m _ _ (P0 q) h)
  have iD : Integrable (fun q => |P q - Q q|) (ν.prod ν) := (iP.sub iQ).abs
  have main : 1 - η ≤ M / r := by
    have h1 := integral_mono (((iP.add iQ).sub iD).div_const 2) (iA.div_const (Z * r)) low
    have e : ∫ q, (P q + Q q - |P q - Q q|) / 2 ∂(ν.prod ν) = (1 + 1 - ∫ q, |P q - Q q| ∂(ν.prod ν)) / 2 := by
      have e1 := integral_sub (iP.add iQ) iD
      have e2 := integral_add iP iQ
      simp only [Pi.add_apply] at e1 e2
      rw [integral_div, e1, e2, oP, oQ]
    have h2 : ∫ q, A q / (Z * r) ∂(ν.prod ν) ≤ M / r := by
      rw [integral_div, div_le_div_iff₀ (by positivity) r0]
      have := form u mu u0 u1
      simp_rw [uu] at this
      rw [← hZ] at this
      calc _ ≤ M * Z * r := mul_le_mul_of_nonneg_right this r0.le
        _ = _ := by ring
    have h3 : (1 + 1 - ∫ q, |P q - Q q| ∂(ν.prod ν)) / 2 ≤ M / r := by rw [← e]; exact h1.trans h2
    have η0 : 0 ≤ η := (integral_nonneg fun q => abs_nonneg _).trans d
    linarith
  have h1 : (1 - η) * r ≤ M := (le_div_iff₀ r0).1 main
  calc (1 - η) ^ 2 * Z = ((1 - η) * r) ^ 2 := by rw [mul_pow, rr]
    _ ≤ M ^ 2 := pow_le_pow_left₀ (mul_nonneg (by linarith) r0.le) h1 2

end YangMills.Ultra

#print axioms YangMills.Ultra.trace_le_of_near_product
