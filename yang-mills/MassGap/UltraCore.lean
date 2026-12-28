import Mathlib

/-! # A mixing bound for functions of one time slice bounds the second eigenvalue

**The mass gap is not proved.** `ψ i` is an orthonormal family in `L²`, `w i ≥ 0` are weights with finite sums (later the
eigenfunctions of the transfer operator and its eigenvalues to the power of half the period). The joint law of two slices at
half a period has density `|∑ w i ψ i(x) ψ i(y)*|²`, so its marginal is `k = ∑ w i ^ 2 * |ψ i| ^ 2`.

`weight_le_of_mixing`: if functions of one slice decorrelate with factor `η` in mean square, every weight but the top one is at
most `4 η ∑ w`. The test functions are `ψ p * ψ q / k`. No positivity of eigenfunctions and no sup norm is used. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Ultra
open MeasureTheory Filter Finset
open scoped ComplexConjugate Topology

variable {X ι : Type*} [MeasurableSpace X] {ν : Measure X}

/-- The density of one slice. -/
def dens (w : ι → ℝ) (ψ : ι → X → ℂ) (x : X) : ℝ := ∑' i, w i ^ 2 * ‖ψ i x‖ ^ 2

/-- The test function `conj (ψ p) * ψ q / k`, cut off where it exceeds `c`. -/
def test (w : ι → ℝ) (ψ : ι → X → ℂ) (p q : ι) (c : ℝ) (x : X) : ℂ :=
  open Classical in
  if ‖conj (ψ p x) * ψ q x / (dens w ψ x : ℂ)‖ ≤ c then conj (ψ p x) * ψ q x / (dens w ψ x : ℂ) else 0

omit [MeasurableSpace X] in
theorem norm_test_le {w : ι → ℝ} {ψ : ι → X → ℂ} {p q : ι} {c : ℝ} (hc : 0 ≤ c) (x : X) : ‖test w ψ p q c x‖ ≤ c := by
  unfold test; split_ifs with h
  · exact h
  · simpa using hc

section
variable [Countable ι] {w : ι → ℝ} {ψ : ι → X → ℂ} (hψ : ∀ i, Measurable (ψ i))
include hψ

theorem measurable_dens : Measurable (dens w ψ) := by
  have h : dens w ψ = fun x => (∑' i, ENNReal.ofReal (w i ^ 2 * ‖ψ i x‖ ^ 2)).toReal := by
    funext x
    rw [ENNReal.tsum_toReal_eq fun i => ENNReal.ofReal_ne_top]
    exact tsum_congr fun i => (ENNReal.toReal_ofReal (by positivity)).symm
  rw [h]
  exact (Measurable.tsum fun i => (((hψ i).norm.pow_const 2).const_mul _).ennreal_ofReal).ennreal_toReal

theorem measurable_test (p q : ι) (c : ℝ) : Measurable (test w ψ p q c) := by
  have h : Measurable fun x => conj (ψ p x) * ψ q x / (dens w ψ x : ℂ) :=
    ((Complex.continuous_conj.measurable.comp (hψ p)).mul (hψ q)).div (Complex.measurable_ofReal.comp (measurable_dens hψ))
  exact Measurable.ite (measurableSet_le h.norm measurable_const) h measurable_const

variable (orth : ∀ i, Integrable (fun x => ‖ψ i x‖ ^ 2) ν ∧ ∫ x, ‖ψ i x‖ ^ 2 ∂ν = 1) (sq : Summable fun i => w i ^ 2)
include orth sq

/-- The series of the density converges almost everywhere, and integrates term by term against a bounded function. -/
theorem dens_facts : (∀ᵐ x ∂ν, HasSum (fun i => w i ^ 2 * ‖ψ i x‖ ^ 2) (dens w ψ x)) ∧ Integrable (dens w ψ) ν ∧
    ∫ x, dens w ψ x ∂ν = ∑' i, w i ^ 2 := by
  have i1 : ∀ i, Integrable (fun x => w i ^ 2 * ‖ψ i x‖ ^ 2) ν := fun i => (orth i).1.const_mul _
  have n1 : ∀ i, ∫ x, ‖w i ^ 2 * ‖ψ i x‖ ^ 2‖ ∂ν = w i ^ 2 := fun i => by
    rw [integral_congr_ae (Eventually.of_forall fun x => Real.norm_of_nonneg (by positivity)), integral_const_mul, (orth i).2,
      mul_one]
  have s1 : Summable fun i => ∫ x, ‖w i ^ 2 * ‖ψ i x‖ ^ 2‖ ∂ν := by simpa only [n1] using sq
  have fin : ∫⁻ x, ∑' i, ENNReal.ofReal (w i ^ 2 * ‖ψ i x‖ ^ 2) ∂ν ≠ ⊤ := by
    rw [lintegral_tsum fun i => (((hψ i).norm.pow_const 2).const_mul _).ennreal_ofReal.aemeasurable]
    have : ∀ i, ∫⁻ x, ENNReal.ofReal (w i ^ 2 * ‖ψ i x‖ ^ 2) ∂ν = ENNReal.ofReal (w i ^ 2) := fun i => by
      rw [← ofReal_integral_eq_lintegral_ofReal (i1 i) (Eventually.of_forall fun x => by positivity), integral_const_mul,
        (orth i).2, mul_one]
    simp_rw [this]
    exact sq.tsum_ofReal_ne_top
  have m1 : Measurable fun x => ∑' i, ENNReal.ofReal (w i ^ 2 * ‖ψ i x‖ ^ 2) :=
    Measurable.tsum fun i => (((hψ i).norm.pow_const 2).const_mul _).ennreal_ofReal
  have ae : ∀ᵐ x ∂ν, Summable fun i => w i ^ 2 * ‖ψ i x‖ ^ 2 := by
    filter_upwards [ae_lt_top m1 fin] with x hx
    have := ENNReal.summable_toReal hx.ne
    refine this.congr fun i => ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
  refine ⟨ae.mono fun x hx => hx.hasSum, ?_, ?_⟩
  · refine ⟨(measurable_dens hψ).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_le_of_lt (lintegral_mono_ae (ae.mono fun x hx => ?_)) (lt_top_iff_ne_top.2 fin)
    have h0 : 0 ≤ dens w ψ x := tsum_nonneg fun i => by positivity
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hx, Real.enorm_of_nonneg h0]
    exact le_rfl
  · have := integral_tsum_of_summable_integral_norm i1 s1
    unfold dens
    rw [← this]
    refine tsum_congr fun i => ?_
    rw [integral_const_mul, (orth i).2, mul_one]

/-- Integrals against the density, term by term. -/
theorem hasSum_integral_dens {f : X → ℂ} (hf : Measurable f) {c : ℝ} (hc : ∀ x, ‖f x‖ ≤ c) :
    HasSum (fun i => ((w i ^ 2 : ℝ) : ℂ) * ∫ x, f x * ((‖ψ i x‖ ^ 2 : ℝ) : ℂ) ∂ν) (∫ x, f x * (dens w ψ x : ℂ) ∂ν) := by
  let H : ι → X → ℂ := fun i x => f x * ((w i ^ 2 * ‖ψ i x‖ ^ 2 : ℝ) : ℂ)
  have i1 : ∀ i, Integrable (H i) ν := fun i =>
    ((orth i).1.const_mul (w i ^ 2)).ofReal.bdd_mul hf.aestronglyMeasurable (Eventually.of_forall hc)
  have b1 : ∀ i, ∫ x, ‖H i x‖ ∂ν ≤ c * w i ^ 2 := fun i => by
    have : ∫ x, c * (w i ^ 2 * ‖ψ i x‖ ^ 2) ∂ν = c * w i ^ 2 := by
      rw [integral_const_mul, integral_const_mul, (orth i).2, mul_one]
    rw [← this]
    refine integral_mono (i1 i).norm (((orth i).1.const_mul _).const_mul _) fun x => ?_
    show ‖f x * _‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hc x) (by positivity)
  have h := hasSum_integral_of_summable_integral_norm i1
    ((sq.mul_left c).of_nonneg_of_le (fun i => integral_nonneg fun x => norm_nonneg _) b1)
  have e : ∫ x, ∑' i, H i x ∂ν = ∫ x, f x * (dens w ψ x : ℂ) ∂ν :=
    integral_congr_ae ((dens_facts hψ orth sq).1.mono fun x hx => ((Complex.hasSum_ofReal.2 hx).mul_left (f x)).tsum_eq)
  rw [e] at h
  refine h.congr_fun fun i => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [H]; push_cast; ring

/-- **The bound.** -/
theorem weight_le_of_mixing (hw : ∀ i, 0 ≤ w i) (sw : Summable w)
    (cross : ∀ p q, p ≠ q → ∫ x, conj (ψ p x) * ψ q x ∂ν = 0) {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1 / 16)
    (mix : ∀ f : X → ℂ, Measurable f → (∃ c : ℝ, ∀ x, ‖f x‖ ≤ c) → ∀ p q,
      w p * w q * ‖∫ x, conj (ψ q x) * f x * ψ p x ∂ν‖ ^ 2 ≤
        ‖∫ x, f x * (dens w ψ x : ℂ) ∂ν‖ ^ 2 / (∑' i, w i ^ 2) + η * ∫ x, ‖f x‖ ^ 2 * dens w ψ x ∂ν)
    {p t : ι} (hpt : p ≠ t) (top : w p ≤ w t) : w p ≤ 4 * η * ∑' i, w i := by
  classical
  obtain ⟨d1, d2, d3⟩ := dens_facts hψ orth sq
  set k := dens w ψ with hk
  set S := ∑' i, w i with hS
  set Z := ∑' i, w i ^ 2 with hZ
  have S0 : 0 ≤ S := tsum_nonneg hw
  rcases (hw p).eq_or_lt with h0 | hp
  · rw [← h0]; positivity
  have ht : 0 < w t := hp.trans_le top
  have Z2 : 2 * w p ^ 2 ≤ Z := by
    have h1 := sq.sum_le_tsum {p, t} fun i _ => sq_nonneg (w i)
    rw [Finset.sum_pair hpt] at h1
    have := pow_le_pow_left₀ hp.le top 2
    linarith
  have Z0 : 0 < Z := by nlinarith [pow_pos hp 2]
  -- the overlaps
  let G : ι → X → ℝ := fun q x => ‖ψ p x‖ ^ 2 * ‖ψ q x‖ ^ 2 / k x
  let γ : ι → ℝ := fun q => ∫ x, G q x ∂ν
  have k0 : ∀ x, 0 ≤ k x := fun x => tsum_nonneg fun i => by positivity
  have G0 : ∀ q x, 0 ≤ G q x := fun q x => div_nonneg (by positivity) (k0 x)
  have γ0 : ∀ q, 0 ≤ γ q := fun q => integral_nonneg (G0 q)
  have term : ∀ᵐ x ∂ν, ∀ i, w i ^ 2 * ‖ψ i x‖ ^ 2 ≤ k x := d1.mono fun x hx i =>
    le_hasSum hx i fun j _ => by positivity
  have Gle : ∀ q, ∀ᵐ x ∂ν, w q ^ 2 * G q x ≤ ‖ψ p x‖ ^ 2 := fun q => term.mono fun x hx => by
    rcases (k0 x).eq_or_lt with h | h
    · simp only [G, ← h, div_zero, mul_zero]; positivity
    · have := hx q
      show w q ^ 2 * (‖ψ p x‖ ^ 2 * ‖ψ q x‖ ^ 2 / k x) ≤ _
      rw [← mul_div_assoc, div_le_iff₀ h]
      nlinarith [sq_nonneg ‖ψ p x‖]
  have mG : ∀ q, Measurable (G q) := fun q =>
    (((hψ p).norm.pow_const 2).mul ((hψ q).norm.pow_const 2)).div (measurable_dens hψ)
  have iG : ∀ q, 0 < w q → Integrable (G q) ν := fun q hq => by
    refine ((orth p).1.const_mul ((w q ^ 2)⁻¹)).mono' (mG q).aestronglyMeasurable ((Gle q).mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (G0 q x), ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
    exact hx
  have iG' : ∀ q, Integrable (fun x => w q ^ 2 * G q x) ν := fun q => by
    rcases (hw q).eq_or_lt with h | h
    · simp [← h]
    · exact (iG q h).const_mul _
  -- one test function
  have one : ∀ q, 0 < w q → w p * w q * γ q ^ 2 ≤ (if q = p then 1 / Z else 0) + η * γ q := fun q hq => by
    set c : ℝ := (w p * w q)⁻¹ with hc
    have c0 : 0 ≤ c := by positivity
    have good : ∀ᵐ x ∂ν, test w ψ p q c x = conj (ψ p x) * ψ q x / (k x : ℂ) := term.mono fun x hx => by
      unfold test
      rw [if_pos]
      rw [norm_div, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (k0 x)]
      rcases (k0 x).eq_or_lt with h | h
      · show ‖ψ p x‖ * ‖ψ q x‖ / k x ≤ c
        rw [← h, div_zero]; exact c0
      · rw [div_le_iff₀ h, hc, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        nlinarith [hx p, hx q, sq_nonneg (w p * ‖ψ p x‖ - w q * ‖ψ q x‖)]
    have zero : ∀ᵐ x ∂ν, k x = 0 → ψ p x = 0 := term.mono fun x hx h => by
      have := hx p
      rw [h] at this
      have h2 : ‖ψ p x‖ ^ 2 ≤ 0 := by
        by_contra hn; rw [not_le] at hn
        have := mul_pos (pow_pos hp 2) hn; linarith
      exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h2 (by positivity)))
    have h := mix (test w ψ p q c) (measurable_test hψ p q c) ⟨c, norm_test_le c0⟩ p q
    have e1 : ∫ x, conj (ψ q x) * test w ψ p q c x * ψ p x ∂ν = ((γ q : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (good.mono fun x hx => ?_)
      dsimp only
      rw [hx]
      have a1 : conj (ψ p x) * ψ p x = ((‖ψ p x‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have a2 : conj (ψ q x) * ψ q x = ((‖ψ q x‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc _ = (conj (ψ p x) * ψ p x) * (conj (ψ q x) * ψ q x) / (k x : ℂ) := by ring
        _ = _ := by rw [a1, a2]; simp only [G]; push_cast; ring
    have e2 : ∫ x, test w ψ p q c x * (k x : ℂ) ∂ν = if q = p then 1 else 0 := by
      have : ∫ x, test w ψ p q c x * (k x : ℂ) ∂ν = ∫ x, conj (ψ p x) * ψ q x ∂ν := by
        refine integral_congr_ae ((good.and zero).mono fun x hx => ?_)
        dsimp only
        rw [hx.1]
        by_cases h : k x = 0
        · rw [h, hx.2 h]; simp
        · exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 h)
      rw [this]
      split_ifs with hqp
      · subst hqp
        have : ∀ x, conj (ψ q x) * ψ q x = ((‖ψ q x‖ ^ 2 : ℝ) : ℂ) := fun x => by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [this]
        rw [integral_complex_ofReal, (orth q).2, Complex.ofReal_one]
      · exact cross p q (Ne.symm hqp)
    have e3 : ∫ x, ‖test w ψ p q c x‖ ^ 2 * k x ∂ν = γ q := by
      refine integral_congr_ae (good.mono fun x hx => ?_)
      dsimp only
      rw [hx, norm_div, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (k0 x)]
      show (‖ψ p x‖ * ‖ψ q x‖ / k x) ^ 2 * k x = ‖ψ p x‖ ^ 2 * ‖ψ q x‖ ^ 2 / k x
      rcases (k0 x).eq_or_lt with h | h
      · rw [← h]; simp
      · field_simp
    rw [e1, e2, e3, Complex.norm_real, Real.norm_of_nonneg (γ0 q)] at h
    refine h.trans (le_of_eq ?_)
    split_ifs <;> simp
  -- the sum of the overlaps is one
  have part : ∀ s : Finset ι, ∑ q ∈ s, w q ^ 2 * γ q ≤ 1 := fun s => by
    have e : ∑ q ∈ s, w q ^ 2 * γ q = ∫ x, ∑ q ∈ s, w q ^ 2 * G q x ∂ν := by
      rw [integral_finsetSum _ fun q _ => iG' q]
      exact sum_congr rfl fun q _ => (integral_const_mul _ _).symm
    rw [e, ← (orth p).2]
    refine integral_mono_ae (integrable_finsetSum _ fun q _ => iG' q) (orth p).1 (d1.mono fun x hx => ?_)
    dsimp only
    have h1 : ∑ q ∈ s, w q ^ 2 * G q x = ‖ψ p x‖ ^ 2 * (∑ q ∈ s, w q ^ 2 * ‖ψ q x‖ ^ 2) / k x := by
      rw [mul_sum, sum_div]; exact sum_congr rfl fun q _ => by simp only [G]; ring
    have h2 : ∑ q ∈ s, w q ^ 2 * ‖ψ q x‖ ^ 2 ≤ k x := sum_le_hasSum s (fun i _ => by positivity) hx
    rw [h1]
    rcases (k0 x).eq_or_lt with h | h
    · rw [← h, div_zero]; positivity
    · rw [div_le_iff₀ h]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have summ : Summable fun q => w q ^ 2 * γ q :=
    summable_of_sum_le (fun q => mul_nonneg (sq_nonneg _) (γ0 q)) part
  have total : HasSum (fun q => w q ^ 2 * γ q) 1 := by
    have n1 : ∀ q, ∫ x, ‖w q ^ 2 * G q x‖ ∂ν = w q ^ 2 * γ q := fun q => by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (G0 q x)))
    have h := hasSum_integral_of_summable_integral_norm iG' (by simpa only [n1] using summ)
    have e : ∫ x, ∑' q, w q ^ 2 * G q x ∂ν = 1 := by
      rw [← (orth p).2]
      refine integral_congr_ae ((d1.and term).mono fun x hx => ?_)
      have h1 : HasSum (fun q => w q ^ 2 * G q x) (‖ψ p x‖ ^ 2 / k x * k x) := by
        refine (hx.1.mul_left (‖ψ p x‖ ^ 2 / k x)).congr_fun fun q => ?_
        simp only [G]; ring
      dsimp only
      rw [h1.tsum_eq]
      by_cases h : k x = 0
      · have h2 := hx.2 p
        rw [h] at h2
        have h3 : ‖ψ p x‖ ^ 2 = 0 := by
          refine le_antisymm ?_ (by positivity)
          by_contra hn; rw [not_le] at hn
          have := mul_pos (pow_pos hp 2) hn; linarith
        rw [h3]; simp
      · exact div_mul_cancel₀ _ h
    rw [e] at h
    refine h.congr_fun fun q => ?_
    rw [integral_const_mul]
  -- the diagonal term
  set y := w p ^ 2 * γ p with hy
  have y0 : 0 ≤ y := mul_nonneg (sq_nonneg _) (γ0 p)
  have y1 : y ≤ 1 := by simpa using part {p}
  have y2 : y ≤ 3 / 4 := by
    have h := one p hp
    rw [if_pos rfl] at h
    have h1 : y ^ 2 ≤ w p ^ 2 / Z + η * y := by
      calc y ^ 2 = w p ^ 2 * (w p * w p * γ p ^ 2) := by rw [hy]; ring
        _ ≤ w p ^ 2 * (1 / Z + η * γ p) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = _ := by rw [hy]; ring
    have h2 : w p ^ 2 / Z ≤ 1 / 2 := by rw [div_le_iff₀ Z0]; linarith
    by_contra hn; rw [not_le] at hn
    nlinarith
  have bound : ∀ q, w q ^ 2 * γ q ≤ (if q = p then y else 0) + η / w p * w q := fun q => by
    split_ifs with hq
    · subst hq
      have : 0 ≤ η / w q * w q := by positivity
      linarith
    · rw [zero_add]
      rcases (hw q).eq_or_lt with h | h
      · rw [← h]; simp
      · have h1 := one q h
        rw [if_neg hq, zero_add] at h1
        rcases (γ0 q).eq_or_lt with g | g
        · rw [← g, mul_zero]; positivity
        · have h2 : w p * w q * γ q ≤ η := by
            by_contra hn; rw [not_le] at hn; nlinarith [mul_lt_mul_of_pos_right hn g]
          rw [div_mul_eq_mul_div, le_div_iff₀ hp]
          nlinarith [mul_le_mul_of_nonneg_left h2 h.le]
  have fin := hasSum_le bound total ((hasSum_ite_eq p y).add (sw.hasSum.mul_left (η / w p)))
  have : 1 / 4 ≤ η / w p * S := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hp] at this
  linarith

end
end YangMills.Ultra

#print axioms YangMills.Ultra.weight_le_of_mixing
