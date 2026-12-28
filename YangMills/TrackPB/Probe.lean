import Mathlib

/-!
# Track PB: what an external probe sees, and what a small loop term can change

* `probe_le`, `le_probe`, `probe_eq`: the response of a massive Gaussian probe to a field `n` lies between
  `|n|⁴ / (⟨n, K n⟩ + m² |n|²)` and `|n|² / m²`, and the upper end is reached when `n` is covariantly constant.
* `two_links`: two links with the transports `1` and `diag(i, -i)` couple only the third components.
* `log_partition_close`, `defect_close`: a term of size at most `c` moves `log Z` by at most `c`.
-/

open MeasureTheory

namespace YangMills.TrackPB

section probe

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Upper bound, for every nonnegative `K` (minus the covariant Laplacian of any background). -/
theorem probe_le (K : H →ₗ[ℝ] H) (hK : ∀ x, 0 ≤ inner ℝ x (K x)) {m2 : ℝ} (hm : 0 < m2) {n g : H}
    (hg : K g + m2 • g = n) : inner ℝ n g ≤ ‖n‖ ^ 2 / m2 := by
  have h1 : inner ℝ g n = inner ℝ g (K g) + m2 * ‖g‖ ^ 2 := by
    rw [← hg, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have h2 : inner ℝ g n ≤ ‖g‖ * ‖n‖ := real_inner_le_norm g n
  have h3 := hK g
  rw [real_inner_comm, le_div_iff₀ hm]
  nlinarith [sq_nonneg (m2 * ‖g‖ - ‖n‖), norm_nonneg g, norm_nonneg n]

/-- Lower bound: a field with small covariant gradient makes the probe respond almost maximally. -/
theorem le_probe (K : H →ₗ[ℝ] H) (hK : ∀ x, 0 ≤ inner ℝ x (K x))
    (hs : ∀ x y, inner ℝ (K x) y = inner ℝ x (K y)) {m2 : ℝ} (hm : 0 < m2) {n g : H}
    (hg : K g + m2 • g = n) :
    ‖n‖ ^ 4 ≤ inner ℝ n g * (inner ℝ n (K n) + m2 * ‖n‖ ^ 2) := by
  have hn : ‖n‖ ^ 2 = inner ℝ g (K n) + m2 * inner ℝ n g := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 1 [← hg]
    rw [inner_add_left, inner_smul_left, hs, real_inner_comm n g]
    simp
  have hq : ∀ t : ℝ, 0 ≤ inner ℝ n g * (t * t) + (-2 * ‖n‖ ^ 2) * t
      + (inner ℝ n (K n) + m2 * ‖n‖ ^ 2) := by
    intro t
    have h0 := hK (t • g - n)
    have h1 : 0 ≤ m2 * ‖t • g - n‖ ^ 2 := by positivity
    have hgg : inner ℝ n g = inner ℝ g (K g) + m2 * ‖g‖ ^ 2 := by
      rw [real_inner_comm]
      nth_rewrite 1 [← hg]
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have e0 : inner ℝ (t • g - n) (K (t • g - n))
        = t * t * inner ℝ g (K g) - 2 * t * inner ℝ g (K n) + inner ℝ n (K n) := by
      have : inner ℝ n (K g) = inner ℝ g (K n) := by rw [← hs, real_inner_comm]
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, this]
      simp
      ring
    have e1 : ‖t • g - n‖ ^ 2 = t * t * ‖g‖ ^ 2 - 2 * t * inner ℝ n g + ‖n‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, inner_smul_left, real_inner_comm n g, mul_pow,
        Real.norm_eq_abs, sq_abs]
      simp
      ring
    rw [e0] at h0
    rw [e1] at h1
    have e2 : t * ‖n‖ ^ 2 = t * (inner ℝ g (K n) + m2 * inner ℝ n g) := by rw [← hn]
    have e3 : t * t * inner ℝ n g = t * t * (inner ℝ g (K g) + m2 * ‖g‖ ^ 2) := by rw [← hgg]
    linarith
  have := discrim_le_zero hq
  unfold discrim at this
  nlinarith

/-- A covariantly constant composite field saturates the upper bound. -/
theorem probe_eq (K : H →ₗ[ℝ] H) (hK : ∀ x, 0 ≤ inner ℝ x (K x)) {m2 : ℝ} (hm : 0 < m2) {n g : H}
    (hn : K n = 0) (hg : K g + m2 • g = n) : inner ℝ n g = ‖n‖ ^ 2 / m2 := by
  have hz : g = m2⁻¹ • n := by
    set d := g - m2⁻¹ • n with hd
    have h : K d + m2 • d = 0 := by
      rw [hd, map_sub, map_smul, hn, smul_sub, smul_smul, mul_inv_cancel₀ hm.ne', one_smul,
        smul_zero, sub_zero, ← add_sub_assoc, hg, sub_self]
    have h2 : inner ℝ d (K d) + m2 * ‖d‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← inner_smul_right, ← inner_add_right, h, inner_zero_right]
    have h3 : ‖d‖ ^ 2 = 0 := by nlinarith [hK d, sq_nonneg ‖d‖]
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))
  rw [hz, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp

end probe

section link

/-- `i v·σ`. -/
def iσ (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * v 2, Complex.I * v 0 + v 1; Complex.I * v 0 - v 1, -(Complex.I * v 2)]

/-- The transport `diag(i, -i)`. -/
def q : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]

/-- Two links with transports `1` and `q`: only the third components stay coupled, with twice the strength. -/
theorem two_links (v w : Fin 3 → ℝ) :
    (iσ v * star (iσ w)).trace.re / 2 + (iσ v * (q * star (iσ w) * star q)).trace.re / 2
      = 2 * (v 2 * w 2) := by
  have h1 : star (iσ w) = !![-(Complex.I * w 2), -(Complex.I * w 0) - w 1;
      -(Complex.I * w 0) + w 1, Complex.I * w 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [iσ]
  have h2 : star q = !![-Complex.I, 0; 0, Complex.I] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [q]
  rw [h1, h2]
  simp [iσ, q, Matrix.trace_fin_two]
  ring

end link

section norm

variable {X : Type*} [MeasurableSpace X]

theorem log_partition_close (μ : Measure X) (S V : X → ℝ) {c : ℝ} (hV : ∀ x, |V x| ≤ c)
    (h0 : Integrable (fun x => Real.exp (S x)) μ) (h1 : Integrable (fun x => Real.exp (S x + V x)) μ)
    (hp : 0 < ∫ x, Real.exp (S x) ∂μ) :
    |Real.log (∫ x, Real.exp (S x + V x) ∂μ) - Real.log (∫ x, Real.exp (S x) ∂μ)| ≤ c := by
  have hu : ∫ x, Real.exp (S x + V x) ∂μ ≤ Real.exp c * ∫ x, Real.exp (S x) ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono h1 (h0.const_mul _) fun x => ?_
    simp only
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hV x)).2])
  have hl : Real.exp (-c) * ∫ x, Real.exp (S x) ∂μ ≤ ∫ x, Real.exp (S x + V x) ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (h0.const_mul _) h1 fun x => ?_
    simp only
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hV x)).1])
  have hp1 : 0 < ∫ x, Real.exp (S x + V x) ∂μ := lt_of_lt_of_le (by positivity) hl
  have a := Real.log_le_log hp1 hu
  have b := Real.log_le_log (by positivity) hl
  rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp] at a b
  rw [abs_le]
  constructor <;> linarith

/-- Strength `κ` per site: on the box of side `4L` the norm alone controls the defect up to `2 κ (4L)⁴`. -/
theorem defect_close {κ L a a' b b' : ℝ} (ha : |a' - a| ≤ κ * (2 * L * (4 * L) ^ 3))
    (hb : |b' - b| ≤ κ * (4 * L) ^ 4) :
    |(2 * a' - b') - (2 * a - b)| ≤ 2 * κ * (4 * L) ^ 4 := by
  rw [abs_le] at *
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

end norm

end YangMills.TrackPB

#print axioms YangMills.TrackPB.probe_le
#print axioms YangMills.TrackPB.le_probe
#print axioms YangMills.TrackPB.probe_eq
#print axioms YangMills.TrackPB.two_links
#print axioms YangMills.TrackPB.log_partition_close
#print axioms YangMills.TrackPB.defect_close
