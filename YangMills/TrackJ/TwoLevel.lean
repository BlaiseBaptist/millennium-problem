import YangMills.TrackJ.Structure

/-!
# Track J: two-level families `Z = f(β)^V + g(β)^V`, `V = abcd`

With `g = h f` this is `f^V (1 + h^V)`: the extensive factor `f^V` drops out of the defect, which
is `2 log (1 + x) − log (1 + x²)` at `x = h^(8 L⁴)`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Polynomial

namespace YangMills.TrackJ

/-- `Z β a b c d = f(β)^(abcd) + g(β)^(abcd)`, and `1` for a degenerate box. -/
def twoLevel (f g : ℝ → ℝ) : Family := fun β a b c d =>
  if a * b * c * d = 0 then 1 else f β ^ (a * b * c * d) + g β ^ (a * b * c * d)

/-- The two eigenvalues are `f^(bcd)` and `g^(bcd)` in every direction. -/
theorem twoLevel_symSpec {f g : ℝ → ℝ} {β : ℝ} (hf : 0 < f β) (hg : 0 ≤ g β) :
    Syl.SymSpec (twoLevel f g β) where
  s01 a b c d := by unfold twoLevel; rw [mul_comm a b]
  s12 a b c d := by unfold twoLevel; rw [mul_right_comm a b c]
  s23 a b c d := by unfold twoLevel; rw [mul_right_comm (a * b) c d]
  spec b c d hb hc hd := by
    let μ : Bool → ℝ := fun i => cond i (f β ^ (b * c * d)) (g β ^ (b * c * d))
    have h0 : ∀ i, 0 ≤ μ i := by
      intro i; cases i
      · exact pow_nonneg hg _
      · exact (pow_pos hf _).le
    have hsum : ∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (twoLevel f g β t b c d) := by
      intro t ht
      have hne : t * b * c * d ≠ 0 := by positivity
      have e : twoLevel f g β t b c d = ∑ i, μ i ^ t := by
        rw [twoLevel, if_neg hne, Fintype.sum_bool]
        simp only [μ, cond_true, cond_false, ← pow_mul]
        rw [show b * c * d * t = t * b * c * d by ring]
      rw [e]; exact hasSum_fintype _
    rcases le_total (μ false) (μ true) with h | h
    · refine ⟨Bool, μ, true, h0, fun i => ?_, pow_pos hf _, hsum⟩
      cases i <;> simp [h]
    · refine ⟨Bool, μ, false, h0, fun i => ?_, (pow_pos hf _).trans_le h, hsum⟩
      cases i <;> simp [h]

/-- A polynomial in `q = exp (-σ β)` with nonnegative coefficients summing to `1` is the Laplace
transform of a probability measure supported on multiples of `σ`. -/
theorem isLaplace_of_poly {z : ℝ → ℝ} {M σ : ℝ} (P : ℝ[X]) (D : ℕ) (hσ : 0 ≤ σ)
    (hc : ∀ n, 0 ≤ P.coeff n) (h1 : P.eval 1 = 1) (hD : P.natDegree ≤ D) (hM : σ * D ≤ M)
    (hz : ∀ β, z β = P.eval (Real.exp (-(σ * β)))) : IsLaplace z M := by
  have hlt : P.natDegree < D + 1 := by omega
  let ν : Measure ℝ := ∑ n ∈ Finset.range (D + 1), ENNReal.ofReal (P.coeff n) • Measure.dirac (σ * n)
  refine ⟨ν, ⟨?_⟩, ?_, fun β => ?_⟩
  · simp only [ν, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => hc n, ← ENNReal.ofReal_one]
    congr 1
    rw [← h1, eval_eq_sum_range' hlt]
    simp
  · rw [ae_iff]
    have hms : MeasurableSet {s : ℝ | ¬ (0 ≤ s ∧ s ≤ M)} := (measurableSet_Icc (a := 0) (b := M)).compl
    simp only [ν, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [Measure.dirac_apply' _ hms, Set.indicator_of_notMem, mul_zero]
    have hn' : (n : ℝ) ≤ D := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    simp only [Set.mem_setOf_eq, not_not]
    exact ⟨by positivity, (mul_le_mul_of_nonneg_left hn' hσ).trans hM⟩
  · rw [hz β, eval_eq_sum_range' hlt, integral_finsetSum_measure]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hc n), smul_eq_mul,
        ← Real.exp_nat_mul]
      congr 2; ring
    · intro n _
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-! ## The defect -/

/-- The defect of a two-level family: the factor `f^V` cancels. -/
theorem defectOf_twoLevel {f g : ℝ → ℝ} {β : ℝ} (hf : 0 < f β) (hg : 0 ≤ g β) {L : ℕ}
    (hL : 0 < L) : defectOf (twoLevel f g) β L =
      2 * Real.log (1 + (g β / f β) ^ (8 * L ^ 4)) - Real.log (1 + ((g β / f β) ^ (8 * L ^ 4)) ^ 2) := by
  set h : ℝ → ℝ := fun β => g β / f β
  have hh : 0 ≤ h β := div_nonneg hg hf.le
  -- the normalised family `1 + h^V`, times `exp (-(-log f) V) = f^V`
  have key := defectOf_extensive (twoLevel (fun _ => 1) h) (fun β => -Real.log (f β)) β L
    (by rw [twoLevel, if_neg (by positivity)]; positivity)
    (by rw [twoLevel, if_neg (by positivity)]; positivity)
  have hbox : ∀ a b c d : ℕ, a * b * c * d ≠ 0 → twoLevel f g β a b c d =
      Real.exp (-(-Real.log (f β) * ((a * b * c * d : ℕ) : ℝ))) *
        twoLevel (fun _ => 1) h β a b c d := by
    intro a b c d hne
    rw [twoLevel, twoLevel, if_neg hne, if_neg hne, neg_mul, neg_neg, mul_comm (Real.log _),
      Real.exp_nat_mul, Real.exp_log hf, one_pow, mul_add, mul_one, ← mul_pow,
      mul_div_cancel₀ _ hf.ne']
  have e : defectOf (twoLevel f g) β L = defectOf (twoLevel (fun _ => 1) h) β L := by
    rw [← key]
    unfold defectOf
    simp only
    rw [hbox _ _ _ _ (by positivity), hbox _ _ _ _ (by positivity)]
  rw [e, defectOf, twoLevel, twoLevel, if_neg (by positivity), if_neg (by positivity), one_pow,
    one_pow, ← pow_mul, show L * (2 * L) * (2 * L) * (2 * L) = 8 * L ^ 4 by ring,
    show 2 * L * (2 * L) * (2 * L) * (2 * L) = 8 * L ^ 4 * 2 by ring]

theorem pairDefect_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 2 * Real.log (1 + x) - Real.log (1 + x ^ 2) := by
  have := Real.log_le_log (by positivity : 0 < 1 + x ^ 2)
    (by nlinarith : 1 + x ^ 2 ≤ (1 + x) ^ 2)
  rw [Real.log_pow] at this
  push_cast at this; linarith

theorem pairDefect_le {x : ℝ} (hx : 0 ≤ x) :
    2 * Real.log (1 + x) - Real.log (1 + x ^ 2) ≤ 2 * x := by
  have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
  have h2 := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ 1 + x ^ 2)
  linarith

theorem defectOf_twoLevel_le {f g : ℝ → ℝ} {β : ℝ} (hf : 0 < f β) (hg : 0 ≤ g β) {L : ℕ}
    (hL : 0 < L) : defectOf (twoLevel f g) β L ≤ 2 * (g β / f β) ^ (8 * L ^ 4) := by
  rw [defectOf_twoLevel hf hg hL]
  exact pairDefect_le (pow_nonneg (div_nonneg hg hf.le) _)

/-- The strong-coupling field for a two-level family whose level ratio is at most `18 β`. -/
theorem twoLevel_strong {f g : ℝ → ℝ} (hf : ∀ β, 0 ≤ β → 0 < f β) (hg : ∀ β, 0 ≤ β → 0 ≤ g β)
    (hr : ∀ β, 0 ≤ β → g β / f β ≤ 18 * β) (β s : ℝ) (R L : ℕ) (hβ : 0 ≤ β) (hs : 1 ≤ s)
    (hθ : 18 * β * s < 1) (hR : 2 ≤ R) (hRL : 2 * R + 1 ≤ L) :
    |defectOf (twoLevel f g) β L| ≤ 6 * (2 * L : ℝ) ^ 4 * (8 * (s⁻¹) ^ (R - 1)) * β := by
  have hL : 0 < L := by omega
  have hh0 : 0 ≤ g β / f β := div_nonneg (hg β hβ) (hf β hβ).le
  have hle := defectOf_twoLevel_le (hf β hβ) (hg β hβ) hL
  have h0 : 0 ≤ defectOf (twoLevel f g) β L := by
    rw [defectOf_twoLevel (hf β hβ) (hg β hβ) hL]
    exact pairDefect_nonneg (pow_nonneg hh0 _)
  rw [abs_of_nonneg h0]
  refine hle.trans ?_
  set h := g β / f β
  have hs0 : 0 < s := by linarith
  have hhs : h ≤ s⁻¹ := by
    refine (hr β hβ).trans ?_
    rw [← one_div, le_div_iff₀ hs0]; exact hθ.le
  have hh1 : h ≤ 1 := hhs.trans (inv_le_one_of_one_le₀ hs)
  have hL1 : 1 ≤ L ^ 4 := Nat.one_le_pow _ _ hL
  have hLR : R ≤ 8 * L ^ 4 := by
    have : L ≤ L ^ 4 := Nat.le_self_pow (by norm_num) L
    omega
  have hp : h ^ (8 * L ^ 4) ≤ (s⁻¹) ^ (R - 1) * (18 * β) := by
    calc h ^ (8 * L ^ 4) ≤ h ^ R := pow_le_pow_of_le_one hh0 hh1 hLR
      _ = h ^ (R - 1) * h := by rw [← pow_succ]; congr 1; omega
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hh0 hhs _) (hr β hβ) hh0 (by positivity)
  have hL1' : (1 : ℝ) ≤ (L : ℝ) ^ 4 := by exact_mod_cast hL1
  have hy : 0 ≤ (s⁻¹) ^ (R - 1) * β := by positivity
  calc 2 * h ^ (8 * L ^ 4) ≤ 36 * ((s⁻¹) ^ (R - 1) * β) := by linarith
    _ ≤ (768 * (L : ℝ) ^ 4) * ((s⁻¹) ^ (R - 1) * β) :=
        mul_le_mul_of_nonneg_right (by linarith) hy
    _ = _ := by ring

/-- A two-level family with ratio `≤ 1/2` at `β` meets the seed at every `L ≥ 256`. -/
theorem twoLevel_seed_of_half {f g : ℝ → ℝ} {β : ℝ} (hf : 0 < f β) (hg : 0 ≤ g β)
    (h : g β / f β ≤ 1 / 2) {L : ℕ} (hL : 256 ≤ L) : SeedAtOf (twoLevel f g) β L := by
  refine ⟨hL, (defectOf_twoLevel_le hf hg (by omega)).trans ?_⟩
  have hL1 : 1 ≤ L ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h0 := div_nonneg hg hf.le
  have : (g β / f β) ^ (8 * L ^ 4) ≤ (1 / 2) ^ 8 :=
    (pow_le_pow_of_le_one h0 (by linarith) (by omega)).trans (pow_le_pow_left₀ h0 h _)
  norm_num at this ⊢; linarith

end YangMills.TrackJ
