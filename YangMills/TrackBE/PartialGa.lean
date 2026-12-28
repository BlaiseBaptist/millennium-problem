import YangMills.TrackBE.Partial

/-!
# Track BE: the Gaussian sequence meets the hypotheses of `P_anti` for `0 < ε ≤ 10⁻⁹`
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackBE

/-- A third difference is a value of the third derivative. -/
theorem third_diff {g g₁ g₂ g₃ : ℝ → ℝ} (h₁ : ∀ x, HasDerivAt g (g₁ x) x)
    (h₂ : ∀ x, HasDerivAt g₁ (g₂ x) x) (h₃ : ∀ x, HasDerivAt g₂ (g₃ x) x) (u : ℝ) :
    ∃ v, u < v ∧ v < u + 3 ∧ g (u + 3) - 3 * g (u + 2) + 3 * g (u + 1) - g u = g₃ v := by
  have mv : ∀ {f f' : ℝ → ℝ}, (∀ x, HasDerivAt f (f' x) x) → ∀ a,
      ∃ c, a < c ∧ c < a + 1 ∧ f' c = f (a + 1) - f a := fun {f f'} h a => by
    obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope f f' (show a < a + 1 by linarith)
      (fun x _ => (h x).continuousAt.continuousWithinAt) fun x _ => h x
    exact ⟨c, hc.1, hc.2, by rw [e]; ring_nf⟩
  have sh : ∀ {f f' : ℝ → ℝ}, (∀ x, HasDerivAt f (f' x) x) → ∀ c x,
      HasDerivAt (fun y => f (y + c)) (f' (x + c)) x := fun {f f'} h c x => (h (x + c)).comp_add_const x c
  obtain ⟨c, c1, c2, ec⟩ := mv (f := fun x => g (x + 2) - 2 * g (x + 1) + g x)
    (f' := fun x => g₁ (x + 2) - 2 * g₁ (x + 1) + g₁ x)
    (fun x => ((sh h₁ 2 x).sub ((sh h₁ 1 x).const_mul 2)).add (h₁ x)) u
  obtain ⟨d, d1, d2, ed⟩ := mv (f := fun x => g₁ (x + 1) - g₁ x)
    (f' := fun x => g₂ (x + 1) - g₂ x) (fun x => (sh h₂ 1 x).sub (h₂ x)) c
  obtain ⟨e, e1, e2, ee⟩ := mv h₃ d
  refine ⟨e, by linarith, by linarith, ?_⟩
  rw [ee, ed]
  rw [show u + 1 + 2 = u + 3 by ring, show u + 1 + 1 = u + 2 by ring] at ec
  rw [show c + 1 + 1 = c + 2 by ring]
  linarith

theorem ga_third {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ((k : ℝ) + 3) * |dd (dd (dd (ga ε))) k| ≤
      468 * ε ^ 2 * (((k + 2).choose 2 : ℕ) * Real.exp (-Real.sqrt ε) ^ k) := by
  have E : ∀ x : ℝ, HasDerivAt (fun u : ℝ => Real.exp (-(ε * u ^ 2)))
      (Real.exp (-(ε * x ^ 2)) * (-(2 * ε * x))) x := fun x => by
    have h := (((hasDerivAt_pow 2 x).const_mul ε).neg).exp
    refine h.congr_deriv ?_
    norm_num; ring_nf
  have E2 : ∀ x : ℝ, HasDerivAt (fun u : ℝ => Real.exp (-(ε * u ^ 2)) * (-(2 * ε * u)))
      (Real.exp (-(ε * x ^ 2)) * (4 * ε ^ 2 * x ^ 2 - 2 * ε)) x := fun x => by
    have h : HasDerivAt (fun u : ℝ => -(2 * ε * u)) (-(2 * ε)) x := by
      have h1 := ((hasDerivAt_id x).const_mul (-(2 * ε)))
      refine (h1.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
      simp only [id]; ring
    refine ((E x).mul h).congr_deriv ?_
    ring
  have E3 : ∀ x : ℝ, HasDerivAt (fun u : ℝ => Real.exp (-(ε * u ^ 2)) * (4 * ε ^ 2 * u ^ 2 - 2 * ε))
      (Real.exp (-(ε * x ^ 2)) * (12 * ε ^ 2 * x - 8 * ε ^ 3 * x ^ 3)) x := fun x => by
    refine ((E x).mul (((hasDerivAt_pow 2 x).const_mul (4 * ε ^ 2)).sub_const (2 * ε))).congr_deriv ?_
    push_cast; ring
  obtain ⟨v, v1, v2, ev⟩ := third_diff E E2 E3 k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hd : dd (dd (dd (ga ε))) k = Real.exp (-(ε * v ^ 2)) * (12 * ε ^ 2 * v - 8 * ε ^ 3 * v ^ 3) := by
    rw [← ev]; unfold dd ga; push_cast; ring_nf
  have hv : 0 < v := by linarith
  set s := ε * v ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  -- `(12 + 8 s) e^{-s/2} ≤ 26`
  have b1 : (12 + 8 * s) * Real.exp (-(s / 2)) ≤ 26 := by
    have h1 : 1 + s / 2 ≤ Real.exp (s / 2) := by linarith [Real.add_one_le_exp (s / 2)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have b2 : |12 * ε ^ 2 * v - 8 * ε ^ 3 * v ^ 3| ≤ ε ^ 2 * v * (12 + 8 * s) := by
    rw [show 12 * ε ^ 2 * v - 8 * ε ^ 3 * v ^ 3 = ε ^ 2 * v * (12 - 8 * s) by rw [hs]; ring, abs_mul,
      abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)
  set l := Real.sqrt ε with hl
  have hl2 : l ^ 2 = ε := Real.sq_sqrt hε.le
  -- `e^{-ε v²/2} ≤ 2 e^{-√ε k}`
  have b3 : Real.exp (-(s / 2)) ≤ 2 * Real.exp (-l) ^ k := by
    have h1 : Real.exp (1 / 2) ≤ 2 := by
      have := Real.exp_one_lt_d9
      have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    calc Real.exp (-(s / 2)) ≤ Real.exp (1 / 2 + k * (-l)) := by
          refine Real.exp_le_exp.2 ?_
          have hkv : (k : ℝ) ≤ v := v1.le
          have h0 : 0 ≤ l := Real.sqrt_nonneg _
          have h3 : l * k ≤ l * v := mul_le_mul_of_nonneg_left hkv h0
          have h4 : s = (l * v) ^ 2 := by rw [mul_pow, hl2]
          rw [h4]
          nlinarith [sq_nonneg (l * v - 1)]
      _ = Real.exp (1 / 2) * Real.exp (-l) ^ k := by rw [Real.exp_add, Real.exp_nat_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
  have b4 : ((k : ℝ) + 3) ^ 2 ≤ 9 * ((k + 2).choose 2 : ℕ) := by
    have : (((k + 2).choose 2 : ℕ) : ℝ) = (k + 2) * (k + 1) / 2 := by
      rw [Nat.cast_choose_two]; push_cast; ring
    rw [this]; nlinarith
  have hE : Real.exp (-s) = Real.exp (-(s / 2)) * Real.exp (-(s / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have e0 := Real.exp_pos (-(s / 2))
  rw [hd, abs_mul, abs_of_pos (Real.exp_pos _), hE]
  have r0 : 0 ≤ Real.exp (-l) ^ k := by positivity
  calc ((k : ℝ) + 3) * (Real.exp (-(s / 2)) * Real.exp (-(s / 2)) *
        |12 * ε ^ 2 * v - 8 * ε ^ 3 * v ^ 3|)
      ≤ ((k : ℝ) + 3) * (Real.exp (-(s / 2)) * Real.exp (-(s / 2)) *
        (ε ^ 2 * v * (12 + 8 * s))) := by gcongr
    _ = ((k : ℝ) + 3) * v * ε ^ 2 * Real.exp (-(s / 2)) * ((12 + 8 * s) * Real.exp (-(s / 2))) := by
        ring
    _ ≤ ((k : ℝ) + 3) * (k + 3) * ε ^ 2 * (2 * Real.exp (-l) ^ k) * 26 := by gcongr
    _ = 52 * ε ^ 2 * Real.exp (-l) ^ k * ((k : ℝ) + 3) ^ 2 := by ring
    _ ≤ 52 * ε ^ 2 * Real.exp (-l) ^ k * (9 * ((k + 2).choose 2 : ℕ)) := by gcongr
    _ = _ := by ring

/-- `p(x) = Σ_{k ≥ 0} (-x)^k e^{-ε k²}`. -/
def pt (ε x : ℝ) : ℝ := P (ga ε) x

theorem pt_anti {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10 ^ 9) {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y)
    (hy1 : y ≤ 1) : pt ε y ≤ pt ε x := by
  set l := Real.sqrt ε with hl
  have hl0 : 0 < l := Real.sqrt_pos.2 hε
  have hl2 : l ^ 2 = ε := Real.sq_sqrt hε.le
  have hl1 : l ≤ 1 / 25000 := by
    by_contra! h
    nlinarith
  set r := Real.exp (-l) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : l / 2 ≤ 1 - r := by
    have h1 : Real.exp (-l) ≤ 1 / (1 + l) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp l])
    have h2 : 1 / (1 + l) ≤ 1 - l / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hg : HasSum (fun k : ℕ => (((k + 2).choose 2 : ℕ) : ℝ) * r ^ k) (1 / (1 - r) ^ 3) :=
    hasSum_choose_mul_geometric_of_norm_lt_one 2
      (by rw [Real.norm_eq_abs, abs_of_pos hr0]; linarith)
  have hg' := hg.mul_left (468 * ε ^ 2)
  have hs : Summable fun k : ℕ => ((k : ℝ) + 3) * |dd (dd (dd (ga ε))) k| :=
    hg'.summable.of_nonneg_of_le (fun k => by positivity) fun k => ga_third hε k
  have hle : (∑' k : ℕ, ((k : ℝ) + 3) * |dd (dd (dd (ga ε))) k|) ≤ 0.2 := by
    refine (hs.tsum_le_tsum (fun k => ga_third hε k) hg'.summable).trans ?_
    rw [hg'.tsum_eq]
    have h1 : (l / 2) ^ 3 ≤ (1 - r) ^ 3 := pow_le_pow_left₀ (by positivity) hr1 3
    calc 468 * ε ^ 2 * (1 / (1 - r) ^ 3) ≤ 468 * ε ^ 2 * (1 / (l / 2) ^ 3) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) h1) (by positivity)
      _ = 3744 * l := by rw [← hl2]; field_simp; norm_num
      _ ≤ 0.2 := by linarith
  have e1 : 1 - ε ≤ ga ε 1 := by
    unfold ga; push_cast; linarith [Real.add_one_le_exp (-(ε * 1 ^ 2))]
  have e2 : 1 - 4 * ε ≤ ga ε 2 := by
    unfold ga; push_cast; linarith [Real.add_one_le_exp (-(ε * 2 ^ 2))]
  have l1 : ga ε 1 ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have l2 : ga ε 2 ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have d1 : |dd (ga ε) 0| ≤ ε := by
    unfold dd; rw [ga_zero]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have d2 : |dd (dd (ga ε)) 0| ≤ 4 * ε := by
    unfold dd; rw [ga_zero]; exact abs_le.2 ⟨by norm_num; linarith, by norm_num; linarith⟩
  exact P_anti (ga_summable hε) (ga_zero ε) hs.hasSum (by linarith) hx0 hxy hy1

/-- The functional equation. -/
theorem pt_rec {ε : ℝ} (hε : 0 < ε) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    pt ε x = 1 - x * Real.exp (-ε) +
      x ^ 2 * Real.exp (-(4 * ε)) * pt ε (Real.exp (-(4 * ε)) * x) := by
  have s := P_summable (ga_summable hε) h0 h1
  unfold pt P
  rw [← s.sum_add_tsum_nat_add 2, ← tsum_mul_left]
  congr 1
  · simp [Finset.sum_range_succ, ga]; ring
  · refine tsum_congr fun k => ?_
    have : ga ε (k + 2) = Real.exp (-(4 * ε)) * Real.exp (-(4 * ε)) ^ k * ga ε k := by
      unfold ga
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    have e : (-(Real.exp (-(4 * ε)) * x)) ^ k = Real.exp (-(4 * ε)) ^ k * (-x) ^ k := by
      rw [← mul_pow]; congr 1; ring
    rw [this, e, pow_add]; ring

end YangMills.TrackBE
