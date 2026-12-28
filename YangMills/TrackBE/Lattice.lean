import YangMills.TrackBE.Theta

/-!
# Track BE: convolution on `ℤ` loses only an exponentially small amount

`LC τ c`: `c (k+1) c (k-1) ≥ e^{-τ} c(k)²`. This is the dual (Fourier side) curvature bound.
`LC.conv`: if `c` and `d` satisfy it with `τ`, so does `c * d` with `τ/2 + 2 e^{-4/τ}`. The Gaussian
value is `τ/2`; the correction comes from the discreteness of `ℤ` alone. There is no term like the
`S³` gain, and this is why U(1) does not run.
-/

set_option autoImplicit false

open Real

noncomputable section

namespace YangMills.TrackBE

/-- The certificate: `p` on `(0, 1]`, reflected on `[1, ∞)`. -/
def ct (ε x : ℝ) : ℝ := if x ≤ 1 then pt ε x else 1 - pt ε (1 / x)

variable {ε : ℝ}

theorem pt_range (hε : 0 < ε) (hε1 : ε ≤ 1 / 10 ^ 9) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1 / 2 ≤ pt ε x ∧ pt ε x ≤ 1 := by
  refine ⟨(pt_one hε).trans (pt_anti hε hε1 h0 h1 le_rfl), ?_⟩
  refine (pt_anti hε hε1 le_rfl h0 h1).trans (le_of_eq ?_)
  have := pt_rec hε le_rfl zero_le_one
  simpa using this

theorem inv_mem {x : ℝ} (h : 1 < x) : 0 ≤ 1 / x ∧ 1 / x ≤ 1 :=
  ⟨by positivity, (div_le_one (by linarith)).2 h.le⟩

theorem ct_range (hε : 0 < ε) (hε1 : ε ≤ 1 / 10 ^ 9) {x : ℝ} (h0 : 0 < x) :
    0 ≤ ct ε x ∧ ct ε x ≤ 1 := by
  unfold ct
  split_ifs with h
  · have := pt_range hε hε1 h0.le h; exact ⟨by linarith, this.2⟩
  · have := inv_mem (not_le.1 h)
    have := pt_range hε hε1 this.1 this.2; exact ⟨by linarith, by linarith⟩

theorem ct_anti (hε : 0 < ε) (hε1 : ε ≤ 1 / 10 ^ 9) {x y : ℝ} (h0 : 0 < x) (hxy : x ≤ y) :
    ct ε y ≤ ct ε x := by
  unfold ct
  split_ifs with h1 h2 h2
  · exact pt_anti hε hε1 h0.le hxy h1
  · exact absurd (hxy.trans h1) h2
  · have := inv_mem (not_le.1 h1)
    have a := pt_range hε hε1 this.1 this.2
    have b := pt_range hε hε1 h0.le h2
    linarith
  · have h3 := inv_mem (not_le.1 h2)
    have := pt_anti hε hε1 (inv_mem (not_le.1 h1)).1
      (one_div_le_one_div_of_le h0 hxy) h3.2
    linarith

theorem ct_ineq (hε : 0 < ε) (hε1 : ε ≤ 1 / 10 ^ 9) {x : ℝ} (h0 : 0 < x) :
    1 - del ε - x * exp (-ε) ≤ ct ε x - x ^ 2 * exp (-(4 * ε)) * ct ε (exp (-(4 * ε)) * x) := by
  have hd : 0 < del ε := exp_pos _
  have hE : exp (-(4 * ε)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hE0 := exp_pos (-(4 * ε))
  by_cases h1 : x ≤ 1
  · have h2 : exp (-(4 * ε)) * x ≤ 1 := by nlinarith
    unfold ct
    rw [if_pos h1, if_pos h2, pt_rec hε h0.le h1]
    linarith
  · have h1' := not_le.1 h1
    by_cases h2 : exp (-(4 * ε)) * x ≤ 1
    · have h3 := theta_small hε hε1 h1'.le h2
      rw [(theta_hasSum hε h1'.le h2).tsum_eq] at h3
      unfold ct
      rw [if_neg h1, if_pos h2]
      linarith
    · have h2' := not_le.1 h2
      have hy := inv_mem h2'
      have hr := pt_rec hε hy.1 hy.2
      unfold ct
      rw [if_neg h1, if_neg h2]
      have e : exp (-(4 * ε)) * (1 / (exp (-(4 * ε)) * x)) = 1 / x := by field_simp
      rw [e] at hr
      set A := pt ε (1 / (exp (-(4 * ε)) * x))
      set B := pt ε (1 / x)
      have hB : B = x ^ 2 * exp (-(4 * ε)) * (A - 1) + x * exp (-ε) := by
        rw [hr]
        have h5 : exp (-(4 * ε)) = exp (-ε) ^ 4 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have h6 := exp_pos (-ε)
        rw [h5]; field_simp; ring
      rw [hB]
      linarith

/-- **Key lemma.** Among positive square-summable sequences with `φ(j+1) φ(j-1) ≥ e^{-4ε} φ(j)²` the
Gaussian minimizes `Σ φ(j) φ(j+1) / Σ φ(j)²`, up to the exponentially small `del ε`. -/
theorem overlap (hε : 0 < ε) (hε1 : ε ≤ 1 / 10 ^ 9) {φ : ℤ → ℝ} (h0 : ∀ j, 0 < φ j)
    (hs : Summable fun j => φ j ^ 2)
    (h : ∀ j, exp (-(4 * ε)) * φ (j + 1) ^ 2 ≤ φ j * φ (j + 2)) :
    (1 - del ε) * exp (-ε) * ∑' j, φ j ^ 2 ≤ ∑' j, φ j * φ (j + 1) := by
  set x : ℤ → ℝ := fun j => φ (j + 1) / φ j * exp (2 * ε) with hx
  have hx0 : ∀ j, 0 < x j := fun j => mul_pos (div_pos (h0 _) (h0 _)) (exp_pos _)
  set F : ℤ → ℝ := fun j => φ j ^ 2 * ct ε (x j) with hF
  have hFs : Summable F := hs.of_nonneg_of_le
    (fun j => mul_nonneg (sq_nonneg _) (ct_range hε hε1 (hx0 j)).1)
    fun j => mul_le_of_le_one_right (sq_nonneg _) (ct_range hε hε1 (hx0 j)).2
  have hs1 : Summable fun j => φ (j + 1) ^ 2 :=
    ((Equiv.addRight (1 : ℤ)).summable_iff (f := fun j => φ j ^ 2)).2 hs
  have hFs1 : Summable fun j => F (j + 1) := ((Equiv.addRight (1 : ℤ)).summable_iff (f := F)).2 hFs
  have hp : Summable fun j => φ j * φ (j + 1) :=
    (hs.add hs1).of_nonneg_of_le (fun j => (mul_pos (h0 _) (h0 _)).le) fun j => by
      nlinarith [sq_nonneg (φ j - φ (j + 1)), sq_nonneg (φ j), sq_nonneg (φ (j + 1))]
  have e0 : ∑' j, F (j + 1) = ∑' j, F j := (Equiv.addRight (1 : ℤ)).tsum_eq F
  have pt : ∀ j, (1 - del ε) * φ j ^ 2 - exp ε * (φ j * φ (j + 1)) ≤ F j - F (j + 1) := by
    intro j
    have hj := h0 j
    have hj1 := h0 (j + 1)
    have h1 := mul_le_mul_of_nonneg_left (ct_ineq hε hε1 (hx0 j)) (sq_nonneg (φ j))
    have h2 : exp (-(4 * ε)) * x j ≤ x (j + 1) := by
      have h3 := h j
      simp only [hx]
      rw [show j + 1 + 1 = j + 2 by ring]
      have : exp (-(4 * ε)) * (φ (j + 1) / φ j) ≤ φ (j + 2) / φ (j + 1) := by
        rw [mul_div_assoc', div_le_div_iff₀ hj hj1]; nlinarith
      have := mul_le_mul_of_nonneg_right this (exp_pos (2 * ε)).le
      linarith
    have h3 := mul_le_mul_of_nonneg_left
      (ct_anti hε hε1 (mul_pos (exp_pos _) (hx0 j)) h2) (sq_nonneg (φ (j + 1)))
    have e1 : φ j ^ 2 * (x j ^ 2 * exp (-(4 * ε))) = φ (j + 1) ^ 2 := by
      have : exp (2 * ε) ^ 2 * exp (-(4 * ε)) = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]; congr 1; push_cast; ring
      simp only [hx]
      calc _ = φ (j + 1) ^ 2 * (exp (2 * ε) ^ 2 * exp (-(4 * ε))) := by field_simp
        _ = _ := by rw [this, mul_one]
    have e2 : φ j ^ 2 * (x j * exp (-ε)) = exp ε * (φ j * φ (j + 1)) := by
      have : exp (2 * ε) * exp (-ε) = exp ε := by rw [← Real.exp_add]; congr 1; ring
      simp only [hx]
      calc _ = φ j * φ (j + 1) * (exp (2 * ε) * exp (-ε)) := by field_simp
        _ = _ := by rw [this]; ring
    have e3 : φ j ^ 2 * (x j ^ 2 * exp (-(4 * ε)) * ct ε (exp (-(4 * ε)) * x j)) =
        φ (j + 1) ^ 2 * ct ε (exp (-(4 * ε)) * x j) := by rw [← e1]; ring
    simp only [hF]
    rw [mul_sub, mul_sub, mul_sub, e3, e2] at h1
    linarith
  have key := ((hs.mul_left (1 - del ε)).sub (hp.mul_left (exp ε))).tsum_le_tsum pt (hFs.sub hFs1)
  rw [(hs.mul_left _).tsum_sub (hp.mul_left _), hFs.tsum_sub hFs1, e0, sub_self, tsum_mul_left,
    tsum_mul_left] at key
  have h5 := mul_le_mul_of_nonneg_left (sub_nonpos.1 key) (exp_pos (-ε)).le
  have h6 : exp (-ε) * (exp ε * ∑' j, φ j * φ (j + 1)) = ∑' j, φ j * φ (j + 1) := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [h6] at h5
  linarith

/-! ## Convolution on `ℤ` -/

/-- Second differences of `log c` are at least `-τ`. -/
def LC (τ : ℝ) (c : ℤ → ℝ) : Prop := ∀ k, exp (-τ) * c k ^ 2 ≤ c (k + 1) * c (k - 1)

/-- Convolution on `ℤ`. -/
def zconv (c d : ℤ → ℝ) (k : ℤ) : ℝ := ∑' x, c x * d (k - x)

variable {c d : ℤ → ℝ}

theorem zconv_summable (hc0 : ∀ k, 0 ≤ c k) (hd0 : ∀ k, 0 ≤ d k) (hc : Summable c)
    (hd : Summable d) (k : ℤ) : Summable fun x => c x * d (k - x) := by
  refine (hc.mul_right (∑' j, d j)).of_nonneg_of_le (fun x => mul_nonneg (hc0 _) (hd0 _)) fun x => ?_
  exact mul_le_mul_of_nonneg_left (hd.le_tsum _ fun j _ => hd0 j) (hc0 _)

/-- The product of two convolution values as a sum over fibres `x + y = n`. -/
theorem fibre (hc0 : ∀ k, 0 ≤ c k) (hd0 : ∀ k, 0 ≤ d k) (hc : Summable c) (hd : Summable d)
    (k l : ℤ) : HasSum (fun p : ℤ × ℤ => c p.2 * d (k - p.2) * (c (p.1 - p.2) * d (l - (p.1 - p.2))))
      (zconv c d k * zconv c d l) := by
  have h1 := zconv_summable hc0 hd0 hc hd k
  have h2 := zconv_summable hc0 hd0 hc hd l
  have h3 := h1.hasSum.mul h2.hasSum (summable_mul_of_summable_norm h1.norm h2.norm)
  let e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun p => (p.2, p.1 - p.2), fun q => (q.1 + q.2, q.1),
    fun p => by simp, fun q => by simp⟩
  exact (e.hasSum_iff (f := fun q : ℤ × ℤ => c q.1 * d (k - q.1) * (c q.2 * d (l - q.2)))).2 h3

theorem LC.conv {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 10 ^ 9) (hc0 : ∀ k, 0 < c k)
    (hd0 : ∀ k, 0 < d k) (hc : Summable c) (hd : Summable d) (Lc : LC τ c) (Ld : LC τ d) (k : ℤ) :
    (1 - del (τ / 2)) * exp (-(τ / 2)) * zconv c d k ^ 2 ≤
      zconv c d (k + 1) * zconv c d (k - 1) := by
  have hc0' := fun k => (hc0 k).le
  have hd0' := fun k => (hd0 k).le
  have H0 := fibre hc0' hd0' hc hd k k
  have H1 := fibre hc0' hd0' hc hd (k + 1) (k - 1)
  rw [sq, ← H0.tsum_eq, ← H1.tsum_eq, H0.summable.tsum_prod, H1.summable.tsum_prod, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n => ?_) (H0.summable.prod.mul_left _) H1.summable.prod
  have S0 := H0.summable.prod_factor n
  have S1 := H1.summable.prod_factor n
  simp only at S0 S1 ⊢
  set q : ℤ → ℝ := fun x => c x * d (k - x) * (c (n - x) * d (k - (n - x))) with hq
  set l : ℤ → ℝ := fun x => c x * d (k + 1 - x) * (c (n - x) * d (k - 1 - (n - x))) with hl
  have hq0 : ∀ x, 0 < q x := fun x =>
    mul_pos (mul_pos (hc0 _) (hd0 _)) (mul_pos (hc0 _) (hd0 _))
  have hl0 : ∀ x, 0 < l x := fun x =>
    mul_pos (mul_pos (hc0 _) (hd0 _)) (mul_pos (hc0 _) (hd0 _))
  set φ : ℤ → ℝ := fun x => Real.sqrt (q x) with hφ
  have hφ2 : ∀ x, φ x ^ 2 = q x := fun x => Real.sq_sqrt (hq0 x).le
  have hφ0 : ∀ x, 0 < φ x := fun x => Real.sqrt_pos.2 (hq0 x)
  -- second differences of `log q`
  have hqq : ∀ j, exp (-(4 * τ)) * q (j + 1) ^ 2 ≤ q j * q (j + 2) := by
    intro j
    have a1 := Lc (j + 1)
    have a2 := Lc (n - (j + 1))
    have a3 := Ld (k - (j + 1))
    have a4 := Ld (k - (n - (j + 1)))
    rw [show j + 1 + 1 = j + 2 by ring, show j + 1 - 1 = j by ring] at a1
    rw [show n - (j + 1) + 1 = n - j by ring, show n - (j + 1) - 1 = n - (j + 2) by ring] at a2
    rw [show k - (j + 1) + 1 = k - j by ring, show k - (j + 1) - 1 = k - (j + 2) by ring] at a3
    rw [show k - (n - (j + 1)) + 1 = k - (n - (j + 2)) by ring,
      show k - (n - (j + 1)) - 1 = k - (n - j) by ring] at a4
    have E := exp_pos (-τ)
    have m1 := mul_le_mul a1 a2 (by positivity) (mul_pos (hc0 _) (hc0 _)).le
    have m2 := mul_le_mul a3 a4 (by positivity) (mul_pos (hd0 _) (hd0 _)).le
    have m3 := mul_le_mul m1 m2 (by positivity)
      (mul_pos (mul_pos (hc0 _) (hc0 _)) (mul_pos (hc0 _) (hc0 _))).le
    have e : exp (-(4 * τ)) = exp (-τ) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e]
    simp only [hq]
    refine le_trans (le_of_eq ?_) (m3.trans (le_of_eq ?_)) <;> ring
  have hφφ : ∀ j, exp (-(4 * (τ / 2))) * φ (j + 1) ^ 2 ≤ φ j * φ (j + 2) := by
    intro j
    refine (sq_le_sq₀ (by have := hφ0 (j + 1); positivity) (mul_pos (hφ0 _) (hφ0 _)).le).1 ?_
    rw [mul_pow, mul_pow, hφ2, hφ2, hφ2, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * -(4 * (τ / 2)) = -(4 * τ) by push_cast; ring]
    exact hqq j
  have O := overlap (half_pos hτ) (by linarith) hφ0 (by simpa only [hφ2] using S0) hφφ
  simp only [hφ2] at O
  refine O.trans ?_
  -- symmetrize
  have hll : ∀ x, φ x * φ (x + 1) ≤ (l (x + 1) + l (n - x)) / 2 := by
    intro x
    have e : q x * q (x + 1) = l (x + 1) * l (n - x) := by
      simp only [hq, hl]
      rw [show k + 1 - (x + 1) = k - x by ring, show k - 1 - (n - (x + 1)) = k - (n - x) by ring,
        show k + 1 - (n - x) = k - (n - (x + 1)) by ring, show n - (n - x) = x by ring,
        show k - 1 - x = k - (x + 1) by ring]
      ring
    have h2 : φ x * φ (x + 1) = Real.sqrt (l (x + 1) * l (n - x)) := by
      rw [← e, Real.sqrt_mul (hq0 _).le]
    rw [h2, Real.sqrt_le_left (by have := hl0 (x + 1); have := hl0 (n - x); positivity)]
    nlinarith [sq_nonneg (l (x + 1) - l (n - x))]
  have s1 : Summable fun x => l (x + 1) := ((Equiv.addRight (1 : ℤ)).summable_iff (f := l)).2 S1
  have s2 : Summable fun x => l (n - x) := ((Equiv.subLeft n).summable_iff (f := l)).2 S1
  have t1 : ∑' x, l (x + 1) = ∑' x, l x := (Equiv.addRight (1 : ℤ)).tsum_eq l
  have t2 : ∑' x, l (n - x) = ∑' x, l x := (Equiv.subLeft n).tsum_eq l
  have s3 := (s1.add s2).div_const 2
  refine ((s3.of_nonneg_of_le (fun x => (mul_pos (hφ0 _) (hφ0 _)).le) hll).tsum_le_tsum hll
    s3).trans (le_of_eq ?_)
  rw [tsum_div_const, s1.tsum_add s2, t1, t2]
  ring

end YangMills.TrackBE
