import YangMills.TrackBE.Bessel
import YangMills.TrackF.Groups

/-!
# Track BE: the U(1) recursion on Fourier coefficients

`Rep f c`: `f(u) = Σ_k c_k z(u)^k` with `c > 0` summable, `z(u)` the phase of `u`. Products of
weights convolve the coefficients on `ℤ`; convolution on U(1) multiplies them.
-/

set_option autoImplicit false

open MeasureTheory Matrix YangMillsMassGap.G5A YangMillsMassGap.G5B Filter
open scoped ComplexConjugate

noncomputable section

namespace YangMills.TrackBE

open YangMills.TrackF

/-- U(1). -/
abbrev T1 := u1.carrier
/-- Its Haar probability measure. -/
abbrev hU : Measure T1 := haarG u1

/-- The phase. -/
def zz (u : T1) : ℂ := (u : Matrix (Fin 1) (Fin 1) ℂ) 0 0

theorem hs_congr {ι : Type*} {f g : ι → ℂ} {a b : ℂ} (h : HasSum f a) (e : ∀ k, g k = f k)
    (e' : b = a) : HasSum g b := by
  rw [e', show g = f from funext e]; exact h

theorem cont_zz : Continuous zz := continuous_subtype_val.matrix_elem 0 0

theorem zz_mul (u v : T1) : zz (u * v) = zz u * zz v := by
  simp [zz, Submonoid.coe_mul, mul_apply]

theorem zz_one : zz 1 = 1 := by simp [zz]

theorem zz_ne (u : T1) : zz u ≠ 0 := by
  intro h
  have := zz_mul u u⁻¹
  rw [mul_inv_cancel, zz_one, h, zero_mul] at this
  exact one_ne_zero this

theorem zz_inv (u : T1) : zz u⁻¹ = (zz u)⁻¹ := by
  rw [← mul_eq_one_iff_eq_inv₀ (zz_ne u), ← zz_mul, inv_mul_cancel, zz_one]

theorem zz_norm (u : T1) : ‖zz u‖ = 1 := by
  have h : zz u * conj (zz u) = 1 := by
    have := congrFun (congrFun (u1.mul_star_self u) 0) 0
    simpa [zz, mul_apply, star_apply] using this
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  have h2 : ‖zz u‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg (zz u)]

theorem zz_zpow_norm (u : T1) (k : ℤ) : ‖zz u ^ k‖ = 1 := by rw [norm_zpow, zz_norm, _root_.one_zpow]

theorem cont_zpow (k : ℤ) : Continuous fun u => zz u ^ k :=
  cont_zz.zpow₀ k fun u => Or.inl (zz_ne u)

/-- Orthogonality. -/
theorem int_zpow (k : ℤ) : ∫ u, zz u ^ k ∂hU = if k = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · have h1 := integral_mul_left_eq_self (μ := hU) (fun u => zz u ^ k) (γu1 (Real.pi / k))
    have hk : (k : ℂ) ≠ 0 := by exact_mod_cast h
    have h2 : zz (γu1 (Real.pi / k)) ^ k = -1 := by
      have : zz (γu1 (Real.pi / k)) = ph (Real.pi / k) := rfl
      rw [this, ph, ← Complex.exp_int_mul, ← Complex.exp_pi_mul_I]
      congr 1; push_cast; field_simp
    simp only [zz_mul, mul_zpow, h2, integral_const_mul] at h1
    linear_combination (-1 / 2 : ℂ) * h1

/-- A weight with positive summable Fourier coefficients `c`. -/
structure Rep (f : T1 → ℝ) (c : ℤ → ℝ) : Prop where
  pos : ∀ k, 0 < c k
  sum : Summable c
  eq : ∀ u, HasSum (fun k => (c k : ℂ) * zz u ^ k) (f u : ℂ)

/-- Cauchy product over `ℤ`. -/
theorem cauchy {F G : ℤ → ℂ} (hF : Summable fun k => ‖F k‖) (hG : Summable fun k => ‖G k‖) :
    HasSum (fun n => ∑' x, F x * G (n - x)) ((∑' x, F x) * ∑' y, G y) := by
  have h3 := hF.of_norm.hasSum.mul hG.of_norm.hasSum (summable_mul_of_summable_norm hF hG)
  let e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun p => (p.2, p.1 - p.2), fun q => (q.1 + q.2, q.1),
    fun p => by simp, fun q => by simp⟩
  have h4 := (e.hasSum_iff (f := fun q : ℤ × ℤ => F q.1 * G q.2)).2 h3
  exact h4.prod_fiberwise fun n => (h4.summable.prod_factor n).hasSum

theorem rep_norm {c : ℤ → ℝ} (h0 : ∀ k, 0 < c k) (h : Summable c) (u : T1) :
    Summable fun k => ‖(c k : ℂ) * zz u ^ k‖ := by
  refine h.congr fun k => ?_
  rw [norm_mul, zz_zpow_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (h0 k).le]

theorem zconv_pos {c d : ℤ → ℝ} (hc : ∀ k, 0 < c k) (hd : ∀ k, 0 < d k) (sc : Summable c)
    (sd : Summable d) (k : ℤ) : 0 < zconv c d k :=
  (zconv_summable (fun k => (hc k).le) (fun k => (hd k).le) sc sd k).tsum_pos
    (fun _ => (mul_pos (hc _) (hd _)).le) 0 (mul_pos (hc _) (hd _))

/-- Products convolve the coefficients. -/
theorem Rep.mul {f g : T1 → ℝ} {c d : ℤ → ℝ} (hf : Rep f c) (hg : Rep g d) :
    Rep (fun u => f u * g u) (zconv c d) := by
  have key : ∀ u, HasSum (fun k => (zconv c d k : ℂ) * zz u ^ k) ((f u * g u : ℝ) : ℂ) := by
    intro u
    have h := cauchy (rep_norm hf.pos hf.sum u) (rep_norm hg.pos hg.sum u)
    rw [(hf.eq u).tsum_eq, (hg.eq u).tsum_eq, ← Complex.ofReal_mul] at h
    refine hs_congr h (fun n => ?_) rfl
    unfold zconv
    rw [Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun x => ?_
    rw [show zz u ^ n = zz u ^ x * zz u ^ (n - x) by
      rw [← zpow_add₀ (zz_ne u)]; congr 1; ring]
    push_cast; ring
  refine ⟨zconv_pos hf.pos hg.pos hf.sum hg.sum, ?_, key⟩
  have := (key 1).summable.norm
  refine this.congr fun k => ?_
  rw [norm_mul, zz_zpow_norm, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (zconv_pos hf.pos hg.pos hf.sum hg.sum k).le]

theorem intC {φ : T1 → ℂ} (h : Continuous φ) : Integrable φ hU := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact Integrable.of_bound h.aestronglyMeasurable C (Eventually.of_forall fun x => hC x trivial)

/-- Term by term integration against a continuous function of modulus at most `f`. -/
theorem Rep.integral {g : T1 → ℝ} {d : ℤ → ℝ} (hg : Rep g d) {φ : T1 → ℂ} (hφ : Continuous φ) :
    HasSum (fun k => (d k : ℂ) * ∫ x, φ x * zz x ^ k ∂hU) (∫ x, φ x * (g x : ℂ) ∂hU) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  have h := hasSum_integral_of_summable_integral_norm (μ := hU)
    (F := fun (k : ℤ) x => φ x * ((d k : ℂ) * zz x ^ k))
    (fun k => intC (hφ.mul (continuous_const.mul (cont_zpow k)))) (by
      refine (hg.sum.mul_left C).of_nonneg_of_le (fun k => integral_nonneg fun x => norm_nonneg _)
        fun k => ?_
      calc ∫ x, ‖φ x * ((d k : ℂ) * zz x ^ k)‖ ∂hU ≤ ∫ _y : T1, C * d k ∂hU := by
            refine integral_mono (intC (hφ.mul (continuous_const.mul (cont_zpow k)))).norm
              (integrable_const _) fun x => ?_
            simp only
            rw [norm_mul, norm_mul, zz_zpow_norm, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (hg.pos k).le]
            exact mul_le_mul_of_nonneg_right (hC x trivial) (hg.pos k).le
        _ = _ := by simp)
  refine hs_congr h (fun k => ?_) ?_
  · rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [tsum_mul_left, (hg.eq x).tsum_eq]

/-- The coefficients are the Fourier integrals. -/
theorem Rep.coeff {f : T1 → ℝ} {c : ℤ → ℝ} (hf : Rep f c) (l : ℤ) :
    ∫ x, zz x ^ (-l) * (f x : ℂ) ∂hU = c l := by
  have h := hf.integral (cont_zpow (-l))
  have e : ∀ k, (c k : ℂ) * ∫ x, zz x ^ (-l) * zz x ^ k ∂hU = if k = l then (c l : ℂ) else 0 := by
    intro k
    have : ∀ x, zz x ^ (-l) * zz x ^ k = zz x ^ (k - l) := fun x => by
      rw [← zpow_add₀ (zz_ne x)]; congr 1; ring
    simp only [this, int_zpow]
    by_cases hk : k = l
    · subst hk; simp
    · rw [if_neg (sub_ne_zero.2 hk), if_neg hk, mul_zero]
  simp only [e] at h
  exact h.unique (hasSum_ite_eq l (c l : ℂ))

/-- Convolution multiplies the coefficients. -/
theorem Rep.conv {f g : T1 → ℝ} {c d : ℤ → ℝ} (cf : Continuous f) (hf : Rep f c) (hg : Rep g d) :
    Rep (conv hU f g) (fun k => c k * d k) := by
  refine ⟨fun k => mul_pos (hf.pos k) (hg.pos k), ?_, fun u => ?_⟩
  · refine (hg.sum.mul_left (∑' j, c j)).of_nonneg_of_le
      (fun k => (mul_pos (hf.pos k) (hg.pos k)).le) fun k => ?_
    exact mul_le_mul_of_nonneg_right (hf.sum.le_tsum _ fun j _ => (hf.pos j).le) (hg.pos k).le
  · -- `x ↦ g (x⁻¹ u)` has the reflected, rotated expansion
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
    have h := hasSum_integral_of_summable_integral_norm (μ := hU)
      (F := fun (k : ℤ) x => (f x : ℂ) * ((d k : ℂ) * zz (x⁻¹ * u) ^ k))
      (fun k => intC ((Complex.continuous_ofReal.comp cf).mul (continuous_const.mul
        ((cont_zpow k).comp (by fun_prop))))) (by
        refine (hg.sum.mul_left C).of_nonneg_of_le (fun k => integral_nonneg fun x => norm_nonneg _)
          fun k => ?_
        calc ∫ x, ‖(f x : ℂ) * ((d k : ℂ) * zz (x⁻¹ * u) ^ k)‖ ∂hU ≤ ∫ _y : T1, C * d k ∂hU := by
              refine integral_mono (intC ((Complex.continuous_ofReal.comp cf).mul
                (continuous_const.mul ((cont_zpow k).comp (by fun_prop))))).norm
                (integrable_const _) fun x => ?_
              simp only
              rw [norm_mul, norm_mul, zz_zpow_norm, mul_one, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (hg.pos k).le]
              exact mul_le_mul_of_nonneg_right (hC x trivial) (hg.pos k).le
          _ = _ := by simp)
    refine hs_congr h (fun k => ?_) ?_
    · have e : ∀ x, (f x : ℂ) * ((d k : ℂ) * zz (x⁻¹ * u) ^ k) =
          (d k * zz u ^ k) * (zz x ^ (-k) * (f x : ℂ)) := fun x => by
        rw [zz_mul, zz_inv, mul_zpow, _root_.inv_zpow, _root_.zpow_neg]; ring
      simp only [e, integral_const_mul, hf.coeff]
      push_cast; ring
    · unfold TrackF.conv
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [tsum_mul_left, (hg.eq _).tsum_eq]; push_cast; rfl

theorem Rep.div_const {f : T1 → ℝ} {c : ℤ → ℝ} (hf : Rep f c) {C : ℝ} (hC : 0 < C) :
    Rep (fun u => f u / C) (fun k => c k / C) := by
  refine ⟨fun k => div_pos (hf.pos k) hC, hf.sum.div_const C, fun u => ?_⟩
  have := (hf.eq u).div_const (C : ℂ)
  exact hs_congr this (fun k => by push_cast; ring) (by push_cast; rfl)

/-- `exp (h w) = Σ P(k) w^k`. -/
theorem poi_cexp (h : ℝ) (w : ℂ) :
    HasSum (fun k : ℤ => (poi h k : ℂ) * w ^ k) (Complex.exp (h * w)) := by
  have h0 : HasSum (fun n : ℕ => ((h : ℂ) * w) ^ n / (n.factorial : ℂ)) (Complex.exp (h * w)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp ((h : ℂ) * w)
  have h1 : HasSum (fun n : ℕ => (poi h ((n : ℕ) : ℤ) : ℂ) * w ^ ((n : ℕ) : ℤ))
      (Complex.exp (h * w)) := by
    refine hs_congr h0 (fun n => ?_) rfl
    rw [poi_nat, zpow_natCast, mul_pow, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast]
    ring
  have h2 : HasSum (fun n : ℕ => (poi h (-((n : ℤ) + 1)) : ℂ) * w ^ (-((n : ℤ) + 1))) 0 := by
    simp only [poi_neg, Complex.ofReal_zero, zero_mul]; exact hasSum_zero
  have h3 := HasSum.of_nat_of_neg_add_one (f := fun k : ℤ => (poi h k : ℂ) * w ^ k) h1 h2
  rwa [add_zero] at h3

set_option maxHeartbeats 800000 in
/-- The Wilson weight. -/
theorem rep_wilson {β : ℝ} (hβ : 0 < β) :
    Rep (wilsonW u1 β) (fun k => bes (β / 2) k / Real.exp β) := by
  set h := β / 2 with hh
  have h0 : 0 < h := by positivity
  have hs := (poi_hasSum h).summable
  have key : ∀ u, HasSum (fun k => (bes h k : ℂ) * zz u ^ k)
      ((Real.exp (β * (zz u).re) : ℝ) : ℂ) := by
    intro u
    have ex := poi_cexp h
    have n1 : Summable fun k : ℤ => ‖(poi h k : ℂ) * zz u ^ k‖ := by
      refine hs.congr fun k => ?_
      rw [norm_mul, zz_zpow_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (poi_nonneg h0 k)]
    have e2 : HasSum (fun k : ℤ => (poi h (-k) : ℂ) * zz u ^ k) (Complex.exp (h * (zz u)⁻¹)) := by
      have := (Equiv.neg ℤ).hasSum_iff.2 (ex (zz u)⁻¹)
      refine hs_congr this (fun k => ?_) rfl
      simp only [Function.comp_apply, Equiv.neg_apply, _root_.inv_zpow, _root_.zpow_neg, inv_inv]
    have n2 : Summable fun k : ℤ => ‖(poi h (-k) : ℂ) * zz u ^ k‖ := by
      refine (((Equiv.neg ℤ).summable_iff (f := poi h)).2 hs).congr fun k => ?_
      rw [norm_mul, zz_zpow_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (poi_nonneg h0 _)]
      rfl
    have hc := cauchy n1 n2
    rw [(ex (zz u)).tsum_eq, e2.tsum_eq, ← Complex.exp_add] at hc
    refine hs_congr hc (fun n => ?_) ?_
    · unfold bes
      rw [Complex.ofReal_tsum, ← tsum_mul_right]
      refine tsum_congr fun x => ?_
      rw [show zz u ^ n = zz u ^ x * zz u ^ (n - x) by
        rw [← zpow_add₀ (zz_ne u)]; congr 1; ring, neg_sub]
      push_cast; ring
    · rw [Complex.ofReal_exp]
      congr 1
      have : (zz u)⁻¹ = conj (zz u) := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, zz_norm]; simp
      rw [this, ← mul_add, Complex.add_conj, hh]
      push_cast; ring
  have hr : Rep (fun u => Real.exp (β * (zz u).re)) (bes h) := by
    refine ⟨bes_pos h0, ?_, key⟩
    refine (key 1).summable.norm.congr fun k => ?_
    rw [norm_mul, zz_zpow_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (bes_pos h0 k).le]
  have e : wilsonW u1 β = fun u => Real.exp (β * (zz u).re) / Real.exp β := by
    funext u
    rw [← Real.exp_sub, wilsonW]
    congr 1
    simp [trace, zz]; ring
  rw [e]
  exact hr.div_const (Real.exp_pos β)

end YangMills.TrackBE
