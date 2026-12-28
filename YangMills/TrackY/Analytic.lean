import YangMills.TrackY.TwoConstants
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Track Y: the logarithm of a zero-free partition function, and propagation along the real axis

Abstract (Mathlib only). `PF Z K` records what is used of a partition function with `K = 2 |P|`:
entire, `|Z(z)| ≤ exp(K max(0, −Re z))`, and `Z(t) ≥ exp(−K t)` real for real `t ≥ 0`.

* `exists_log`: if `Z` has no zero in the disc `|z − c| < δ` (`c ≥ 0` real), there is a holomorphic
  `g` with `exp g = Z` there and `|g| ≤ K (2δ + 3c)` on `|z − c| < δ/2` (Borel–Carathéodory).
  The bound is linear in the volume `K`, with a constant independent of the volume.
* `exists_defect`: the same for `2 log Z₁ − log Z₂`, real on the real axis.
* `chain`: propagation of smallness of a real function `d` that is locally the restriction of
  bounded holomorphic functions: `|d| ≤ M e^{−s}` on `[0, a₀]` gives
  `|d| ≤ M e^{3 − s/4^k}` on `[0, a₀ + k R/32]`.
-/

set_option autoImplicit false

open Metric Complex ComplexConjugate

namespace YangMills.TrackY

/-- What is used of a partition function. All three clauses are theorems for `ZqC`. -/
def PF (Z : ℂ → ℂ) (K : ℝ) : Prop :=
  Differentiable ℂ Z ∧ (∀ z, ‖Z z‖ ≤ Real.exp (K * max 0 (-z.re))) ∧
    ∀ t : ℝ, 0 ≤ t → ∃ r : ℝ, Z t = r ∧ Real.exp (-(K * t)) ≤ r

theorem PF.real_pos {Z : ℂ → ℂ} {K : ℝ} (h : PF Z K) {t : ℝ} (ht : 0 ≤ t) :
    Z t = ((Z t).re : ℂ) ∧ Real.exp (-(K * t)) ≤ (Z t).re ∧ (Z t).re ≤ 1 := by
  obtain ⟨r, hr, hr1⟩ := h.2.2 t ht
  have h1 : (Z t).re = r := by rw [hr]; simp
  refine ⟨by rw [h1]; exact hr, by rw [h1]; exact hr1, ?_⟩
  have h2 := h.2.1 t
  rw [hr, Complex.norm_real, Real.norm_eq_abs] at h2
  have : max 0 (-(t : ℂ).re) = 0 := by simp [ht]
  rw [this, mul_zero, Real.exp_zero] at h2
  rw [h1]; exact (le_abs_self r).trans h2

/-- **Logarithm of a zero-free partition function, with a bound linear in the volume.** -/
theorem exists_log {Z : ℂ → ℂ} {K c δ : ℝ} (h : PF Z K) (hK : 0 < K) (hc : 0 ≤ c) (hδ : 0 < δ)
    (hz : ∀ z ∈ ball (c : ℂ) δ, Z z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (c : ℂ) δ) ∧ (∀ z ∈ ball (c : ℂ) δ, cexp (g z) = Z z) ∧
      ∀ z ∈ ball (c : ℂ) (δ / 2), ‖g z‖ ≤ K * (2 * δ + 3 * c) := by
  obtain ⟨hcr, hlow, hup⟩ := PF.real_pos h hc
  obtain ⟨hd, hub, -⟩ := h
  set r : ℝ := (Z c).re with hr
  have hr0 : 0 < r := (Real.exp_pos _).trans_le hlow
  have hcm : (c : ℂ) ∈ ball (c : ℂ) δ := mem_ball_self hδ
  -- primitive of `Z'/Z`
  have hq : DifferentiableOn ℂ (fun z => deriv Z z / Z z) (ball (c : ℂ) δ) :=
    (hd.differentiableOn.deriv isOpen_ball).div hd.differentiableOn hz
  obtain ⟨F, hF⟩ := hq.isExactOn_ball
  -- `Z e^{-F}` is constant
  have hH : ∀ z ∈ ball (c : ℂ) δ, HasDerivAt (fun z => Z z * cexp (-F z)) 0 z := by
    intro z hzb
    have h1 := (hd z).hasDerivAt
    have h2 := ((hF z hzb).neg).cexp
    have h3 : HasDerivAt (fun z => Z z * cexp (-F z))
        (deriv Z z * cexp (-F z) + Z z * (cexp (-F z) * -(deriv Z z / Z z))) z := h1.mul h2
    have hne := hz z hzb
    have e : deriv Z z * cexp (-F z) + Z z * (cexp (-F z) * -(deriv Z z / Z z)) = 0 := by
      field_simp; ring
    rw [e] at h3; exact h3
  have hconst : ∀ z ∈ ball (c : ℂ) δ, Z z * cexp (-F z) = Z c * cexp (-F c) := fun z hzb =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun w hw => (hH w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hH w hw).deriv) hzb hcm
  set g : ℂ → ℂ := fun z => F z - F c + (Real.log r : ℂ) with hg
  have hgd : DifferentiableOn ℂ g (ball (c : ℂ) δ) := fun z hzb =>
    (((hF z hzb).differentiableAt.sub_const _).add_const _).differentiableWithinAt
  have hexp : ∀ z ∈ ball (c : ℂ) δ, cexp (g z) = Z z := by
    intro z hzb
    have h1 := hconst z hzb
    have h2 : Z z = Z c * cexp (-F c) * cexp (F z) := by
      rw [← h1, mul_assoc, ← Complex.exp_add]; simp
    rw [h2, hg]
    simp only
    rw [Complex.exp_add, Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log hr0, hcr,
      Complex.exp_neg]
    field_simp
  refine ⟨g, hgd, hexp, ?_⟩
  -- real part bound
  have hre : ∀ z ∈ ball (c : ℂ) δ, (g z).re ≤ K * δ := by
    intro z hzb
    have h1 : Real.exp (g z).re = ‖Z z‖ := by rw [← Complex.norm_exp, hexp z hzb]
    have h2 := hub z
    rw [← h1, Real.exp_le_exp] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    have h3 : |(z - (c : ℂ)).re| ≤ ‖z - (c : ℂ)‖ := Complex.abs_re_le_norm _
    have h4 : ‖z - (c : ℂ)‖ < δ := by rwa [mem_ball_iff_norm] at hzb
    have h5 : (z - (c : ℂ)).re = z.re - c := by simp
    rw [h5] at h3
    have := (abs_le.1 h3).1
    exact max_le hδ.le (by linarith)
  have hgc : ‖g c‖ ≤ K * c := by
    have : g c = (Real.log r : ℂ) := by simp [hg]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor
    · have := Real.log_le_log (Real.exp_pos _) hlow
      rw [Real.log_exp] at this
      linarith
    · have := Real.log_nonpos hr0.le hup
      nlinarith
  intro z hzb
  set w : ℂ := z - c with hw
  have hwn : ‖w‖ < δ / 2 := by rwa [mem_ball_iff_norm] at hzb
  have hwb : w ∈ ball (0 : ℂ) δ := by rw [mem_ball_zero_iff]; linarith
  have hmap : ∀ u ∈ ball (0 : ℂ) δ, (c : ℂ) + u ∈ ball (c : ℂ) δ := fun u hu => by
    rw [mem_ball_iff_norm] at hu ⊢; simpa using hu
  have hBC := Complex.borelCaratheodory (f := fun u => g (c + u)) (M := K * δ) (R := δ) (z := w)
    (by positivity)
    (fun u hu => ((hgd.differentiableAt (isOpen_ball.mem_nhds (hmap u hu))).comp u
      ((differentiableAt_id).const_add _)).differentiableWithinAt)
    (fun u hu => hre _ (hmap u hu)) hδ hwb
  have e1 : (c : ℂ) + w = z := by rw [hw]; ring
  simp only [e1, add_zero] at hBC
  have hden : 0 < δ - ‖w‖ := by linarith
  have hw0 := norm_nonneg w
  have b1 : 2 * (K * δ) * ‖w‖ / (δ - ‖w‖) ≤ 2 * (K * δ) := by
    rw [div_le_iff₀ hden]
    have : 0 ≤ K * δ := by positivity
    nlinarith
  have b2 : ‖g c‖ * (δ + ‖w‖) / (δ - ‖w‖) ≤ 3 * (K * c) := by
    rw [div_le_iff₀ hden]
    have h0 := norm_nonneg (g c)
    nlinarith
  linarith

/-- **The analytic defect.** For two zero-free partition functions, `2 log Z₁ − log Z₂` extends
from the real axis to a holomorphic function on the disc, bounded linearly in the volume. -/
theorem exists_defect {Z₁ Z₂ : ℂ → ℂ} {K₁ K₂ c δ : ℝ} (h₁ : PF Z₁ K₁) (h₂ : PF Z₂ K₂)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hc : 0 ≤ c) (hδ : 0 < δ)
    (hz₁ : ∀ z ∈ ball (c : ℂ) δ, Z₁ z ≠ 0) (hz₂ : ∀ z ∈ ball (c : ℂ) δ, Z₂ z ≠ 0) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball (c : ℂ) (δ / 2)) ∧
      (∀ z ∈ ball (c : ℂ) (δ / 2), ‖f z‖ ≤ (2 * K₁ + K₂) * (2 * δ + 3 * c)) ∧
      ∀ t : ℝ, 0 ≤ t → (t : ℂ) ∈ ball (c : ℂ) (δ / 2) →
        f t = ((2 * Real.log (Z₁ t).re - Real.log (Z₂ t).re : ℝ) : ℂ) := by
  obtain ⟨g₁, hd₁, he₁, hb₁⟩ := exists_log h₁ hK₁ hc hδ hz₁
  obtain ⟨g₂, hd₂, he₂, hb₂⟩ := exists_log h₂ hK₂ hc hδ hz₂
  have hsub : ball (c : ℂ) (δ / 2) ⊆ ball (c : ℂ) δ := ball_subset_ball (by linarith)
  have hconj : ∀ z ∈ ball (c : ℂ) (δ / 2), conj z ∈ ball (c : ℂ) (δ / 2) := fun z hzb => by
    rw [mem_ball] at hzb ⊢
    have : dist (conj z) (c : ℂ) = dist (conj z) (conj (c : ℂ)) := by rw [Complex.conj_ofReal]
    rw [this, Complex.dist_conj_conj]; exact hzb
  set D : ℂ → ℂ := fun z => 2 * g₁ z - g₂ z with hD
  have hDd : ∀ z ∈ ball (c : ℂ) (δ / 2), DifferentiableAt ℂ D z := fun z hzb =>
    (((hd₁.differentiableAt (isOpen_ball.mem_nhds (hsub hzb))).const_mul 2).sub
      (hd₂.differentiableAt (isOpen_ball.mem_nhds (hsub hzb))))
  have hDb : ∀ z ∈ ball (c : ℂ) (δ / 2), ‖D z‖ ≤ (2 * K₁ + K₂) * (2 * δ + 3 * c) := by
    intro z hzb
    have := hb₁ z hzb
    have := hb₂ z hzb
    calc ‖D z‖ ≤ ‖2 * g₁ z‖ + ‖g₂ z‖ := norm_sub_le _ _
      _ = 2 * ‖g₁ z‖ + ‖g₂ z‖ := by rw [norm_mul]; simp
      _ ≤ (2 * K₁ + K₂) * (2 * δ + 3 * c) := by nlinarith
  refine ⟨fun z => (D z + (conj ∘ D ∘ conj) z) / 2, ?_, ?_, ?_⟩
  · intro z hzb
    have h1 : DifferentiableAt ℂ (conj ∘ D ∘ conj) z := by
      have := (hDd _ (hconj z hzb)).conj_conj
      simpa using this
    exact (((hDd z hzb).add h1).div_const 2).differentiableWithinAt
  · intro z hzb
    have h1 := hDb z hzb
    have h2 := hDb _ (hconj z hzb)
    have h3 : ‖(conj ∘ D ∘ conj) z‖ = ‖D (conj z)‖ := by simp
    rw [norm_div]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this, div_le_iff₀ (by norm_num)]
    calc ‖D z + (conj ∘ D ∘ conj) z‖ ≤ ‖D z‖ + ‖(conj ∘ D ∘ conj) z‖ := norm_add_le _ _
      _ ≤ (2 * K₁ + K₂) * (2 * δ + 3 * c) * 2 := by rw [h3]; linarith
  · intro t ht htb
    have hre : ∀ {Z : ℂ → ℂ} {K : ℝ} {g : ℂ → ℂ}, PF Z K → cexp (g t) = Z t →
        (g t).re = Real.log (Z t).re := by
      intro Z K g hP he
      obtain ⟨hcr, hlow, -⟩ := PF.real_pos hP ht
      have hr0 : 0 < (Z t).re := (Real.exp_pos _).trans_le hlow
      have : Real.exp (g t).re = (Z t).re := by
        rw [← Complex.norm_exp, he, hcr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
        · simp
        · simpa using hr0
      rw [← this, Real.log_exp]
    have r1 := hre h₁ (he₁ t (hsub htb))
    have r2 := hre h₂ (he₂ t (hsub htb))
    have hDre : (D t).re = 2 * Real.log (Z₁ t).re - Real.log (Z₂ t).re := by
      simp [hD, r1, r2]
    show (D t + (conj ∘ D ∘ conj) t) / 2 = _
    have : (conj ∘ D ∘ conj) (t : ℂ) = conj (D t) := by simp
    rw [this, Complex.add_conj, hDre]
    push_cast; ring

/-- **Propagation along the real axis.** -/
theorem chain {d : ℝ → ℝ} {β₁ R R' M s a₀ : ℝ} (hR : 0 < R) (hRR' : R < R')
    (ha : R / 32 ≤ a₀) (hs : 0 ≤ s)
    (hloc : ∀ c : ℝ, 0 ≤ c → c ≤ β₁ → ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball (c : ℂ) R') ∧
      (∀ z ∈ ball (c : ℂ) R', ‖f z‖ ≤ M) ∧
      ∀ t : ℝ, 0 ≤ t → (t : ℂ) ∈ ball (c : ℂ) R' → f t = (d t : ℂ))
    (h0 : ∀ t, 0 ≤ t → t ≤ a₀ → |d t| ≤ M * Real.exp (-s)) (k : ℕ) :
    ∀ t, 0 ≤ t → t ≤ β₁ → t ≤ a₀ + k * (R / 32) → |d t| ≤ M * Real.exp (3 - s / 4 ^ k) := by
  have hρ : 0 < R / 32 := by positivity
  induction k with
  | zero =>
    intro t ht ht1 ht2
    have hM : 0 ≤ M := by
      obtain ⟨f, -, hb, -⟩ := hloc 0 le_rfl (ht.trans ht1)
      exact (norm_nonneg _).trans (hb _ (mem_ball_self (hR.trans hRR')))
    refine (h0 t ht (by simpa using ht2)).trans (mul_le_mul_of_nonneg_left ?_ hM)
    exact Real.exp_le_exp.2 (by simp)
  | succ k ih =>
    intro t ht ht1 ht2
    have hM : 0 ≤ M := by
      obtain ⟨f, -, hb, -⟩ := hloc 0 le_rfl (ht.trans ht1)
      exact (norm_nonneg _).trans (hb _ (mem_ball_self (hR.trans hRR')))
    have h4 : (0 : ℝ) < 4 ^ k := by positivity
    have hstep : s / 4 ^ (k + 1) = s / 4 ^ k / 4 := by rw [pow_succ]; field_simp
    have hmono : s / 4 ^ (k + 1) ≤ s / 4 ^ k := by
      rw [hstep]; have : 0 ≤ s / 4 ^ k := by positivity
      linarith
    rcases le_or_gt t (a₀ + k * (R / 32)) with hle | hgt
    · exact (ih t ht ht1 hle).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hM)
    · set c : ℝ := a₀ + k * (R / 32) with hc
      have hk0 : (0 : ℝ) ≤ k * (R / 32) := by positivity
      have hc0 : 0 ≤ c := by rw [hc]; linarith
      obtain ⟨f, hfd, hfb, hfr⟩ := hloc c hc0 (hgt.le.trans ht1)
      have hin : ∀ u : ℝ, |u - c| ≤ R / 32 → (u : ℂ) ∈ ball (c : ℂ) R' := fun u hu => by
        rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        linarith
      have hε : ∀ u : ℝ, c - R / 32 ≤ u → u ≤ c →
          ‖f u‖ ≤ M * Real.exp (-(s / 4 ^ k - 3)) := by
        intro u hu1 hu2
        have hu0 : 0 ≤ u := by rw [hc] at hu1; linarith
        rw [hfr u hu0 (hin u (by rw [abs_le]; constructor <;> linarith)), Complex.norm_real,
          Real.norm_eq_abs]
        have := ih u hu0 (hu2.trans (hgt.le.trans ht1)) hu2
        rwa [show -(s / 4 ^ k - 3) = 3 - s / 4 ^ k by ring]
      have htc : |t - c| ≤ R / 32 := by
        rw [abs_le]; push_cast at ht2; constructor <;> linarith
      have hmain := interval_to_disc hR hRR' hfd hfb hε (t : ℂ) (by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact htc)
      rw [hfr t ht (hin t htc), Complex.norm_real, Real.norm_eq_abs] at hmain
      refine hmain.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM)
      rw [hstep]; linarith

end YangMills.TrackY

#print axioms YangMills.TrackY.exists_defect
#print axioms YangMills.TrackY.chain
