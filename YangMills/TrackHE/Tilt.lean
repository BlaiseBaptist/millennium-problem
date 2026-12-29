import YangMills.TrackCA.Sens
import YangMills.TrackC.Tilt

/-!
# Track HE, part 1: the one-link law with a tilt that is not linear

The law `∝ exp (⟨a, u⟩ + g u) dσ` on `S³`, with `|a| ≤ 2` and a continuous `g` that oscillates by at most `Ω`. Track CA has `g = 0`:
the mean of a chordal 1-Lipschitz function moves by at most `|b - a| / 4`.

* `cov_tilt`: with the tilt the constant is `CC Ω = 1/4 + 3η/4 + η²/2`, `η = (e^Ω - 1)/2`.
* `sens_tilt`: changing `g` too costs its sup distance.
-/

set_option autoImplicit false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackHE

open TrackD hiding sens cov_lip link_infl
open TrackCA TrackC

/-- Half the relative spread of a tilt that oscillates by `Ω`. -/
def eta (Ω : ℝ) : ℝ := (Real.exp Ω - 1) / 2

/-- The constant that replaces `1/4`. -/
def CC (Ω : ℝ) : ℝ := 1 / 4 + 3 / 4 * eta Ω + eta Ω ^ 2 / 2

theorem eta_nonneg {Ω : ℝ} (h : 0 ≤ Ω) : 0 ≤ eta Ω := by
  have := Real.one_le_exp h; unfold eta; linarith

theorem CC_pos {Ω : ℝ} (h : 0 ≤ Ω) : 0 < CC Ω := by
  have := eta_nonneg h; unfold CC; positivity

theorem CC_mono {Ω Ω' : ℝ} (h0 : 0 ≤ Ω) (h : Ω ≤ Ω') : CC Ω ≤ CC Ω' := by
  have h1 := eta_nonneg h0
  have h2 : eta Ω ≤ eta Ω' := by have := Real.exp_le_exp.2 h; unfold eta; linarith
  have := pow_le_pow_left₀ h1 h2 2
  unfold CC; linarith

theorem lip_inner {e : ℍ[ℝ]} (he : ‖e‖ = 1) : Lip1 fun U => ⟪e, qt U⟫_ℝ := fun s t => by
  rw [← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [he, one_mul]; rfl

set_option maxHeartbeats 1000000 in
/-- The covariance bound for a weight `1 ≤ w ≤ 1 + 2η`. -/
theorem cov_weight {f w : S2 → ℝ} (hf : Lip1 f) {e a : ℍ[ℝ]} (he : ‖e‖ = 1) (ha : ‖a‖ ^ 2 ≤ 4) (cw : Continuous w) {η : ℝ}
    (h0 : 0 ≤ η) (h1 : ∀ s, 1 ≤ w s) (h2 : ∀ s, w s ≤ 1 + 2 * η) :
    |vN a (fun U => f U * w U * ⟪e, qt U⟫_ℝ) * vN a w - vN a (fun U => f U * w U) * vN a (fun U => w U * ⟪e, qt U⟫_ℝ)|
      ≤ (1 / 4 + 3 / 4 * η + η ^ 2 / 2) * vN a w ^ 2 := by
  have cq := continuous_qt
  have cf := hf.continuous
  set l : S2 → ℝ := fun U => ⟪e, qt U⟫_ℝ with hl
  have cl : Continuous l := by fun_prop
  set Z := vN a fun _ => (1 : ℝ) with hZ
  have hZ0 : 0 < Z := Z_pos a
  set mf := vN a f / Z with hmf
  set ml := vN a l / Z with hml
  have ef : vN a f = mf * Z := by rw [hmf]; field_simp
  have el : vN a l = ml * Z := by rw [hml]; field_simp
  set F : S2 → ℝ := fun U => f U + -mf with hF
  set G : S2 → ℝ := fun U => l U + -ml with hG
  have cF : Continuous F := by fun_prop
  have cG : Continuous G := by fun_prop
  have nF : vN a F = 0 := by rw [hF, vN_add cf continuous_const, vN_const, ef]; ring
  have nG : vN a G = 0 := by rw [hG, vN_add cl continuous_const, vN_const, el]; ring
  have expand : ∀ {p q : S2 → ℝ} (_ : Continuous p) (_ : Continuous q) (x y : ℝ),
      vN a (fun U => (p U + -x) * (q U + -y)) = vN a (fun U => p U * q U) - y * vN a p - x * vN a q + x * y * Z := by
    intro p q cp cq x y
    have e1 : (fun U => (p U + -x) * (q U + -y)) =
        fun U => ((p U * q U + (-y) * p U) + (-x) * q U) + (x * y) * 1 := by funext U; ring
    rw [e1, vN_add (by fun_prop) (by fun_prop), vN_add (by fun_prop) (by fun_prop), vN_add (by fun_prop) (by fun_prop),
      vN_smul, vN_smul, vN_smul]
    ring
  -- second moments under the law without tilt
  have cFG : |vN a fun U => F U * G U| ≤ Z / 4 := by
    have h := cov_lip hf he ha
    rw [← hZ] at h
    have e1 : (vN a fun U => F U * G U) * Z = vN a (fun U => f U * l U) * Z - vN a f * vN a l := by
      rw [hF, hG, expand cf cl, ef, el]; ring
    have h3 : |vN a fun U => F U * G U| * Z ≤ Z / 4 * Z := by
      rw [← abs_of_pos hZ0, ← abs_mul, e1, abs_of_pos hZ0]; refine h.trans (le_of_eq ?_); ring
    exact le_of_mul_le_mul_right h3 hZ0
  have vG : vN a (fun U => G U ^ 2) ≤ Z / 4 := by
    have h := cov_lip (lip_inner he) he ha
    rw [← hZ] at h
    have e1 : vN a (fun U => G U ^ 2) * Z = vN a (fun U => l U * l U) * Z - vN a l * vN a l := by
      have : (fun U => G U ^ 2) = fun U => (l U + -ml) * (l U + -ml) := by funext U; simp only [hG]; ring
      rw [this, expand cl cl, el]; ring
    have h3 : vN a (fun U => G U ^ 2) * Z ≤ Z / 4 * Z := by
      rw [e1]; refine (le_abs_self _).trans (h.trans (le_of_eq ?_)); ring
    exact le_of_mul_le_mul_right h3 hZ0
  have vF : vN a (fun U => F U ^ 2) ≤ Z := by
    obtain ⟨f0, hf0⟩ := exists_mid hf
    have e1 : vN a (fun U => F U ^ 2) = vN a (fun U => (f U + -f0) * (f U + -f0)) - (mf - f0) ^ 2 * Z := by
      have : (fun U => F U ^ 2) = fun U => (f U + -mf) * (f U + -mf) := by funext U; simp only [hF]; ring
      rw [this, expand cf cf, expand cf cf, ef]; ring
    have e2 : vN a (fun U => (f U + -f0) * (f U + -f0)) ≤ Z := vN_mono (by fun_prop) continuous_const fun U => by
      have := abs_le.1 (hf0 U); nlinarith [this.1, this.2]
    rw [e1]; nlinarith [mul_nonneg (sq_nonneg (mf - f0)) hZ0.le]
  -- the tilt around its middle
  set v : S2 → ℝ := fun U => w U + -(1 + η) with hv
  have cv : Continuous v := by fun_prop
  have hv1 : ∀ U, |v U| ≤ η := fun U => by
    have a1 := h1 U; have a2 := h2 U
    simp only [hv]; rw [abs_le]; constructor <;> linarith
  have tilt : ∀ {p : S2 → ℝ} (_ : Continuous p), vN a (fun U => p U * w U) = (1 + η) * vN a p + vN a (fun U => p U * v U) := by
    intro p cp
    have : (fun U => p U * w U) = fun U => (1 + η) * p U + p U * v U := by funext U; simp only [hv]; ring
    rw [this, vN_add (by fun_prop) (by fun_prop), vN_smul]
  have bd : ∀ {p q : S2 → ℝ} (_ : Continuous p) (_ : Continuous q), (∀ U, |p U| ≤ q U) →
      |vN a fun U => p U * v U| ≤ η * vN a q := by
    intro p q cp cq hpq
    rw [← vN_smul]
    refine vN_abs_le (by fun_prop) (by fun_prop) fun U => ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul (hv1 U) (hpq U) (abs_nonneg _) h0
  have b1 : |vN a fun U => F U * G U * v U| ≤ η * (Z / 2) := by
    refine (bd (q := fun U => 1 / 4 * F U ^ 2 + G U ^ 2) (by fun_prop) (by fun_prop) fun U => ?_).trans
      (mul_le_mul_of_nonneg_left ?_ h0)
    · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (F U / 2 + G U), sq_nonneg (F U / 2 - G U)]
    · rw [vN_add (by fun_prop) (by fun_prop), vN_smul]; linarith
  have b2 : |vN a fun U => F U * v U| ≤ η * Z := by
    refine (bd (q := fun U => 1 / 2 * F U ^ 2 + 1 / 2 * 1) (by fun_prop) (by fun_prop) fun U => ?_).trans
      (mul_le_mul_of_nonneg_left ?_ h0)
    · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (F U + 1), sq_nonneg (F U - 1)]
    · rw [vN_add (by fun_prop) (by fun_prop), vN_smul, vN_smul]; linarith
  have b3 : |vN a fun U => G U * v U| ≤ η * (Z / 2) := by
    refine (bd (q := fun U => G U ^ 2 + 1 / 4 * 1) (by fun_prop) (by fun_prop) fun U => ?_).trans
      (mul_le_mul_of_nonneg_left ?_ h0)
    · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (G U + 1 / 2), sq_nonneg (G U - 1 / 2)]
    · rw [vN_add (by fun_prop) (by fun_prop), vN_smul]; linarith
  set W := vN a w with hW
  have hWZ : Z ≤ W := vN_mono continuous_const cw h1
  -- the covariance does not see the means
  have e1 : vN a (fun U => f U * w U * l U) * W - vN a (fun U => f U * w U) * vN a (fun U => w U * l U)
      = vN a (fun U => F U * G U * w U) * W - vN a (fun U => F U * w U) * vN a (fun U => G U * w U) := by
    have i1 : (fun U => F U * G U * w U) =
        fun U => ((f U * w U * l U + (-ml) * (f U * w U)) + (-mf) * (w U * l U)) + (mf * ml) * w U := by
      funext U; simp only [hF, hG]; ring
    have i2 : (fun U => F U * w U) = fun U => f U * w U + (-mf) * w U := by funext U; simp only [hF]; ring
    have i3 : (fun U => G U * w U) = fun U => w U * l U + (-ml) * w U := by funext U; simp only [hG]; ring
    rw [i1, i2, i3, vN_add (by fun_prop) (by fun_prop), vN_add (by fun_prop) (by fun_prop), vN_add (by fun_prop) (by fun_prop),
      vN_add (by fun_prop) (by fun_prop), vN_add (by fun_prop) (by fun_prop), vN_smul, vN_smul, vN_smul, vN_smul, vN_smul]
    ring
  have t2 := tilt cF
  have t3 := tilt cG
  rw [nF, mul_zero, zero_add] at t2
  rw [nG, mul_zero, zero_add] at t3
  rw [e1, tilt (p := fun U => F U * G U) (by fun_prop), t2, t3]
  set A := vN a fun U => F U * G U
  set A' := vN a fun U => F U * G U * v U
  set P := vN a fun U => F U * v U
  set Q := vN a fun U => G U * v U
  have hW0 : 0 < W := hZ0.trans_le hWZ
  have c1 : |((1 + η) * A + A') * W| ≤ ((1 + η) * (Z / 4) + η * (Z / 2)) * W := by
    rw [abs_mul, abs_of_pos hW0]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ b1)) hW0.le
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + η)]
    exact mul_le_mul_of_nonneg_left cFG (by linarith)
  have c2 : |P * Q| ≤ η * Z * (η * (Z / 2)) := by
    rw [abs_mul]; exact mul_le_mul b2 b3 (abs_nonneg _) (by positivity)
  refine (abs_sub _ _).trans ((add_le_add c1 c2).trans ?_)
  have d1 : Z * W ≤ W ^ 2 := by nlinarith
  have d2 : Z * Z ≤ W ^ 2 := by nlinarith
  have g1 : 0 ≤ 1 / 4 + 3 / 4 * η := by linarith
  have m1 := mul_le_mul_of_nonneg_left d1 g1
  have m2 := mul_le_mul_of_nonneg_left d2 (by positivity : 0 ≤ η ^ 2 / 2)
  calc _ = (1 / 4 + 3 / 4 * η) * (Z * W) + η ^ 2 / 2 * (Z * Z) := by ring
    _ ≤ (1 / 4 + 3 / 4 * η) * W ^ 2 + η ^ 2 / 2 * W ^ 2 := add_le_add m1 m2
    _ = _ := by ring

/-- **The covariance bound under a tilt that oscillates by `Ω`.** -/
theorem cov_tilt {f g : S2 → ℝ} (hf : Lip1 f) {e a : ℍ[ℝ]} (he : ‖e‖ = 1) (ha : ‖a‖ ^ 2 ≤ 4) (cg : Continuous g) {Ω : ℝ}
    (hg : ∀ s s', g s - g s' ≤ Ω) :
    |vN a (fun U => f U * Real.exp (g U) * ⟪e, qt U⟫_ℝ) * vN a (fun U => Real.exp (g U))
        - vN a (fun U => f U * Real.exp (g U)) * vN a (fun U => Real.exp (g U) * ⟪e, qt U⟫_ℝ)|
      ≤ CC Ω * vN a (fun U => Real.exp (g U)) ^ 2 := by
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn (s := (Set.univ : Set S2)) ⟨1, trivial⟩ cg.continuousOn
  have h0 : 0 ≤ Ω := by simpa using hg 1 1
  set k := Real.exp (g p) with hk
  have hk0 : 0 < k := Real.exp_pos _
  set w : S2 → ℝ := fun U => Real.exp (g U - g p) with hw
  have ew : ∀ U, Real.exp (g U) = k * w U := fun U => by rw [hw, hk, ← Real.exp_add]; congr 1; ring
  have h := cov_weight hf he ha (w := w) (by fun_prop) (eta_nonneg h0)
    (fun s => Real.one_le_exp (sub_nonneg.2 (hp (Set.mem_univ s))))
    (fun s => by
      have := Real.exp_le_exp.2 (hg s p)
      simp only [hw]; unfold eta; linarith)
  have e1 : (fun U => f U * Real.exp (g U) * ⟪e, qt U⟫_ℝ) = fun U => k * (f U * w U * ⟪e, qt U⟫_ℝ) := by
    funext U; rw [ew]; ring
  have e2 : (fun U => Real.exp (g U)) = fun U => k * w U := funext ew
  have e3 : (fun U => f U * Real.exp (g U)) = fun U => k * (f U * w U) := by funext U; rw [ew]; ring
  have e4 : (fun U => Real.exp (g U) * ⟪e, qt U⟫_ℝ) = fun U => k * (w U * ⟪e, qt U⟫_ℝ) := by funext U; rw [ew]; ring
  rw [e1, e2, e3, e4, vN_smul, vN_smul, vN_smul, vN_smul]
  have e5 : ∀ A B C D : ℝ, k * A * (k * B) - k * C * (k * D) = k ^ 2 * (A * B - C * D) := fun _ _ _ _ => by ring
  rw [e5, abs_mul, abs_of_pos (by positivity : 0 < k ^ 2)]
  calc _ ≤ k ^ 2 * (CC Ω * vN a w ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- The mean of `f` under the law `∝ exp (⟨a, u⟩ + g u)`. -/
def mean (a : ℍ[ℝ]) (g f : S2 → ℝ) : ℝ := vN a (fun U => f U * Real.exp (g U)) / vN a fun U => Real.exp (g U)

theorem vN_exp_pos (a : ℍ[ℝ]) {g : S2 → ℝ} (cg : Continuous g) : 0 < vN a fun U => Real.exp (g U) := by
  have cq := continuous_qt
  have h : (vN a fun U => Real.exp (g U)) = ∫ U, Real.exp (g U + ⟪a, qt U⟫_ℝ) ∂sig := by
    unfold vN; simp only [Real.exp_add]
  rw [h]
  exact integral_exp_pos (intg (by fun_prop))

/-- Moving the linear part. -/
theorem sens_lin {f g : S2 → ℝ} (hf : Lip1 f) (cg : Continuous g) {Ω : ℝ} (hg : ∀ s s', g s - g s' ≤ Ω) {a b : ℍ[ℝ]}
    (ha : ‖a‖ ^ 2 ≤ 4) (hb : ‖b‖ ^ 2 ≤ 4) : |mean b g f - mean a g f| ≤ CC Ω * ‖b - a‖ := by
  have cq := continuous_qt
  have cf := hf.continuous
  rcases eq_or_ne b a with rfl | hne
  · simp
  set w := b - a with hw
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set e := ‖w‖⁻¹ • w with he
  have he1 : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
  have hwe : ∀ U : S2, ⟪w, qt U⟫_ℝ = ‖w‖ * ⟪e, qt U⟫_ℝ := by
    intro U; rw [he, inner_smul_left]; simp; field_simp
  have hcv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖a + t • w‖ ^ 2 ≤ 4 := by
    intro t ht
    have e1 : a + t • w = (1 - t) • a + t • b := by rw [hw, smul_sub, sub_smul, one_smul]; abel
    have h1 : ‖a + t • w‖ ≤ (1 - t) * ‖a‖ + t * ‖b‖ := by
      rw [e1]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
    have ha' : ‖a‖ ≤ 2 := by nlinarith [norm_nonneg a]
    have hb' : ‖b‖ ≤ 2 := by nlinarith [norm_nonneg b]
    have h2 : ‖a + t • w‖ ≤ 2 := by nlinarith [ht.1, ht.2]
    nlinarith [norm_nonneg (a + t • w)]
  let E' : ℝ → ℝ := fun t => ((vN (a + t • w) fun U => f U * Real.exp (g U) * ⟪w, qt U⟫_ℝ)
      * (vN (a + t • w) fun U => Real.exp (g U)) - vN (a + t • w) (fun U => f U * Real.exp (g U))
        * (vN (a + t • w) fun U => Real.exp (g U) * ⟪w, qt U⟫_ℝ)) / (vN (a + t • w) fun U => Real.exp (g U)) ^ 2
  have hE : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => mean (a + t • w) g f) (E' t) (Set.Icc 0 1) t :=
    fun t _ => ((hasDerivAt_vN a w (cf.mul cg.rexp) t).div (hasDerivAt_vN a w cg.rexp t)
      (vN_exp_pos _ cg).ne').hasDerivWithinAt
  have hB : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖E' t‖ ≤ CC Ω * ‖w‖ := by
    intro t ht
    have hZ := vN_exp_pos (a + t • w) cg
    have h1 := cov_tilt hf he1 (hcv t ⟨ht.1, ht.2.le⟩) cg hg
    have e1 : (vN (a + t • w) fun U => f U * Real.exp (g U) * ⟪w, qt U⟫_ℝ)
        = ‖w‖ * vN (a + t • w) fun U => f U * Real.exp (g U) * ⟪e, qt U⟫_ℝ := by
      rw [← vN_smul]; congr 1; funext U; rw [hwe]; ring
    have e2 : (vN (a + t • w) fun U => Real.exp (g U) * ⟪w, qt U⟫_ℝ)
        = ‖w‖ * vN (a + t • w) fun U => Real.exp (g U) * ⟪e, qt U⟫_ℝ := by
      rw [← vN_smul]; congr 1; funext U; rw [hwe]; ring
    simp only [E', e1, e2]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hZ 2), div_le_iff₀ (pow_pos hZ 2)]
    have e3 : ∀ A Z M X : ℝ, ‖w‖ * A * Z - M * (‖w‖ * X) = ‖w‖ * (A * Z - M * X) := fun _ _ _ _ => by ring
    rw [e3, abs_mul, abs_of_pos hw0]
    calc _ ≤ ‖w‖ * _ := mul_le_mul_of_nonneg_left h1 hw0.le
      _ = _ := by ring
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' hE hB
  simp only [one_smul, zero_smul, add_zero, Real.norm_eq_abs] at key
  rwa [show a + w = b by rw [hw]; abel] at key

theorem tanh_le_self {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => y * Real.cosh y - Real.sinh y) (y * Real.sinh y) y := fun y =>
    (((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)).congr_deriv (by ring)
  have hm : MonotoneOn (fun y => y * Real.cosh y - Real.sinh y) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => by
        rw [interior_Ici] at hy
        rw [(hd y).deriv]
        exact mul_nonneg (le_of_lt hy) (Real.sinh_nonneg_iff.2 (le_of_lt hy))
  have h := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp at h
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos x)]
  exact h

/-- Moving the tilt by at most `D` in sup norm. -/
theorem sens_g {f g₁ g₂ : S2 → ℝ} (hf : Lip1 f) (c₁ : Continuous g₁) (c₂ : Continuous g₂) {D : ℝ}
    (hD : ∀ s, |g₂ s - g₁ s| ≤ D) (a : ℍ[ℝ]) : |mean a g₂ f - mean a g₁ f| ≤ D := by
  have cq := continuous_qt
  have cf := hf.continuous
  obtain ⟨f0, hf0⟩ := exists_mid hf
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 1)
  let V : (S2 → ℝ) → S2 → ℝ := fun g s => -(g s + ⟪a, qt s⟫_ℝ)
  let k : (S2 → ℝ) → S2 → ℝ := fun g s => Real.exp (-V g s) / ∫ r, Real.exp (-V g r) ∂sig
  have cV : ∀ g, Continuous g → Continuous (V g) := fun g cg => by fun_prop
  have e : ∀ g, Continuous g → mean a g f = f0 + ∫ s, (f s - f0) * k g s ∂sig ∧ Continuous (k g) := by
    intro g cg
    have hc := cV g cg
    have ck : Continuous (k g) := hc.neg.rexp.div_const _
    refine ⟨?_, ck⟩
    have hZ : (vN a fun U => Real.exp (g U)) = ∫ r, Real.exp (-V g r) ∂sig := by
      unfold vN; simp only [V, neg_neg, Real.exp_add]
    have hp := vN_exp_pos a cg
    have e1 : ∫ s, k g s ∂sig = 1 := by
      simp only [k]; rw [integral_div, ← hZ, div_self hp.ne']
    have e2 : mean a g f = ∫ s, f s * k g s ∂sig := by
      unfold mean
      rw [hZ, vN, ← integral_div]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      simp only [k, V, neg_neg, Real.exp_add]; ring
    have e3 : ∫ s, (f s - f0) * k g s ∂sig = (∫ s, f s * k g s ∂sig) - f0 * ∫ s, k g s ∂sig := by
      rw [← integral_const_mul, ← integral_sub (intg (by fun_prop)) (intg (by fun_prop))]
      congr 1; funext s; ring
    rw [e3, e1, e2]; ring
  obtain ⟨e1, k1⟩ := e g₁ c₁
  obtain ⟨e2, k2⟩ := e g₂ c₂
  have tv := tv_tilt_tanh sig (cV g₁ c₁) (cV g₂ c₂) (ω := 2 * D) (by positivity) fun s s' => by
    have a1 := abs_le.1 (hD s); have a2 := abs_le.1 (hD s')
    simp only [V]; linarith
  have ht : 2 * Real.tanh (2 * D / 4) ≤ D := by
    have := tanh_le_self (show 0 ≤ 2 * D / 4 by positivity); linarith
  rw [e1, e2, add_sub_add_left_eq_sub, ← integral_sub (intg (by fun_prop)) (intg (by fun_prop))]
  refine abs_integral_le_integral_abs.trans (le_trans ?_ (tv.trans ht))
  refine integral_mono (intg (by fun_prop)) (intg (k1.sub k2).abs) fun s => ?_
  show |(f s - f0) * k g₂ s - (f s - f0) * k g₁ s| ≤ |k g₁ s - k g₂ s|
  rw [← mul_sub, abs_mul, abs_sub_comm (k g₂ s)]
  exact mul_le_of_le_one_left (abs_nonneg _) (hf0 s)

/-- **Sensitivity of the one-link law**, linear part and tilt. -/
theorem sens_tilt {f g₁ g₂ : S2 → ℝ} (hf : Lip1 f) (c₁ : Continuous g₁) (c₂ : Continuous g₂) {Ω D : ℝ}
    (hg : ∀ s s', g₁ s - g₁ s' ≤ Ω) (hD : ∀ s, |g₂ s - g₁ s| ≤ D) {a b : ℍ[ℝ]} (ha : ‖a‖ ^ 2 ≤ 4) (hb : ‖b‖ ^ 2 ≤ 4) :
    |mean b g₂ f - mean a g₁ f| ≤ CC Ω * ‖b - a‖ + D := by
  have h1 := sens_lin hf c₁ hg ha hb
  have h2 := sens_g hf c₁ c₂ hD b
  have h3 := abs_sub_le (mean b g₂ f) (mean b g₁ f) (mean a g₁ f)
  linarith

end YangMills.TrackHE

#print axioms YangMills.TrackHE.sens_tilt
