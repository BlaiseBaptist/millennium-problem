import YangMills.TrackMM.Poin
import YangMills.TrackMM.CovR

/-!
# Track MM (4): the density of one D-link, and the influence between D-links

`dens`: with the B- and C-links integrated out, the density of the D-link `i` is at most `exp(ℓπ/2)` times
its mean, where `ℓ = ell i` bounds the derivative of its logarithm along great circles.
`Cv_lip2`: so the covariance of two Lipschitz functions of that link has the constant
`cv ℓ = 5π²/96 · exp(ℓπ/2)` in place of 1. `infl2` is the influence bound with this constant.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackMM

open TrackD TrackSD TrackBK Dob

section gen

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Slope of a log partition function along a circle. -/
theorem log_slope {V A B : (I → S2) → ℝ} (cV : Continuous V) (cA : Continuous A) (cB : Continuous B) {l : ℝ}
    (h : ∀ τ : ℝ, |Ex (fun x => V x + (Real.cos τ * A x + Real.sin τ * B x))
      (fun x => -Real.sin τ * A x + Real.cos τ * B x)| ≤ l) {α : ℝ} (hα : 0 ≤ α) :
    Real.log (∫ x, Real.exp (V x + A x) ∂(piS I)) - l * α
      ≤ Real.log (∫ x, Real.exp (V x + (Real.cos α * A x + Real.sin α * B x)) ∂(piS I)) := by
  set E : ℝ → (I → S2) → ℝ := fun τ x => V x + (Real.cos τ * A x + Real.sin τ * B x) with hE
  set D : ℝ → (I → S2) → ℝ := fun τ x => -Real.sin τ * A x + Real.cos τ * B x with hD
  have cE2 : Continuous fun p : ℝ × (I → S2) => E p.1 p.2 := by
    have := cV.comp (continuous_snd (X := ℝ)); have := cA.comp (continuous_snd (X := ℝ))
    have := cB.comp (continuous_snd (X := ℝ))
    simp only [hE]; fun_prop
  have cD2 : Continuous fun p : ℝ × (I → S2) => D p.1 p.2 := by
    have := cA.comp (continuous_snd (X := ℝ)); have := cB.comp (continuous_snd (X := ℝ))
    simp only [hD]; fun_prop
  have cE : ∀ τ, Continuous (E τ) := fun τ => by simp only [hE]; fun_prop
  have dE : ∀ x τ, HasDerivAt (fun τ => Real.exp (E τ x)) (D τ x * Real.exp (E τ x)) τ := by
    intro x τ
    have h1 := (((Real.hasDerivAt_cos τ).mul_const (A x)).add ((Real.hasDerivAt_sin τ).mul_const (B x))).const_add (V x)
    have h2 := h1.exp
    rw [mul_comm] at h2
    exact h2
  have dZ := fun τ => hasDerivAt_int (f := fun τ x => Real.exp (E τ x)) (g := fun τ x => D τ x * Real.exp (E τ x))
    (cD2.mul cE2.rexp) (fun τ => (cE τ).rexp) dE τ
  have pZ : ∀ τ, 0 < ∫ x, Real.exp (E τ x) ∂(piS I) := fun τ => pf_pos (cE τ)
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun τ => Real.log (∫ x, Real.exp (E τ x) ∂(piS I)))
    (C := l) (a := 0) (b := α) (fun τ _ => ((dZ τ).log (pZ τ).ne').hasDerivWithinAt)
    (fun τ _ => by rw [Real.norm_eq_abs]; exact h τ) α ⟨hα, le_rfl⟩
  rw [Real.norm_eq_abs] at key
  have k := (abs_le.1 key).1
  have e0 : E 0 = fun x => V x + A x := by funext x; simp [hE]
  simp only [e0] at k
  linarith

/-- A positive function whose logarithm has slope at most `l` is at most `exp(lπ/2)` times its mean. -/
theorem le_mean {ζ : S2 → ℝ} (cζ : Continuous ζ) (pζ : ∀ s, 0 < ζ s) {l : ℝ}
    (h : ∀ s t, Real.log (ζ s) - l * Real.arccos ⟪qt s, qt t⟫_ℝ ≤ Real.log (ζ t)) (s : S2) :
    ζ s ≤ Real.exp (l * Real.pi / 2) * ∫ t, ζ t ∂sig := by
  have cm : Continuous fun t : S2 => ζ (mI * t) := by fun_prop
  have h1 : ∀ t, 2 * (Real.exp (-(l * Real.pi / 2)) * ζ s) ≤ ζ t + ζ (mI * t) := by
    intro t
    have a1 := h s t
    have a2 := h s (mI * t)
    rw [qt_mI, inner_neg_right, Real.arccos_neg] at a2
    set u := Real.log (ζ t); set v := Real.log (ζ (mI * t))
    have e1 : ζ t = Real.exp (u / 2) ^ 2 := by
      rw [← Real.exp_nat_mul, show ((2:ℕ):ℝ) * (u / 2) = u by push_cast; ring, Real.exp_log (pζ t)]
    have e2 : ζ (mI * t) = Real.exp (v / 2) ^ 2 := by
      rw [← Real.exp_nat_mul, show ((2:ℕ):ℝ) * (v / 2) = v by push_cast; ring, Real.exp_log (pζ _)]
    have e3 : Real.exp (-(l * Real.pi / 2)) * ζ s = Real.exp (Real.log (ζ s) - l * Real.pi / 2) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (pζ s), mul_comm]
    have h3 : Real.exp (Real.log (ζ s) - l * Real.pi / 2) ≤ Real.exp (u / 2) * Real.exp (v / 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    rw [e1, e2, e3]
    nlinarith [sq_nonneg (Real.exp (u / 2) - Real.exp (v / 2))]
  have h2 : ∫ _t : S2, 2 * (Real.exp (-(l * Real.pi / 2)) * ζ s) ∂sig ≤ ∫ t, (ζ t + ζ (mI * t)) ∂sig :=
    integral_mono (μ := sig) (integrable_const _) ((intg cζ).add (intg cm)) h1
  rw [← iadd cζ cm, integral_mul_left_eq_self (μ := sig) ζ mI] at h2
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left (show Real.exp (-(l * Real.pi / 2)) * ζ s ≤ ∫ t, ζ t ∂sig by linarith)
    (Real.exp_pos (l * Real.pi / 2)).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h3

/-- The constant. -/
def cv (l : ℝ) : ℝ := 5 * Real.pi ^ 2 / 96 * Real.exp (l * Real.pi / 2)

theorem cv_nn (l : ℝ) : 0 ≤ cv l := by unfold cv; positivity

/-- **Covariance of two Lipschitz functions of one link**, from a bound of its density. -/
theorem Cv_lip2 {V : (I → S2) → ℝ} (hV : Continuous V) {i : I} {l : ℝ}
    (hd : ∀ φ : S2 → ℝ, Continuous φ → (∀ s, 0 ≤ φ s) →
      Ex V (fun x => φ (x i)) ≤ Real.exp (l * Real.pi / 2) * ∫ s, φ s ∂sig)
    {f g : S2 → ℝ} (hf : Continuous f) (hg : Continuous g) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfa : ∀ s t, |f s - f t| ≤ a * dq s t) (hgb : ∀ s t, |g s - g t| ≤ b * dq s t) :
    |Cv V (fun x => f (x i)) fun x => g (x i)| ≤ cv l * (a * b) := by
  have var : ∀ (h : S2 → ℝ) (L : ℝ), Continuous h → 0 ≤ L → (∀ s t, |h s - h t| ≤ L * dq s t) →
      0 ≤ Cv V (fun x => h (x i)) (fun x => h (x i)) ∧
      Cv V (fun x => h (x i)) (fun x => h (x i)) ≤ cv l * L ^ 2 := by
    intro h L ch hL hh
    have cH : Continuous fun x : I → S2 => h (x i) := by fun_prop
    have e : ∀ c : ℝ, Ex V (fun x => (h (x i) - c) ^ 2)
        = Cv V (fun x => h (x i)) (fun x => h (x i)) + (Ex V (fun x => h (x i)) - c) ^ 2 := by
      intro c
      rw [show (fun x : I → S2 => (h (x i) - c) ^ 2) = fun x => (h (x i) * h (x i) + -(2 * c) * h (x i)) + c ^ 2 by
        funext x; ring, Ex_add hV (cadd (cmul cH cH) (ccm _ cH)) continuous_const,
        Ex_add hV (cmul cH cH) (ccm _ cH), Ex_smul, Ex_const hV]
      unfold Cv; ring
    constructor
    · have h1 := e (Ex V fun x => h (x i))
      rw [sub_self, zero_pow two_ne_zero, add_zero] at h1
      rw [← h1, ← Ex_const hV 0]
      exact Ex_mono hV continuous_const (by fun_prop) fun x => sq_nonneg _
    · have h1 := e (∫ s, h s ∂sig)
      have h2 := hd (fun s => (h s - ∫ s, h s ∂sig) ^ 2) (by fun_prop) fun s => sq_nonneg _
      have h3 := mul_le_mul_of_nonneg_left (var_unif hL ch hh) (Real.exp_pos (l * Real.pi / 2)).le
      have h4 := sq_nonneg (Ex V (fun x => h (x i)) - ∫ s, h s ∂sig)
      unfold cv
      rw [h1] at h2; linarith
  have cF : Continuous fun x : I → S2 => f (x i) := by fun_prop
  have cG : Continuous fun x : I → S2 => g (x i) := by fun_prop
  have cst : ∀ (h k : S2 → ℝ), Continuous k → (∀ s t, |h s - h t| ≤ 0 * dq s t) →
      Cv V (fun x => h (x i)) (fun x => k (x i)) = 0 := by
    intro h k ck hh
    have : (fun x : I → S2 => h (x i)) = fun _ => h 1 := by
      funext x
      have := hh (x i) 1
      rw [zero_mul] at this
      exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
    unfold Cv
    have e2 : ∀ x : I → S2, h (x i) = h 1 := fun x => congrFun this x
    simp only [e2]
    rw [Ex_smul, Ex_const hV]; ring
  rcases ha.eq_or_lt with rfl | ha'
  · rw [cst f g hg hfa]; simp
  rcases hb.eq_or_lt with rfl | hb'
  · rw [TrackBK.Cv_comm, cst g f hf hgb]; simp
  have hab : 0 < a * b := mul_pos ha' hb'
  have lp : ∀ e : ℝ, |e| = 1 → ∀ s t, |(b * f s + e * a * g s) - (b * f t + e * a * g t)| ≤ (2 * (a * b)) * dq s t := by
    intro e he s t
    have h1 := mul_le_mul_of_nonneg_left (hfa s t) hb
    have h2 := mul_le_mul_of_nonneg_left (hgb s t) ha
    rw [show (b * f s + e * a * g s) - (b * f t + e * a * g t) = b * (f s - f t) + e * (a * (g s - g t)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul e, abs_mul a, he, abs_of_pos ha', abs_of_pos hb', one_mul]
    linarith
  have ex : ∀ e : ℝ, Cv V (fun x => b * f (x i) + e * a * g (x i)) (fun x => b * f (x i) + e * a * g (x i))
      = b ^ 2 * Cv V (fun x => f (x i)) (fun x => f (x i)) + 2 * e * (a * b) * Cv V (fun x => f (x i)) (fun x => g (x i))
        + e ^ 2 * a ^ 2 * Cv V (fun x => g (x i)) (fun x => g (x i)) := by
    intro e
    unfold Cv
    rw [show (fun x : I → S2 => (b * f (x i) + e * a * g (x i)) * (b * f (x i) + e * a * g (x i)))
        = fun x => (b ^ 2 * (f (x i) * f (x i)) + (2 * e * (a * b)) * (f (x i) * g (x i)))
          + (e ^ 2 * a ^ 2) * (g (x i) * g (x i)) by funext x; ring,
      Ex_add hV (cadd (ccm _ (cmul cF cF)) (ccm _ (cmul cF cG))) (ccm _ (cmul cG cG)),
      Ex_add hV (ccm _ (cmul cF cF)) (ccm _ (cmul cF cG)), Ex_add hV (ccm _ cF) (ccm _ cG)]
    simp only [Ex_smul]; ring
  have p := var _ _ (by fun_prop) (by positivity) (lp 1 (by norm_num))
  have n := var _ _ (by fun_prop) (by positivity) (lp (-1) (by norm_num))
  rw [ex] at p n
  have k1 : 4 * (a * b) * Cv V (fun x => f (x i)) (fun x => g (x i)) ≤ 4 * (a * b) * (cv l * (a * b)) := by
    nlinarith [p.2, n.1]
  have k2 : 4 * (a * b) * -Cv V (fun x => f (x i)) (fun x => g (x i)) ≤ 4 * (a * b) * (cv l * (a * b)) := by
    nlinarith [n.2, p.1]
  have h4 : 0 < 4 * (a * b) := by positivity
  exact abs_le'.2 ⟨le_of_mul_le_mul_left k1 h4, le_of_mul_le_mul_left k2 h4⟩

end gen

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P] {T : Tri I P}

theorem adj_opR (h : T.Ok) (p : P) (q : ℍ[ℝ]) :
    ContinuousLinearMap.adjoint (opR (h.bil p) q) = opR (h.bil' p) q := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro y x
  rw [opR_apply, opR_apply, ← h.adj]

theorem cf_cA (h : T.Ok) (β : ℝ) (q : P → ℍ[ℝ]) : Cf (cA h β q) := by
  rintro ⟨p, b⟩
  refine ⟨β * (β * ⟪q p, q p⟫_ℝ), fun u => ?_⟩
  cases b
  · have : dr (cA h β q) (p, false) = β • opR (h.bil' p) (q p) := by
      show ContinuousLinearMap.adjoint (β • opR (h.bil p) (q p)) = _
      rw [map_smulₛₗ (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := ℍ[ℝ]) (F := ℍ[ℝ])), adj_opR h]; rfl
    rw [this, smul_apply, inner_smul_left, inner_smul_right, opR_apply, BiN.inner (h.bil' p), norm_qt]
    simp
  · show ⟪(β • opR (h.bil p) (q p)) _, (β • opR (h.bil p) (q p)) _⟫_ℝ = _
    rw [smul_apply, inner_smul_left, inner_smul_right, opR_apply, BiN.inner (h.bil p), norm_qt]
    simp

/-- The partition function given the D-link `i`. -/
def ze (T : Tri I P) (d : P → I) (β : ℝ) (i : I) (q : P → ℍ[ℝ]) (v : ℍ[ℝ]) : ℝ :=
  ∫ x, Real.exp (T.pot β (upq d i v q) x) ∂(piS I)

theorem marg (h : T.Ok) {d : P → I} {β : ℝ} {i : I} (hi : i ∉ T.act) {q : P → ℍ[ℝ]} {φ : S2 → ℝ}
    (cφ : Continuous φ) : ∫ x, φ (x i) * Real.exp (Jp T d β i q x) ∂(piS I)
      = ∫ s, φ s * ze T d β i q (qt s) ∂sig := by
  have cV : Continuous (Jp T d β i q) := continuous_Jp h d β i q
  have cF : Continuous fun x : I → S2 => φ (x i) := by fun_prop
  have hbn : ∀ p, T.b p ∉ T.actᶜ := fun p => by simpa using T.b_act p
  have hcn : ∀ p, T.c p ∉ T.actᶜ := fun p => by simpa using T.c_act p
  have hin : i ∈ T.actᶜ := by simpa using hi
  rw [← integral_pw T.actᶜ (cmE cF cV)]
  have e : ∀ z : I → S2, ∫ x, φ (pw T.actᶜ z x i) * Real.exp (Jp T d β i q (pw T.actᶜ z x)) ∂(piS I)
      = φ (z i) * ze T d β i q (qt (z i)) := by
    intro z
    unfold ze Jp Tri.pot
    simp only [pw_mem hin, pw_notMem (hbn _), pw_notMem (hcn _)]
    rw [integral_const_mul]
  simp only [e]
  have hmp := measurePreserving_eval (fun _ : I => sig) i
  have cz : Continuous fun s : S2 => φ s * ze T d β i q (qt s) := by
    refine cφ.mul (continuous_int (f := fun (s : S2) x => Real.exp (T.pot β (upq d i (qt s) q) x)) ?_)
    have cq := continuous_qt
    refine Real.continuous_exp.comp ?_
    unfold Tri.pot
    refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
    have h1 : Continuous fun x : S2 × (I → S2) => qt (x.2 (T.b p)) := by fun_prop
    have h2 : Continuous fun x : S2 × (I → S2) => T.N p (qt (x.2 (T.c p))) (upq d i (qt x.1) q p) := by
      have h3 : Continuous fun x : S2 × (I → S2) => (qt (x.2 (T.c p)), upq d i (qt x.1) q p) := by
        unfold upq; split_ifs <;> fun_prop
      exact (h.bil p).cont.comp h3
    fun_prop
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable cz.aestronglyMeasurable]

section infl

variable (h : T.Ok) {d : P → I} {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β * 6 / 4 < 1)
  (hdeg : ∀ i, ((nt h).out i).card ≤ 6) {T0 : I → I → ℝ} {W : P × Bool → I → ℝ} (hT : TW (nt h) β T0 W)
include hβ hβ1 hdeg hT

/-- The slope of the log density of the D-link `i`. -/
def ell (h : T.Ok) (d : P → I) (β : ℝ) (W : P × Bool → I → ℝ) (i : I) : ℝ :=
  β * ∑ p, mk d i p * (β / 4 * ∑ e ∈ ((nt h).out ((nt h).b p)).erase (p, true), W e ((nt h).c p))

theorem slope {i : I} {q : P → ℍ[ℝ]} (hq : ∀ p, ‖q p‖ ≤ 1) {u v : ℍ[ℝ]} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (huv : ⟪u, v⟫_ℝ = 0) :
    |Ex (T.pot β (upq d i v q)) (fun x => β * (nt h).En (Lk h d i u) x)| ≤ ell h d β W i := by
  rw [Ex_smul, abs_mul, abs_of_nonneg hβ]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  rw [pot_En h, show (nt h).En (Lk h d i u) = fun y => ∑ p, bf ((nt h).b p) ((nt h).c p) (Lk h d i u p) y from rfl,
    Ex_sum (continuous_En _ _) _ fun p => continuous_bf _ _ _]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  unfold mk
  split_ifs with hp
  · have hL : Lk h d i u p = opR (h.bil p) u := if_pos hp
    rw [hL]
    exact mean_edge (N := nt h) hβ hβ1 hdeg hT (norm_cA h hβ (upq_le (d := d) (k := i) hv hq)) (p, true)
      (O := opR (h.bil p) u) (M := 1) ((norm_opR _ _).trans hu) fun s => by
        show ⟪opR (h.bil p) u (qt s), (β • opR (h.bil p) (upq d i v q p)) (qt s)⟫_ℝ = 0
        rw [smul_apply, inner_smul_right, opR_apply, opR_apply, BiN.inner (h.bil p)]
        unfold upq; rw [if_pos hp, huv]; ring
  · have hL : Lk h d i u p = 0 := if_neg hp
    rw [hL, zero_mul]
    have : bf ((nt h).b p) ((nt h).c p) (0 : Op) = fun _ : I → S2 => (0 : ℝ) := by
      funext y; simp [bf]
    rw [this, Ex_const (continuous_En _ _)]; simp

/-- **The density of one D-link.** -/
theorem dens {i : I} (hi : i ∉ T.act) {q : P → ℍ[ℝ]} (hq : ∀ p, ‖q p‖ ≤ 1) {φ : S2 → ℝ}
    (cφ : Continuous φ) (hφ : ∀ s, 0 ≤ φ s) :
    Ex (Jp T d β i q) (fun x => φ (x i)) ≤ Real.exp (ell h d β W i * Real.pi / 2) * ∫ s, φ s ∂sig := by
  have cp : ∀ v, Continuous (T.pot β (upq d i v q)) := fun v => h.continuous_pot β _
  have cE : ∀ u, Continuous fun x => β * (nt h).En (Lk h d i u) x := fun u => ccm _ (continuous_En _ _)
  have lin2 : ∀ (a b : ℍ[ℝ]) (r s : ℝ) x, T.pot β (upq d i (r • a + s • b) q) x
      = T.pot β (upq d i 0 q) x + (r * (β * (nt h).En (Lk h d i a) x) + s * (β * (nt h).En (Lk h d i b) x)) := by
    intro a b r s x
    rw [pot_upq h, show r • a = 0 + r • a by rw [zero_add], pot_upq h]; ring
  have linE : ∀ (a b : ℍ[ℝ]) (r s : ℝ) x, β * (nt h).En (Lk h d i (r • a + s • b)) x
      = r * (β * (nt h).En (Lk h d i a) x) + s * (β * (nt h).En (Lk h d i b) x) := by
    intro a b r s x
    have h1 := lin2 a b r s x
    have h2 := pot_upq h d β i 0 (r • a + s • b) 1 q x
    rw [one_smul, zero_add] at h2
    linarith
  have pz : ∀ v, 0 < ze T d β i q v := fun v => pf_pos (cp v)
  have cz : Continuous fun s : S2 => ze T d β i q (qt s) := by
    refine continuous_int (f := fun (s : S2) x => Real.exp (T.pot β (upq d i (qt s) q) x)) ?_
    have cq := continuous_qt
    refine Real.continuous_exp.comp ?_
    unfold Tri.pot
    refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
    have h1 : Continuous fun x : S2 × (I → S2) => qt (x.2 (T.b p)) := by fun_prop
    have h2 : Continuous fun x : S2 × (I → S2) => T.N p (qt (x.2 (T.c p))) (upq d i (qt x.1) q p) := by
      have h3 : Continuous fun x : S2 × (I → S2) => (qt (x.2 (T.c p)), upq d i (qt x.1) q p) := by
        unfold upq; split_ifs <;> fun_prop
      exact (h.bil p).cont.comp h3
    fun_prop
  have sl : ∀ s t : S2, Real.log (ze T d β i q (qt s)) - ell h d β W i * Real.arccos ⟪qt s, qt t⟫_ℝ
      ≤ Real.log (ze T d β i q (qt t)) := by
    intro s t
    have ns : star (qt s) * qt s = 1 := by
      rw [Quaternion.star_mul_self, normSq_eq_norm_mul_self, norm_qt]; simp
    have ns' : qt s * star (qt s) = 1 := by
      rw [Quaternion.self_mul_star, normSq_eq_norm_mul_self, norm_qt]; simp
    obtain ⟨x, y, z, hn, e⟩ := polar (q := star (qt s) * qt t) (by rw [norm_mul, norm_star, norm_qt, norm_qt, one_mul])
    have ere : (star (qt s) * qt t).re = ⟪qt s, qt t⟫_ℝ := by rw [inner_eq]; simp
    rw [ere] at e
    set α := Real.arccos ⟪qt s, qt t⟫_ℝ with hα
    set a := qt s with ha
    set b := qt s * im3 x y z with hb
    have na : ‖a‖ = 1 := norm_qt s
    have nb : ‖b‖ = 1 := by rw [hb, norm_mul, norm_qt, norm_im3 hn, one_mul]
    have iab : ⟪a, b⟫_ℝ = 0 := by
      rw [hb, inner_eq]; simp [im3]; ring
    have et : qt t = Real.cos α • a + Real.sin α • b := by
      have : qt t = qt s * (star (qt s) * qt t) := by rw [← mul_assoc, ns', one_mul]
      rw [this, e]; unfold pth; rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one]
    have nc : ∀ r r' : ℝ, r ^ 2 + r' ^ 2 = 1 → ‖r • a + r' • b‖ ≤ 1 := by
      intro r r' hr
      have : ‖r • a + r' • b‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, na, nb, inner_smul_left, inner_smul_right, iab]
        simp; exact hr
      nlinarith [norm_nonneg (r • a + r' • b)]
    have key := log_slope (V := T.pot β (upq d i 0 q)) (A := fun x => β * (nt h).En (Lk h d i a) x)
      (B := fun x => β * (nt h).En (Lk h d i b) x) (l := ell h d β W i) (cp 0) (cE a) (cE b) (fun τ => by
        have h1 := slope h hβ hβ1 hdeg hT (d := d) (i := i) hq
          (u := (-Real.sin τ) • a + Real.cos τ • b) (v := Real.cos τ • a + Real.sin τ • b)
          (nc _ _ (by nlinarith [Real.sin_sq_add_cos_sq τ])) (nc _ _ (by nlinarith [Real.sin_sq_add_cos_sq τ]))
          (by
            rw [inner_add_left, inner_add_right, inner_add_right]
            simp only [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, na, nb, iab,
              real_inner_comm a b]
            simp; ring)
        rw [show T.pot β (upq d i (Real.cos τ • a + Real.sin τ • b) q) = _ from funext (lin2 a b _ _)] at h1
        simp only [linE] at h1
        exact h1) (Real.arccos_nonneg _ : 0 ≤ α)
    have e1 : ze T d β i q (qt t) = ∫ x, Real.exp (T.pot β (upq d i 0 q) x
        + (Real.cos α * (β * (nt h).En (Lk h d i a) x) + Real.sin α * (β * (nt h).En (Lk h d i b) x))) ∂(piS I) := by
      unfold ze; rw [et]; simp only [lin2]
    have e2 : ze T d β i q a = ∫ x, Real.exp (T.pot β (upq d i 0 q) x + β * (nt h).En (Lk h d i a) x) ∂(piS I) := by
      unfold ze
      have := lin2 a a 1 0
      simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul] at this
      simp only [this]
    rw [e1, e2]; exact key
  have le := le_mean cz (fun s => pz _) sl
  have pI : 0 < ∫ s, ze T d β i q (qt s) ∂sig := by
    have := le 1
    have h2 := pz (qt 1)
    by_contra hc; push Not at hc
    have := mul_nonneg_of_nonpos_of_nonpos (a := (∫ s, ze T d β i q (qt s) ∂sig)) hc (by linarith [Real.exp_pos (ell h d β W i * Real.pi / 2)] : -Real.exp (ell h d β W i * Real.pi / 2) ≤ 0)
    linarith
  unfold Ex
  have m1 := marg h (d := d) (β := β) hi (q := q) cφ
  have m2 := marg h (d := d) (β := β) hi (q := q) (φ := fun _ => 1) continuous_const
  simp only [one_mul] at m2
  rw [m1, m2, div_le_iff₀ pI]
  have h1 : ∫ s, φ s * ze T d β i q (qt s) ∂sig
      ≤ ∫ s, φ s * (Real.exp (ell h d β W i * Real.pi / 2) * ∫ t, ze T d β i q (qt t) ∂sig) ∂sig :=
    integral_mono (intg (cφ.mul cz)) (intg (by fun_prop)) fun s => mul_le_mul_of_nonneg_left (le s) (hφ s)
  rw [integral_mul_const] at h1
  linarith

/-- Covariance of the couplings of two D-links. -/
theorem cov_dd2 {i k : I} (hik : i ≠ k) {σ : Ix I P → ℝ} (hQ : QQ (nt h) β (mk d k) σ) {q : P → ℍ[ℝ]}
    (hq : ∀ p, ‖q p‖ ≤ 1) {v u u' : ℍ[ℝ]} (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hu' : ‖u'‖ ≤ 1) :
    |Cv (T.pot β (upq d i v q)) ((nt h).En (Lk h d k u')) ((nt h).En (Lk h d i u))|
      ≤ ∑ p, mk d i p * sz σ (p, true) := by
  rw [TrackBK.Cv_comm, pot_En h]
  have e : (nt h).En (Lk h d i u)
      = fun y => ∑ p, bf ((nt h).b p) ((nt h).c p) (Lk h d i u p) y := rfl
  rw [e, Cv_sum _ (continuous_En _ _) (fun p => continuous_bf _ _ _) (continuous_En _ _)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have nA := norm_cA h hβ (upq_le (d := d) (k := i) hv hq)
  have nL := norm_Lk h d k hu'
  unfold mk
  split_ifs with hp
  · have hL : Lk h d i u p = opR (h.bil p) u := if_pos hp
    have hm : mk d k p = 0 := if_neg fun e => hik (hp.symm.trans e)
    rw [hL, one_mul]
    have := (hQ _ _ nA nL (cf_cA h β _)).2.2.2 (p, true) 1 (opR (h.bil p) u) 1
      ⟨β * ⟪u, v⟫_ℝ, fun s => by
        show ⟪opR (h.bil p) u (qt s), (β • opR (h.bil p) (upq d i v q p)) (qt s)⟫_ℝ = _
        rw [smul_apply, inner_smul_right, opR_apply, opR_apply, BiN.inner (h.bil p), norm_qt]
        unfold upq; rw [if_pos hp]; ring⟩ zero_le_one le_rfl (Bd.one nA) (Bd.one nL) ((norm_opR _ _).trans hu)
    rw [show ((p, true) : P × Bool).1 = p from rfl, hm, zero_div, zero_add, one_mul, one_mul] at this
    exact this
  · have hL : Lk h d i u p = 0 := if_neg hp
    rw [hL, zero_mul]
    have : bf ((nt h).b p) ((nt h).c p) (0 : Op) = fun _ : I → S2 => (0 : ℝ) := by
      funext y; simp [bf]
    rw [this]
    unfold Cv
    simp only [zero_mul]
    rw [Ex_const (continuous_En _ _)]; simp

/-- **Influence of the D-link `k` on the D-link `i`.** -/
theorem infl2 {i k : I} (hi : i ∉ T.act) (hik : i ≠ k) {σ : Ix I P → ℝ} (hσ : ∀ a, 0 ≤ σ a)
    (hQ : QQ (nt h) β (mk d k) σ) {q : P → ℍ[ℝ]} (hq : ∀ p, ‖q p‖ ≤ 1) {f : S2 → ℝ}
    (cf : Continuous f) {a : ℝ} (ha : 0 ≤ a) (hf : ∀ s t, |f s - f t| ≤ a * dq s t) {v v' : ℍ[ℝ]}
    (hv : ‖v‖ ≤ 1) (hv' : ‖v'‖ ≤ 1) :
    |Ex (Jp T d β i (upq d k v' q)) (fun y => f (y i)) - Ex (Jp T d β i (upq d k v q)) (fun y => f (y i))|
      ≤ a * (cv (ell h d β W i) * (β ^ 2 * ∑ p, mk d i p * sz σ (p, true))) * ‖v' - v‖ := by
  set Y := ∑ p, mk d i p * sz σ (p, true) with hY
  have Yn : 0 ≤ Y := Finset.sum_nonneg fun p _ => mul_nonneg (mk_nn _ _ _) (hσ _)
  set c := cv (ell h d β W i) with hc
  have cF : Continuous fun y : I → S2 => f (y i) := by fun_prop
  refine (move_d (V := fun v => Jp T d β i (upq d k v q)) (B := fun u => (nt h).En (Lk h d k u)) hβ
    (fun v => continuous_Jp h d β i _) (fun u => continuous_En _ _) (fun v u r y => ?_) cF
    (M := c * (a * (β * Y))) (fun v u hv hu => ?_) hv hv').trans (le_of_eq (by ring))
  · unfold Jp
    rw [upq_comm hik, upq_comm hik, pot_upq h]
  · set V := Jp T d β i (upq d k v q) with hVd
    have cV : Continuous V := continuous_Jp h d β i _
    set B := (nt h).En (Lk h d k u) with hB
    have cB : Continuous B := continuous_En _ _
    set g : S2 → ℝ := fun s => Ex (T.pot β (upq d i (qt s) (upq d k v q))) B with hg
    have hbn : ∀ p, T.b p ∉ T.actᶜ := fun p => by simpa using T.b_act p
    have hcn : ∀ p, T.c p ∉ T.actᶜ := fun p => by simpa using T.c_act p
    have hG : ∀ z, Cx V B T.actᶜ z = g (z i) := by
      intro z
      unfold Cx
      congr 1
      · funext y
        simp only [hVd]
        unfold Jp
        rw [pw_mem (by simpa using hi)]
        unfold Tri.pot
        simp only [pw_notMem (hbn _), pw_notMem (hcn _)]
      · funext y
        simp only [hB]
        unfold Net.En
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [show (nt h).b p = T.b p from rfl, show (nt h).c p = T.c p from rfl, pw_notMem (hbn p),
          pw_notMem (hcn p)]
    have cg : Continuous g := by
      have h1 := continuous_Cx cV cB T.actᶜ
      have h2 : g = fun s => Cx V B T.actᶜ (fun _ => s) := by funext s; rw [hG]
      rw [h2]; exact h1.comp (continuous_pi fun _ => continuous_id)
    have hgl : ∀ s t, |g s - g t| ≤ (β * Y) * dq s t := by
      intro s t
      exact move_d (V := fun w => T.pot β (upq d i w (upq d k v q)))
        (B := fun u => (nt h).En (Lk h d i u)) hβ (fun v => h.continuous_pot β _)
        (fun u => continuous_En _ _) (fun v u r y => pot_upq h d β i v u r _ y) cB
        (fun w u' hw hu' => cov_dd2 h hβ hβ1 hdeg hT hik hQ (upq_le hv hq) hw hu' hu)
        (norm_qt t).le (norm_qt s).le
    have e : Cv V (fun y => f (y i)) B = Cv V (fun y => f (y i)) fun y => g (y i) := by
      unfold Cv
      rw [Ex_tower_mul cV cB cF T.actᶜ (fun z y => by rw [pw_mem (by simpa using hi)]),
        Ex_tower cV cB T.actᶜ, show Cx V B T.actᶜ = fun y => g (y i) from funext hG]
    change |Cv V (fun y => f (y i)) B| ≤ _
    rw [e]
    exact Cv_lip2 cV (fun φ cφ hφ => dens h hβ hβ1 hdeg hT hi (upq_le hv hq) cφ hφ) cf cg ha
      (mul_nonneg hβ Yn) hf hgl

end infl

end YangMills.TrackMM
