import YangMills.TrackCA.Flow
import YangMills.TrackCA.Smooth
import YangMills.TrackD.Staple

/-!
# Track CA: the chordal sensitivity of the single-link law is `1/4`

`cov_lip`: under the law `∝ e^{⟨a,u⟩} dσ` on `S³`, `|a| ≤ 2`, a chordal 1-Lipschitz function and
`⟨e,u⟩`, `|e| = 1`, have covariance at most `1/4`. The constant is attained by `f = ⟨e,·⟩` at `a = 0`.
`sens` and `link_infl` follow Track D's proofs with this constant.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackCA

open TrackD Dob Dob.Wilson Dob.Geom

theorem abs_al_le {A c : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 4) (hc : c ^ 2 ≤ A) : |c * al A 1| ≤ 1 := by
  have h1 : |c| ≤ 2 := by
    apply abs_le_of_sq_le_sq' _ (by norm_num) |> abs_le.2
    linarith
  have h2 : |al A 1| ≤ 1 / 4 := by unfold al; rw [abs_le]; constructor <;> linarith
  rw [abs_mul]
  nlinarith [abs_nonneg c, abs_nonneg (al A 1)]

/-- One-sided covariance bound. -/
theorem cov_le {f : S2 → ℝ} (hf : Lip1 f) {e a : ℍ[ℝ]} (he : ‖e‖ = 1) (ha : ‖a‖ ^ 2 ≤ 4) :
    vN a (fun U => f U * ⟪e, qt U⟫_ℝ) * vN a (fun _ => 1)
        - vN a f * vN a (fun U => ⟪e, qt U⟫_ℝ) ≤ 1 / 4 * vN a (fun _ => 1) ^ 2 := by
  have cq := continuous_qt
  have cf := hf.continuous
  set Z := vN a fun _ => 1 with hZ
  have hZ0 : 0 < Z := Z_pos a
  set m := vN a f / Z with hm
  set k := ⟪a, e⟫_ℝ * al (‖a‖ ^ 2) 1 with hk
  have hk1 : |k| ≤ 1 := by
    apply abs_al_le (sq_nonneg _) ha
    have h := abs_real_inner_le_norm a e
    rw [he, mul_one] at h
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rwa [sq_abs] at this
  obtain ⟨g, hg, hgf⟩ := exists_ext hf
  -- `g` is within 2 of the mean of `f` on the ball
  have hball : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ U : S2, |g (r • qt U) - m| ≤ 2 := by
    intro r hr0 hr1 U
    have h1 : ∀ V : S2, |g (r • qt U) - f V| ≤ 2 := by
      intro V
      have h := hg.dist_le_mul (r • qt U) (qt V)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, hgf] at h
      have h2 := norm_sub_le (r • qt U) (qt V)
      rw [norm_smul, norm_qt, norm_qt, Real.norm_of_nonneg hr0] at h2
      linarith
    have h2 := vN_abs_le (a := a) (f := fun V => g (r • qt U) + -1 * f V) (g := fun _ => 2)
      (by fun_prop) continuous_const (fun V => by
        have := h1 V; rwa [show g (r • qt U) + -1 * f V = g (r • qt U) - f V by ring])
    rw [vN_add continuous_const (by fun_prop), vN_const a (g (r • qt U)), vN_const a 2, vN_smul,
      ← hZ] at h2
    have e1 : g (r • qt U) - m = (g (r • qt U) * Z + -1 * vN a f) / Z := by
      rw [hm]; field_simp; ring
    rw [e1, abs_div, abs_of_pos hZ0, div_le_iff₀ hZ0]
    exact h2
  -- the bound for `f`, up to `ε`
  have key : ∀ ε : ℝ, 0 < ε → vN a (fun U => (f U - m) * (⟪e, qt U⟫_ℝ + k))
      ≤ 1 / 4 * Z + ε * (9 / 4 * Z) := by
    intro ε hε
    obtain ⟨F, hF, hF1, hFg⟩ := exists_smooth hg hε
    have cF := hF.continuous
    have hp : 0 < 1 + ε := by linarith
    have hin : 0 ≤ (1 + ε)⁻¹ := (inv_pos.2 hp).le
    have h := flow_smooth (F := fun x => (1 + ε)⁻¹ * F x) (contDiff_const.mul hF)
      (m0 := (1 + ε)⁻¹ * m) (fun x => by
        have h1 : fderiv ℝ (fun x => (1 + ε)⁻¹ * F x) x = (1 + ε)⁻¹ • fderiv ℝ F x :=
          ((hF.differentiable one_ne_zero x).hasFDerivAt.const_mul _).fderiv
        rw [h1]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
        have h2 := (fderiv ℝ F x).le_opNorm v
        have h3 := mul_le_mul_of_nonneg_right (hF1 x) (norm_nonneg v)
        change ‖(1 + ε)⁻¹ * fderiv ℝ F x v‖ ≤ _
        rw [norm_mul, Real.norm_of_nonneg hin, inv_mul_le_iff₀ hp]
        nlinarith [norm_nonneg v])
      (fun r hr0 hr1 U => by
        rw [← mul_sub, abs_mul, abs_of_nonneg hin, inv_mul_le_iff₀ hp]
        have h1 := hball r hr0 hr1 U
        have h2 := hFg (r • qt U)
        have h3 := abs_sub_le (F (r • qt U)) (g (r • qt U)) m
        linarith) he ha
    have e1 : ∫ U, ((1 + ε)⁻¹ * F (qt U) - (1 + ε)⁻¹ * m)
          * (⟪e, qt U⟫_ℝ + ⟪a, e⟫_ℝ * al (‖a‖ ^ 2) 1) * Real.exp ⟪a, qt U⟫_ℝ ∂sig
        = (1 + ε)⁻¹ * vN a fun U => (F (qt U) - m) * (⟪e, qt U⟫_ℝ + k) := by
      rw [← vN_smul]; unfold vN; congr 1; funext U; rw [hk]; ring
    rw [e1, inv_mul_le_iff₀ hp, ← hZ] at h
    have h2 := vN_mono (a := a) (f := fun U => (f U - m) * (⟪e, qt U⟫_ℝ + k))
      (g := fun U => (F (qt U) - m) * (⟪e, qt U⟫_ℝ + k) + ε * 2) (by fun_prop) (by fun_prop)
      (fun U => by
        have h3 := hFg (qt U)
        rw [hgf] at h3
        have h4 : |⟪e, qt U⟫_ℝ + k| ≤ 2 := by
          have := abs_inner_qt_le e U
          rw [he] at this
          exact (abs_add_le _ _).trans (by linarith)
        have h5 : (f U - F (qt U)) * (⟪e, qt U⟫_ℝ + k) ≤ ε * 2 := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul h3 h4 (abs_nonneg _) hε.le
        linarith)
    rw [vN_add (by fun_prop) continuous_const, vN_const, ← hZ] at h2
    linarith
  have key0 : vN a (fun U => (f U - m) * (⟪e, qt U⟫_ℝ + k)) ≤ 1 / 4 * Z := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    have h := key (δ / (9 / 4 * Z)) (by positivity)
    rwa [div_mul_cancel₀ _ (by positivity)] at h
  have e2 : vN a (fun U => (f U - m) * (⟪e, qt U⟫_ℝ + k))
      = vN a (fun U => f U * ⟪e, qt U⟫_ℝ) - m * vN a (fun U => ⟪e, qt U⟫_ℝ) := by
    have e3 : (fun U : S2 => (f U - m) * (⟪e, qt U⟫_ℝ + k))
        = fun U => ((f U * ⟪e, qt U⟫_ℝ + (-m) * ⟪e, qt U⟫_ℝ) + k * f U) + -(m * k) := by
      funext U; ring
    rw [e3, vN_add (by fun_prop) continuous_const, vN_add (by fun_prop) (by fun_prop),
      vN_add (by fun_prop) (by fun_prop), vN_smul, vN_smul, vN_const, ← hZ]
    have : vN a f = m * Z := by rw [hm]; field_simp
    rw [this]; ring
  rw [e2] at key0
  have h := mul_le_mul_of_nonneg_right key0 hZ0.le
  have e4 : vN a f = m * Z := by rw [hm]; field_simp
  rw [e4]
  calc _ = (vN a (fun U => f U * ⟪e, qt U⟫_ℝ) - m * vN a (fun U => ⟪e, qt U⟫_ℝ)) * Z := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- **Covariance bound for chordal 1-Lipschitz functions**, with the best constant. -/
theorem cov_lip {f : S2 → ℝ} (hf : Lip1 f) {e a : ℍ[ℝ]} (he : ‖e‖ = 1) (ha : ‖a‖ ^ 2 ≤ 4) :
    |vN a (fun U => f U * ⟪e, qt U⟫_ℝ) * vN a (fun _ => 1)
        - vN a f * vN a (fun U => ⟪e, qt U⟫_ℝ)| ≤ 1 / 4 * vN a (fun _ => 1) ^ 2 := by
  rw [abs_le]
  refine ⟨?_, cov_le hf he ha⟩
  have h := cov_le hf (e := -e) (by rwa [norm_neg]) ha
  have e1 : (fun U : S2 => f U * ⟪-e, qt U⟫_ℝ) = fun U => -1 * (f U * ⟪e, qt U⟫_ℝ) := by
    funext U; rw [inner_neg_left]; ring
  have e2 : (fun U : S2 => ⟪-e, qt U⟫_ℝ) = fun U => -1 * ⟪e, qt U⟫_ℝ := by
    funext U; rw [inner_neg_left]; ring
  rw [e1, e2, vN_smul, vN_smul] at h
  linarith

/-- **Sensitivity of the single-link law.** -/
theorem sens {f : S2 → ℝ} (hf : Lip1 f) {a b : ℍ[ℝ]} (ha : ‖a‖ ^ 2 ≤ 4) (hb : ‖b‖ ^ 2 ≤ 4) :
    |vN b f / vN b (fun _ => 1) - vN a f / vN a (fun _ => 1)|
      ≤ 1 / 4 * ‖b - a‖ := by
  have cq := continuous_qt
  rcases eq_or_ne b a with rfl | hne
  · simp
  set w := b - a with hw
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set e := ‖w‖⁻¹ • w with he
  have he1 : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
  have hwe : ∀ U : S2, ⟪w, qt U⟫_ℝ = ‖w‖ * ⟪e, qt U⟫_ℝ := by
    intro U
    rw [he, inner_smul_left]; simp; field_simp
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
  let E : ℝ → ℝ := fun t => vN (a + t • w) f / vN (a + t • w) fun _ => 1
  let E' : ℝ → ℝ := fun t => ((vN (a + t • w) fun U => f U * ⟪w, qt U⟫_ℝ)
      * (vN (a + t • w) fun _ => 1) - vN (a + t • w) f
        * (vN (a + t • w) fun U => 1 * ⟪w, qt U⟫_ℝ)) / (vN (a + t • w) fun _ => 1) ^ 2
  have hE : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt E (E' t) (Set.Icc 0 1) t := fun t _ =>
    ((hasDerivAt_vN a w hf.continuous t).div (hasDerivAt_vN a w continuous_const t)
      (Z_pos _).ne').hasDerivWithinAt
  have hB : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖E' t‖ ≤ 1 / 4 * ‖w‖ := by
    intro t ht
    have hZ := Z_pos (a + t • w)
    have h1 := cov_lip hf he1 (hcv t ⟨ht.1, ht.2.le⟩)
    have e1 : (vN (a + t • w) fun U => f U * ⟪w, qt U⟫_ℝ)
        = ‖w‖ * vN (a + t • w) fun U => f U * ⟪e, qt U⟫_ℝ := by
      rw [← vN_smul]; congr 1; funext U; rw [hwe]; ring
    have e2 : (vN (a + t • w) fun U => 1 * ⟪w, qt U⟫_ℝ)
        = ‖w‖ * vN (a + t • w) fun U => ⟪e, qt U⟫_ℝ := by
      rw [← vN_smul]; congr 1; funext U; rw [hwe]; ring
    simp only [E', e1, e2]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hZ 2), div_le_iff₀ (pow_pos hZ 2)]
    set Z := vN (a + t • w) fun _ => 1
    set A := vN (a + t • w) fun U => f U * ⟪e, qt U⟫_ℝ
    set X := vN (a + t • w) fun U => ⟪e, qt U⟫_ℝ
    set M := vN (a + t • w) f
    have e3 : ‖w‖ * A * Z - M * (‖w‖ * X) = ‖w‖ * (A * Z - M * X) := by ring
    rw [e3, abs_mul, abs_of_pos hw0]
    calc _ ≤ ‖w‖ * (1 / 4 * Z ^ 2) := mul_le_mul_of_nonneg_left h1 hw0.le
      _ = _ := by ring
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' hE hB
  simp only [E, one_smul, zero_smul, add_zero, Real.norm_eq_abs] at key
  rwa [show a + w = b by rw [hw]; abel] at key

variable {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- Influence of a link on Lipschitz observables of another: `(1/4) β` per shared plaquette. -/
theorem link_infl (hT : 1 < T) (hS : ∀ k, 1 < S k) {β : ℝ} (hβ : 0 ≤ β) (hβ2 : 9 * β ^ 2 ≤ 1)
    {i j : Link (RTorus T S)} (hj : j ≠ i) (U : GaugeConfig UGroup.su2 (RTorus T S)) (t : S2)
    {f : S2 → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ s s', |f s - f s'| ≤ M * dq s s') :
    |∫ s, f s * wilsonK (G := UGroup.su2) β i (update U j t) s ∂sig
        - ∫ s, f s * wilsonK (G := UGroup.su2) β i U s ∂sig|
      ≤ 1 / 4 * β * (mult i j : ℝ) * M * dq t (U j) := by
  obtain ⟨a, h1, h2, h3⟩ := link_vmf hT hS hβ i
  have hn : ∀ V, ‖a V‖ ^ 2 ≤ 4 := fun V => by
    have := pow_le_pow_left₀ (norm_nonneg _) (h1 V) 2
    nlinarith
  have e : ∀ V, ∫ s, f s * wilsonK (G := UGroup.su2) β i V s ∂sig
      = vN (a V) f / vN (a V) fun _ => 1 := fun V => by
    simp only [h2, ← mul_div_assoc]
    rw [integral_div]; rfl
  rw [e, e]
  rcases hM.eq_or_lt with rfl | hM
  · have hc : ∀ s, f s = f 1 := fun s => by
      have := hf s 1
      rw [zero_mul] at this
      exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
    have hc' : f = fun _ => f 1 := funext hc
    have : ∀ b, vN b f / vN b (fun _ => 1) = f 1 := fun b => by
      rw [hc', vN_const, mul_div_assoc, div_self (Z_pos b).ne', mul_one]
    simp [this]
  · have hL : Lip1 fun s => M⁻¹ * f s := fun s s' => by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hM), inv_mul_le_iff₀ hM]; exact hf s s'
    have h := sens hL (hn U) (hn (update U j t))
    have e2 : ∀ b, vN b f = M * vN b fun s => M⁻¹ * f s := fun b => by
      rw [← vN_smul]; congr 1; funext s; field_simp
    rw [e2, e2 (a U), mul_div_assoc, mul_div_assoc, ← mul_sub, abs_mul, abs_of_pos hM]
    calc _ ≤ M * (1 / 4 * (β * (mult i j : ℝ) * dq t (U j))) :=
          mul_le_mul_of_nonneg_left (h.trans
            (mul_le_mul_of_nonneg_left (h3 U j t hj) (by positivity))) hM.le
      _ = _ := by ring

end YangMills.TrackCA
