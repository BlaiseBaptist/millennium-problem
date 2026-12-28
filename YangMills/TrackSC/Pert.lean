import YangMills.TrackSC.Bessel

/-!
# Track SC (3): sensitivity of a perturbed single-link law

Density `h(u) e^{⟨a,u⟩}` with `1 - η ≤ h ≤ 1` and `|a|² ≤ 9/2`. A chordal 1-Lipschitz function and
`⟨e,u⟩` have covariance at most `K` when `1/4 + 0.1255 η ≤ K (1 - η)`.
-/

set_option autoImplicit false

open MeasureTheory Quaternion YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackSC

open TrackD

theorem lip1_inner {e : ℍ[ℝ]} (he : ‖e‖ = 1) : Lip1 fun U => ⟪e, qt U⟫_ℝ := by
  intro s t
  rw [← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [he, one_mul]; exact le_rfl

/-- `|∫ f g|² ≤ ∫ f² ∫ g²`, with bounds put in. -/
theorem vN_abs_mul_le {a : ℍ[ℝ]} {f g : S2 → ℝ} (hf : Continuous f) (hg : Continuous g)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h1 : vN a (fun U => f U ^ 2) ≤ A ^ 2)
    (h2 : vN a (fun U => g U ^ 2) ≤ B ^ 2) : vN a (fun U => |f U| * |g U|) ≤ A * B := by
  have h := vN_cs (a := a) hf.abs hg.abs
  simp only [sq_abs] at h
  have h3 : vN a (fun U => |f U| * |g U|) ^ 2 ≤ (A * B) ^ 2 := by
    rw [mul_pow]
    exact h.trans (mul_le_mul h1 h2 (vN_nonneg fun U => sq_nonneg _) (sq_nonneg _))
  exact le_of_sq_le_sq h3 (mul_nonneg hA hB)

set_option maxHeartbeats 800000 in
/-- **Covariance under a perturbed law.** -/
theorem cov_pert {f h : S2 → ℝ} (hf : Lip1 f) (hc : Continuous h) {η K : ℝ}
    (h1 : ∀ U, 1 - η ≤ h U) (h2 : ∀ U, h U ≤ 1) (hη : η ≤ 1 / 25) (hK : 1 / 4 + 0.1255 * η ≤ K * (1 - η))
    {e a : ℍ[ℝ]} (he : ‖e‖ = 1) (ha : ‖a‖ ^ 2 ≤ 9 / 2) :
    |vN a (fun U => f U * ⟪e, qt U⟫_ℝ * h U) * vN a h
        - vN a (fun U => f U * h U) * vN a (fun U => ⟪e, qt U⟫_ℝ * h U)| ≤ K * vN a h ^ 2 := by
  have cq := continuous_qt
  have cf := hf.continuous
  have hη0 : 0 ≤ η := by have := h1 1; have := h2 1; linarith
  set x : S2 → ℝ := fun U => ⟪e, qt U⟫_ℝ with hx
  have cx : Continuous x := by fun_prop
  set Z := vN a fun _ => 1 with hZ
  have hZ0 : 0 < Z := Z_pos a
  set W := vN a h with hW
  have hW1 : (1 - η) * Z ≤ W := by
    rw [hZ, ← vN_const]; exact vN_mono continuous_const hc h1
  have hW2 : W ≤ Z := vN_mono hc continuous_const h2
  have hW0 : 0 < W := lt_of_lt_of_le (mul_pos (by linarith) hZ0) hW1
  set m := vN a f / Z with hm
  set e0 := vN a x / Z with he0
  set e1 := vN a (fun U => x U * h U) / W with he1
  have emf : vN a f = m * Z := by rw [hm]; field_simp
  have emx : vN a x = e0 * Z := by rw [he0]; field_simp
  have emxh : vN a (fun U => x U * h U) = e1 * W := by rw [he1]; field_simp
  -- variances
  have vf : vN a (fun U => (f U - m) ^ 2) ≤ Z := by
    obtain ⟨f0, hf0⟩ := exists_mid hf
    have s1 : vN a (fun U => (f U - f0) ^ 2) ≤ Z := vN_mono (by fun_prop) continuous_const fun U => by
      have := pow_le_pow_left₀ (abs_nonneg _) (hf0 U) 2
      rwa [sq_abs, one_pow] at this
    have s2 : vN a (fun U => (f U - f0) ^ 2)
        = vN a (fun U => (f U - m) ^ 2) + (m - f0) ^ 2 * Z := by
      have : (fun U => (f U - f0) ^ 2)
          = fun U => ((f U - m) ^ 2 + (2 * (m - f0)) * f U) + ((m - f0) ^ 2 - 2 * (m - f0) * m) := by
        funext U; ring
      rw [this, vN_add (by fun_prop) continuous_const, vN_add (by fun_prop) (by fun_prop), vN_smul,
        vN_const, emf, ← hZ]; ring
    nlinarith [mul_nonneg (sq_nonneg (m - f0)) hZ0.le]
  have vx : vN a (fun U => (x U - e0) ^ 2) ≤ 1 / 4 * Z := by
    have s1 := (le_abs_self _).trans (cov_lip (lip1_inner he) he ha)
    have s2 : vN a (fun U => (x U - e0) ^ 2) = vN a (fun U => x U * x U) - e0 ^ 2 * Z := by
      have : (fun U => (x U - e0) ^ 2) = fun U => (x U * x U + (-2 * e0) * x U) + e0 ^ 2 := by
        funext U; ring
      rw [this, vN_add (by fun_prop) continuous_const, vN_add (by fun_prop) (by fun_prop), vN_smul,
        vN_const, emx, ← hZ]; ring
    rw [s2]
    change vN a (fun U => x U * x U) * Z - vN a x * vN a x ≤ _ at s1
    rw [emx] at s1
    have : (vN a (fun U => x U * x U) - e0 ^ 2 * Z) * Z ≤ (1 / 4 * Z) * Z := by nlinarith
    exact le_of_mul_le_mul_right this hZ0
  -- the mean of `x` moves little
  have hsq : Real.sqrt Z ^ 2 = Z := Real.sq_sqrt hZ0.le
  have hs0 := Real.sqrt_nonneg Z
  have de : |e1 - e0| ≤ 1 / 48 := by
    have s1 : W * (e1 - e0) = vN a (fun U => (x U - e0) * (h U - 1)) := by
      have : (fun U => (x U - e0) * (h U - 1))
          = fun U => ((x U * h U + (-e0) * h U) + (-1) * x U) + e0 := by funext U; ring
      rw [this, vN_add (by fun_prop) continuous_const, vN_add (by fun_prop) (by fun_prop),
        vN_add (by fun_prop) (by fun_prop), vN_smul, vN_smul, vN_const, emx, emxh, ← hZ, ← hW]; ring
    have s2 : |vN a (fun U => (x U - e0) * (h U - 1))| ≤ η * (1 / 2 * Z) := by
      have s3 := vN_abs_mul_le (a := a) (f := fun U => x U - e0) (g := fun _ => 1) (by fun_prop)
        continuous_const (A := 1 / 2 * Real.sqrt Z) (B := Real.sqrt Z) (by positivity) hs0
        (by rw [mul_pow, hsq]; norm_num; linarith) (by rw [hsq]; norm_num; exact hZ.symm.le)
      have s4 := vN_abs_le (a := a) (f := fun U => (x U - e0) * (h U - 1))
        (g := fun U => η * (|x U - e0| * |(1 : ℝ)|)) (by fun_prop) (by fun_prop) (fun U => by
          rw [abs_mul, abs_one, mul_one, mul_comm]
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          rw [abs_le]; constructor <;> linarith [h1 U, h2 U])
      rw [vN_smul] at s4
      refine s4.trans (mul_le_mul_of_nonneg_left (s3.trans (le_of_eq ?_)) hη0)
      calc _ = 1 / 2 * Real.sqrt Z ^ 2 := by ring
        _ = _ := by rw [hsq]
    rw [← s1, abs_mul, abs_of_pos hW0] at s2
    have s5 : (1 - η) * Z * |e1 - e0| ≤ η * (1 / 2 * Z) :=
      (mul_le_mul_of_nonneg_right hW1 (abs_nonneg _)).trans s2
    have s6 : (1 - η) * |e1 - e0| ≤ η / 2 := by
      have : ((1 - η) * |e1 - e0|) * Z ≤ η / 2 * Z := by nlinarith
      exact le_of_mul_le_mul_right this hZ0
    nlinarith [abs_nonneg (e1 - e0)]
  have vx1 : vN a (fun U => (x U - e1) ^ 2) ≤ (0.501 * Real.sqrt Z) ^ 2 := by
    have s2 : vN a (fun U => (x U - e1) ^ 2)
        = vN a (fun U => (x U - e0) ^ 2) + (e0 - e1) ^ 2 * Z := by
      have : (fun U => (x U - e1) ^ 2)
          = fun U => ((x U - e0) ^ 2 + (2 * (e0 - e1)) * x U) + ((e0 - e1) ^ 2 - 2 * (e0 - e1) * e0) := by
        funext U; ring
      rw [this, vN_add (by fun_prop) continuous_const, vN_add (by fun_prop) (by fun_prop), vN_smul,
        vN_const, emx, ← hZ]; ring
    have s3 : (e0 - e1) ^ 2 ≤ (1 / 48) ^ 2 := by
      rw [← sq_abs, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) de 2
    rw [s2, mul_pow, hsq]
    nlinarith [mul_le_mul_of_nonneg_right s3 hZ0.le]
  -- the main identity
  have main : vN a (fun U => f U * x U * h U) * W - vN a (fun U => f U * h U)
      * vN a (fun U => x U * h U) = W * vN a (fun U => (f U - m) * (x U - e1) * h U) := by
    have : (fun U => (f U - m) * (x U - e1) * h U)
        = fun U => ((f U * x U * h U + (-e1) * (f U * h U)) + (-m) * (x U * h U)) + (m * e1) * h U := by
      funext U; ring
    rw [this, vN_add (by fun_prop) (by fun_prop), vN_add (by fun_prop) (by fun_prop),
      vN_add (by fun_prop) (by fun_prop), vN_smul, vN_smul, vN_smul, emxh, ← hW]; ring
  have split : vN a (fun U => (f U - m) * (x U - e1) * h U)
      = (1 - η / 2) * (vN a (fun U => f U * x U) - m * vN a x)
        + vN a (fun U => (f U - m) * (x U - e1) * (h U - (1 - η / 2))) := by
    have : (fun U => (f U - m) * (x U - e1) * (h U - (1 - η / 2)))
        = fun U => (f U - m) * (x U - e1) * h U
          + (-(1 - η / 2)) * (((f U * x U + (-e1) * f U) + (-m) * x U) + m * e1) := by
      funext U; ring
    rw [this, vN_add (by fun_prop) (by fun_prop), vN_smul, vN_add (by fun_prop) continuous_const,
      vN_add (by fun_prop) (by fun_prop), vN_add (by fun_prop) (by fun_prop), vN_smul, vN_smul,
      vN_const, emf, ← hZ]; ring
  have p1 : |vN a (fun U => f U * x U) - m * vN a x| ≤ 1 / 4 * Z := by
    have s := cov_lip hf he ha
    change |vN a (fun U => f U * x U) * Z - vN a f * vN a x| ≤ 1 / 4 * Z ^ 2 at s
    rw [emf, show vN a (fun U => f U * x U) * Z - m * Z * vN a x
      = (vN a (fun U => f U * x U) - m * vN a x) * Z by ring, abs_mul, abs_of_pos hZ0] at s
    have : |vN a (fun U => f U * x U) - m * vN a x| * Z ≤ (1 / 4 * Z) * Z := by linarith
    exact le_of_mul_le_mul_right this hZ0
  have p2 : |vN a (fun U => (f U - m) * (x U - e1) * (h U - (1 - η / 2)))| ≤ η / 2 * (0.501 * Z) := by
    have s3 := vN_abs_mul_le (a := a) (f := fun U => f U - m) (g := fun U => x U - e1) (by fun_prop)
      (by fun_prop) (A := Real.sqrt Z) (B := 0.501 * Real.sqrt Z) hs0 (by positivity)
      (by rw [hsq]; exact vf) vx1
    have s4 := vN_abs_le (a := a) (f := fun U => (f U - m) * (x U - e1) * (h U - (1 - η / 2)))
      (g := fun U => η / 2 * (|f U - m| * |x U - e1|)) (by fun_prop) (by fun_prop) (fun U => by
        rw [abs_mul, abs_mul, mul_comm]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [abs_le]; constructor <;> linarith [h1 U, h2 U])
    rw [vN_smul] at s4
    refine s4.trans (mul_le_mul_of_nonneg_left (s3.trans (le_of_eq ?_)) (by linarith))
    calc _ = 0.501 * Real.sqrt Z ^ 2 := by ring
      _ = _ := by rw [hsq]
  change |vN a (fun U => f U * x U * h U) * W - vN a (fun U => f U * h U)
    * vN a (fun U => x U * h U)| ≤ _
  rw [main, split, abs_mul, abs_of_pos hW0]
  have p3 : |(1 - η / 2) * (vN a (fun U => f U * x U) - m * vN a x)
      + vN a (fun U => (f U - m) * (x U - e1) * (h U - (1 - η / 2)))|
      ≤ (1 / 4 + 0.1255 * η) * Z := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < 1 - η / 2)]
    have := mul_le_mul_of_nonneg_left p1 (by linarith : (0:ℝ) ≤ 1 - η / 2)
    nlinarith
  have hK0 : 0 ≤ K := by
    by_contra hn
    push Not at hn
    nlinarith
  calc _ ≤ W * ((1 / 4 + 0.1255 * η) * Z) := mul_le_mul_of_nonneg_left p3 hW0.le
    _ ≤ W * (K * (1 - η) * Z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK hZ0.le) hW0.le
    _ ≤ W * (K * W) := by
      apply mul_le_mul_of_nonneg_left _ hW0.le
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hW1 hK0
    _ = _ := by ring

/-- Mean of `f` under the law with density `h e^{⟨a,·⟩}`. -/
def pm (h : S2 → ℝ) (a : ℍ[ℝ]) (f : S2 → ℝ) : ℝ := vN a (fun U => f U * h U) / vN a h

theorem vN_pos {h : S2 → ℝ} (hc : Continuous h) (h0 : ∀ U, 0 < h U) (a : ℍ[ℝ]) : 0 < vN a h := by
  have cq := continuous_qt
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn (s := (Set.univ : Set S2))
    ⟨1, trivial⟩ hc.continuousOn
  have h1 : vN a (fun _ => h p) ≤ vN a h := vN_mono continuous_const hc fun U => hp (Set.mem_univ U)
  rw [vN_const] at h1
  exact lt_of_lt_of_le (mul_pos (h0 p) (Z_pos a)) h1

theorem pm_const {h : S2 → ℝ} (hc : Continuous h) (h0 : ∀ U, 0 < h U) (a : ℍ[ℝ]) (r : ℝ) :
    pm h a (fun _ => r) = r := by
  unfold pm; rw [vN_smul, mul_div_assoc, div_self (vN_pos hc h0 a).ne', mul_one]

theorem pm_smul (h : S2 → ℝ) (a : ℍ[ℝ]) (r : ℝ) (f : S2 → ℝ) :
    pm h a (fun U => r * f U) = r * pm h a f := by
  unfold pm; rw [← mul_div_assoc, ← vN_smul]; simp only [mul_assoc]

/-- Sensitivity from a covariance bound along the segment. -/
theorem pm_sens_of_cov {f h : S2 → ℝ} (hf : Continuous f) (hc : Continuous h) (h0 : ∀ U, 0 < h U)
    {K : ℝ} {a b : ℍ[ℝ]}
    (H : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : ℍ[ℝ], ‖e‖ = 1 →
      |vN (a + t • (b - a)) (fun U => f U * ⟪e, qt U⟫_ℝ * h U) * vN (a + t • (b - a)) h
        - vN (a + t • (b - a)) (fun U => f U * h U)
          * vN (a + t • (b - a)) (fun U => ⟪e, qt U⟫_ℝ * h U)| ≤ K * vN (a + t • (b - a)) h ^ 2) :
    |pm h b f - pm h a f| ≤ K * ‖b - a‖ := by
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
  let E : ℝ → ℝ := fun t => vN (a + t • w) (fun U => f U * h U) / vN (a + t • w) h
  let E' : ℝ → ℝ := fun t => ((vN (a + t • w) fun U => f U * h U * ⟪w, qt U⟫_ℝ)
      * (vN (a + t • w) h) - vN (a + t • w) (fun U => f U * h U)
        * (vN (a + t • w) fun U => h U * ⟪w, qt U⟫_ℝ)) / (vN (a + t • w) h) ^ 2
  have hE : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt E (E' t) (Set.Icc 0 1) t := fun t _ =>
    ((hasDerivAt_vN a w (hf.mul hc) t).div (hasDerivAt_vN a w hc t)
      (vN_pos hc h0 _).ne').hasDerivWithinAt
  have hB : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖E' t‖ ≤ K * ‖w‖ := by
    intro t ht
    have hZ := vN_pos hc h0 (a + t • w)
    have h1 := H t ⟨ht.1, ht.2.le⟩ e he1
    have e1 : (vN (a + t • w) fun U => f U * h U * ⟪w, qt U⟫_ℝ)
        = ‖w‖ * vN (a + t • w) fun U => f U * ⟪e, qt U⟫_ℝ * h U := by
      rw [← vN_smul]; congr 1; funext U; rw [hwe]; ring
    have e2 : (vN (a + t • w) fun U => h U * ⟪w, qt U⟫_ℝ)
        = ‖w‖ * vN (a + t • w) fun U => ⟪e, qt U⟫_ℝ * h U := by
      rw [← vN_smul]; congr 1; funext U; rw [hwe]; ring
    simp only [E', e1, e2]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hZ 2), div_le_iff₀ (pow_pos hZ 2)]
    set Z := vN (a + t • w) h
    set A := vN (a + t • w) fun U => f U * ⟪e, qt U⟫_ℝ * h U
    set X := vN (a + t • w) fun U => ⟪e, qt U⟫_ℝ * h U
    set M := vN (a + t • w) fun U => f U * h U
    have e3 : ‖w‖ * A * Z - M * (‖w‖ * X) = ‖w‖ * (A * Z - M * X) := by ring
    rw [e3, abs_mul, abs_of_pos hw0]
    calc _ ≤ ‖w‖ * (K * Z ^ 2) := mul_le_mul_of_nonneg_left h1 hw0.le
      _ = _ := by ring
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' hE hB
  simp only [E, one_smul, zero_smul, add_zero, Real.norm_eq_abs] at key
  rwa [show a + w = b by rw [hw]; abel] at key

theorem seg_sq_le {a b : ℍ[ℝ]} {M : ℝ} (ha : ‖a‖ ^ 2 ≤ M) (hb : ‖b‖ ^ 2 ≤ M) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖a + t • (b - a)‖ ^ 2 ≤ M := by
  have e1 : a + t • (b - a) = (1 - t) • a + t • b := by
    rw [smul_sub, sub_smul, one_smul]; abel
  have h1 : ‖a + t • (b - a)‖ ≤ (1 - t) * ‖a‖ + t * ‖b‖ := by
    rw [e1]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [mul_nonneg (sub_nonneg.2 ht.2) ht.1, sq_nonneg (‖a‖ - ‖b‖), ht.1, ht.2,
    mul_nonneg (mul_nonneg (sub_nonneg.2 ht.2) ht.1) (sq_nonneg (‖a‖ - ‖b‖))]

/-- **Sensitivity of a perturbed law**, for a function of Lipschitz constant `M`. -/
theorem pm_sens {f h : S2 → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ s s', |f s - f s'| ≤ M * dq s s')
    (hc : Continuous h) {η K : ℝ} (h1 : ∀ U, 1 - η ≤ h U) (h2 : ∀ U, h U ≤ 1) (hη : η ≤ 1 / 25)
    (hK : 1 / 4 + 0.1255 * η ≤ K * (1 - η)) {a b : ℍ[ℝ]} (ha : ‖a‖ ^ 2 ≤ 9 / 2)
    (hb : ‖b‖ ^ 2 ≤ 9 / 2) : |pm h b f - pm h a f| ≤ K * M * ‖b - a‖ := by
  have h0 : ∀ U, 0 < h U := fun U => lt_of_lt_of_le (by linarith) (h1 U)
  rcases hM.eq_or_lt with rfl | hM
  · have hc' : f = fun _ => f 1 := funext fun s => by
      have := hf s 1
      rw [zero_mul] at this
      exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
    rw [hc', pm_const hc h0, pm_const hc h0]; simp
  · have hL : Lip1 fun s => M⁻¹ * f s := fun s s' => by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hM), inv_mul_le_iff₀ hM]; exact hf s s'
    have h := pm_sens_of_cov (K := K) (a := a) (b := b) hL.continuous hc h0 fun t ht e he =>
      cov_pert hL hc h1 h2 hη hK he (seg_sq_le ha hb ht)
    rw [pm_smul, pm_smul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hM), inv_mul_le_iff₀ hM] at h
    calc _ ≤ _ := h
      _ = _ := by ring

/-- A crude bound with no restriction on the field. -/
theorem vN_sens_crude {f : S2 → ℝ} (hf : Lip1 f) (a b : ℍ[ℝ]) :
    |pm (fun _ => 1) b f - pm (fun _ => 1) a f| ≤ 2 * ‖b - a‖ := by
  have cq := continuous_qt
  have cf := hf.continuous
  refine pm_sens_of_cov cf continuous_const (fun _ => one_pos) fun t _ e he => ?_
  obtain ⟨f0, hf0⟩ := exists_mid hf
  set c := a + t • (b - a)
  set Z := vN c fun _ => 1 with hZ
  have hZ0 : 0 < Z := Z_pos c
  simp only [mul_one]
  have hx : ∀ U : S2, |⟪e, qt U⟫_ℝ| ≤ 1 := fun U => by rw [← he]; exact abs_inner_qt_le e U
  have i1 : |vN c (fun U => (f U - f0) * ⟪e, qt U⟫_ℝ)| ≤ Z := vN_abs_le (by fun_prop)
    continuous_const fun U => by
      rw [abs_mul]; exact mul_le_one₀ (hf0 U) (abs_nonneg _) (hx U)
  have i2 : |vN c (fun U => f U - f0)| ≤ Z := vN_abs_le (by fun_prop) continuous_const hf0
  have i3 : |vN c (fun U => ⟪e, qt U⟫_ℝ)| ≤ Z := vN_abs_le (by fun_prop) continuous_const hx
  have e1 : vN c (fun U => (f U - f0) * ⟪e, qt U⟫_ℝ)
      = vN c (fun U => f U * ⟪e, qt U⟫_ℝ) - f0 * vN c (fun U => ⟪e, qt U⟫_ℝ) := by
    have : (fun U : S2 => (f U - f0) * ⟪e, qt U⟫_ℝ)
        = fun U => f U * ⟪e, qt U⟫_ℝ + (-f0) * ⟪e, qt U⟫_ℝ := by funext U; ring
    rw [this, vN_add (by fun_prop) (by fun_prop), vN_smul]; ring
  have e2 : vN c (fun U => f U - f0) = vN c f - f0 * Z := by
    have : (fun U : S2 => f U - f0) = fun U => f U + (-f0) := by funext U; ring
    rw [this, vN_add cf continuous_const, vN_const]; ring
  have e3 : vN c (fun U => f U * ⟪e, qt U⟫_ℝ) * Z - vN c f * vN c (fun U => ⟪e, qt U⟫_ℝ)
      = vN c (fun U => (f U - f0) * ⟪e, qt U⟫_ℝ) * Z
        - vN c (fun U => f U - f0) * vN c (fun U => ⟪e, qt U⟫_ℝ) := by rw [e1, e2]; ring
  rw [e3]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hZ0]
  nlinarith [mul_le_mul i2 i3 (abs_nonneg _) hZ0.le, mul_le_mul_of_nonneg_right i1 hZ0.le]

end YangMills.TrackSC
