import YangMills.TrackVW.Coord

/-!
# Track VW, part 5: the fluctuations around one flat connection

`in_up`, `in_lo`: the integral over all fluctuations around the flat connection `θ` is the Gaussian integral `GG`, up to the factor
`exp (± 154 β P δ³)` and exponentially small terms. Both are uniform in `θ` as long as `|sin θ_i| ≥ σ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset MeasureTheory Quaternion YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  YangMills.TrackE YangMills.TrackWC YangMills.TrackD YangMills.TrackVL
open scoped ENNReal

namespace YangMills.TrackVW

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-! ## Global gauge transformations -/

theorem En_conj (g : S2) (U : Cf N) : En (fun ℓ => g * U ℓ * g⁻¹) = En U := by
  unfold En
  refine sum_congr rfl fun p _ => ?_
  have e : Fp (fun ℓ => g * U ℓ * g⁻¹) p = qt g * Fp U p * qt g⁻¹ := by
    have h : ∀ a b : S2, qt (g * a * g⁻¹) * qt (g * b * g⁻¹) = qt g * (qt a * qt b) * qt g⁻¹ := fun a b => by
      rw [← qt_mul, ← qt_mul, ← qt_mul, ← qt_mul]; congr 1; group
    unfold Fp
    rw [h, h, mul_sub, sub_mul]
  rw [e, norm_mul_qt, norm_qt_mul]

theorem cfg_conj (g : S2) (h : Fin 4 → S2) (v : Off N → S2) :
    cfg 1 (fun μ => g * h μ * g⁻¹) (fun ℓ => g * v ℓ * g⁻¹) = fun ℓ => g * cfg 1 h v ℓ * g⁻¹ := by
  funext ℓ
  unfold cfg
  split_ifs
  · simp
  · rfl
  · rfl

theorem G0_conj (β : ℝ) (g : S2) (h : Fin 4 → S2) : G0 N β (fun μ => g * h μ * g⁻¹) = G0 N β h := by
  have ht := lintegral_translate (G := UGroup.su2) (measurable_exEn_right (N := N) β fun μ => g * h μ * g⁻¹)
    (fun _ => g) fun _ => g⁻¹
  refine ht.symm.trans (lintegral_congr fun v => ?_)
  have e : En (cfg 1 (fun μ => g * h μ * g⁻¹) fun ℓ : Off N => g * v ℓ * g⁻¹) = En (cfg 1 h v) := by
    rw [cfg_conj]; exact En_conj g _
  exact congrArg (fun x => ex (-(β / 2 * x))) e

/-- The free links relative to the flat connection. -/
def Uh (i : Fin 4) (θ : Fin 4 → ℝ) (z : Fin 3 → ℂ) (w : Off N → S2) : Cf N :=
  cfg 1 (Hc i θ z) fun ℓ => w ℓ * Tq (rf 0 θ ℓ.1)

theorem G0_Hc (β : ℝ) (i : Fin 4) (θ : Fin 4 → ℝ) (z : Fin 3 → ℂ) :
    G0 N β (Hc i θ z) = ∫⁻ w : Off N → S2, ex (-(β / 2 * En (Uh i θ z w))) ∂(Measure.pi fun _ => sig) := by
  have ht := lintegral_translate (G := UGroup.su2) (measurable_exEn_right (N := N) β (Hc i θ z))
    (fun _ => 1) fun ℓ => Tq (rf 0 θ ℓ.1)
  refine ht.symm.trans (lintegral_congr fun v => ?_)
  have e : (fun ℓ : Off N => (1 : S2) * v ℓ * Tq (rf 0 θ ℓ.1)) = fun ℓ => v ℓ * Tq (rf 0 θ ℓ.1) := by funext ℓ; rw [one_mul]
  show ex (-(β / 2 * En (cfg 1 (Hc i θ z) fun ℓ : Off N => (1 : S2) * v ℓ * Tq (rf 0 θ ℓ.1)))) = _
  rw [e]; rfl

theorem measurable_exUh (β : ℝ) (i : Fin 4) (θ : Fin 4 → ℝ) (z : Fin 3 → ℂ) :
    Measurable fun w : Off N → S2 => ex (-(β / 2 * En (Uh i θ z w))) := by
  refine (measurable_exEn_right (N := N) β (Hc i θ z)).comp (measurable_pi_lambda _ fun ℓ => ?_)
  exact (measurable_pi_apply ℓ).mul measurable_const

/-- The small transversal variables. -/
def Az (δ : ℝ) : Set (Fin 3 → ℂ) := {z | ∀ j, ‖z j‖ < δ}
theorem measurableSet_Az (δ : ℝ) : MeasurableSet (Az δ) := by
  have : Az δ = ⋂ j, {z : Fin 3 → ℂ | ‖z j‖ < δ} := by ext; simp [Az]
  rw [this]
  exact MeasurableSet.iInter fun j => (isOpen_lt (by fun_prop) continuous_const).measurableSet

/-- The error of the local expansion. -/
def le3 (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (β δ : ℝ) : ℝ := β / 2 * (308 * nP N * δ ^ 3)
/-- The exponent of the far fluctuations. -/
def lE (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (β σ δ : ℝ) : ℝ := β / 2 * (σ * δ / (40 * KS N)) ^ 2

theorem Uh_ug (i : Fin 4) (θ : Fin 4 → ℝ) (z : Fin 3 → ℂ) (y : Off N → V3) :
    Uh i θ z (fun ℓ => ug (y ℓ)) = Ut θ (Yc i z y) := cfg_Ut i θ z y

theorem near_int (β : ℝ) (i : Fin 4) (θ : Fin 4 → ℝ) (z : Fin 3 → ℂ) (δ : ℝ) :
    ∫⁻ w in Set.univ.pi fun _ : Off N => Bn δ, ex (-(β / 2 * En (Uh i θ z w))) ∂(Measure.pi fun _ => sig) =
      cH ^ nO N * ∫⁻ y in Set.univ.pi fun _ : Off N => Bl δ,
        (∏ ℓ, TrackWC.dens (y ℓ)) * ex (-(β / 2 * En (Ut θ (Yc i z y)))) := by
  have h := lintegral_near (ι := Off N) δ (measurable_exUh (N := N) β i θ z)
  simp only [Uh_ug] at h
  exact h

variable {β δ σ : ℝ} {i : Fin 4} {θ : Fin 4 → ℝ}

theorem local_z (hβ : 0 ≤ β) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {z : Fin 3 → ℂ} (hz : z ∈ Az δ) {y : Off N → V3}
    (hy : y ∈ Set.univ.pi fun _ : Off N => Bl δ) :
    |β / 2 * En (Ut θ (Yc i z y)) - β / 2 * QT θ (Yc i z y)| ≤ le3 N β δ := by
  have h := En_local (N := N) θ hδ.le hδ1 (nsq_Yc_le (i := i) hδ.le (fun j => (hz j).le) fun ℓ => (le_of_lt (hy ℓ trivial) : nsq (y ℓ) ≤ δ ^ 2))
  rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : 0 ≤ β / 2)]
  exact mul_le_mul_of_nonneg_left h (by linarith)

/-- **Upper bound for all fluctuations.** -/
theorem in_up (hβ : 0 ≤ β) (hσ : 0 < σ) (hσ1 : σ ≤ |Real.sin (θ i)|) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫⁻ z, dz z * G0 N β (Hc i θ z) ≤
      cH ^ nO N * (ex (le3 N β δ) * GG i θ β N) + ex (-lE N β σ δ) * ∫⁻ z, dz z := by
  have hS : MeasurableSet (Set.univ.pi fun _ : Off N => Bn δ) := MeasurableSet.univ_pi fun _ => measurableSet_Bn δ
  have hB : MeasurableSet (Set.univ.pi fun _ : Off N => Bl δ) := MeasurableSet.univ_pi fun _ => measurableSet_Bl δ
  have far : ∀ z (T : Set (Off N → S2)), MeasurableSet T → (∀ w ∈ T, (∃ j, δ ≤ ‖z j‖) ∨ ∃ ℓ, w ℓ ∉ Bn δ) →
      ∫⁻ w in T, ex (-(β / 2 * En (Uh i θ z w))) ∂(Measure.pi fun _ => sig) ≤ ex (-lE N β σ δ) := fun z T hT h => by
    refine (setLIntegral_mono' (g := fun _ => ex (-lE N β σ δ)) hT fun w hw => ex_mono (neg_le_neg ?_)).trans ?_
    · exact mul_le_mul_of_nonneg_left (conc (N := N) hσ hσ1 hδ hδ1 (h w hw)) (by linarith)
    · rw [setLIntegral_const]; exact mul_le_of_le_one_right' prob_le_one
  have key : ∀ z : Fin 3 → ℂ, dz z * G0 N β (Hc i θ z) ≤
      cH ^ nO N * (ex (le3 N β δ) * ∫⁻ y : Off N → V3, ex (-(β / 2 * QT θ (Yc i z y)))) + ex (-lE N β σ δ) * dz z := fun z => by
    have hd : dz z ≤ 1 := prod_dens_le _
    rw [G0_Hc]
    by_cases hz : z ∈ Az δ
    · rw [← lintegral_add_compl _ hS, mul_add]
      refine add_le_add ((mul_le_of_le_one_left' hd).trans ?_) ?_
      · rw [near_int]
        refine mul_le_mul_right ?_ _
        rw [← lintegral_const_mul' _ _ (ex_ne_top _)]
        refine (setLIntegral_mono' hB fun y hy => ?_).trans (setLIntegral_le_lintegral _ _)
        refine (mul_le_of_le_one_left' (prod_dens_le y)).trans ?_
        rw [← ex_add]
        refine ex_mono ?_
        have := (abs_le.1 (local_z (N := N) (i := i) (θ := θ) hβ hδ hδ1 hz hy)).1
        linarith
      · rw [mul_comm]
        refine mul_le_mul_left (far z _ hS.compl fun w hw => Or.inr ?_) _
        simpa only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies, not_forall] using hw
    · refine le_trans ?_ le_add_self
      rw [mul_comm]
      refine mul_le_mul_left ?_ _
      have h := far z Set.univ MeasurableSet.univ fun w _ => Or.inl (by simpa [Az] using hz)
      rwa [setLIntegral_univ] at h
  refine (lintegral_mono key).trans (le_of_eq ?_)
  rw [lintegral_add_right _ (measurable_dz.const_mul _), lintegral_const_mul' _ _ (ENNReal.pow_ne_top cH_ne_top),
    lintegral_const_mul' _ _ (ex_ne_top _), lintegral_const_mul' _ _ (ex_ne_top _)]
  rfl

theorem measurable_Yc (i : Fin 4) : Measurable fun p : (Fin 3 → ℂ) × (Off N → V3) => Yc i p.1 p.2 := by
  refine measurable_pi_lambda _ fun ℓ => ?_
  unfold Yc cfg
  split_ifs
  · exact measurable_const
  · unfold Zc
    rcases Fin.eq_self_or_eq_succAbove i ℓ.dir with h | ⟨j, h⟩
    · rw [h]; simp only [Fin.insertNth_apply_same]; exact measurable_const
    · rw [h]; simp only [Fin.insertNth_apply_succAbove]
      exact measurable_mk3.comp (measurable_const.prodMk ((measurable_pi_apply j).comp measurable_fst))
  · exact (measurable_pi_apply _).comp measurable_snd

theorem continuous_QT (θ : Fin 4 → ℝ) : Continuous (QT (N := N) θ) := by
  unfold QT Flin
  refine continuous_finsetSum _ fun p _ => continuous_nsq.comp ?_
  have h : ∀ (a : ℝ) (ℓ : Link (QTorus N)), Continuous fun Y : Link (QTorus N) → V3 => Rt a (Y ℓ) := fun a ℓ =>
    (Rt a).continuous_of_finiteDimensional.comp (continuous_apply ℓ)
  exact (((continuous_apply _).add (h _ _)).sub (continuous_apply _)).sub (h _ _)

theorem measurable_exQT (t : ℝ) (i : Fin 4) (θ : Fin 4 → ℝ) :
    Measurable fun p : (Fin 3 → ℂ) × (Off N → V3) => ex (-(t / 2 * QT θ (Yc i p.1 p.2))) :=
  measurable_ex.comp (((continuous_QT θ).measurable.comp (measurable_Yc i)).const_mul _).neg

/-- The Gaussian integral over small fluctuations. -/
theorem GG_near (hβ : 0 < β) (hσ : 0 < σ) (hσ1 : σ ≤ |Real.sin (θ i)|) (hδ : 0 < δ) :
    GG i θ β N ≤ (∫⁻ z in Az δ, ∫⁻ y in Set.univ.pi fun _ : Off N => Bl δ, ex (-(β / 2 * QT θ (Yc i z y)))) +
      ex (-(1 / 2 * lE N β σ δ)) * GG i θ (β / 2) N := by
  have hB : MeasurableSet (Set.univ.pi fun _ : Off N => Bl δ) := MeasurableSet.univ_pi fun _ => measurableSet_Bl δ
  have far : ∀ z (y : Off N → V3), ((∃ j, δ ≤ ‖z j‖) ∨ ∃ ℓ, δ ^ 2 ≤ nsq (y ℓ)) →
      ex (-(β / 2 * QT θ (Yc i z y))) ≤ ex (-(1 / 2 * lE N β σ δ)) * ex (-(β / 2 / 2 * QT θ (Yc i z y))) := fun z y h => by
    rw [← ex_add]
    refine ex_mono ?_
    have h1 := mul_le_mul_of_nonneg_left (coer (N := N) hσ hσ1 hδ h) (by linarith : 0 ≤ β / 4)
    unfold lE; linarith
  have key : ∀ z : Fin 3 → ℂ, ∫⁻ y : Off N → V3, ex (-(β / 2 * QT θ (Yc i z y))) ≤
      (Az δ).indicator (fun z => ∫⁻ y in Set.univ.pi fun _ : Off N => Bl δ, ex (-(β / 2 * QT θ (Yc i z y)))) z +
        ex (-(1 / 2 * lE N β σ δ)) * ∫⁻ y : Off N → V3, ex (-(β / 2 / 2 * QT θ (Yc i z y))) := fun z => by
    by_cases hz : z ∈ Az δ
    · rw [Set.indicator_of_mem hz, ← lintegral_add_compl _ hB]
      refine add_le_add le_rfl ?_
      rw [← lintegral_const_mul' _ _ (ex_ne_top _)]
      refine (setLIntegral_mono' hB.compl fun y hy => far z y (Or.inr ?_)).trans (setLIntegral_le_lintegral _ _)
      simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hy
      obtain ⟨ℓ, hℓ⟩ := hy
      exact ⟨ℓ, not_lt.1 hℓ⟩
    · refine le_trans ?_ le_add_self
      rw [← lintegral_const_mul' _ _ (ex_ne_top _)]
      exact lintegral_mono fun y => far z y (Or.inl (by simpa [Az] using hz))
  refine (lintegral_mono key).trans (le_of_eq ?_)
  rw [lintegral_add_right _ ((Measurable.lintegral_prod_right' (measurable_exQT (β / 2) i θ)).const_mul _),
    lintegral_indicator (measurableSet_Az δ), lintegral_const_mul' _ _ (ex_ne_top _)]
  rfl

/-- **Lower bound for small fluctuations.** -/
theorem in_lo (hβ : 0 ≤ β) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    dn δ ^ (nO N + 3) * (cH ^ nO N * (ex (-le3 N β δ) *
      ∫⁻ z in Az δ, ∫⁻ y in Set.univ.pi fun _ : Off N => Bl δ, ex (-(β / 2 * QT θ (Yc i z y))))) ≤
        ∫⁻ z in Az δ, dz z * G0 N β (Hc i θ z) := by
  have hd : dn δ ≠ ∞ := ENNReal.ofReal_ne_top
  have hB : MeasurableSet (Set.univ.pi fun _ : Off N => Bl δ) := MeasurableSet.univ_pi fun _ => measurableSet_Bl δ
  rw [← lintegral_const_mul' _ _ (ex_ne_top _), ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top cH_ne_top),
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hd)]
  refine setLIntegral_mono' (measurableSet_Az δ) fun z hz => ?_
  have h3 : dn δ ^ 3 ≤ dz z := by
    have := dn_pow_le (ι := Fin 3) (ρ := δ) (q := fun j => mk3 0 (z j)) fun j => by
      show nsq _ < δ ^ 2
      rw [nsq_mk3]; have := pow_lt_pow_left₀ (hz j) (norm_nonneg _) two_ne_zero; linarith
    rwa [Fintype.card_fin] at this
  rw [pow_add, mul_comm (dn δ ^ nO N), mul_assoc]
  refine mul_le_mul' h3 ?_
  rw [G0_Hc]
  refine le_trans ?_ (setLIntegral_le_lintegral (Set.univ.pi fun _ : Off N => Bn δ) _)
  rw [near_int, mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_const_mul' _ _ (ex_ne_top _), ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hd)]
  refine setLIntegral_mono' hB fun y hy => ?_
  refine mul_le_mul' (dn_pow_le fun ℓ => hy ℓ trivial) ?_
  rw [← ex_add]
  refine ex_mono ?_
  have := (abs_le.1 (local_z (N := N) (i := i) (θ := θ) hβ hδ hδ1 hz hy)).2
  linarith

theorem lint_dz_ne_top : ∫⁻ z, dz z ≠ ∞ := by
  have h1 := lintegral_pi_prod (ι := Fin 3) (volume : Measure ℂ) (f := fun _ z => TrackWC.dens (mk3 0 z))
    fun _ => measurable_dens.comp (measurable_mk3.comp measurable_prodMk_left)
  have h2 := lintegral_torus (φ := fun _ => 1) measurable_const
  simp only [mul_one, setLIntegral_const, one_mul] at h2
  have hI : volume Ia ≠ 0 := by unfold Ia; rw [Real.volume_Ioo]; simp [Real.pi_pos]
  have h3 : ∫⁻ z : ℂ, TrackWC.dens (mk3 0 z) ≠ ∞ := fun h => by
    rw [h, ENNReal.top_mul hI, ENNReal.mul_top cH_pos] at h2
    exact measure_ne_top sig Up h2
  show ∫⁻ z : Fin 3 → ℂ, ∏ j, TrackWC.dens (mk3 0 (z j)) ≠ ∞
  rw [volume_pi, h1]
  exact ENNReal.prod_ne_top fun _ _ => h3

end YangMills.TrackVW
