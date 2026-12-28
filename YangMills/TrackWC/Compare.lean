import YangMills.TrackWC.OneLoop
import YangMills.TrackWC.Weights

/-!
# Track WC, part 24: the defect of an asymptotically Wilson weight

`compare`: on a fixed box, a weight within the bounds `Bd ε δ β c` has the partition function of the Wilson weight at
`β`, up to `c^(number of plaquettes)` and a factor close to `1`. The constant cancels in the defect: `AW.defect`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMillsMassGap.R5 YangMills.TrackE YangMills.TrackD YangMills.TrackF

namespace YangMills.TrackWC

section box
variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- `1 - cos θ` summed over the plaquettes. -/
def sP (U : Cf N) : ℝ := ∑ p : Plaquette (QTorus N), ss (plaquetteHolonomy U p)

theorem sP_nonneg (U : Cf N) : 0 ≤ sP U := Finset.sum_nonneg fun _ _ => ss_nonneg _

theorem boltz_sP (κ : ℝ) (U : Cf N) : boltz κ U = Real.exp (-(κ * sP U)) := by
  unfold boltz wilsonAction sP
  congr 3
  refine Finset.sum_congr rfl fun p _ => ?_
  have := one_sub_tr (plaquetteHolonomy U p)
  unfold plaqTerm ss
  push_cast
  exact this

variable (N) in
/-- Number of plaquettes. -/
def cP : ℕ := Fintype.card (Plaquette (QTorus N))

theorem zR_int (κ : ℝ) : zR N κ = ∫ U : Cf N, Real.exp (-(κ * sP U)) ∂haarConfigG UGroup.su2 (Site := QTorus N) := by
  rw [zR, ← partition_eq]
  simp only [← boltz_sP]
  exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun U => (Real.exp_pos _).le)
    (continuous_boltz κ).aestronglyMeasurable).symm

theorem cont_sP (κ : ℝ) : Continuous fun U : Cf N => Real.exp (-(κ * sP U)) := by
  simp only [← boltz_sP]; exact continuous_boltz κ

theorem int_cf {F : Cf N → ℝ} (hF : Continuous F) : Integrable F (haarConfigG UGroup.su2 (Site := QTorus N)) :=
  integrable_of_cont _ hF

theorem zR_pos (κ : ℝ) : 0 < zR N κ := by
  rw [zR_int]
  exact integral_pos_of_cont _ (cont_sP κ) fun _ => Real.exp_pos _

theorem ZW_int (g : S2 → ℝ) : ZW UGroup.su2 g 1 N =
    ∫ U : Cf N, ∏ p : Plaquette (QTorus N), g (plaquetteHolonomy U p) ∂haarConfigG UGroup.su2 (Site := QTorus N) := by
  rw [ZW, dif_pos fun μ => Nat.pos_of_ne_zero (NeZero.ne (N μ))]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [twist, ite_self, one_mul]

theorem cont_prod {g : S2 → ℝ} (hg : Continuous g) :
    Continuous fun U : Cf N => ∏ p : Plaquette (QTorus N), g (plaquetteHolonomy U p) :=
  continuous_finsetProd _ fun p _ => hg.comp (continuous_holonomy p)

theorem prod_exp (c a κ : ℝ) (U : Cf N) : ∏ p : Plaquette (QTorus N), (c * Real.exp (a - κ * ss (plaquetteHolonomy U p))) =
    c ^ cP N * Real.exp (cP N * a) * Real.exp (-(κ * sP U)) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum, mul_assoc, ← Real.exp_add]
  congr 2
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, sP, cP]; ring

theorem ZW_upper {g : S2 → ℝ} (hg : Continuous g) (hg0 : ∀ u, 0 < g u) {ε δ β c : ℝ} (h : Bd ε δ β c g) :
    ZW UGroup.su2 g 1 N ≤ c ^ cP N * Real.exp (cP N * ε) * zR N ((1 - ε) * β) := by
  rw [ZW_int, zR_int, ← integral_const_mul]
  refine integral_mono (int_cf (cont_prod hg)) ((int_cf (cont_sP _)).const_mul _) fun U => ?_
  dsimp only
  rw [← prod_exp]
  exact Finset.prod_le_prod (fun p _ => (hg0 _).le) fun p _ => h.1 _

theorem ZW_lower {g : S2 → ℝ} (hg : Continuous g) (hg0 : ∀ u, 0 < g u) {ε δ β c : ℝ} (hc : 0 < c)
    (hβ : 0 ≤ (1 + ε) * β) (h : Bd ε δ β c g) :
    c ^ cP N * Real.exp (cP N * -ε) * (zR N ((1 + ε) * β) -
      Real.exp (-((1 + ε) * β * δ / 2)) * zR N ((1 + ε) * β / 2)) ≤ ZW UGroup.su2 g 1 N := by
  set κ := (1 + ε) * β with hκ
  rw [ZW_int, zR_int, zR_int, ← integral_const_mul, ← integral_sub (int_cf (cont_sP _)) ((int_cf (cont_sP _)).const_mul _),
    ← integral_const_mul]
  refine integral_mono (((int_cf (cont_sP _)).sub ((int_cf (cont_sP _)).const_mul _)).const_mul _)
    (int_cf (cont_prod hg)) fun U => ?_
  dsimp only
  have hk : 0 < c ^ cP N * Real.exp (cP N * -ε) := by positivity
  by_cases hU : ∀ p : Plaquette (QTorus N), ss (plaquetteHolonomy U p) ≤ δ
  · have h1 : c ^ cP N * Real.exp (cP N * -ε) * Real.exp (-(κ * sP U)) ≤
        ∏ p : Plaquette (QTorus N), g (plaquetteHolonomy U p) := by
      rw [← prod_exp]
      exact Finset.prod_le_prod (fun p _ => by positivity) fun p _ => h.2 _ (hU p)
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hk.le) h1
  · rw [not_forall] at hU
    obtain ⟨p, hp⟩ := hU
    have h1 : δ ≤ sP U := (not_le.1 hp).le.trans (Finset.single_le_sum (f := fun p => ss (plaquetteHolonomy U p))
      (fun _ _ => ss_nonneg _) (Finset.mem_univ p))
    have h2 : Real.exp (-(κ * sP U)) - Real.exp (-(κ * δ / 2)) * Real.exp (-(κ / 2 * sP U)) ≤ 0 := by
      rw [sub_nonpos, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left h1 hβ
      linarith
    exact (mul_nonpos_of_nonneg_of_nonpos hk.le h2).trans (Finset.prod_nonneg fun p _ => (hg0 _).le)

/-! ## Slow variation of the partition function -/

theorem zR_up {t η : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hη : 0 < η) : ∀ᶠ β : ℝ in atTop,
    Real.log (zR N (t * β)) ≤ Real.log (zR N β) + Real.log (upf (nO N) t) + η := by
  have a1 := (Metric.tendsto_nhds.1 (log_asymp (N := N))) (η / 2) (by positivity)
  have a2 := (tendsto_id.const_mul_atTop ht).eventually a1
  have a3 := (tendsto_id.const_mul_atTop ht).eventually (Wm_pos (N := N))
  filter_upwards [a1, a2, a3, Wm_pos (N := N), eventually_gt_atTop 0] with β b1 b2 b3 b4 h0
  simp only [id] at b2 b3
  rw [Real.dist_eq, sub_zero] at b1 b2
  have h1 := Wm_up (N := N) (β := β) ht ht1
  change Wm N (t * β) ≤ _ at h1
  have hst := Real.sqrt_pos.2 ht
  have hu : 0 < upf (nO N) t := by unfold upf; positivity
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Wm_ne_top h0.le)) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hu.le] at h2
  have h3 := Real.log_le_log b3 h2
  rw [Real.log_mul hu.ne' b4.ne'] at h3
  have := (abs_lt.1 b1).1
  have := (abs_lt.1 b2).2
  linarith

theorem zR_lo {t η : ℝ} (ht : 1 ≤ t) (hη : 0 < η) : ∀ᶠ β : ℝ in atTop,
    Real.log (zR N β) ≤ Real.log (zR N (t * β)) + Real.log (lof (nO N) t) + η := by
  have ht0 : 0 < t := by linarith
  have a1 := (Metric.tendsto_nhds.1 (log_asymp (N := N))) (η / 2) (by positivity)
  have a2 := (tendsto_id.const_mul_atTop ht0).eventually a1
  have a3 := (tendsto_id.const_mul_atTop ht0).eventually (Wm_pos (N := N))
  filter_upwards [a1, a2, a3, Wm_pos (N := N), eventually_gt_atTop 0] with β b1 b2 b3 b4 h0
  simp only [id] at b2 b3
  rw [Real.dist_eq, sub_zero] at b1 b2
  have h1 := Wm_lo (N := N) (β := β) ht
  change _ ≤ _ * Wm N (t * β) at h1
  have hst := Real.sqrt_pos.2 ht0
  have hu : 0 < lof (nO N) t := by unfold lof; positivity
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Wm_ne_top (by positivity))) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hu.le] at h2
  have h3 := Real.log_le_log b4 h2
  rw [Real.log_mul hu.ne' b3.ne'] at h3
  have := (abs_lt.1 b1).2
  have := (abs_lt.1 b2).1
  linarith

/-- **Comparison with the Wilson weight on a fixed box.** -/
theorem compare {η : ℝ} (hη : 0 < η) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ δ : ℝ, 0 < δ → ∀ᶠ β : ℝ in atTop,
    ∀ (g : S2 → ℝ) (c : ℝ), Continuous g → (∀ u, 0 < g u) → 0 < c → Bd ε δ β c g →
      |Real.log (ZW UGroup.su2 g 1 N) - (cP N * Real.log c + Real.log (zR N β))| ≤ η := by
  set m := nO N
  have c1 : ContinuousAt (fun ε : ℝ => cP N * ε + Real.log (upf m (1 - ε))) 0 := by
    refine ContinuousAt.add (by fun_prop) (ContinuousAt.log ?_ (by simp [upf]))
    unfold upf
    refine ContinuousAt.mul (ContinuousAt.inv₀ (by fun_prop) (by simp)) (ContinuousAt.inv₀ (by fun_prop) (by simp))
  have c2 : ContinuousAt (fun ε : ℝ => cP N * ε + Real.log (lof m (1 + ε))) 0 := by
    refine ContinuousAt.add (by fun_prop) (ContinuousAt.log ?_ (by simp [lof]))
    unfold lof; fun_prop
  have e1 : ∀ᶠ ε : ℝ in 𝓝 0, cP N * ε + Real.log (upf m (1 - ε)) < η / 4 :=
    c1.eventually_lt continuousAt_const (by simp [upf]; linarith)
  have e2 : ∀ᶠ ε : ℝ in 𝓝 0, cP N * ε + Real.log (lof m (1 + ε)) < η / 4 :=
    c2.eventually_lt continuousAt_const (by simp [lof]; linarith)
  filter_upwards [e1.filter_mono nhdsWithin_le_nhds, e2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds] with ε h1 h2 hε hε1 δ hδ
  have hε : 0 < ε := hε
  have hup := zR_up (N := N) (t := 1 - ε) (by linarith) (by linarith) (by positivity : 0 < η / 4)
  have hlo := zR_lo (N := N) (t := 1 + ε) (by linarith) (by positivity : 0 < η / 4)
  have hhalf := ((tendsto_id.const_mul_atTop (by linarith : 0 < 1 + ε)).eventually
    (zR_up (N := N) (t := 1 / 2) (by norm_num) (by norm_num) one_pos))
  -- the exponential error
  set D := Real.exp (Real.log (upf m (1 / 2)) + 1) with hD
  have hsm : 0 < 1 - Real.exp (-(η / 4)) := by rw [sub_pos]; exact Real.exp_lt_one_iff.2 (by linarith)
  have herr : ∀ᶠ β : ℝ in atTop, Real.exp (-((1 + ε) * δ / 2 * β)) * D ≤ 1 - Real.exp (-(η / 4)) := by
    have h3 : Tendsto (fun β : ℝ => Real.exp (-((1 + ε) * δ / 2 * β)) * D) atTop (𝓝 (0 * D)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))).mul_const D
    rw [zero_mul] at h3
    exact h3.eventually_le_const hsm
  filter_upwards [hup, hlo, hhalf, herr, eventually_gt_atTop 0] with β hup hlo hhalf herr hβ g c hg hg0 hc hB
  simp only [id] at hhalf
  have hκ : 0 ≤ (1 + ε) * β := by positivity
  have u1 := ZW_upper (N := N) hg hg0 hB
  have l1 := ZW_lower (N := N) hg hg0 hc hκ hB
  have hZ : 0 < ZW UGroup.su2 g 1 N := by
    rw [ZW_int]; exact integral_pos_of_cont _ (cont_prod hg) fun U => Finset.prod_pos fun p _ => hg0 _
  have z0 := zR_pos (N := N) β
  have z1 := zR_pos (N := N) ((1 - ε) * β)
  have z2 := zR_pos (N := N) ((1 + ε) * β)
  have hcP : 0 < c ^ cP N := by positivity
  -- upper
  have u2 := Real.log_le_log hZ u1
  rw [Real.log_mul (by positivity) z1.ne', Real.log_mul hcP.ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at u2
  -- lower
  have h4 : zR N ((1 + ε) * β / 2) ≤ D * zR N ((1 + ε) * β) := by
    rw [show 1 / 2 * ((1 + ε) * β) = (1 + ε) * β / 2 by ring] at hhalf
    have h5 := Real.exp_le_exp.2 hhalf
    rw [Real.exp_log (zR_pos _), add_assoc, Real.exp_add, Real.exp_log z2] at h5
    exact h5.trans_eq (mul_comm _ _)
  have h6 : Real.exp (-(η / 4)) * zR N ((1 + ε) * β) ≤ zR N ((1 + ε) * β) -
      Real.exp (-((1 + ε) * β * δ / 2)) * zR N ((1 + ε) * β / 2) := by
    have h7 : Real.exp (-((1 + ε) * β * δ / 2)) * zR N ((1 + ε) * β / 2) ≤
        (1 - Real.exp (-(η / 4))) * zR N ((1 + ε) * β) := by
      calc _ ≤ Real.exp (-((1 + ε) * β * δ / 2)) * (D * zR N ((1 + ε) * β)) :=
            mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
        _ = Real.exp (-((1 + ε) * δ / 2 * β)) * D * zR N ((1 + ε) * β) := by
            rw [show (1 + ε) * β * δ / 2 = (1 + ε) * δ / 2 * β by ring]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right herr z2.le
    linarith
  have l2 := (mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ c ^ cP N * Real.exp (cP N * -ε))).trans l1
  have l3 := Real.log_le_log (by positivity) l2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hcP.ne' (Real.exp_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' z2.ne', Real.log_pow, Real.log_exp, Real.log_exp] at l3
  exact abs_le.2 ⟨by linarith, by linarith⟩

end box

theorem cP_bx (T M : ℕ) [NeZero T] [NeZero M] : (cP (bx T M) : ℝ) = 6 * (T * (M : ℝ) ^ 3) := by
  rw [← nV_bx, cP, card_plaquette]; push_cast; rfl

/-- **The defect of an asymptotically Wilson weight** at a fixed box is that of the Wilson weight. -/
theorem AW.defect {f : ℝ → S2 → ℝ} (hf : AW 1 f) (L : ℕ) [NeZero L] :
    Tendsto (fun β => defectW UGroup.su2 (f β) L - Dz β L) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨ε, ⟨⟨h1, h2⟩, hε⟩, hε1⟩ := (((compare (N := bx L (2 * L)) (by positivity : 0 < η / 4)).and
    (compare (N := bx (2 * L) (2 * L)) (by positivity : 0 < η / 4))).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0) |>.and
      ((eventually_lt_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨δ, hδ, h3⟩ := hf.bd ε hε hε1
  filter_upwards [h1 δ hδ, h2 δ hδ, h3] with β b1 b2 ⟨c, hc, hB⟩
  rw [one_mul] at hB
  have a1 := b1 (f β) c (hf.cont β) (hf.pos β) hc hB
  have a2 := b2 (f β) c (hf.cont β) (hf.pos β) hc hB
  rw [cP_bx] at a1 a2
  rw [Real.dist_eq, sub_zero]
  unfold defectW YangMillsMassGap.E8.seed0 Dz
  dsimp only
  rw [← bx_eq, ← bx_eq]
  push_cast at a1 a2
  have e : 6 * (2 * (L : ℝ) * (2 * L) ^ 3) = 2 * (6 * (L * (2 * (L : ℝ)) ^ 3)) := by ring
  rw [e] at a2
  obtain ⟨p1, p2⟩ := abs_le.1 a1
  obtain ⟨q1, q2⟩ := abs_le.1 a2
  exact abs_lt.2 ⟨by linarith, by linarith⟩

end YangMills.TrackWC
