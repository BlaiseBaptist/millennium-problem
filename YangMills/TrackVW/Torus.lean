import YangMills.TrackWC.Core

/-!
# Track VW, part 1: coordinates around the maximal torus

`Tq θ = cos θ + i sin θ`. `mk3 a z`: the imaginary quaternion with neutral part `a` and charged part `z`. `Rt φ`: rotation of the
charged part. `Ut θ Y ℓ = ug (Y ℓ) · Tq (θ on wrapping links)`: links around the flat connection with angles `θ`.
`En_local`: the action is the quadratic form `QT θ` up to `308 P δ³`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Quaternion YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMillsMassGap.R5 YangMills.TrackE YangMills.TrackD YangMills.TrackWC

namespace YangMills.TrackVW

/-- Neutral and charged part. -/
def mk3 (a : ℝ) (z : ℂ) : V3 := ![a, z.re, z.im]

theorem nsq_mk3 (a : ℝ) (z : ℂ) : nsq (mk3 a z) = a ^ 2 + ‖z‖ ^ 2 := by
  rw [nsq_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [mk3]; ring

theorem mk3_zero : mk3 0 0 = 0 := by funext i; fin_cases i <;> simp [mk3]

theorem norm_quat_sq (q : ℍ[ℝ]) : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [sq, ← normSq_eq_norm_mul_self, Quaternion.normSq_def']

theorem exists_Tq (θ : ℝ) : ∃ u : S2, qt u = ⟨Real.cos θ, Real.sin θ, 0, 0⟩ := by
  refine exists_qt ?_
  have h2 := Real.sin_sq_add_cos_sq θ
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [norm_quat_sq]; simp only; linarith

/-- The element of the maximal torus with angle `θ`. -/
def Tq (θ : ℝ) : S2 := (exists_Tq θ).choose
theorem qt_Tq (θ : ℝ) : qt (Tq θ) = ⟨Real.cos θ, Real.sin θ, 0, 0⟩ := (exists_Tq θ).choose_spec

theorem Tq_zero : Tq 0 = 1 := by
  apply qt_injective
  rw [qt_Tq, qt_one]; ext <;> simp

theorem Tq_comm (a b : ℝ) : qt (Tq a) * qt (Tq b) = qt (Tq b) * qt (Tq a) := by
  rw [qt_Tq, qt_Tq]; ext <;> simp <;> ring

/-- Rotation of the charged part. -/
def Rt (φ : ℝ) : V3 →ₗ[ℝ] V3 where
  toFun q := ![q 0, Real.cos φ * q 1 - Real.sin φ * q 2, Real.sin φ * q 1 + Real.cos φ * q 2]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by funext i; fin_cases i <;> simp <;> ring

theorem Rt_apply (φ : ℝ) (q : V3) :
    Rt φ q = ![q 0, Real.cos φ * q 1 - Real.sin φ * q 2, Real.sin φ * q 1 + Real.cos φ * q 2] := rfl

theorem nsq_Rt (φ : ℝ) (q : V3) : nsq (Rt φ q) = nsq q := by
  rw [nsq_eq, nsq_eq, Rt_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (q 1 ^ 2 + q 2 ^ 2) * Real.sin_sq_add_cos_sq φ

theorem Rt_zero (q : V3) : Rt 0 q = q := by funext i; fin_cases i <;> simp [Rt_apply]

theorem Tq_im (θ : ℝ) (q : V3) : qt (Tq θ) * im q = im (Rt (2 * θ) q) * qt (Tq θ) := by
  have h := Real.sin_sq_add_cos_sq θ
  rw [qt_Tq, im_apply, im_apply, Rt_apply, Real.cos_two_mul, Real.sin_two_mul]
  ext
  · simp; ring
  · simp; ring
  · simp; linear_combination (-2 * Real.cos θ * q 1) * h
  · simp; linear_combination (-2 * Real.cos θ * q 2) * h

theorem Tq_ug (θ : ℝ) (q : V3) : qt (Tq θ) * qt (ug q) = qt (ug (Rt (2 * θ) q)) * qt (Tq θ) := by
  have e : sf (Rt (2 * θ) q) = sf q := by unfold sf; rw [nsq_Rt]
  rw [qt_ug, qt_ug, e, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, Tq_im]

/-- The chart is linear up to second order. -/
theorem ug_lin {q : V3} {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : nsq q ≤ δ ^ 2) : ‖qt (ug q) - (1 + im q)‖ ≤ 2 * δ ^ 2 := by
  have e : qt (ug q) - (1 + im q) = (sf q - 1) • (1 + im q) := by rw [qt_ug, sub_smul, one_smul]
  have h1 := norm_im_le hδ h
  have h2 := norm_add_le (1 : ℍ[ℝ]) (im q)
  rw [norm_one] at h2
  have h3 := one_sub_sf_le q
  have h4 := sf_le_one q
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith), mul_comm]
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)

theorem mul_lin {q q' : V3} {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : nsq q ≤ δ ^ 2) (h' : nsq q' ≤ δ ^ 2) :
    ‖qt (ug q) * qt (ug q') - (1 + im q + im q')‖ ≤ 7 * δ ^ 2 := by
  have a := ug_lin hδ hδ1 h
  have b := ug_lin hδ hδ1 h'
  have c := norm_im_le hδ h
  have d := norm_im_le hδ h'
  have e : qt (ug q) * qt (ug q') - (1 + im q + im q') = (qt (ug q) - (1 + im q)) * qt (ug q') +
      (1 + im q) * (qt (ug q') - (1 + im q')) + im q * im q' := by noncomm_ring
  have f := norm_add_le (1 : ℍ[ℝ]) (im q)
  rw [norm_one] at f
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have g1 := norm_add_le ((qt (ug q) - (1 + im q)) * qt (ug q')) ((1 + im q) * (qt (ug q') - (1 + im q')))
  rw [norm_mul_qt] at g1
  have g2 : ‖(1 + im q) * (qt (ug q') - (1 + im q'))‖ ≤ 2 * (2 * δ ^ 2) :=
    (norm_mul_le _ _).trans (mul_le_mul (by linarith) b (norm_nonneg _) (by norm_num))
  have g3 : ‖im q * im q'‖ ≤ δ * δ := (norm_mul_le _ _).trans (mul_le_mul c d (norm_nonneg _) hδ)
  nlinarith

section
variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- Links around the flat connection with angles `θ`. -/
def Ut (θ : Fin 4 → ℝ) (Y : Link (QTorus N) → V3) : Cf N := fun ℓ => ug (Y ℓ) * Tq (rf 0 θ ℓ)

/-- The linearized plaquette. -/
def Flin (θ : Fin 4 → ℝ) (Y : Link (QTorus N) → V3) (p : Plaquette (QTorus N)) : V3 :=
  Y (la p) + Rt (2 * rf 0 θ (la p)) (Y (lb p)) - Y (ld p) - Rt (2 * rf 0 θ (ld p)) (Y (lc p))

/-- The quadratic form. -/
def QT (θ : Fin 4 → ℝ) (Y : Link (QTorus N) → V3) : ℝ := ∑ p, nsq (Flin θ Y p)

theorem QT_nonneg (θ : Fin 4 → ℝ) (Y : Link (QTorus N) → V3) : 0 ≤ QT θ Y := Finset.sum_nonneg fun _ _ => nsq_nonneg _

theorem QT_smul (θ : Fin 4 → ℝ) (t : ℝ) (Y : Link (QTorus N) → V3) : QT θ (t • Y) = t ^ 2 * QT θ Y := by
  unfold QT
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← nsq_smul]
  congr 1
  simp only [Flin, Pi.smul_apply, map_smul, smul_sub, smul_add]

theorem norm_Fp_Ut (θ : Fin 4 → ℝ) (Y : Link (QTorus N) → V3) (p : Plaquette (QTorus N)) :
    ‖Fp (Ut θ Y) p‖ = ‖qt (ug (Y (la p))) * qt (ug (Rt (2 * rf 0 θ (la p)) (Y (lb p)))) -
      qt (ug (Y (ld p))) * qt (ug (Rt (2 * rf 0 θ (ld p)) (Y (lc p))))‖ := by
  unfold Fp Ut
  simp only [qt_mul, rf_lb, rf_lc]
  set a := rf 0 θ (la p)
  set d := rf 0 θ (ld p)
  have h1 := Tq_ug a (Y (lb p))
  have h2 := Tq_ug d (Y (lc p))
  have h3 := Tq_comm d a
  have e1 : qt (ug (Y (la p))) * qt (Tq a) * (qt (ug (Y (lb p))) * qt (Tq d)) =
      qt (ug (Y (la p))) * qt (ug (Rt (2 * a) (Y (lb p)))) * qt (Tq a * Tq d) := by
    rw [qt_mul, mul_assoc, ← mul_assoc (qt (Tq a)), h1]; simp only [mul_assoc]
  have e2 : qt (ug (Y (ld p))) * qt (Tq d) * (qt (ug (Y (lc p))) * qt (Tq a)) =
      qt (ug (Y (ld p))) * qt (ug (Rt (2 * d) (Y (lc p)))) * qt (Tq a * Tq d) := by
    rw [qt_mul, ← h3, mul_assoc, ← mul_assoc (qt (Tq d)), h2]; simp only [mul_assoc]
  rw [e1, e2, ← sub_mul, norm_mul_qt]

theorem norm_four_im (a b c d : V3) {δ : ℝ} (ha : ‖im a‖ ≤ δ) (hb : ‖im b‖ ≤ δ) (hc : ‖im c‖ ≤ δ) (hd : ‖im d‖ ≤ δ) :
    ‖im (a + b - c - d)‖ ≤ 4 * δ := by
  rw [map_sub, map_sub, map_add]
  have h1 := norm_sub_le (im a + im b - im c) (im d)
  have h2 := norm_sub_le (im a + im b) (im c)
  have h3 := norm_add_le (im a) (im b)
  linarith

variable (N) in
/-- Number of plaquettes. -/
def nP : ℝ := (Fintype.card (Plaquette (QTorus N)) : ℝ)

theorem nP_nonneg : 0 ≤ nP N := Nat.cast_nonneg _

/-- **The action near a flat connection.** -/
theorem En_local (θ : Fin 4 → ℝ) {Y : Link (QTorus N) → V3} {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : ∀ ℓ, nsq (Y ℓ) ≤ δ ^ 2) :
    |En (Ut θ Y) - QT θ Y| ≤ 308 * nP N * δ ^ 3 := by
  have key : ∀ p : Plaquette (QTorus N), |‖Fp (Ut θ Y) p‖ ^ 2 - nsq (Flin θ Y p)| ≤ 308 * δ ^ 3 := fun p => by
    rw [norm_Fp_Ut, ← norm_im_sq]
    have r1 : nsq (Rt (2 * rf 0 θ (la p)) (Y (lb p))) ≤ δ ^ 2 := by rw [nsq_Rt]; exact h _
    have r2 : nsq (Rt (2 * rf 0 θ (ld p)) (Y (lc p))) ≤ δ ^ 2 := by rw [nsq_Rt]; exact h _
    have h1 := mul_lin hδ hδ1 (h (la p)) r1
    have h2 := mul_lin hδ hδ1 (h (ld p)) r2
    have h3 : ‖im (Flin θ Y p)‖ ≤ 4 * δ := norm_four_im _ _ _ _ (norm_im_le hδ (h _)) (norm_im_le hδ r1)
      (norm_im_le hδ (h _)) (norm_im_le hδ r2)
    set A := qt (ug (Y (la p))) * qt (ug (Rt (2 * rf 0 θ (la p)) (Y (lb p))))
    set B := qt (ug (Y (ld p))) * qt (ug (Rt (2 * rf 0 θ (ld p)) (Y (lc p))))
    have e : A - B - im (Flin θ Y p) = (A - (1 + im (Y (la p)) + im (Rt (2 * rf 0 θ (la p)) (Y (lb p))))) -
        (B - (1 + im (Y (ld p)) + im (Rt (2 * rf 0 θ (ld p)) (Y (lc p))))) := by
      unfold Flin; rw [map_sub, map_sub, map_add]; abel
    have h4 : ‖A - B - im (Flin θ Y p)‖ ≤ 14 * δ ^ 2 := by
      rw [e]; refine (norm_sub_le _ _).trans ?_; linarith
    have h5 := (abs_norm_sub_norm_le (A - B) (im (Flin θ Y p))).trans h4
    have h6 := (abs_le.1 h5).2
    have hd2 : δ ^ 2 ≤ δ := by nlinarith
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ (22 * δ) * (14 * δ ^ 2) := mul_le_mul (by linarith) h5 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  unfold En QT
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => key p).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nP]; ring

/-! ## The gauge -/

/-- Constant modes: direction `i` in the torus, the others with a charged part. -/
def Zc (i : Fin 4) (z : Fin 3 → ℂ) : Fin 4 → V3 := i.insertNth 0 fun j => mk3 0 (z j)

theorem Zc_same (i : Fin 4) (z : Fin 3 → ℂ) : Zc i z i = 0 := by unfold Zc; exact Fin.insertNth_apply_same _ _ _
theorem Zc_succ (i : Fin 4) (z : Fin 3 → ℂ) (j : Fin 3) : Zc i z (i.succAbove j) = mk3 0 (z j) := by
  unfold Zc; exact Fin.insertNth_apply_succAbove _ _ _ _

/-- The constant modes as group elements. -/
def Hc (i : Fin 4) (θ : Fin 4 → ℝ) (z : Fin 3 → ℂ) (μ : Fin 4) : S2 := ug (Zc i z μ) * Tq (θ μ)

/-- All links. -/
def Yc (i : Fin 4) (z : Fin 3 → ℂ) (y : Off N → V3) : Link (QTorus N) → V3 := cfg 0 (Zc i z) y

theorem cfg_Hc (i : Fin 4) (θ : Fin 4 → ℝ) (z : Fin 3 → ℂ) (w : Off N → S2) :
    (cfg 1 (Hc i θ z) fun ℓ : Off N => w ℓ * Tq (rf 0 θ ℓ.1)) =
      fun ℓ => cfg 1 (fun μ => ug (Zc i z μ)) w ℓ * Tq (rf 0 θ ℓ) := by
  funext ℓ
  by_cases ht : Tree ℓ
  · rw [cfg_tree _ _ _ ht, cfg_tree _ _ _ ht, rf, if_neg ht.not_wrap, Tq_zero, one_mul]
  · by_cases hs : Spec ℓ
    · rw [cfg_spec _ _ _ hs, cfg_spec _ _ _ hs, rf, if_pos hs.wrap]; rfl
    · rw [cfg_off _ _ _ ⟨ℓ, ht, hs⟩, cfg_off _ _ _ ⟨ℓ, ht, hs⟩]

theorem cfg_Ut (i : Fin 4) (θ : Fin 4 → ℝ) (z : Fin 3 → ℂ) (y : Off N → V3) :
    (cfg 1 (Hc i θ z) fun ℓ : Off N => ug (y ℓ) * Tq (rf 0 θ ℓ.1)) = Ut θ (Yc i z y) := by
  rw [cfg_Hc i θ z fun ℓ => ug (y ℓ)]
  funext ℓ
  rw [show cfg 1 (fun μ => ug (Zc i z μ)) (fun ℓ => ug (y ℓ)) ℓ = ug (cfg 0 (Zc i z) y ℓ) from
    congrFun (cfg_ug (Zc i z) y) ℓ]
  rfl

theorem norm_cq_Tq (θ : ℝ) (z : ℂ) : ‖cq (qt (Tq θ)) (im (mk3 0 z))‖ = 2 * |Real.sin θ| * ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have e : cq (qt (Tq θ)) (im (mk3 0 z)) = ⟨0, 0, -2 * Real.sin θ * z.im, 2 * Real.sin θ * z.re⟩ := by
    rw [cq, qt_Tq, im_apply]
    ext <;> simp [mk3] <;> ring
  have h1 : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h2 : (2 * |Real.sin θ| * ‖z‖) ^ 2 = 4 * |Real.sin θ| ^ 2 * ‖z‖ ^ 2 := by ring
  rw [e, norm_quat_sq, h2, h1, sq_abs]
  simp only; ring

theorem norm_cq_comm (a b : ℍ[ℝ]) : ‖cq a b‖ = ‖cq b a‖ := by
  rw [← norm_neg]; congr 1; unfold cq; abel

/-- **Large fluctuations cost energy.** -/
theorem conc {i : Fin 4} {θ : Fin 4 → ℝ} {σ δ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ |Real.sin (θ i)|) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {z : Fin 3 → ℂ} {w : Off N → S2} (h : (∃ j, δ ≤ ‖z j‖) ∨ ∃ ℓ, w ℓ ∉ Bn δ) :
    (σ * δ / (40 * KS N)) ^ 2 ≤ En (cfg 1 (Hc i θ z) fun ℓ : Off N => w ℓ * Tq (rf 0 θ ℓ.1)) := by
  set U := cfg 1 (Hc i θ z) fun ℓ : Off N => w ℓ * Tq (rf 0 θ ℓ.1) with hU
  have hK := KS_ge_one N
  have hσ2 : σ ≤ 1 := hσ1.trans (Real.abs_sin_le_one _)
  have hE := Real.sqrt_nonneg (En U)
  -- a large charged constant mode
  have big : ∀ (ε : ℝ) (j : Fin 3), 0 < ε → ε ≤ 1 → ε ≤ ‖z j‖ → σ * ε ≤ 5 * KS N * √(En U) := fun ε j hε hε1 hj => by
    have h1 : ‖cq (qt (Hc i θ z i)) (qt (Hc i θ z (i.succAbove j)))‖ ≤ 5 * KS N * √(En U) := by
      rcases lt_or_gt_of_ne (Fin.succAbove_ne i j) with hl | hl
      · rw [norm_cq_comm]; exact global_comm _ _ hl
      · exact global_comm _ _ hl
    have e : cq (qt (Hc i θ z i)) (qt (Hc i θ z (i.succAbove j))) =
        sf (mk3 0 (z j)) • (cq (qt (Tq (θ i))) (im (mk3 0 (z j))) * qt (Tq (θ (i.succAbove j)))) := by
      unfold Hc
      rw [Zc_same, Zc_succ, ug_zero, one_mul, qt_mul, qt_ug]
      have := Tq_comm (θ i) (θ (i.succAbove j))
      unfold cq
      rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, ← smul_sub]
      congr 1
      rw [add_mul, one_mul, mul_add, add_mul, this, sub_mul]
      simp only [mul_assoc]
      rw [this]; abel
    rw [e, norm_smul, norm_mul_qt, norm_cq_Tq, Real.norm_eq_abs, abs_of_pos (sf_pos _)] at h1
    have h2 : ε / 2 ≤ sf (mk3 0 (z j)) * ‖z j‖ := by
      refine (sq_le_sq₀ (by linarith) (mul_nonneg (sf_pos _).le (norm_nonneg _))).1 ?_
      have hp : 0 < 1 + ‖z j‖ ^ 2 := by positivity
      rw [mul_pow, sf, nsq_mk3, inv_pow, Real.sq_sqrt (by positivity), zero_pow two_ne_zero, zero_add, inv_mul_eq_div,
        le_div_iff₀ hp]
      have h3 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
      have h4 := pow_le_pow_left₀ hε.le hj 2
      nlinarith [sq_nonneg ‖z j‖]
    refine le_trans ?_ h1
    calc σ * ε = 2 * σ * (ε / 2) := by ring
      _ ≤ 2 * |Real.sin (θ i)| * (sf (mk3 0 (z j)) * ‖z j‖) := by gcongr
      _ = _ := by ring
  have fin : σ * δ ≤ 40 * KS N * √(En U) := by
    by_cases hz : ∃ j, δ / 8 ≤ ‖z j‖
    · obtain ⟨j, hj⟩ := hz
      have := big (δ / 8) j (by linarith) (by linarith) hj
      linarith
    · rw [not_exists] at hz
      have hz' : ∀ μ, ‖qt (ug (Zc i z μ)) - 1‖ ≤ δ / 4 := fun μ => by
        have : ug (Zc i z μ) ∈ Bn (δ / 8) := by
          refine ug_mem_Bn.2 ?_
          show nsq _ < _
          rcases Fin.eq_self_or_eq_succAbove i μ with rfl | ⟨j, rfl⟩
          · rw [Zc_same, nsq_eq_zero.2 rfl]; positivity
          · rw [Zc_succ, nsq_mk3, zero_pow two_ne_zero, zero_add]
            exact pow_lt_pow_left₀ (not_le.1 (hz j)) (norm_nonneg _) two_ne_zero
        have := dist_of_mem_Bn (by linarith) this
        linarith
      rcases h with ⟨j, hj⟩ | ⟨ℓ, hℓ⟩
      · exact absurd (by linarith) (hz j)
      have h1 : δ / 2 ≤ ‖qt (w ℓ) - 1‖ := by
        by_contra hc; exact hℓ (mem_Bn_of_dist hδ hδ1 (not_le.1 hc))
      have h2 := global_link (Hc i θ z) (fun ℓ : Off N => w ℓ * Tq (rf 0 θ ℓ.1)) ℓ.1
      rw [cfg_off] at h2
      have h3 : ‖qt (w ℓ) - 1‖ ≤ KS N * √(En U) + δ / 4 := by
        by_cases hw : Wrap ℓ.1
        · have e : qt (w ℓ * Tq (rf 0 θ ℓ.1)) - qt (rf 1 (Hc i θ z) ℓ.1) =
              (qt (w ℓ) - qt (ug (Zc i z ℓ.1.dir))) * qt (Tq (θ ℓ.1.dir)) := by
            rw [rf, if_pos hw, rf, if_pos hw, Hc, qt_mul, qt_mul, sub_mul]
          rw [e, norm_mul_qt] at h2
          have h4 := norm_add_le (qt (w ℓ) - qt (ug (Zc i z ℓ.1.dir))) (qt (ug (Zc i z ℓ.1.dir)) - 1)
          rw [sub_add_sub_cancel] at h4
          linarith [hz' ℓ.1.dir]
        · rw [rf, if_neg hw, rf, if_neg hw, Tq_zero, mul_one, qt_one] at h2
          linarith
      have h4 : δ / 4 ≤ KS N * √(En U) := by linarith
      have h5 : σ * δ ≤ δ := mul_le_of_le_one_left hδ.le hσ2
      have h6 : 0 ≤ KS N * √(En U) := by positivity
      linarith
  have h1 : σ * δ / (40 * KS N) ≤ √(En U) := by rw [div_le_iff₀ (by positivity)]; linarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rwa [Real.sq_sqrt (En_nonneg U)] at h2

theorem Yc_smul (i : Fin 4) (t : ℝ) (z : Fin 3 → ℂ) (y : Off N → V3) : Yc i (t • z) (t • y) = t • Yc i z y := by
  have h : Zc i (t • z) = t • Zc i z := by
    funext μ
    rcases Fin.eq_self_or_eq_succAbove i μ with rfl | ⟨j, rfl⟩
    · rw [Pi.smul_apply, Zc_same, Zc_same, smul_zero]
    · rw [Pi.smul_apply, Zc_succ, Zc_succ]
      funext k; fin_cases k <;> simp [mk3]
  funext ℓ
  unfold Yc
  rw [h, Pi.smul_apply]
  unfold cfg
  split_ifs <;> simp

theorem nsq_Yc_le {i : Fin 4} {z : Fin 3 → ℂ} {y : Off N → V3} {δ : ℝ} (hδ : 0 ≤ δ) (hz : ∀ j, ‖z j‖ ≤ δ)
    (hy : ∀ ℓ, nsq (y ℓ) ≤ δ ^ 2) (ℓ : Link (QTorus N)) : nsq (Yc i z y ℓ) ≤ δ ^ 2 := by
  refine nsq_cfg_le (fun μ => ?_) hy ℓ
  rcases Fin.eq_self_or_eq_succAbove i μ with rfl | ⟨j, rfl⟩
  · rw [Zc_same, nsq_eq_zero.2 rfl]; positivity
  · rw [Zc_succ, nsq_mk3, zero_pow two_ne_zero, zero_add]; exact pow_le_pow_left₀ (norm_nonneg _) (hz j) 2

set_option maxHeartbeats 1000000 in
/-- **The quadratic form is coercive**, by scaling from the group. -/
theorem coer {i : Fin 4} {θ : Fin 4 → ℝ} {σ m : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ |Real.sin (θ i)|) (hm : 0 < m)
    {z : Fin 3 → ℂ} {y : Off N → V3} (h : (∃ j, m ≤ ‖z j‖) ∨ ∃ ℓ, m ^ 2 ≤ nsq (y ℓ)) :
    (σ * m / (40 * KS N)) ^ 2 ≤ QT θ (Yc i z y) := by
  have hK := KS_ge_one N
  have hP := nP_nonneg (N := N)
  -- a bound for all variables
  set B := 1 + m + ∑ j, ‖z j‖ + ∑ ℓ, nsq (y ℓ) with hB
  have z0 : 0 ≤ ∑ j, ‖z j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have y0 : 0 ≤ ∑ ℓ, nsq (y ℓ) := Finset.sum_nonneg fun _ _ => nsq_nonneg _
  have hB1 : 1 ≤ B := by linarith
  have hBm : m ≤ B := by linarith
  have hBz : ∀ j, ‖z j‖ ≤ B := fun j => by
    have := Finset.single_le_sum (f := fun j => ‖z j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    linarith
  have hBy : ∀ ℓ, nsq (y ℓ) ≤ B ^ 2 := fun ℓ => by
    have := Finset.single_le_sum (f := fun ℓ => nsq (y ℓ)) (fun _ _ => nsq_nonneg _) (Finset.mem_univ ℓ)
    nlinarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set t := min (1 / B) (ε / (308 * nP N * B ^ 3 + 1)) with ht
  have hB0 : 0 < B := by linarith
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have htB : t * B ≤ 1 := by
    calc t * B ≤ 1 / B * B := by gcongr; exact min_le_left _ _
      _ = 1 := by field_simp
  have htε : 308 * nP N * B ^ 3 * t ≤ ε := by
    have h1 : t ≤ ε / (308 * nP N * B ^ 3 + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have h1 := conc (N := N) (i := i) (θ := θ) (σ := σ) (δ := t * m) (z := t • z) (w := fun ℓ => ug ((t • y) ℓ)) hσ hσ1
    (by positivity) ((mul_le_mul_of_nonneg_left hBm ht0.le).trans htB) (by
      rcases h with ⟨j, hj⟩ | ⟨ℓ, hℓ⟩
      · left; refine ⟨j, ?_⟩
        rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]; gcongr
      · right; refine ⟨ℓ, fun hc => ?_⟩
        have h2 : nsq ((t • y) ℓ) < (t * m) ^ 2 := ug_mem_Bn.1 hc
        rw [Pi.smul_apply, nsq_smul, mul_pow] at h2
        exact absurd h2 (not_lt.2 (by gcongr)))
  rw [cfg_Ut, Yc_smul] at h1
  have h2 := En_local (N := N) θ (Y := t • Yc i z y) (δ := t * B) (by positivity) htB fun ℓ => by
    rw [Pi.smul_apply, nsq_smul, mul_pow]
    exact mul_le_mul_of_nonneg_left (nsq_Yc_le hB0.le hBz hBy ℓ) (by positivity)
  rw [QT_smul] at h2
  have h3 := (abs_le.1 h2).2
  have h4 : t ^ 2 * (σ * m / (40 * KS N)) ^ 2 ≤ t ^ 2 * (QT θ (Yc i z y) + ε) := by
    calc _ = (σ * (t * m) / (40 * KS N)) ^ 2 := by ring
      _ ≤ t ^ 2 * QT θ (Yc i z y) + 308 * nP N * (t * B) ^ 3 := by linarith
      _ = t ^ 2 * (QT θ (Yc i z y) + 308 * nP N * B ^ 3 * t) := by ring
      _ ≤ _ := by gcongr
  exact le_of_mul_le_mul_left h4 (by positivity)

end

end YangMills.TrackVW
