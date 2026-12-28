import YangMills.TrackWC.FP
import YangMills.TrackWC.Modes
import YangMills.TrackWC.Asymp
import YangMills.TrackF.Comparison

/-!
# Track WC, part 21: the one-loop limit of the defect at a fixed box

`HA L = 2 log AN - log AN` for the two boxes of the defect. `HA_eq`: it is `hS L` up to a constant.
`defect_limit`: `D(β, b L) - D(β, L) → hS (b L) - hS L` as `β → ∞`, for the Wilson weight.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMillsMassGap.R5 YangMills.TrackE YangMills.TrackD YangMills.TrackF
open scoped ENNReal

namespace YangMills.TrackWC

section count
variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

theorem nO_eq : nO N + 3 = 3 * nV N := by
  have h1 : Fintype.card (TL N) = nV N - 1 := by
    rw [Fintype.card_congr (tE N), nV]
    exact Set.card_ne_eq (0 : QTorus N)
  have h2 := Fintype.card_congr (linkSplit N)
  rw [Fintype.card_sum, Fintype.card_sum, h1, Fintype.card_congr (lkE N), Fintype.card_prod, Fintype.card_fin] at h2
  have h3 : 0 < nV N := Fintype.card_pos
  change nV N - 1 + (4 + nO N) = 4 * nV N at h2
  omega

end count

/-- The box `T × M³`. -/
def bx (T M : ℕ) : Fin 4 → ℕ := Fin.cons T fun _ => M

theorem bx_eq (T M : ℕ) : bx T M = ![T, M, M, M] := by
  funext μ; fin_cases μ <;> rfl

instance bxNe (T M : ℕ) [NeZero T] [NeZero M] : ∀ μ, NeZero (bx T M μ) := fun μ => by
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact (inferInstance : NeZero T)
  · exact (inferInstance : NeZero M)

theorem bx_mul (b T M : ℕ) : bx (b * T) (b * M) = fun μ => b * bx T M μ := by
  funext μ; refine Fin.cases rfl (fun i => rfl) μ

theorem nV_bx (T M : ℕ) [NeZero T] [NeZero M] : (nV (bx T M) : ℝ) = T * (M : ℝ) ^ 3 := by
  rw [nV_eq, Fin.prod_univ_succ, Finset.prod_congr rfl fun i _ => show ((bx T M (Fin.succ i) : ℕ) : ℝ) = M from rfl,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- **The determinant of the box.** -/
theorem det_bx (T M : ℕ) [NeZero T] [NeZero M] :
    (Am (bx T M)).det = (T : ℝ) ^ 2 * ∏ κ ∈ Finset.univ.erase (0 : Fin 3 → ZMod M), PC T (mu M κ) := by
  let e : ZMod T × (Fin 3 → ZMod M) ≃ QTorus (bx T M) := Fin.consEquiv fun μ => ZMod (bx T M μ)
  have hev : ∀ (j : ZMod T) (κ : Fin 3 → ZMod M), ev (e (j, κ)) = mu M κ + xi T j := fun j κ => by
    rw [ev, Fin.sum_univ_succ, add_comm]; rfl
  have h0 : ∀ (j : ZMod T) (κ : Fin 3 → ZMod M), e (j, κ) = 0 ↔ κ = 0 ∧ j = 0 := fun j κ => by
    have : e (0, 0) = 0 := by funext μ; refine Fin.cases rfl (fun i => rfl) μ
    rw [← this, e.injective.eq_iff, Prod.mk.injEq, and_comm]
  rw [det_Am]
  have h1 : ∏ k ∈ Finset.univ.erase (0 : QTorus (bx T M)), ev k =
      ∏ k : QTorus (bx T M), if k = 0 then 1 else ev k := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : QTorus (bx T M))), if_pos rfl, one_mul]
    exact Finset.prod_congr rfl fun k hk => (if_neg (Finset.ne_of_mem_erase hk)).symm
  rw [h1, ← e.prod_comp, Fintype.prod_prod_type_right, ← Finset.mul_prod_erase Finset.univ _
    (Finset.mem_univ (0 : Fin 3 → ZMod M))]
  congr 1
  · rw [← prod_xi T, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : ZMod T)),
      if_pos ((h0 0 0).2 ⟨rfl, rfl⟩), one_mul]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [if_neg fun h => Finset.ne_of_mem_erase hj ((h0 _ _).1 h).2, hev]
    simp [mu, xi_zero]
  · refine Finset.prod_congr rfl fun κ hκ => ?_
    rw [← PC_prod T (mu_nonneg M κ)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [if_neg fun h => Finset.ne_of_mem_erase hκ ((h0 _ _).1 h).1, hev]

/-- Logarithm of the Gaussian constant. -/
theorem log_AN (T M : ℕ) [NeZero T] [NeZero M] : Real.log (AN (bx T M)).toReal =
    3 * ((Real.log T + 3 * Real.log M) / 2 - (2 * Real.log T +
      ∑ κ ∈ Finset.univ.erase (0 : Fin 3 → ZMod M), Real.log (PC T (mu M κ))) +
        (3 * (T * (M : ℝ) ^ 3) - 3) * Real.log tp) := by
  have hT : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne T))
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hV := nV_pos (N := bx T M)
  have hD := det_Am_pos (N := bx T M)
  have ht := tp_pos
  have hmu : ∀ κ ∈ Finset.univ.erase (0 : Fin 3 → ZMod M), 0 < PC T (mu M κ) := fun κ hκ => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (Finset.ne_of_mem_erase hκ)
    exact PC_pos (Finset.sum_pos' (fun _ _ => xi_nonneg _ _) ⟨i, Finset.mem_univ i, xi_pos _ hi⟩) (NeZero.ne T)
  rw [AN_eq_cube, AN1_eq, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), Real.log_pow]
  push_cast
  congr 1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_inv, Real.log_sqrt hV.le, Real.log_pow, Real.log_pow,
    det_bx, Real.log_mul (by positivity) (Finset.prod_pos hmu).ne', Real.log_prod fun κ hκ => (hmu κ hκ).ne',
    Real.log_pow, nV_bx, Real.log_mul hT.ne' (by positivity), Real.log_pow]
  push_cast
  rw [nV_bx]; ring

/-- The Gaussian constant of the defect. -/
def HA (L : ℕ) [NeZero L] : ℝ :=
  2 * Real.log (AN (bx L (2 * L))).toReal - Real.log (AN (bx (2 * L) (2 * L))).toReal

/-- **The one-loop constant in closed form.** -/
theorem HA_eq (L : ℕ) [NeZero L] : HA L = hS L + (9 * Real.log 2 - 9 * Real.log tp) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have e2 : Real.log ((2 * L : ℕ) : ℝ) = Real.log 2 + Real.log L := by
    push_cast; exact Real.log_mul two_ne_zero hL.ne'
  have hsum : ∑ κ ∈ Finset.univ.erase (0 : Fin 3 → ZMod (2 * L)), Real.log (PC (2 * L) (mu (2 * L) κ)) =
      2 * ∑ κ ∈ Finset.univ.erase (0 : Fin 3 → ZMod (2 * L)), Real.log (PC L (mu (2 * L) κ)) +
        ∑ κ ∈ Finset.univ.erase (0 : Fin 3 → ZMod (2 * L)), tL L (mu (2 * L) κ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun κ hκ => ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (Finset.ne_of_mem_erase hκ)
    have hm : 0 < mu (2 * L) κ :=
      Finset.sum_pos' (fun _ _ => xi_nonneg _ _) ⟨i, Finset.mem_univ i, xi_pos _ hi⟩
    have hP := PC_pos hm (NeZero.ne L)
    have e : PC 2 (PC L (mu (2 * L) κ)) = PC L (mu (2 * L) κ) * (PC L (mu (2 * L) κ) + 4) := by
      show _ * ((_ + 2) * 1 - 0 + 2) = _; ring
    rw [PC_mul 2 L hm.le, e, tL]
    set P := PC L (mu (2 * L) κ)
    rw [show 1 + 4 / P = (P + 4) / P by field_simp, Real.log_div (by positivity) hP.ne',
      Real.log_mul hP.ne' (by positivity)]
    ring
  rw [HA, log_AN, log_AN, hsum, hS, e2]
  push_cast
  ring

/-! ## Logarithms of the partition functions -/

section logs
variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

theorem Wm_pos : ∀ᶠ β : ℝ in atTop, 0 < (Wm N β).toReal := by
  filter_upwards [Wm_large (N := N) 1, eventually_gt_atTop 0] with β h h0
  refine ENNReal.toReal_pos (fun e => ?_) (Wm_ne_top h0.le)
  rw [e, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, one_mul] at h
  exact absurd (Pw_pos (m := nO N) h0) (not_lt.2 h)

variable (N) in
/-- Real partition function. -/
def zR (β : ℝ) : ℝ := (Zl N β).toReal

theorem ratio_log {W Z : ℝ≥0∞} {η : ℝ} (hη : 0 < η) (hW : W ≠ ∞) (hZ : Z ≠ ∞) (hW0 : 0 < W.toReal)
    (h1 : Z ≤ ENNReal.ofReal (1 + η) * W) (h2 : W ≤ ENNReal.ofReal (1 + η) * Z) :
    0 < Z.toReal ∧ |Real.log Z.toReal - Real.log W.toReal| ≤ η := by
  have a1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW) h1
  have a2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at a1 a2
  have hZ0 : 0 < Z.toReal := by
    by_contra h
    have : Z.toReal = 0 := le_antisymm (not_lt.1 h) ENNReal.toReal_nonneg
    rw [this, mul_zero] at a2; linarith
  refine ⟨hZ0, ?_⟩
  have hl : Real.log (1 + η) ≤ η := by have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + η); linarith
  have b1 := Real.log_le_log hZ0 a1
  have b2 := Real.log_le_log hW0 a2
  rw [Real.log_mul (by linarith) hW0.ne'] at b1
  rw [Real.log_mul (by linarith) hZ0.ne'] at b2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem Zl_ne_top {β : ℝ} (hβ : 0 ≤ β) : Zl N β ≠ ∞ := by
  rw [Zl_eq]
  exact ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top ENNReal.one_ne_top (Zup_le_one β hβ))

/-- **Logarithmic asymptotic** of the partition function on a fixed box. -/
theorem log_asymp : Tendsto (fun β => Real.log (zR N β) - (Real.log 16 + Real.log (Wm N β).toReal)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [asymp_upper (N := N) (half_pos hε), asymp_lower (N := N) (half_pos hε), Wm_pos (N := N),
    eventually_ge_atTop 0] with β h1 h2 h3 h0
  have hZ : Zup N β ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (Zup_le_one β h0)
  obtain ⟨h4, h5⟩ := ratio_log (half_pos hε) (Wm_ne_top h0) hZ h3 h1 h2
  rw [Real.dist_eq, sub_zero, zR, Zl_eq, ENNReal.toReal_mul, Real.log_mul (by norm_num) h4.ne']
  have : (16 : ℝ≥0∞).toReal = 16 := by norm_num
  rw [this]
  calc _ = |Real.log (Zup N β).toReal - Real.log (Wm N β).toReal| := by congr 1; ring
    _ < ε := by linarith

/-- The leading term in logarithms. -/
theorem log_Wm {β : ℝ} (hβ : 0 < β) (h : 0 < (Wm N β).toReal) : Real.log (Wm N β).toReal =
    (3 * nV N + 1) * Real.log cH.toReal + (-((9 * nV N - 9) * Real.log √β) + Real.log (AN N).toReal) +
      Real.log (Jc N β 1).toReal := by
  have hn : (nO N : ℝ) = 3 * nV N - 3 := by
    have := nO_eq (N := N)
    have h2 : (nO N : ℝ) + 3 = 3 * nV N := by exact_mod_cast this
    linarith
  have hs : 0 < √β := Real.sqrt_pos.2 hβ
  have hA : 0 < (AN N).toReal := ENNReal.toReal_pos AN_ne_zero AN_ne_top
  have hc : 0 < cH.toReal := ENNReal.toReal_pos cH_pos cH_ne_top
  have e : (Wm N β).toReal = cH.toReal ^ 4 * (cH.toReal ^ nO N * (((√β ^ (3 * nO N))⁻¹ * (AN N).toReal) *
      (Jc N β 1).toReal)) := by
    rw [Wm, gN]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow]
    rw [ENNReal.toReal_ofReal (by positivity)]
  have hJ : 0 < (Jc N β 1).toReal := by
    by_contra hj
    have : (Jc N β 1).toReal = 0 := le_antisymm (not_lt.1 hj) ENNReal.toReal_nonneg
    rw [e, this] at h; simp at h
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hJ.ne', Real.log_mul (by positivity) hA.ne', Real.log_inv, Real.log_pow,
    Real.log_pow, Real.log_pow]
  push_cast
  rw [hn]; ring

end logs

/-- The defect through the real partition functions. -/
def Dz (β : ℝ) (L : ℕ) [NeZero L] : ℝ :=
  2 * Real.log (zR (bx L (2 * L)) β) - Real.log (zR (bx (2 * L) (2 * L)) β)

/-- Leading term of the defect: only `HA L` depends on the box beyond its shape. -/
def Dw (β : ℝ) (L : ℕ) [NeZero L] : ℝ :=
  2 * Real.log (Wm (bx L (2 * L)) β).toReal - Real.log (Wm (bx (2 * L) (2 * L)) β).toReal

theorem Jc_mul {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {b : ℕ} [NeZero b] {N' : Fin 4 → ℕ} [∀ μ, NeZero (N' μ)]
    (h : N' = fun μ => b * N μ) (β ρ : ℝ) : Jc N' β ρ = Jc N β ρ := by
  subst h
  unfold Jc
  simp only [Wh_double]

theorem Dw_sub {b L : ℕ} [NeZero b] [NeZero L] [NeZero (b * L)] :
    ∀ᶠ β : ℝ in atTop, Dw β (b * L) - Dw β L = HA (b * L) - HA L := by
  filter_upwards [Wm_pos (N := bx L (2 * L)), Wm_pos (N := bx (2 * L) (2 * L)),
    Wm_pos (N := bx (b * L) (2 * (b * L))), Wm_pos (N := bx (2 * (b * L)) (2 * (b * L))),
    eventually_gt_atTop 0] with β h1 h2 h3 h4 h0
  have j1 : Jc (bx (b * L) (2 * (b * L))) β 1 = Jc (bx L (2 * L)) β 1 :=
    Jc_mul (b := b) (by rw [← bx_mul]; congr 1; ring) β 1
  have j2 : Jc (bx (2 * (b * L)) (2 * (b * L))) β 1 = Jc (bx (2 * L) (2 * L)) β 1 :=
    Jc_mul (b := b) (by rw [← bx_mul]; congr 1 <;> ring) β 1
  unfold Dw HA
  rw [log_Wm h0 h1, log_Wm h0 h2, log_Wm h0 h3, log_Wm h0 h4, j1, j2]
  simp only [nV_bx]
  push_cast
  ring

/-- **The one-loop limit.** -/
theorem Dz_limit {b L : ℕ} [NeZero b] [NeZero L] [NeZero (b * L)] :
    Tendsto (fun β => Dz β (b * L) - Dz β L) atTop (𝓝 (hS (b * L) - hS L)) := by
  have a1 := log_asymp (N := bx L (2 * L))
  have a2 := log_asymp (N := bx (2 * L) (2 * L))
  have a3 := log_asymp (N := bx (b * L) (2 * (b * L)))
  have a4 := log_asymp (N := bx (2 * (b * L)) (2 * (b * L)))
  have h := (((a3.const_mul 2).sub a4).sub ((a1.const_mul 2).sub a2)).add_const (hS (b * L) - hS L)
  simp only [mul_zero, sub_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [Dw_sub (b := b) (L := L)] with β hβ
  rw [HA_eq, HA_eq] at hβ
  unfold Dw at hβ
  unfold Dz
  linarith

/-- The partition function of the theory. -/
theorem zR_eq (T M : ℕ) [NeZero T] [NeZero M] (β : ℝ) : ZW UGroup.su2 (wilsonW UGroup.su2 β) 1 ![T, M, M, M] =
    zR (bx T M) β := by
  rw [ZW_wilson, ← bx_eq, ZqG, dif_pos fun μ => Nat.pos_of_ne_zero (NeZero.ne (bx T M μ)), partitionG, zR,
    ← partition_eq]
  exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun U => (Real.exp_pos _).le)
    (continuous_boltz β).aestronglyMeasurable

theorem Dz_eq (β : ℝ) (L : ℕ) [NeZero L] : defectW UGroup.su2 (wilsonW UGroup.su2 β) L = Dz β L := by
  unfold defectW YangMillsMassGap.E8.seed0 Dz
  dsimp only
  rw [zR_eq, zR_eq]

/-- **The one-loop limit of the defect** of SU(2) lattice gauge theory at a fixed box. -/
theorem defect_limit {b L : ℕ} [NeZero b] [NeZero L] [NeZero (b * L)] :
    Tendsto (fun β => defect UGroup.su2 β (b * L) - defect UGroup.su2 β L) atTop (𝓝 (hS (b * L) - hS L)) := by
  simp only [← defectW_wilson, Dz_eq]
  exact Dz_limit

end YangMills.TrackWC
