import YangMills.Target
import YangMills.TrackH.Sectors
import YangMills.TrackH.Algebra

/-!
# Track H: the defect split into the neutral sector and the electric sectors

`G` is any gauge group with `-1 ∈ G`; for SU(2) use `neg_one_mem_su2`. All boxes are those of
`defect G β L`: the weights `q_e` and the twists live on `L × (2L)³`.
-/

set_option autoImplicit false

noncomputable section

open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.R5

namespace YangMills.TrackH

variable {d : ℕ} {G : UGroup d}

/-- The box `t × (2L)³`. -/
abbrev box (t L : ℕ) : Fin 4 → ℕ := ![t, 2 * L, 2 * L, 2 * L]

variable (G) in
/-- Sector weight `q_e = Z_e(L) / Z(L)`. -/
def qsec (β : ℝ) (L : ℕ) (e : K3) : ℝ := Zsec G β (box L L) e / ZqG G β (box L L)

variable (G) in
/-- Sector defect `D_e = 2 log Z_e(L) - log Z_e(2L)`. -/
def Dsec (β : ℝ) (L : ℕ) (e : K3) : ℝ :=
  2 * Real.log (Zsec G β (box L L) e) - Real.log (Zsec G β (box (2 * L) L) e)

variable (G) in
/-- Electric weight `p_el = 1 - Z_0(L) / Z(L)`. -/
def pel (β : ℝ) (L : ℕ) : ℝ := 1 - qsec G β L 0

variable (G) in
/-- Twist ratio `Z_twist(m) / Z` on `L × (2L)³`. -/
def twistRatio (β : ℝ) (L : ℕ) (m : K3) : ℝ := Ztw G β (box L L) m / ZqG G β (box L L)

theorem Zq_pos {β : ℝ} (hβ : 0 ≤ β) (N : Fin 4 → ℕ) : 0 < ZqG G β N := by
  rw [← Ztw_zero]; exact Ztw_pos hβ N 0

theorem sum_qsec {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) : ∑ e, qsec G β L e = 1 := by
  unfold qsec
  rw [← Finset.sum_div, sum_Zsec, div_self (Zq_pos hβ _).ne']

theorem qsec_zero_pos {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) : 0 < qsec G β L 0 :=
  div_pos (Zsec_zero_pos hβ _) (Zq_pos hβ _)

theorem qsec_le_neutral {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) (e : K3) : qsec G β L e ≤ qsec G β L 0 :=
  div_le_div_of_nonneg_right (Zsec_le_neutral hβ _ e) (Zq_pos hβ _).le

theorem twistRatio_eq (β : ℝ) (L : ℕ) (m : K3) :
    twistRatio G β L m = ∑ e, chi e m * qsec G β L e := by
  unfold twistRatio qsec
  rw [Ztw_eq_sum, Finset.sum_div]
  simp only [mul_div_assoc]

theorem exp_neg_two_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.exp (-(2 * Real.log a - Real.log b)) = b / a ^ 2 := by
  rw [neg_sub, Real.exp_sub, Real.exp_log hb, two_mul, Real.exp_add, Real.exp_log ha, sq]

section Transfer

variable (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β : ℝ} (hβ : 0 ≤ β) {L : ℕ}
  (hL : 2 ≤ L)
include h hβ hL

theorem qsec_nonneg (e : K3) : 0 ≤ qsec G β L e :=
  div_nonneg (Zsec_nonneg h hβ hL (by omega) (by omega) (by omega) e) (Zq_pos hβ _).le

/-- `0 < Z_twist(m)/Z ≤ 1`. -/
theorem twistRatio_mem (m : K3) : 0 < twistRatio G β L m ∧ twistRatio G β L m ≤ 1 :=
  ⟨div_pos (Ztw_pos hβ _ m) (Zq_pos hβ _), (div_le_one (Zq_pos hβ _)).2
    (Ztw_le h hβ hL (by omega) (by omega) (by omega) m)⟩

/-- `D_e ≥ 0`. -/
theorem exp_neg_Dsec_le_one (e : K3) : Real.exp (-Dsec G β L e) ≤ 1 := by
  have hn := Zsec_nonneg h hβ hL (b := 2 * L) (c := 2 * L) (f := 2 * L)
    (by omega) (by omega) (by omega) e
  obtain ⟨h1, h2⟩ := Zsec_double h hβ hL (b := 2 * L) (c := 2 * L) (f := 2 * L)
    (by omega) (by omega) (by omega) e
  refine Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)
  unfold Dsec
  rcases hn.eq_or_lt with h0 | h0
  · have h3 : Zsec G β (box (2 * L) L) e = 0 := le_antisymm (by rw [← h0] at h1; simpa using h1)
      (Zsec_nonneg h hβ (by omega) (by omega) (by omega) (by omega) e)
    rw [h3, ← h0]; simp
  · have := Real.log_le_log (h2 h0) h1
    rw [Real.log_pow] at this
    push_cast at this
    linarith

theorem qsec_sq_mul (e : K3) : qsec G β L e ^ 2 * Real.exp (-Dsec G β L e) =
    Zsec G β (box (2 * L) L) e / ZqG G β (box L L) ^ 2 := by
  have hn := Zsec_nonneg h hβ hL (b := 2 * L) (c := 2 * L) (f := 2 * L)
    (by omega) (by omega) (by omega) e
  obtain ⟨h1, h2⟩ := Zsec_double h hβ hL (b := 2 * L) (c := 2 * L) (f := 2 * L)
    (by omega) (by omega) (by omega) e
  have hZ := (Zq_pos (G := G) hβ (box L L)).ne'
  rcases hn.eq_or_lt with h0 | h0
  · have h3 : Zsec G β (box (2 * L) L) e = 0 := le_antisymm (by rw [← h0] at h1; simpa using h1)
      (Zsec_nonneg h hβ (by omega) (by omega) (by omega) (by omega) e)
    rw [h3, qsec, ← h0]; simp
  · have h4 := h2 h0
    have h5 : Real.exp (-Dsec G β L e) =
        Zsec G β (box (2 * L) L) e / Zsec G β (box L L) e ^ 2 := exp_neg_two_log_sub h0 h4
    rw [h5, qsec]
    have h6 : Zsec G β (box L L) e ≠ 0 := h0.ne'
    field_simp

/-- **The exact split**: `exp(-D) = Σ_e q_e² exp(-D_e)`. -/
theorem exp_neg_defect :
    Real.exp (-defect G β L) = ∑ e, qsec G β L e ^ 2 * Real.exp (-Dsec G β L e) := by
  simp only [qsec_sq_mul h hβ hL]
  rw [← Finset.sum_div, sum_Zsec]
  exact exp_neg_two_log_sub (Zq_pos (G := G) hβ (box L L)) (Zq_pos (G := G) hβ (box (2 * L) L))

/-- **Sufficient side**: `D ≤ D_0 - 2 log (1 - p_el)`. -/
theorem defect_le_neutral :
    defect G β L ≤ Dsec G β L 0 - 2 * Real.log (1 - pel G β L) := by
  rw [show 1 - pel G β L = qsec G β L 0 by unfold pel; ring]
  exact Alg.defect_le (r := fun e => Real.exp (-Dsec G β L e)) (qsec_zero_pos hβ L)
    (fun _ => (Real.exp_pos _).le) rfl (exp_neg_defect h hβ hL)

/-- **Necessary side**: `2 p_el (1 - p_el) ≤ 1 - exp(-D)` and `p_el ≤ 1 - exp(-D)`, always. -/
theorem pel_le : 2 * pel G β L * (1 - pel G β L) ≤ 1 - Real.exp (-defect G β L) ∧
    pel G β L ≤ 1 - Real.exp (-defect G β L) := by
  rw [show 1 - pel G β L = qsec G β L 0 by unfold pel; ring]
  exact Alg.electric_le (r := fun e => Real.exp (-Dsec G β L e)) (qsec_nonneg h hβ hL)
    (sum_qsec hβ L) (exp_neg_Dsec_le_one h hβ hL) (qsec_le_neutral hβ L) (exp_neg_defect h hβ hL)

/-- **Necessary side**: `D_0 ≤ D` whenever `D < log 2`. -/
theorem Dsec_zero_le (hD : defect G β L < Real.log 2) : Dsec G β L 0 ≤ defect G β L := by
  refine Alg.neutral_defect_le (r := fun e => Real.exp (-Dsec G β L e)) (qsec_nonneg h hβ hL)
    (sum_qsec hβ L) (exp_neg_Dsec_le_one h hβ hL) (qsec_le_neutral hβ L) rfl
    (exp_neg_defect h hβ hL) ?_
  have h1 : (2 : ℝ)⁻¹ ≤ Real.exp (-defect G β L) := by
    rw [← Real.exp_log (show (0 : ℝ) < 2⁻¹ by norm_num), Real.log_inv]
    exact Real.exp_le_exp.2 (by linarith)
  nlinarith

/-- **Necessary conditions for the seed**: `D ≤ 0.058` forces `D_0 ≤ 0.058` and `p_el ≤ 0.0291`. -/
theorem necessary_of_defect (hD : defect G β L ≤ 0.058) :
    Dsec G β L 0 ≤ 0.058 ∧ pel G β L ≤ 0.0291 := by
  constructor
  · exact (Dsec_zero_le h hβ hL (by linarith [Real.log_two_gt_d9])).trans hD
  · obtain ⟨h1, h2⟩ := pel_le h hβ hL
    exact Alg.electric_le_058 (q := qsec G β L 0) hD
      (by have e : 1 - pel G β L = qsec G β L 0 := by unfold pel; ring
          rw [e] at h1; exact h1) h2

/-- `Z_twist(m)/Z ≥ 1 - 2 p_el`. -/
theorem twistRatio_ge (m : K3) : 1 - 2 * pel G β L ≤ twistRatio G β L m := by
  rw [twistRatio_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K3)), chi_zero_left, one_mul]
  have h1 := Alg.sum_erase (o := (0 : K3)) (sum_qsec (G := G) hβ L)
  have h2 : -∑ e ∈ Finset.univ.erase (0 : K3), qsec G β L e ≤
      ∑ e ∈ Finset.univ.erase (0 : K3), chi e m * qsec G β L e := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun e _ => by
      nlinarith [(abs_le.1 (abs_chi e m).le).1, qsec_nonneg h hβ hL e]
  unfold pel
  linarith

end Transfer

/-- A twist bound for all `m` bounds the electric weight: `p_el ≤ 7ε/8`. -/
theorem pel_le_of_twist {β : ℝ} {L : ℕ} {ε : ℝ} (hβ : 0 ≤ β)
    (htw : ∀ m, 1 - ε ≤ twistRatio G β L m) : pel G β L ≤ 7 / 8 * ε := by
  have hZ := (Zq_pos (G := G) hβ (box L L)).ne'
  have h1 : qsec G β L 0 = 8⁻¹ * ∑ m, twistRatio G β L m := by
    unfold qsec Zsec twistRatio
    simp only [chi_zero_left, one_mul]
    rw [← Finset.sum_div, mul_div_assoc]
  have h0 : twistRatio G β L 0 = 1 := by
    unfold twistRatio; rw [Ztw_zero, div_self hZ]
  have h2 : ∑ m ∈ Finset.univ.erase (0 : K3), (1 - ε) ≤
      ∑ m ∈ Finset.univ.erase (0 : K3), twistRatio G β L m :=
    Finset.sum_le_sum fun m _ => htw m
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_K3,
    nsmul_eq_mul, show ((8 - 1 : ℕ) : ℝ) = 7 by norm_num] at h2
  unfold pel
  rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K3)), h0]
  linarith

/-- **Neutral bound + twist bound ⇒ seed**, with general constants. -/
theorem seedAt_of_neutral_of_twist (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β : ℝ}
    (hβ : 0 ≤ β) {L : ℕ} (hL : 256 ≤ L) {δ ε : ℝ} (hneutral : Dsec G β L 0 ≤ δ)
    (htwist : ∀ m, 1 - ε ≤ twistRatio G β L m) (hε : 7 / 8 * ε < 1)
    (hδε : δ - 2 * Real.log (1 - 7 / 8 * ε) ≤ 0.058) : SeedAt G β L := by
  refine ⟨hL, (defect_le_neutral h hβ (by omega)).trans ?_⟩
  have h1 := Real.log_le_log (by linarith : 0 < 1 - 7 / 8 * ε)
    (by linarith [pel_le_of_twist hβ htwist] : 1 - 7 / 8 * ε ≤ 1 - pel G β L)
  linarith

/-- **Neutral bound + twist bound ⇒ seed**: `D_0 ≤ 0.030` and `Z_twist(m)/Z ≥ 1 - 0.0158`. -/
theorem seedAt_of_neutral_of_twist_explicit
    (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β : ℝ} (hβ : 0 ≤ β) {L : ℕ}
    (hL : 256 ≤ L) (hneutral : Dsec G β L 0 ≤ 0.030)
    (htwist : ∀ m, 1 - 0.0158 ≤ twistRatio G β L m) : SeedAt G β L := by
  refine seedAt_of_neutral_of_twist h hβ hL hneutral htwist (by norm_num) ?_
  have := Alg.neg_two_log_le (q := 1 - 7 / 8 * 0.0158) (by norm_num)
  linarith

/-- Converse: the seed forces `D_0 ≤ 0.058` and `Z_twist(m)/Z ≥ 1 - 0.0582` for every twist. -/
theorem neutral_and_twist_of_seedAt (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β : ℝ}
    (hβ : 0 ≤ β) {L : ℕ} (hs : SeedAt G β L) :
    Dsec G β L 0 ≤ 0.058 ∧ ∀ m, 1 - 0.0582 ≤ twistRatio G β L m := by
  have hL : 2 ≤ L := le_trans (by norm_num) hs.1
  obtain ⟨h1, h2⟩ := necessary_of_defect h hβ hL hs.2
  exact ⟨h1, fun m => by linarith [twistRatio_ge h hβ hL m]⟩

/-- `Z_twist(m)/Z ≥ 1 - 2 D`. -/
theorem twistRatio_ge_defect (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β : ℝ}
    (hβ : 0 ≤ β) {L : ℕ} (hL : 2 ≤ L) (m : K3) :
    1 - 2 * defect G β L ≤ twistRatio G β L m := by
  linarith [twistRatio_ge h hβ hL m, (pel_le h hβ hL).2, Real.add_one_le_exp (-defect G β L)]

/-! ## Strong coupling -/

/-- **Twist bound at strong coupling**, exponentially small in `R < L/2` for `18 β s < 1`. It is read
off from the Dobrushin bound on the untwisted defect (`Dob.Seed.seed0_bound`). -/
theorem twistRatio_strong (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β s : ℝ}
    (hβ : 0 ≤ β) (hs : 1 ≤ s) (hθ : 18 * β * s < 1) {L R : ℕ} (hR : 2 ≤ R)
    (hRL : 2 * R + 1 ≤ L) (m : K3) :
    1 - 2 * (6 * (2 * L : ℝ) ^ 4 * (8 * (s⁻¹) ^ (R - 1)) * β) ≤ twistRatio G β L m := by
  haveI : NeZero L := ⟨by omega⟩
  have h1 := (le_abs_self _).trans (Dob.Seed.seed0_bound (G := G) hβ hs hθ hR hRL)
  have h2 := twistRatio_ge_defect h hβ (by omega : 2 ≤ L) m
  unfold defect at h2
  linarith

/-- At `β ≤ 1/100`, `L = 512`, both hypotheses of `seedAt_of_neutral_of_twist_explicit` hold, so that
theorem is not vacuous. -/
theorem hypotheses_hold_strong (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 100) :
    Dsec G β 512 0 ≤ 0.030 ∧ ∀ m, 1 - 0.0158 ≤ twistRatio G β 512 m := by
  have h1 : defect G β 512 ≤ 8 / 1000 := (le_abs_self _).trans (Dob.Seed.seed0_strong hβ hβ1)
  refine ⟨?_, fun m => ?_⟩
  · have := Dsec_zero_le h hβ (by norm_num : 2 ≤ 512) (by linarith [Real.log_two_gt_d9])
    linarith
  · obtain ⟨h2, h3⟩ := pel_le h hβ (by norm_num : 2 ≤ 512)
    have h4 := Real.add_one_le_exp (-defect G β 512)
    have h5 : pel G β 512 ≤ 0.0079 := by
      by_contra hc
      push Not at hc
      nlinarith
    linarith [twistRatio_ge h hβ (by norm_num : 2 ≤ 512) m]

/-- The SU(2) case of the main implication. -/
theorem su2_seedAt {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 256 ≤ L)
    (hneutral : Dsec UGroup.su2 β L 0 ≤ 0.030)
    (htwist : ∀ m, 1 - 0.0158 ≤ twistRatio UGroup.su2 β L m) : SeedAt UGroup.su2 β L :=
  seedAt_of_neutral_of_twist_explicit neg_one_mem_su2 hβ hL hneutral htwist

end YangMills.TrackH

#print axioms YangMills.TrackH.Ztw_eq
#print axioms YangMills.TrackH.Ztw_pos
#print axioms YangMills.TrackH.Ztw_le
#print axioms YangMills.TrackH.sum_Zsec
#print axioms YangMills.TrackH.Zsec_nonneg
#print axioms YangMills.TrackH.exp_neg_defect
#print axioms YangMills.TrackH.defect_le_neutral
#print axioms YangMills.TrackH.necessary_of_defect
#print axioms YangMills.TrackH.seedAt_of_neutral_of_twist_explicit
#print axioms YangMills.TrackH.neutral_and_twist_of_seedAt
#print axioms YangMills.TrackH.twistRatio_strong
#print axioms YangMills.TrackH.hypotheses_hold_strong
#print axioms YangMills.TrackH.su2_seedAt
