import YangMills.TrackSC.Invar

/-!
# Track SC (10): the plaquette averaged over its B-link

`g1` is the mean of the plaquette `p₀` over its own B-link. It does not see the B-links, and it is
Lipschitz with constant at most `6` in each link near `p₀` (a crude constant is enough here).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackSC

open TrackD Dob Dob.Wilson Dob.Geom YangMills.TrackC

variable {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {C : Coord (RTorus T S)}

local notation "Cfg" => GaugeConfig UGroup.su2 (RTorus T S)

theorem st_fz_sub {p : Plaquette (RTorus T S)} (hp : NW C p) {b j : Link (RTorus T S)}
    (hb : b ∈ plaqSupp p) (hjb : j ≠ b) (hF : ¬ C.Frozen j) (x : Cfg) (t : S2) :
    ‖st p b (fz C (update x j t)) - st p b (fz C x)‖ ≤ if j ∈ plaqSupp p then dq t (x j) else 0 := by
  rw [fz_update C hF]
  split_ifs with h
  · rw [norm_st_update hp.nd hb (Finset.mem_erase.2 ⟨hjb, h⟩), Finset.prod_eq_one, mul_one,
      fz_apply C hF]
    · exact le_rfl
    · exact fun l _ => norm_fz C x l
  · rw [st_update_of_notMem hp.nd hb fun h' => h (Finset.mem_of_mem_erase h'), sub_self, norm_zero]

theorem fld_sub {β : ℝ} (hβ : 0 ≤ β) {b j : Link (RTorus T S)} (hb : ∀ p ∈ Pl b, NW C p)
    (hjb : j ≠ b) (hF : ¬ C.Frozen j) (x : Cfg) (t : S2) :
    ‖fld C β b (update x j t) - fld C β b x‖
      ≤ if ∃ p ∈ Pl b, j ∈ plaqSupp p then 6 * β * dq t (x j) else 0 := by
  have hd := dq_nonneg t (x j)
  have h1 : ‖fld C β b (update x j t) - fld C β b x‖
      ≤ β * ∑ p ∈ Pl b, if j ∈ plaqSupp p then dq t (x j) else 0 := by
    unfold fld
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp =>
      st_fz_sub (hb p hp) (mem_Pl.1 hp) hjb hF x t)) hβ
  refine h1.trans ?_
  split_ifs with h
  · have : ∑ p ∈ Pl b, (if j ∈ plaqSupp p then dq t (x j) else 0) ≤ 6 * dq t (x j) := by
      calc _ ≤ ∑ p ∈ Pl b, dq t (x j) := Finset.sum_le_sum fun p _ => by split_ifs <;> simp [hd]
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_Pl b) hd
    nlinarith
  · push Not at h
    rw [Finset.sum_eq_zero fun p hp => if_neg (h p hp), mul_zero]

theorem exp_fA_update {β : ℝ} {b : Link (RTorus T S)} (hb : ∀ p ∈ Pl b, NW C p)
    (hF : ¬ C.Frozen b) (x : Cfg) : ∃ c : ℝ, 0 < c ∧ ∀ s, Real.exp (-fA C β (update x b s))
      = c * Real.exp ⟪fld C β b x, qt s⟫_ℝ := by
  refine ⟨Real.exp (-(β * ∑ p ∈ Finset.univ.filter (fun p => b ∉ plaqSupp p),
    plaqTerm (C.freeze x) p)) * Real.exp (-(β * (Pl b).card)), by positivity, fun s => ?_⟩
  have h2 : fA C β (update x b s) = β * ∑ p ∈ Pl b, plaqTerm (C.freeze (update x b s)) p
      + β * ∑ p ∈ Finset.univ.filter (fun p => b ∉ plaqSupp p), plaqTerm (C.freeze x) p := by
    have h3 : ∑ p ∈ Finset.univ.filter (fun p => b ∉ plaqSupp p),
        plaqTerm (C.freeze (update x b s)) p
        = ∑ p ∈ Finset.univ.filter (fun p => b ∉ plaqSupp p), plaqTerm (C.freeze x) p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [C.freeze_update x hF]
      exact plaqTerm_update_of_not_mem p _ b s (Finset.mem_filter.1 hp).2
    rw [← h3, ← mul_add]
    exact congrArg (β * ·) (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p => b ∈ plaqSupp p) _).symm
  rw [h2, neg_add, sum_plaq_update C hb hF, Real.exp_add, Real.exp_add]; ring

/-- The plaquette `p₀` averaged over its B-link. -/
def g1 (C : Coord (RTorus T S)) (β : ℝ) (p₀ : Plaquette (RTorus T S)) (x : Cfg) : ℝ :=
  pm (fun _ => 1) (fld C β (bl C p₀) x) fun s => 1 - ⟪st p₀ (bl C p₀) (fz C x), qt s⟫_ℝ

section

variable {β : ℝ} {p₀ : Plaquette (RTorus T S)} (h0 : NW C p₀) (h1 : ∀ p ∈ Pl (bl C p₀), NW C p)
include h0 h1

theorem Kop_g0 (x : Cfg) :
    Kop sig (C.fixK β (bl C p₀)) (bl C p₀) (fun U => plaqTerm (C.freeze U) p₀) x = g1 C β p₀ x := by
  obtain ⟨hb, hB, -⟩ := bl_spec C h0
  unfold g1
  have hbN := h1
  generalize bl C p₀ = b at hb hB hbN ⊢
  have hF : ¬ C.Frozen b := fun h => not_isB_of_frozen C h hB
  have e1 : ∀ s, plaqTerm (C.freeze (update x b s)) p₀ = 1 - ⟪st p₀ b (fz C x), qt s⟫_ℝ := by
    intro s
    have e := inner_st h0.nd hb (update (fz C x) b (qt s))
    rw [update_self, st_update_of_notMem h0.nd hb (by simp)] at e
    rw [plaqTerm_Pq, e, ← fz_update C hF]; rfl
  obtain ⟨c, hc, e2⟩ := exp_fA_update (β := β) hbN hF x
  rw [← condK_fA C β hF]
  unfold Kop condK condZ pm vN
  simp only [e1, e2, ← mul_div_assoc]
  rw [integral_div, integral_const_mul]
  have e3 : ∀ s, (1 - ⟪st p₀ b (fz C x), qt s⟫_ℝ) * (c * Real.exp ⟪fld C β b x, qt s⟫_ℝ)
      = c * ((1 - ⟪st p₀ b (fz C x), qt s⟫_ℝ) * 1 * Real.exp ⟪fld C β b x, qt s⟫_ℝ) :=
    fun s => by ring
  simp only [e3]
  rw [integral_const_mul, mul_div_mul_left _ _ hc.ne']
  simp only [one_mul]

theorem continuous_g1 : Continuous (g1 C β p₀) := by
  have : g1 C β p₀ = Kop sig (C.fixK β (bl C p₀)) (bl C p₀) fun U => plaqTerm (C.freeze U) p₀ :=
    funext fun x => (Kop_g0 h0 h1 x).symm
  rw [this]
  exact continuous_Kop' sig (C.continuous_fixK β _) _
    ((continuous_plaqTerm p₀).comp C.continuous_freeze)

theorem g1_blind {j : Link (RTorus T S)} (hj : C.Frozen j ∨ IsB C j) (x : Cfg) (t : S2) :
    g1 C β p₀ (update x j t) = g1 C β p₀ x := by
  obtain ⟨hb, hB, hu⟩ := bl_spec C h0
  by_cases hF : C.Frozen j
  · unfold g1 fld; rw [fz_update_frozen C hF]
  · have hjB := hj.resolve_left hF
    unfold g1
    rw [fld_update_B C h1 hB hjB hF, fz_update C hF, st_update_of_notMem h0.nd hb]
    intro h
    exact Finset.ne_of_mem_erase h (hu j (Finset.mem_of_mem_erase h) hjB)

theorem g1_lip (hβ : 0 ≤ β) (hβ1 : β ≤ 2 / 5) {j : Link (RTorus T S)} (hF : ¬ C.Frozen j)
    (hB' : ¬ IsB C j) (x : Cfg) (t : S2) :
    |g1 C β p₀ (update x j t) - g1 C β p₀ x|
      ≤ (if ∃ p ∈ Pl (bl C p₀), j ∈ plaqSupp p then 6 else 0) * dq t (x j) := by
  obtain ⟨hb, hB, -⟩ := bl_spec C h0
  have hjb : j ≠ bl C p₀ := fun e => hB' (e ▸ hB)
  have hd := dq_nonneg t (x j)
  have cq := continuous_qt
  have a1 := fld_sub hβ h1 hjb hF x t
  have a2 := st_fz_sub h0 hb hjb hF x t
  set b := bl C p₀
  set a := fld C β b x
  set a' := fld C β b (update x j t)
  set e := st p₀ b (fz C x)
  set e' := st p₀ b (fz C (update x j t))
  have hmem : p₀ ∈ Pl b := mem_Pl.2 hb
  have he : ‖e‖ = 1 := norm_st_fz h0 hb x
  have hL : Lip1 fun s => 1 - ⟪e, qt s⟫_ℝ := by
    intro s s'
    have := lip1_inner he s' s
    rw [sub_sub_sub_cancel_left]
    rwa [show dq s' s = dq s s' from norm_sub_rev _ _] at this
  have b1 := vN_sens_crude hL a a'
  have hpos : 0 < vN a' fun _ => 1 := ze_pos a'
  have b2 : |pm (fun _ => 1) a' (fun s => 1 - ⟪e', qt s⟫_ℝ) - pm (fun _ => 1) a' (fun s => 1 - ⟪e, qt s⟫_ℝ)|
      ≤ ‖e' - e‖ := by
    unfold pm
    rw [← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have e1 : vN a' (fun s => (1 - ⟪e', qt s⟫_ℝ) * 1) - vN a' (fun s => (1 - ⟪e, qt s⟫_ℝ) * 1)
        = vN a' fun s => ⟪e - e', qt s⟫_ℝ := by
      have h := vN_add (a := a') (f := fun s => ⟪e - e', qt s⟫_ℝ)
        (g := fun s => (1 - ⟪e, qt s⟫_ℝ) * 1) (by fun_prop) (by fun_prop)
      rw [sub_eq_iff_eq_add, ← h]
      congr 1; funext s; rw [inner_sub_left]; ring
    rw [e1]
    have h2 := vN_abs_le (a := a') (f := fun s => ⟪e - e', qt s⟫_ℝ) (g := fun _ => ‖e' - e‖)
      (by fun_prop) continuous_const fun s => by
        refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
        rw [norm_qt, mul_one, norm_sub_rev]
    rwa [vN_const] at h2
  have key : |g1 C β p₀ (update x j t) - g1 C β p₀ x| ≤ ‖e' - e‖ + 2 * ‖a' - a‖ := by
    refine (abs_sub_le _ (pm (fun _ => 1) a' (fun s => 1 - ⟪e, qt s⟫_ℝ)) _).trans ?_
    exact add_le_add b2 b1
  refine key.trans ?_
  by_cases h : ∃ p ∈ Pl b, j ∈ plaqSupp p
  · rw [if_pos h] at a1 ⊢
    have a3 : ‖e' - e‖ ≤ dq t (x j) := a2.trans (by split_ifs <;> simp [hd])
    nlinarith
  · rw [if_neg h] at a1 ⊢
    rw [if_neg fun h' => h ⟨p₀, hmem, h'⟩] at a2
    linarith

end

end YangMills.TrackSC
