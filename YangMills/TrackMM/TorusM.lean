import YangMills.TrackMM.LatM
import YangMills.TrackBK.Torus

/-!
# Track MM (12): comparison of the two tori for `β ≤ 16/25`

The set-up is that of `TrackBK.Torus` (block of the C-links and the B-links next to them, D-links updated one at a
time), with the new comparison theorem, the new table and weights that grow by `2001/2000` per step.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackMM

open TrackD TrackSC TrackSD Dob Dob.Wilson Dob.Geom Dob.Slab YangMills.TrackC
open TrackBK hiding ww ww_pos ww_near ww_step KK0 KK0_pos box_compare plaq_compare

variable {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {C : Coord (RTorus T S)}

local notation "Cfg" => GaugeConfig UGroup.su2 (RTorus T S)

open Classical in
/-- The weights. -/
def ww (C : Coord (RTorus T S)) (R : ℕ) (i : Link (RTorus T S)) : ℝ :=
  if IsK C pat i then 1 else (2001 / 2000 : ℝ)⁻¹ ^ (depth C R i.site - 3)

theorem ww_pos (R : ℕ) (i : Link (RTorus T S)) : 0 < ww C R i := by
  unfold ww; split_ifs <;> positivity

theorem ww_near {R : ℕ} {i : Link (RTorus T S)} (h : depth C R i.site ≤ 3) : ww C R i = 1 := by
  unfold ww; rw [show depth C R i.site - 3 = 0 by omega, pow_zero, ite_self]

theorem ww_step (R : ℕ) {l l' : Link (RTorus T S)} (hl : ¬ IsK C pat l) (hl' : ¬ IsK C pat l')
    (h : depth C R l'.site ≤ depth C R l.site + 1) : ww C R l ≤ (2001 / 2000) * ww C R l' := by
  unfold ww
  rw [if_neg hl, if_neg hl']
  have hs0 : (0 : ℝ) < (2001 / 2000 : ℝ)⁻¹ := by norm_num
  have hs1 : (2001 / 2000 : ℝ)⁻¹ ≤ 1 := by norm_num
  calc (2001 / 2000 : ℝ)⁻¹ ^ (depth C R l.site - 3)
      = (2001 / 2000) * (2001 / 2000 : ℝ)⁻¹ ^ (depth C R l.site - 3 + 1) := by rw [pow_succ]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs0.le hs1 (by omega)) (by norm_num)

variable {J : Finset (Link (RTorus T S))}

/-! ### The two measures -/

/-- The constant. -/
def KK0 : ℝ := 2 * 50.025 + (2 + 2 * (24 * (16 / 25) * 50.025 * Real.exp (12 * (16 / 25))) / ((1 - 0.98) / 2))
  * (1 + 2 * (16 / 25) * 1.138753591 * (2001 / 2000))

theorem KK0_pos : 0 < KK0 := by unfold KK0; have := Real.exp_pos (12 * (16 / 25)); positivity

set_option maxHeartbeats 1000000 in
/-- **Two measures on the box**: a plaquette at depth at least 4 has the same mean up to the weight. -/
theorem box_compare (hC : Sep C) {R : ℕ} (hsz : ∀ μ, 2 * R + 1 ≤ C.sz μ) {β : ℝ} (hβ : 0 ≤ β)
    (hb : β ≤ 16 / 25) (μ ν : Measure Cfg) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ i, Inside C R i → ¬ C.Frozen i → ∀ F : Cfg → ℝ, Continuous F →
      ∫ x, Kop sig (C.fixK β i) i F x ∂μ = ∫ x, F x ∂μ)
    (hν : ∀ i, Inside C R i → ¬ C.Frozen i → ∀ F : Cfg → ℝ, Continuous F →
      ∫ x, Kop sig (C.fixK β i) i F x ∂ν = ∫ x, F x ∂ν) (p0 : PT C patC (JC C R)) :
    |∫ x, ⟪TrackSC.fz C x (lk C patB p0.1), st p0.1 (lk C patB p0.1) (TrackSC.fz C x)⟫_ℝ ∂μ
        - ∫ x, ⟪TrackSC.fz C x (lk C patB p0.1), st p0.1 (lk C patB p0.1) (TrackSC.fz C x)⟫_ℝ ∂ν|
      ≤ KK0 * ww C R (lk C patD p0.1) := by
  classical
  set Tr := LT C patC patD (JC C R) with hTr
  have ok : Tr.Ok := lt_ok pal_CD hC
  have hd := ld_act (C := C) (J := JC C R) pal_CD
  have hc := vok (J := JC C R) hC
  have hJ : ∀ i ∈ JC C R, IsK C patC i ∧ Inside2 C R i := fun i hi => (Finset.mem_filter.1 hi).2
  have hJ' : ∀ i, IsK C patC i → Inside2 C R i → i ∈ JC C R := fun i h1 h2 =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩
  have npB : ∀ {i}, IsK C patB i → ¬ IsK C pat i := fun h h' => ne_AB _ (Eq.trans h' (Eq.symm h))
  have npC : ∀ {i}, IsK C patC i → ¬ IsK C pat i := fun h h' => ne_AC _ (Eq.trans h' (Eq.symm h))
  have npD : ∀ {i}, IsK C patD i → ¬ IsK C pat i := fun h h' => ne_AD _ (Eq.trans h' (Eq.symm h))
  have sB : ∀ p : PT C patC (JC C R), lk C patB p.1 ∈ plaqSupp p.1 ∧ IsK C patB (lk C patB p.1) :=
    fun p => ⟨(lk_spec C good_B p.2.1).1, (lk_spec C good_B p.2.1).2.1⟩
  have sC : ∀ p : PT C patC (JC C R), lk C patC p.1 ∈ plaqSupp p.1 ∧ IsK C patC (lk C patC p.1) :=
    fun p => ⟨(lk_spec C good_C p.2.1).1, (lk_spec C good_C p.2.1).2.1⟩
  have sD : ∀ p : PT C patC (JC C R), lk C patD p.1 ∈ plaqSupp p.1 ∧ IsK C patD (lk C patD p.1) :=
    fun p => ⟨(lk_spec C good_D p.2.1).1, (lk_spec C good_D p.2.1).2.1⟩
  have wstep : ∀ (p : PT C patC (JC C R)) (l l' : Link (RTorus T S)), l ∈ plaqSupp p.1 → l' ∈ plaqSupp p.1 →
      ¬ IsK C pat l → ¬ IsK C pat l' → ww C R l ≤ (2001 / 2000) * ww C R l' := fun p l l' h1 h2 h3 h4 =>
    ww_step R h3 h4 (depth_plaq R p.2.1 h2 h1)
  have npe : ∀ (c : Bool) {i}, IsK C (co c) i → ¬ IsK C pat i := by
    intro c i h; cases c
    · exact npC h
    · exact npB h
  have w1 : ∀ i, ∀ e ∈ (LN hC (JC C R)).out i, ww C R ((LN hC (JC C R)).tgt e) ≤ (2001 / 2000) * ww C R i := by
    intro i e he
    have hs := (LN hC (JC C R)).mem_out.1 he
    have := src_col hC e
    rw [hs] at this
    exact wstep e.1 _ _ (by rw [tgt_eq]; exact (lk_spec C (good_co _) e.1.2.1).1) (out_mem hC he)
      (npe _ (tgt_col hC e)) (npe _ this)
  have w2 : ∀ i, ∀ e ∈ (LN hC (JC C R)).out i,
      ww C R (ld C patC patD (JC C R) e.1) ≤ (2001 / 2000) * ww C R i := by
    intro i e he
    have hs := (LN hC (JC C R)).mem_out.1 he
    have := src_col hC e
    rw [hs] at this
    exact wstep e.1 _ _ (sD e.1).1 (out_mem hC he) (npD (sD e.1).2) (npe _ this)
  have hw := ww_pos (C := C) R
  -- the D-links that are updated
  set A : Finset (Link (RTorus T S)) := Finset.univ.filter fun i => IsK C patD i ∧ Inside3 C R i with hAd
  have hA : ∀ i ∈ A, IsK C patD i ∧ Inside3 C R i := fun i hi => (Finset.mem_filter.1 hi).2
  have i32 : ∀ {i}, Inside3 C R i → Inside2 C R i := fun h μ => by have := h μ; omega
  have i21 : ∀ {i}, Inside2 C R i → Inside C R i := fun h μ => by have := h μ; omega
  have nbr : ∀ {i}, Inside3 C R i → ∀ p ∈ Pl i, NW C p ∧ ∀ l ∈ plaqSupp p, Inside2 C R l := by
    intro i hi p hp
    refine ⟨nw_of_inside hsz (i21 (i32 hi)) hp, fun l hl μ => ?_⟩
    have := inside_neighbor C hsz (i21 (i32 hi)) (mem_Pl.1 hp) hl μ
    have := hi μ; omega
  have hAN : ∀ i ∈ A, ∀ p ∈ Pl i, NW C p ∧ lk C patC p ∈ JC C R := fun i hi p hp => by
    obtain ⟨h1, h2⟩ := nbr (hA i hi).2 p hp
    have := lk_spec C good_C h1
    exact ⟨h1, hJ' _ this.2.1 (h2 _ this.1)⟩
  have hbk : ∀ p : PT C patC (JC C R), Inside C R (lk C patB p.1) := fun p =>
    (inside_nb hsz (hJ _ p.2.2).2 (mem_Pl.2 (sC p).1)).2 _ (sB p).1
  have actc : ∀ i ∈ Tr.act, IsK C patB i ∨ IsK C patC i := by
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hi; exact Or.inl (sB p).2
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hi; exact Or.inr (sC p).2
  have hAact : ∀ i ∈ A, i ∉ Tr.act := by
    intro i hi h
    rcases actc i h with h1 | h1
    · exact h1.ne C ne_BD (hA i hi).1 rfl
    · exact h1.ne C ne_CD (hA i hi).1 rfl
  have expl : ∀ i : Link (RTorus T S), ∃ p, p ∈ Pl i := by
    rintro ⟨y, μ⟩
    obtain ⟨ν, hν⟩ : ∃ ν : Fin 4, μ ≠ ν := (by decide : ∀ μ : Fin 4, ∃ ν : Fin 4, μ ≠ ν) μ
    rcases lt_or_gt_of_ne hν with h1 | h1
    · exact ⟨⟨y, μ, ν, h1⟩, mem_Pl.2 (by simp [plaqSupp])⟩
    · exact ⟨⟨y, ν, μ, h1⟩, mem_Pl.2 (by simp [plaqSupp])⟩
  have hwA : ∀ i ∉ A, i ∉ Tr.act → 1 ≤ ww C R i := by
    intro i hiA hiT
    by_cases h3 : Inside3 C R i
    · obtain ⟨p, hp⟩ := expl i
      obtain ⟨hn, hl⟩ := nbr h3 p hp
      have hcJ : lk C patC p ∈ JC C R := hJ' _ (lk_spec C good_C hn).2.1 (hl _ (lk_spec C good_C hn).1)
      rcases mem_four pal_CD hn (mem_Pl.1 hp) with h | h | h | h
      · unfold ww; rw [if_pos (h ▸ (lk_spec C good_A hn).2.1)]
      · exact absurd (h ▸ Tri.b_act Tr ⟨p, hn, hcJ⟩) hiT
      · exact absurd (h ▸ Tri.c_act Tr ⟨p, hn, hcJ⟩) hiT
      · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, h ▸ (lk_spec C good_D hn).2.1, h3⟩) hiA
    · exact (ww_near ((depth_of_not3 h3).trans (by norm_num))).ge
  have hdd : ∀ i, (Finset.univ.filter fun p => ld C patC patD (JC C R) p = i).card ≤ 6 := fun i =>
    card_sub (C := C) (J := JC C R) pal_CD (fun p => lk C patD p = i) i
      fun p h1 h2 => h2 ▸ (lk_spec C good_D h1).1
  -- the boundary error
  set ε : Link (RTorus T S) → ℝ := fun i => if i ∈ Tr.act then β * (20 / 9) * bdr C patC (JC C R) i else 0
    with hεd
  have bdr0 : ∀ i, 0 ≤ bdr C patC (JC C R) i := fun i => by unfold bdr; split_ifs <;> norm_num
  have hε0 : ∀ i, 0 ≤ ε i := fun i => by
    simp only [hεd]; have := bdr0 i; split_ifs <;> positivity
  have hε : ∀ i ∈ Tr.act, ∀ x, 1 / 4 * ‖TrackSC.fld C β i x - Tr.fi (ld C patC patD (JC C R)) β i x‖ ≤ ε i := by
    intro i hi x
    simp only [hεd]; rw [if_pos hi]
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hi
      exact fi_b' hβ p (fun p' hp' => nw_of_inside hsz (hbk p) hp') x
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hi
      rw [fi_c pal_CD (fun i hi p' hp' => nw_of_inside hsz (i21 (hJ i hi).2) hp') p x, sub_self, norm_zero,
        mul_zero]
      have := bdr0 (Tr.c p); positivity
  have hεw : ∀ i, ε i ≤ 0.96 * ww C R i := by
    intro i
    have hwi := (hw i).le
    simp only [hεd]
    split_ifs with hi
    · unfold bdr
      split_ifs with h1
      · obtain ⟨hiB, p', hp', hJp⟩ := h1
        have hI : Inside C R i := by
          rcases Finset.mem_union.1 hi with hi | hi
          · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hi; exact hbk p
          · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hi
            exact absurd rfl (hiB.ne C ne_BC (sC p).2)
        have hn := nw_of_inside hsz hI hp'
        have hs := lk_spec C good_C hn
        have h2 : ¬ Inside2 C R (lk C patC p') := fun h => hJp (hJ' _ hs.2.1 h)
        have h3 := depth_of_not2 h2
        have h4 := depth_plaq R hn (mem_Pl.1 hp') hs.1
        rw [ww_near (by omega)]
        linarith
      · rw [mul_zero]; positivity
    · positivity
  have hv : ∀ i, ε i + ∑ j, Tr.cf β ∅ i j * (25 * ww C R j) ≤ 25 * ww C R i := by
    intro i
    have a1 : ∑ j, Tr.cf β ∅ i j * (25 * ww C R j) ≤ ∑ j, Tr.cf β ∅ i j * (25.0125 * ww C R i) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hn := Tr.cf_nn hβ ∅ i j
      by_cases h0 : Tr.cf β ∅ i j = 0
      · rw [h0, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ hn
        have : ∃ p, (Tr.b p = i ∧ Tr.c p = j) ∨ (Tr.c p = i ∧ Tr.b p = j) := by
          by_contra hno; push Not at hno
          apply h0
          unfold Tri.cf
          rw [if_neg (by simp), Finset.sum_eq_zero, mul_zero]
          intro p _
          have := hno p
          rw [if_neg (fun e => this.1 e.1 e.2), if_neg (fun e => this.2 e.1 e.2), add_zero]
        obtain ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := this
        · have := wstep p _ _ (sC p).1 (sB p).1 (npC (sC p).2) (npB (sB p).2)
          change 25 * ww C R (lk C patC p.1) ≤ 25.0125 * ww C R (lk C patB p.1); linarith
        · have := wstep p _ _ (sB p).1 (sC p).1 (npB (sB p).2) (npC (sC p).2)
          change 25 * ww C R (lk C patB p.1) ≤ 25.0125 * ww C R (lk C patC p.1); linarith
    rw [← Finset.sum_mul] at a1
    have a2 := mul_le_mul_of_nonneg_right (ok.sum_cf_le hβ ∅ i) (by have := hw i; positivity : 0 ≤ 25.0125 * ww C R i)
    have a3 := hεw i
    have a4 := mul_le_mul_of_nonneg_right hb (hw i).le
    have := (hw i).le
    linarith
  -- invariance
  have inv : ∀ (ρ : Measure Cfg), (∀ i, Inside C R i → ¬ C.Frozen i → ∀ F : Cfg → ℝ, Continuous F →
      ∫ x, Kop sig (C.fixK β i) i F x ∂ρ = ∫ x, F x ∂ρ) → ∀ i, i ∈ Tr.act ∨ i ∈ A →
      ∀ F : Cfg → ℝ, Continuous F → ∫ x, F x ∂ρ = ∫ x, Rs (TrackSC.fld C β i) i F x ∂ρ := by
    intro ρ hρ i hi F cF
    have h12 : Inside C R i ∧ ¬ C.Frozen i := by
      rcases hi with hi | hi
      · rcases Finset.mem_union.1 hi with hi | hi
        · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hi
          exact ⟨hbk p, nf_of_K ne_AB (sB p).2⟩
        · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hi
          exact ⟨i21 (hJ _ p.2.2).2, nf_of_K ne_AC (sC p).2⟩
      · exact ⟨i21 (i32 (hA i hi).2), nf_of_K ne_AD (hA i hi).1⟩
    rw [← hρ i h12.1 h12.2 F cF]
    congr 1; funext x
    exact Kop_eq_Rs (fun p hp => nw_of_inside hsz h12.1 hp) h12.2 F x
  have hdeg := hc.deg
  have key := compare2 ok hd hβ hb (by norm_num) hdeg hdd (tw hc) hw
    (S := SS (LN hC (JC C R)) (vv C) (ww C R)) (SS_pos hc hw) (l := 1999 / 2000) (by norm_num) (by norm_num)
    (sup hc hw (fun p => (hw _).le) w1 w2) (A := A) hAact hwA (lr := 0.98) (by norm_num) (by norm_num)
    (fun i _ => row2 ok hc hw i (hdd i) fun p e =>
      e ▸ wstep p _ _ (sB p).1 (sD p).1 (npB (sB p).2) (npD (sD p).2))
    (φ' := TrackSC.fld C β) (fun i => TrackSC.continuous_fld C β i)
    (fun i hi => fi_d (hA i hi).1 (hAN i hi)) hε0 hε (v := fun i => 25 * ww C R i)
    (fun i => by have := hw i; positivity) hv (Kv := 50.025) (by norm_num)
    (fun i _ p e => by
      have a1 := wstep p _ _ (sB p).1 (sD p).1 (npB (sB p).2) (npD (sD p).2)
      have a2 := wstep p _ _ (sC p).1 (sD p).1 (npC (sC p).2) (npD (sD p).2)
      rw [← e]
      change 25 * ww C R (lk C patB p.1) + 25 * ww C R (lk C patC p.1) ≤ 50.025 * ww C R (lk C patD p.1)
      linarith)
    μ ν (inv μ hμ) (inv ν hν) p0
  have eG : ∀ x : Cfg, ⟪TrackSC.fz C x (lk C patB p0.1), st p0.1 (lk C patB p0.1) (TrackSC.fz C x)⟫_ℝ
      = ⟪qt (x (Tr.b p0)), Tr.N p0 (qt (x (Tr.c p0))) (qf (ld C patC patD (JC C R)) x p0)⟫_ℝ := by
    intro x
    rw [st_N pal_CD p0 x, fz_apply C (nf_of_K ne_AB (sB p0).2)]; rfl
  simp only [eG]
  refine key.trans ?_
  -- constants
  have a1 := wstep p0 _ _ (sB p0).1 (sD p0).1 (npB (sB p0).2) (npD (sD p0).2)
  have a2 := wstep p0 _ _ (sC p0).1 (sD p0).1 (npC (sC p0).2) (npD (sD p0).2)
  have hX : XX (vv C (Tr.b p0) (Tr.c p0)) ≤ 1.138753591 :=
    (hc.D (Tr.b p0) (p0, true) ((LN hC (JC C R)).mem_out.2 rfl)).2.1
  set W := ww C R (lk C patD p0.1) with hW
  have hW0 : 0 < W := hw _
  change 2 * (25 * ww C R (lk C patB p0.1) + 25 * ww C R (lk C patC p0.1))
    + (2 + 2 * (24 * β * 50.025 * Real.exp (12 * β)) / ((1 - 0.98) / 2))
      * (W + 2 * β * (XX (vv C (Tr.b p0) (Tr.c p0)) * ww C R (lk C patB p0.1))) ≤ KK0 * W
  have e1 : Real.exp (12 * β) ≤ Real.exp (12 * (16 / 25)) := Real.exp_le_exp.2 (by linarith)
  have b1 : 2 * (25 * ww C R (lk C patB p0.1) + 25 * ww C R (lk C patC p0.1)) ≤ 2 * 50.025 * W := by linarith
  have b2 : 2 + 2 * (24 * β * 50.025 * Real.exp (12 * β)) / ((1 - 0.98) / 2)
      ≤ 2 + 2 * (24 * (16 / 25) * 50.025 * Real.exp (12 * (16 / 25))) / ((1 - 0.98) / 2) := by
    gcongr
  have b3 : W + 2 * β * (XX (vv C (Tr.b p0) (Tr.c p0)) * ww C R (lk C patB p0.1)) ≤ (1 + 2 * (16 / 25) * 1.138753591 * (2001 / 2000)) * W := by
    have c1 := mul_le_mul hX a1 (hw _).le (by norm_num)
    have c2 := mul_le_mul hb c1 (mul_nonneg (XX_nn _) (hw _).le) (by norm_num)
    linarith
  have hwb := (hw (lk C patB p0.1)).le
  have hx0 := XX_nn (vv C (Tr.b p0) (Tr.c p0))
  have b4 := mul_le_mul b2 b3 (by positivity) (by
    have := Real.exp_pos (12 * (16 / 25))
    have h0 : (0:ℝ) < (1 - 0.98) / 2 := by norm_num
    positivity)
  unfold KK0
  linarith

set_option maxHeartbeats 1000000 in
/-- **Comparison of the two tori for `β ≤ 11/20`.** -/
theorem plaq_compare {L : ℕ} [NeZero L] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]
    {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 16 / 25)
    {R : ℕ} (hR : 4 ≤ R) (hRL : 2 * R + 1 ≤ L) (hS : ∀ k, 2 * R + 1 ≤ S k)
    (p₀ : Plaquette (RTorus (2 * L) S)) :
    |∫ U, plaqTerm U p₀ ∂(ymMeasureG UGroup.su2 (Site := RTorus (2 * L) S) β)
      - ∫ U, plaqTerm U (homP cov p₀) ∂(ymMeasureG UGroup.su2 (Site := RTorus L S) β)|
      ≤ KK0 * (2001 / 2000 : ℝ)⁻¹ ^ (R - 4) := by
  classical
  haveI := isProbabilityMeasure_ymMeasure (G := UGroup.su2) (Site := RTorus (2 * L) S) hβ
  haveI := isProbabilityMeasure_ymMeasure (G := UGroup.su2) (Site := RTorus L S) hβ
  have hL1 : 1 < L := by omega
  have hS1 : ∀ k, 1 < S k := fun k => by have := hS k; omega
  let C : Coord (RTorus (2 * L) S) := boxC p₀.site R
  have hsep : Sep C := sep_boxC p₀.site R
  have hsz : ∀ μ, 2 * R + 1 ≤ C.sz μ := by
    intro μ
    induction μ using Fin.cases with
    | zero => show 2 * R + 1 ≤ 2 * L; omega
    | succ k => exact hS k
  have hc0 : ∀ μ, C.c μ p₀.site = R := fun μ =>
    boxC_center p₀.site (by omega) (fun k => by have := hS k; omega) μ
  have hk0 : ∀ ℓ ∈ plaqSupp p₀, ∀ μ, C.c μ ℓ.site = R ∨ C.c μ ℓ.site = R + 1 := by
    intro ℓ hℓ μ
    have h1 := hc0 μ
    have h2 := hsz μ
    rcases coord_of_mem C hℓ μ with h | h | h <;> omega
  have hkk : ∀ ℓ : Link (RTorus (2 * L) S), kk p₀.site.1 R ℓ = C.c 0 ℓ.site := fun ℓ => rfl
  have hN0 : NW C p₀ := fun μ => by have := hc0 μ; have := hsz μ; omega
  let ν₀ := (ymMeasureG UGroup.su2 (Site := RTorus L S) β).map (slabMap (G := UGroup.su2) p₀.site.1 R)
  haveI : IsProbabilityMeasure ν₀ :=
    Measure.isProbabilityMeasure_map (continuous_slabMap _ _).measurable.aemeasurable
  have hgm : ∀ ρ : Measure (GaugeConfig UGroup.su2 (RTorus (2 * L) S)),
      AEMeasurable (C.gfix (G := UGroup.su2)) ρ := fun ρ => C.continuous_gfix.measurable.aemeasurable
  let μ₂ := (ymMeasureG UGroup.su2 (Site := RTorus (2 * L) S) β).map (C.gfix (G := UGroup.su2))
  let ν := ν₀.map (C.gfix (G := UGroup.su2))
  haveI : IsProbabilityMeasure μ₂ := Measure.isProbabilityMeasure_map (hgm _)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hgm _)
  have iμ : ∀ i, Inside C R i → ¬ C.Frozen i → ∀ F : GaugeConfig UGroup.su2 (RTorus (2 * L) S) → ℝ,
      Continuous F → ∫ x, Kop sig (C.fixK β i) i F x ∂μ₂ = ∫ x, F x ∂μ₂ :=
    fun i hi hF F cF => C.fix_invariant β hF _ (fun g hg => ym_invariant i hg) cF
  have iν : ∀ i, Inside C R i → ¬ C.Frozen i → ∀ F : GaugeConfig UGroup.su2 (RTorus (2 * L) S) → ℝ,
      Continuous F → ∫ x, Kop sig (C.fixK β i) i F x ∂ν = ∫ x, F x ∂ν :=
    fun i hi hF F cF => C.fix_invariant β hF _ (fun g hg => slab_invariant hβ hRL hL1 hS1 _
      (by rw [hkk]; exact (hi 0).1) (by rw [hkk]; exact (hi 0).2) hg) cF
  have hcs := lk_spec C good_C hN0
  have hds := lk_spec C good_D hN0
  have hcJ : lk C patC p₀ ∈ JC C R := Finset.mem_filter.2 ⟨Finset.mem_univ _, hcs.2.1, fun μ => by
    have := hk0 _ hcs.1 μ; omega⟩
  have key := box_compare hsep hsz hβ hβ1 μ₂ ν iμ iν ⟨p₀, hN0, hcJ⟩
  have e1 := int_plaq (C := C) (ymMeasureG UGroup.su2 (Site := RTorus (2 * L) S) β) hN0
  have e2 := int_plaq (C := C) ν₀ hN0
  have e3 : ∫ U, plaqTerm U p₀ ∂ν₀
      = ∫ U, plaqTerm U (homP cov p₀) ∂(ymMeasureG UGroup.su2 (Site := RTorus L S) β) := by
    rw [integral_map (continuous_slabMap _ _).measurable.aemeasurable
      (continuous_plaqTerm p₀).aestronglyMeasurable]
    congr 1; funext U
    rw [← plaqTerm_pullback cov_shift]
    apply plaqTerm_congr; intro ℓ hℓ
    have : kk p₀.site.1 R ℓ ≤ 2 * R := by
      rw [hkk]; rcases hk0 ℓ hℓ 0 with h | h <;> omega
    simp only [slabMap, if_pos this]
  rw [← e3, e1, e2, abs_sub_comm, sub_sub_sub_cancel_left]
  refine key.trans ?_
  change KK0 * ww C R (lk C patD p₀) ≤ _
  refine mul_le_mul_of_nonneg_left ?_ KK0_pos.le
  have hnp : ¬ IsK C pat (lk C patD p₀) := fun h' => ne_AD _ (Eq.trans h' (Eq.symm hds.2.1))
  unfold ww
  rw [if_neg hnp]
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
  have : R - 1 ≤ depth C R (lk C patD p₀).site := by
    unfold depth
    apply Finset.le_inf'
    intro μ _
    have h1 := hk0 _ hds.1 μ
    unfold dep; omega
  omega

end YangMills.TrackMM
