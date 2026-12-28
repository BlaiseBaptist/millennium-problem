import YangMills.TrackBK.GridL
import YangMills.TrackSD.Compare

/-!
# Track BK (11): comparison of the two tori for `β ≤ 11/20`

The block is all C-links inside the box and the B-links next to them; the D-links further inside are
updated one at a time from their marginal law. `plaq_compare`: the tori `2L` and `L` give a plaquette the
same mean up to `c · 1.01^{-R}`. The set-up of the two measures follows `TrackSD.plaq_compare`, and
through it `Dob.Slab.plaq_compare` (vendor, MIT, José Cláudio da Silva Junior).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackBK

open TrackD TrackSC TrackSD Dob Dob.Wilson Dob.Geom Dob.Slab YangMills.TrackC

variable {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {C : Coord (RTorus T S)}

local notation "Cfg" => GaugeConfig UGroup.su2 (RTorus T S)

/-! ### Weights -/

/-- Depths in one plaquette differ by at most one. -/
theorem depth_plaq (R : ℕ) {p : Plaquette (RTorus T S)} (h : NW C p) {l l' : Link (RTorus T S)}
    (hl : l ∈ plaqSupp p) (hl' : l' ∈ plaqSupp p) : depth C R l.site ≤ depth C R l'.site + 1 := by
  obtain ⟨μ, -, hμ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun μ : Fin 4 => dep R (C.c μ l'.site))
  have k1 := Finset.inf'_le (fun μ : Fin 4 => dep R (C.c μ l.site)) (Finset.mem_univ μ)
  have h0 := h μ
  have k3 : dep R (C.c μ l.site) ≤ dep R (C.c μ l'.site) + 1 := by
    unfold dep
    rcases coord_of_mem C hl μ with a | a | a <;> rcases coord_of_mem C hl' μ with b | b | b <;> omega
  unfold depth; rw [hμ]; exact k1.trans k3

/-- Margin 3. -/
def Inside3 (C : Coord (RTorus T S)) (R : ℕ) (i : Link (RTorus T S)) : Prop :=
  ∀ μ, 3 ≤ C.c μ i.site ∧ C.c μ i.site ≤ 2 * R - 3

theorem depth_of_not2 {R : ℕ} {i : Link (RTorus T S)} (h : ¬ Inside2 C R i) : depth C R i.site ≤ 1 := by
  unfold Inside2 at h; push Not at h
  obtain ⟨μ, hμ⟩ := h
  refine (Finset.inf'_le (fun μ : Fin 4 => dep R (C.c μ i.site)) (Finset.mem_univ μ)).trans ?_
  unfold dep
  by_cases h1 : 2 ≤ C.c μ i.site
  · have := hμ h1; omega
  · omega

theorem depth_of_not3 {R : ℕ} {i : Link (RTorus T S)} (h : ¬ Inside3 C R i) : depth C R i.site ≤ 2 := by
  unfold Inside3 at h; push Not at h
  obtain ⟨μ, hμ⟩ := h
  refine (Finset.inf'_le (fun μ : Fin 4 => dep R (C.c μ i.site)) (Finset.mem_univ μ)).trans ?_
  unfold dep
  by_cases h1 : 3 ≤ C.c μ i.site
  · have := hμ h1; omega
  · omega

open Classical in
/-- The weights. -/
def ww (C : Coord (RTorus T S)) (R : ℕ) (i : Link (RTorus T S)) : ℝ :=
  if IsK C pat i then 1 else (1.01 : ℝ)⁻¹ ^ (depth C R i.site - 3)

theorem ww_pos (R : ℕ) (i : Link (RTorus T S)) : 0 < ww C R i := by
  unfold ww; split_ifs <;> positivity

theorem ww_near {R : ℕ} {i : Link (RTorus T S)} (h : depth C R i.site ≤ 3) : ww C R i = 1 := by
  unfold ww; rw [show depth C R i.site - 3 = 0 by omega, pow_zero, ite_self]

theorem ww_step (R : ℕ) {l l' : Link (RTorus T S)} (hl : ¬ IsK C pat l) (hl' : ¬ IsK C pat l')
    (h : depth C R l'.site ≤ depth C R l.site + 1) : ww C R l ≤ 1.01 * ww C R l' := by
  unfold ww
  rw [if_neg hl, if_neg hl']
  have hs0 : (0 : ℝ) < (1.01 : ℝ)⁻¹ := by norm_num
  have hs1 : (1.01 : ℝ)⁻¹ ≤ 1 := by norm_num
  calc (1.01 : ℝ)⁻¹ ^ (depth C R l.site - 3)
      = 1.01 * (1.01 : ℝ)⁻¹ ^ (depth C R l.site - 3 + 1) := by rw [pow_succ]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs0.le hs1 (by omega)) (by norm_num)

/-! ### The field at a D-link -/

theorem upd2_comm {i j : Link (RTorus T S)} (h : i ≠ j) (x y : ℍ[ℝ]) : upd2 i x j y = upd2 j y i x := by
  unfold upd2; rw [update_comm h]

variable {J : Finset (Link (RTorus T S))}

/-- One plaquette, seen from its B-link and from its D-link. -/
theorem st_d {p : Plaquette (RTorus T S)} (hn : NW C p) (x : Cfg) (q : ℍ[ℝ]) :
    ⟪qt (x (lk C patB p)), st p (lk C patB p)
      (upd2 (lk C patC p) (qt (x (lk C patC p))) (lk C patD p) q)⟫_ℝ
      = ⟪st p (lk C patD p) (fz C x), q⟫_ℝ := by
  have b := lk_spec C good_B hn
  have c := lk_spec C good_C hn
  have d := lk_spec C good_D hn
  have hbc := b.2.1.ne C ne_BC c.2.1
  have hbd := b.2.1.ne C ne_BD d.2.1
  have hcd := c.2.1.ne C ne_CD d.2.1
  have e : st p (lk C patD p) (fz C x) = st p (lk C patD p)
      (upd2 (lk C patB p) (qt (x (lk C patB p))) (lk C patC p) (qt (x (lk C patC p)))) := by
    refine fz_eq pal_CD hn hbc x d.1 (nf_of_K ne_AB b.2.1) (nf_of_K ne_AC c.2.1) fun k hk hne => ?_
    rcases mem_four pal_CD hn hk with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd h hne
  rw [e, upd2_comm hcd]
  exact st_adj hn.nd b.1 d.1 hbd hbc hcd.symm _ _ _

/-- **At a D-link whose plaquettes all lie in the block, the field is a function of the block.** -/
theorem fi_d {β : ℝ} {i : Link (RTorus T S)} (hi : IsK C patD i)
    (hN : ∀ p ∈ Pl i, NW C p ∧ lk C patC p ∈ J) :
    Fi (LT C patC patD J) (ld C patC patD J) β i (TrackSC.fld C β i) := by
  classical
  have key : ∀ (x : Cfg) (q : ℍ[ℝ]), β * ∑ p : PT C patC J, (if ld C patC patD J p = i then
      ⟪qt (x ((LT C patC patD J).b p)), (LT C patC patD J).N p (qt (x ((LT C patC patD J).c p))) q⟫_ℝ else 0)
      = ⟪TrackSC.fld C β i x, q⟫_ℝ := by
    intro x q
    unfold TrackSC.fld
    rw [real_inner_smul_left, sum_inner]
    congr 1
    refine (sum_PT (C := C) (f := patC) (J := J) fun p : Plaquette (RTorus T S) =>
      if lk C patD p = i then ⟪qt (x (lk C patB p)), st p (lk C patB p)
        (upd2 (lk C patC p) (qt (x (lk C patC p))) (lk C patD p) q)⟫_ℝ else 0).trans ?_
    unfold Pl at hN ⊢
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hm : i ∈ plaqSupp p
    · obtain ⟨hn, hJ⟩ := hN p (by simpa using hm)
      have e : i = lk C patD p := (lk_spec C good_D hn).2.2 i hm hi
      rw [if_pos ⟨hn, hJ⟩, if_pos e.symm, if_pos hm, st_d hn, ← e]
    · rw [if_neg hm]
      split_ifs with h1 h2
      · exact absurd (h2 ▸ (lk_spec C good_D h1.1).1) hm
      · rfl
      · rfl
  refine ⟨TrackSC.continuous_fld C β i, fun x y hxy => ext_inner_right ℝ fun q => ?_, key⟩
  rw [← key, ← key]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hxy _ (Tri.b_act _ p), hxy _ (Tri.c_act _ p)]

/-! ### The boundary term, at any coupling -/

theorem fld_scale (t β : ℝ) (i : Link (RTorus T S)) (x : Cfg) :
    TrackSC.fld C (t * β) i x = t • TrackSC.fld C β i x := by
  unfold TrackSC.fld; rw [smul_smul]

theorem fi_scale {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P] (Tr : Tri I P)
    (d : P → I) (t β : ℝ) (i : I) (x : I → S2) : Tr.fi d (t * β) i x = t • Tr.fi d β i x := by
  unfold Tri.fi Tri.fld; rw [if_neg (by simp), if_neg (by simp), smul_smul]

theorem fi_b' {β : ℝ} (hβ : 0 ≤ β) (p0 : PT C patC J)
    (hN : ∀ p ∈ Pl ((LT C patC patD J).b p0), NW C p) (x : Cfg) :
    1 / 4 * ‖TrackSC.fld C β ((LT C patC patD J).b p0) x
        - (LT C patC patD J).fi (ld C patC patD J) β ((LT C patC patD J).b p0) x‖
      ≤ β * (20 / 9) * bdr C patC J ((LT C patC patD J).b p0) := by
  have h := fi_b pal_CD (J := J) (β := 9 / 20) (by norm_num) le_rfl p0 hN x
  have e : β = β * (20 / 9) * (9 / 20) := by ring
  rw [e, fld_scale, fi_scale, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), ← e]
  have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ β * (20 / 9))
  linarith

/-! ### The two measures -/

/-- The C-links that are integrated out. -/
abbrev JC (C : Coord (RTorus T S)) (R : ℕ) : Finset (Link (RTorus T S)) := JK C patC R

/-- The constant. -/
def KK0 : ℝ := 2 * 10.1 + (2 + 2 * (24 * (11 / 20) * 10.1 * Real.exp (12 * (11 / 20))) / ((1 - 0.94) / 2))
  * (1 + 2 * (11 / 20) * 0.96121 * 1.01)

theorem KK0_pos : 0 < KK0 := by unfold KK0; have := Real.exp_pos (12 * (11 / 20)); positivity

set_option maxHeartbeats 1000000 in
/-- **Two measures on the box**: a plaquette at depth at least 4 has the same mean up to the weight. -/
theorem box_compare (hC : Sep C) {R : ℕ} (hsz : ∀ μ, 2 * R + 1 ≤ C.sz μ) {β : ℝ} (hβ : 0 ≤ β)
    (hb : β ≤ 11 / 20) (μ ν : Measure Cfg) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ i, Inside C R i → ¬ C.Frozen i → ∀ F : Cfg → ℝ, Continuous F →
      ∫ x, Kop sig (C.fixK β i) i F x ∂μ = ∫ x, F x ∂μ)
    (hν : ∀ i, Inside C R i → ¬ C.Frozen i → ∀ F : Cfg → ℝ, Continuous F →
      ∫ x, Kop sig (C.fixK β i) i F x ∂ν = ∫ x, F x ∂ν) (p0 : PT C patC (JC C R)) :
    |∫ x, ⟪fz C x (lk C patB p0.1), st p0.1 (lk C patB p0.1) (fz C x)⟫_ℝ ∂μ
        - ∫ x, ⟪fz C x (lk C patB p0.1), st p0.1 (lk C patB p0.1) (fz C x)⟫_ℝ ∂ν|
      ≤ KK0 * ww C R (lk C patD p0.1) := by
  classical
  set Tr := LT C patC patD (JC C R) with hTr
  have ok : Tr.Ok := lt_ok pal_CD hC
  have hd := ld_act (C := C) (J := JC C R) pal_CD
  have hc := clsOK (J := JC C R) hC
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
      ¬ IsK C pat l → ¬ IsK C pat l' → ww C R l ≤ 1.01 * ww C R l' := fun p l l' h1 h2 h3 h4 =>
    ww_step R h3 h4 (depth_plaq R p.2.1 h2 h1)
  have npe : ∀ (c : Bool) {i}, IsK C (co c) i → ¬ IsK C pat i := by
    intro c i h; cases c
    · exact npC h
    · exact npB h
  have w1 : ∀ i, ∀ e ∈ (LN hC (JC C R)).out i, ww C R ((LN hC (JC C R)).tgt e) ≤ 1.01 * ww C R i := by
    intro i e he
    have hs := (LN hC (JC C R)).mem_out.1 he
    have := src_col hC e
    rw [hs] at this
    exact wstep e.1 _ _ (by rw [tgt_eq]; exact (lk_spec C (good_co _) e.1.2.1).1) (out_mem hC he)
      (npe _ (tgt_col hC e)) (npe _ this)
  have w2 : ∀ i, ∀ e ∈ (LN hC (JC C R)).out i,
      ww C R (ld C patC patD (JC C R) e.1) ≤ 1.01 * ww C R i := by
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
  have hεw : ∀ i, ε i ≤ 0.825 * ww C R i := by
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
  have hv : ∀ i, ε i + ∑ j, Tr.cf β ∅ i j * (5 * ww C R j) ≤ 5 * ww C R i := by
    intro i
    have a1 : ∑ j, Tr.cf β ∅ i j * (5 * ww C R j) ≤ ∑ j, Tr.cf β ∅ i j * (5.05 * ww C R i) := by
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
          change 5 * ww C R (lk C patC p.1) ≤ 5.05 * ww C R (lk C patB p.1); linarith
        · have := wstep p _ _ (sB p).1 (sC p).1 (npB (sB p).2) (npC (sC p).2)
          change 5 * ww C R (lk C patB p.1) ≤ 5.05 * ww C R (lk C patC p.1); linarith
    rw [← Finset.sum_mul] at a1
    have a2 := mul_le_mul_of_nonneg_right (ok.sum_cf_le hβ ∅ i) (by have := hw i; positivity : 0 ≤ 5.05 * ww C R i)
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
  have key := compare ok hd hβ (by linarith) hdeg hdd (tok hc hβ hb) hw
    (X := fun i j => vX (cl C) i j * ww C R i) (fun i j => mul_pos (vX_pos _ _ _) (hw _)) (l := 0.93)
    (by norm_num) (by norm_num)
    (supX hc hβ hb hw (fun p => (hw _).le) w1 w2) (supX0 hc hβ hb hw w1) (A := A) hAact hwA (lr := 0.94)
    (by norm_num) (by norm_num)
    (fun i _ => row_cert hc hβ hb hw (fun p => (hw _).le) w1 w2 i (hdd i) fun p e =>
      e ▸ wstep p _ _ (sB p).1 (sD p).1 (npB (sB p).2) (npD (sD p).2))
    (φ' := TrackSC.fld C β) (fun i => TrackSC.continuous_fld C β i)
    (fun i hi => fi_d (hA i hi).1 (hAN i hi)) hε0 hε (v := fun i => 5 * ww C R i)
    (fun i => by have := hw i; positivity) hv (Kv := 10.1) (by norm_num)
    (fun i _ p e => by
      have a1 := wstep p _ _ (sB p).1 (sD p).1 (npB (sB p).2) (npD (sD p).2)
      have a2 := wstep p _ _ (sC p).1 (sD p).1 (npC (sC p).2) (npD (sD p).2)
      rw [← e]
      change 5 * ww C R (lk C patB p.1) + 5 * ww C R (lk C patC p.1) ≤ 10.1 * ww C R (lk C patD p.1)
      linarith)
    μ ν (inv μ hμ) (inv ν hν) p0
  have eG : ∀ x : Cfg, ⟪fz C x (lk C patB p0.1), st p0.1 (lk C patB p0.1) (fz C x)⟫_ℝ
      = ⟪qt (x (Tr.b p0)), Tr.N p0 (qt (x (Tr.c p0))) (qf (ld C patC patD (JC C R)) x p0)⟫_ℝ := by
    intro x
    rw [st_N pal_CD p0 x, fz_apply C (nf_of_K ne_AB (sB p0).2)]; rfl
  simp only [eG]
  refine key.trans ?_
  -- constants
  have a1 := wstep p0 _ _ (sB p0).1 (sD p0).1 (npB (sB p0).2) (npD (sD p0).2)
  have a2 := wstep p0 _ _ (sC p0).1 (sD p0).1 (npC (sC p0).2) (npD (sD p0).2)
  have hX : vX (cl C) (Tr.b p0) (Tr.c p0) = 0.96121 := by
    have := hc.adj (Tr.b p0) (p0, true) ((LN hC (JC C R)).mem_out.2 rfl)
    unfold vX
    rw [show cl C (Tr.b p0) (Tr.c p0) = 2 from this]; norm_num [tX]
  set W := ww C R (lk C patD p0.1) with hW
  have hW0 : 0 < W := hw _
  change 2 * (5 * ww C R (lk C patB p0.1) + 5 * ww C R (lk C patC p0.1))
    + (2 + 2 * (24 * β * 10.1 * Real.exp (12 * β)) / ((1 - 0.94) / 2))
      * (W + 2 * β * (vX (cl C) (Tr.b p0) (Tr.c p0) * ww C R (lk C patB p0.1))) ≤ KK0 * W
  rw [hX]
  have e1 : Real.exp (12 * β) ≤ Real.exp (12 * (11 / 20)) := Real.exp_le_exp.2 (by linarith)
  have b1 : 2 * (5 * ww C R (lk C patB p0.1) + 5 * ww C R (lk C patC p0.1)) ≤ 2 * 10.1 * W := by linarith
  have b2 : 2 + 2 * (24 * β * 10.1 * Real.exp (12 * β)) / ((1 - 0.94) / 2)
      ≤ 2 + 2 * (24 * (11 / 20) * 10.1 * Real.exp (12 * (11 / 20))) / ((1 - 0.94) / 2) := by
    gcongr
  have b3 : W + 2 * β * (0.96121 * ww C R (lk C patB p0.1)) ≤ (1 + 2 * (11 / 20) * 0.96121 * 1.01) * W := by
    have := mul_le_mul hb a1 (hw _).le (by norm_num)
    linarith
  have hwb := (hw (lk C patB p0.1)).le
  have b4 := mul_le_mul b2 b3 (by positivity) (by
    have := Real.exp_pos (12 * (11 / 20))
    have h0 : (0:ℝ) < (1 - 0.94) / 2 := by norm_num
    positivity)
  unfold KK0
  linarith

/-- A gauge-fixed plaquette is one minus the bilinear form at its B-link. -/
theorem plaq_form {p : Plaquette (RTorus T S)} (hn : NW C p) (U : Cfg) :
    plaqTerm (C.gfix U) p = 1 - ⟪fz C (C.gfix U) (lk C patB p),
      st p (lk C patB p) (fz C (C.gfix U))⟫_ℝ := by
  have e : fz C (C.gfix U) = fun ℓ => qt (C.gfix U ℓ) := by
    funext ℓ; unfold fz; rw [C.freeze_gfix]
  rw [plaqTerm_Pq, real_inner_comm, inner_st hn.nd (lk_spec C good_B hn).1, e]

theorem int_plaq (ρ : Measure Cfg) [IsProbabilityMeasure ρ] {p : Plaquette (RTorus T S)} (hn : NW C p) :
    ∫ U, plaqTerm U p ∂ρ = 1 - ∫ x, ⟪fz C x (lk C patB p), st p (lk C patB p) (fz C x)⟫_ℝ
      ∂(ρ.map (C.gfix (G := UGroup.su2))) := by
  have cg := (C.continuous_gfix (G := UGroup.su2)).measurable.aemeasurable (μ := ρ)
  have c1 : Continuous fun x : Cfg => ⟪fz C x (lk C patB p), st p (lk C patB p) (fz C x)⟫_ℝ :=
    (continuous_fz C _).inner (TrackSC.continuous_st p _ (continuous_fz C))
  rw [integral_map cg c1.aestronglyMeasurable]
  have c2 : Continuous fun U : Cfg => ⟪fz C (C.gfix U) (lk C patB p),
      st p (lk C patB p) (fz C (C.gfix U))⟫_ℝ := c1.comp C.continuous_gfix
  obtain ⟨K, hK⟩ := (isCompact_univ.image c2).isBounded.exists_norm_le
  have i2 : Integrable (fun U : Cfg => ⟪fz C (C.gfix U) (lk C patB p),
      st p (lk C patB p) (fz C (C.gfix U))⟫_ℝ) ρ :=
    Integrable.of_bound c2.aestronglyMeasurable K (Filter.Eventually.of_forall fun x => hK _ ⟨x, trivial, rfl⟩)
  rw [show (1 : ℝ) = ∫ _U : Cfg, (1 : ℝ) ∂ρ by simp, ← integral_sub (integrable_const _) i2]
  congr 1; funext U
  rw [← plaq_form hn, C.plaqTerm_gfix]

set_option maxHeartbeats 1000000 in
/-- **Comparison of the two tori for `β ≤ 11/20`.** -/
theorem plaq_compare {L : ℕ} [NeZero L] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]
    {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 11 / 20)
    {R : ℕ} (hR : 4 ≤ R) (hRL : 2 * R + 1 ≤ L) (hS : ∀ k, 2 * R + 1 ≤ S k)
    (p₀ : Plaquette (RTorus (2 * L) S)) :
    |∫ U, plaqTerm U p₀ ∂(ymMeasureG UGroup.su2 (Site := RTorus (2 * L) S) β)
      - ∫ U, plaqTerm U (homP cov p₀) ∂(ymMeasureG UGroup.su2 (Site := RTorus L S) β)|
      ≤ KK0 * (1.01 : ℝ)⁻¹ ^ (R - 4) := by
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

end YangMills.TrackBK
