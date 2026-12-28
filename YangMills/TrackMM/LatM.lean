import YangMills.TrackMM.ChkR
import YangMills.TrackMM.Symm

/-!
# Track MM (11): the table on the lattice

`vv i j` is the value of the displacement from `j` to `i`, read from the table after the symmetry map. `vok`: the
B- and C-links of any box satisfy the inequalities of the table. Missing plaquettes only make the sums smaller.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Function YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

noncomputable section

namespace YangMills.TrackMM

open TrackD TrackSC TrackSD TrackBK Dob Dob.Wilson Dob.Geom YangMills.TrackC

open Classical in
/-- The value of a displacement. -/
def vm (b b' : Fin 4) (m : ML) : ℕ := if gd b b' m then val (kz b b' m).toNat else FAR

theorem val_base : val 1589776 = V1 := by decide +kernel

theorem gd_base (b b' : Fin 4) : gd b b' (0, b) := by
  intro κ; unfold xi; simp only [Pi.zero_apply]; split_ifs <;> simp

theorem vm_base (b b' : Fin 4) : vm b b' (0, b) = V1 := by
  unfold vm; rw [if_pos (gd_base b b'), (kz_base (gd_base b b')).2 rfl]; exact val_base

theorem vm_eq {b b' : Fin 4} {m : ML} (h : vm b b' m = V1) : m = (0, b) := by
  unfold vm at h
  split_ifs at h with hg
  · by_cases h0 : tab.find (kz b b' m).toNat = 0
    · rw [val_far h0] at h; exact absurd h far_ne
    · by_cases hk : (kz b b' m).toNat = bk
      · refine (kz_base hg).1 ?_
        have := kz_nn hg
        have hb : bk = 1589776 := rfl
        omega
      · unfold val at h; rw [fv_ne h0] at h
        exact absurd h ((row_ok h0).2.2.2 hk).1
  · exact absurd h far_ne

theorem vm_pos (b b' : Fin 4) (m : ML) : 0 < XX (vm b b' m) := by
  unfold vm; split_ifs
  · exact val_pos _
  · exact XX_far

/-- A link of the table with its neighbours. -/
theorem vm_row {q : Fin 4 → Bool} {c c' : Bool} {m : ML} (hm : m.2 = co c' (mpar q m.1))
    (hg : gd (co c q) (co (!c) q) m) (h0 : tab.find (kz (co c q) (co (!c) q) m).toNat ≠ 0) :
    (∀ n ∈ nb q c' m, gd (co c q) (co (!c) q) n ∧
      (kz (co c q) (co (!c) q) n).toNat ∈ nks (kz (co c q) (co (!c) q) m).toNat) ∧
    ((nb q c' m).map (vm (co c q) (co (!c) q))).Perm ((nks (kz (co c q) (co (!c) q) m).toNat).map val) := by
  obtain ⟨k1, k2⟩ := nb_keys hm hg (inb_iff hg (row_ok h0).1)
  refine ⟨fun n hn => ⟨k1 n hn, k2.subset (List.mem_map_of_mem (f := fun n => (kz (co c q) (co (!c) q) n).toNat) hn)⟩, ?_⟩
  have k3 := k2.map val
  rw [List.map_map] at k3
  refine List.Perm.trans (List.Perm.of_eq (List.map_congr_left fun n hn => ?_)) k3
  unfold vm; rw [if_pos (k1 n hn)]; rfl

section site

variable {Site : Type*} [Lattice4D Site] [DecidableEq Site] (C : Coord Site)

open Classical in
/-- The value of a pair of links. -/
def vv (i j : Link Site) : ℕ :=
  if i = j then V1 else if IsK C patB j then vm (co true (C.par j.site)) (co false (C.par j.site)) (dis C i j)
    else if IsK C patC j then vm (co false (C.par j.site)) (co true (C.par j.site)) (dis C i j) else FAR

variable {C}

theorem vv_col {j : Link Site} {c : Bool} (h : IsK C (co c) j) (i : Link Site) :
    vv C i j = vm (co c (C.par j.site)) (co (!c) (C.par j.site)) (dis C i j) := by
  unfold vv
  split_ifs with h1 h2 h3
  · subst h1; rw [dis_self C h]; exact (vm_base _ _).symm
  · cases c
    · exact absurd rfl (h2.ne C ne_BC h)
    · rfl
  · cases c
    · rfl
    · exact absurd h h2
  · cases c
    · exact absurd h h3
    · exact absurd h h2

theorem vv_none {j : Link Site} (h : ¬ ∃ c, IsK C (co c) j) {i : Link Site} (hij : i ≠ j) : vv C i j = FAR := by
  unfold vv
  rw [if_neg hij, if_neg fun h' : IsK C patB j => h ⟨true, h'⟩, if_neg fun h' : IsK C patC j => h ⟨false, h'⟩]

theorem vv_ne (hC : Sep C) {i j : Link Site} (hij : i ≠ j) : vv C i j ≠ V1 := by
  by_cases hj : ∃ c, IsK C (co c) j
  · obtain ⟨c, hj⟩ := hj
    rw [vv_col hj]
    exact fun h => hij (eq_of_dis hC hj (vm_eq h))
  · rw [vv_none hj hij]; exact far_ne

theorem vv_pos (i j : Link Site) : 0 < XX (vv C i j) := by
  unfold vv; split_ifs
  · unfold XX; rw [show vx V1 = 1735979467 from by decide +kernel]; norm_num
  · exact vm_pos _ _ _
  · exact vm_pos _ _ _
  · exact XX_far

end site

variable {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {C : Coord (RTorus T S)}
  {J : Finset (Link (RTorus T S))}

/-- Sums over the plaquettes at `i` are at most the sums in the model. -/
theorem sum_le_model (hC : Sep C) {i j : Link (RTorus T S)} {c : Bool}
    (hc : ∀ e ∈ (LN hC J).out i, e.2 = c) (g : ML → ℝ)
    (hg : ∀ n ∈ nb (C.par j.site) c (dis C i j), 0 ≤ g n) :
    ∑ e ∈ (LN hC J).out i, g (dis C ((LN hC J).tgt e) j) ≤ ((nb (C.par j.site) c (dis C i j)).map g).sum := by
  classical
  have e0 : ((nb (C.par j.site) c (dis C i j)).map g).sum
      = ∑ t ∈ (ty i.dir).toFinset, g (mnb (co !c) (C.par j.site) (dis C i j) t) := by
    rw [List.sum_toFinset _ (nodup_ty _)]
    unfold nb; rw [List.map_map]; rfl
  rw [e0]
  have e1 : ∀ e ∈ (LN hC J).out i, g (dis C ((LN hC J).tgt e) j)
      = (fun t => g (mnb (co !c) (C.par j.site) (dis C i j) t)) (tp C e.1.1 i) := by
    intro e he
    have h1 := (LN hC J).mem_out.1 he
    rw [tgt_eq, dis_step e.1.2.1, ← src_eq hC, h1, hc e he]
  rw [Finset.sum_congr rfl e1, ← Finset.sum_image (f := fun t => g (mnb (co !c) (C.par j.site) (dis C i j) t))
    (g := fun e : PT C patC J × Bool => tp C e.1.1 i) fun e he e' he' ht => out_inj hC he he' ht]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t ht _ => ?_
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ht
    exact List.mem_toFinset.2 (mem_ty _ _ (tp_ne (out_mem hC he)))
  · exact hg _ (List.mem_map_of_mem (List.mem_toFinset.1 ht))

theorem mem_model (hC : Sep C) {i j : Link (RTorus T S)} {e : PT C patC J × Bool} (he : e ∈ (LN hC J).out i) :
    dis C ((LN hC J).tgt e) j ∈ nb (C.par j.site) e.2 (dis C i j) := by
  rw [← (LN hC J).mem_out.1 he, tgt_eq, src_eq]; exact dis_mem e.1.2.1 e.2 j

/-- **One row on the lattice.** -/
theorem model (hC : Sep C) {i j : Link (RTorus T S)} (hij : i ≠ j) {e0 : PT C patC J × Bool}
    (he0 : e0 ∈ (LN hC J).out i) : ∃ L : List ℕ, chk (vv C i j) L = true ∧
      (∀ e ∈ (LN hC J).out i, vv C ((LN hC J).tgt e) j ∈ L) ∧
      ∀ F : ℕ → ℝ, (∀ w ∈ L, 0 ≤ F w) → ∑ e ∈ (LN hC J).out i, F (vv C ((LN hC J).tgt e) j) ≤ (L.map F).sum := by
  have far : vv C i j = FAR → (∀ e ∈ (LN hC J).out i, vv C ((LN hC J).tgt e) j = FAR) → ∃ L : List ℕ,
      chk (vv C i j) L = true ∧ (∀ e ∈ (LN hC J).out i, vv C ((LN hC J).tgt e) j ∈ L) ∧
      ∀ F : ℕ → ℝ, (∀ w ∈ L, 0 ≤ F w) → ∑ e ∈ (LN hC J).out i, F (vv C ((LN hC J).tgt e) j) ≤ (L.map F).sum := by
    intro h1 h2
    refine ⟨List.replicate 6 FAR, by rw [h1]; exact far_ok, fun e he => by rw [h2 e he]; simp, fun F hF => ?_⟩
    rw [Finset.sum_congr rfl fun e he => by rw [h2 e he], Finset.sum_const, nsmul_eq_mul, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast deg_LN hC i) (hF FAR (by simp))
  by_cases hj : ∃ c', IsK C (co c') j
  swap
  · refine far (vv_none hj hij) fun e _ => vv_none hj fun h => hj ⟨_, h ▸ tgt_col hC e⟩
  obtain ⟨c', hj⟩ := hj
  set q := C.par j.site with hq
  have hsi := (LN hC J).mem_out.1 he0
  have hc : ∀ e ∈ (LN hC J).out i, e.2 = e0.2 := fun e he => out_col hC he he0
  have colm : ∀ {l : Link (RTorus T S)} {c : Bool}, IsK C (co c) l → (dis C l j).2 = co c (mpar q (dis C l j).1) := by
    intro l c h
    have e : C.par l.site = mpar q (dis C l j).1 := (rep_dis C l j).1.par C
    rw [← e]; exact h.symm
  have hmi : (dis C i j).2 = co e0.2 (mpar q (dis C i j).1) := by
    have := src_col hC e0
    rw [hsi] at this; exact colm this
  by_cases hin : gd (co c' q) (co (!c') q) (dis C i j) ∧ tab.find (kz (co c' q) (co (!c') q) (dis C i j)).toNat ≠ 0
  · obtain ⟨hg, h0⟩ := hin
    obtain ⟨k1, k2⟩ := vm_row hmi hg h0
    have hk : (kz (co c' q) (co (!c') q) (dis C i j)).toNat ≠ bk := by
      intro h
      have h1 := kz_nn hg
      have hb : bk = 1589776 := rfl
      exact hij (eq_of_dis hC hj ((kz_base hg).1 (by omega)))
    have r := ((row_ok h0).2.2.2 hk).2
    have hv : vv C i j = tab.find (kz (co c' q) (co (!c') q) (dis C i j)).toNat := by
      rw [vv_col hj]; unfold vm; rw [if_pos hg]; exact fv_ne h0
    refine ⟨_, hv ▸ r, fun e he => ?_, fun F hF => ?_⟩
    · rw [vv_col hj]
      refine k2.subset (List.mem_map_of_mem ?_)
      have := mem_model hC (j := j) he
      rwa [hc e he] at this
    · have a := sum_le_model hC (i := i) (j := j) hc (fun n => F (vm (co c' q) (co (!c') q) n)) fun n hn =>
        hF _ (k2.subset (List.mem_map_of_mem hn))
      have b : ((nb q e0.2 (dis C i j)).map fun n => F (vm (co c' q) (co (!c') q) n)).sum
          = (((nks (kz (co c' q) (co (!c') q) (dis C i j)).toNat).map val).map F).sum := by
        have := (k2.map F).sum_eq
        rw [← this, List.map_map]; rfl
      rw [← b]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_)) a
      rw [vv_col hj]
  · have f1 : ∀ {m : ML}, ¬ (gd (co c' q) (co (!c') q) m ∧ tab.find (kz (co c' q) (co (!c') q) m).toNat ≠ 0) →
        vm (co c' q) (co (!c') q) m = FAR := by
      intro m h
      unfold vm; split_ifs with hg
      · exact val_far (by_contra fun h0 => h ⟨hg, h0⟩)
      · rfl
    refine far (by rw [vv_col hj]; exact f1 hin) fun e he => ?_
    rw [vv_col hj]
    by_contra hne
    have hn : gd (co c' q) (co (!c') q) (dis C ((LN hC J).tgt e) j) ∧
        tab.find (kz (co c' q) (co (!c') q) (dis C ((LN hC J).tgt e) j)).toNat ≠ 0 := by
      by_contra h; exact hne (f1 h)
    obtain ⟨k1, -⟩ := vm_row (colm (tgt_col hC e)) hn.1 hn.2
    have hm : dis C i j ∈ nb q (!e.2) (dis C ((LN hC J).tgt e) j) := by
      rw [← (LN hC J).mem_out.1 he, src_eq, tgt_eq]
      have := dis_mem e.1.2.1 (!e.2) j
      rwa [Bool.not_not] at this
    obtain ⟨g1, g2⟩ := k1 _ hm
    refine hin ⟨g1, ((row_ok hn.2).2.1.resolve_left fun h => hne ?_) _ g2⟩
    unfold vm; rw [if_pos hn.1]; unfold val; rw [fv_ne hn.2]; exact h

theorem tgt_inj (hC : Sep C) {i : Link (RTorus T S)} {e e' : PT C patC J × Bool} (h : e ∈ (LN hC J).out i)
    (h' : e' ∈ (LN hC J).out i) (ht : (LN hC J).tgt e = (LN hC J).tgt e') : e = e' := by
  have hc := out_col hC h h'
  have hs := ((LN hC J).mem_out.1 h).trans ((LN hC J).mem_out.1 h').symm
  have ok := lt_ok (J := J) pal_CD hC
  obtain ⟨p, c⟩ := e
  obtain ⟨p', c'⟩ := e'
  have hc' : c = c' := hc
  subst hc'
  cases c
  · exact Prod.ext (ok.uniq p p' ht hs) rfl
  · exact Prod.ext (ok.uniq p p' hs ht) rfl

/-- **The table holds on the lattice.** -/
theorem vok (hC : Sep C) : VOK (LN hC J) (vv C) where
  self i := by unfold vv; rw [if_pos rfl]
  ne i j hij := vv_ne hC hij
  deg := deg_LN hC
  xp := vv_pos
  pos i j hij e he := by
    obtain ⟨L, h1, h2, -⟩ := model hC hij he
    exact (chk_real (vv_ne hC hij) h1).1 _ (h2 e he)
  A i j hij := by
    rcases ((LN hC J).out i).eq_empty_or_nonempty with h0 | ⟨e0, he0⟩
    · rw [h0, Finset.sum_empty, mul_zero]; exact TT_nn _
    · obtain ⟨L, h1, -, h3⟩ := model hC hij he0
      have c := chk_real (vv_ne hC hij) h1
      exact (mul_le_mul_of_nonneg_left (h3 (Wr (vv C i j)) fun w hw => (c.1 w hw).1) (by norm_num)).trans c.2.1
  B i j hij := by
    rcases ((LN hC J).out i).eq_empty_or_nonempty with h0 | ⟨e0, he0⟩
    · rw [h0, Finset.sum_empty]; have := XX_nn (vv C i j); positivity
    · obtain ⟨L, h1, -, h3⟩ := model hC hij he0
      have c := chk_real (vv_ne hC hij) h1
      exact (h3 (Gr (vv C i j)) fun w hw => add_nonneg (G0_nn (c.1 w hw).1 (c.1 w hw).2)
        (mul_nonneg (by norm_num) (TT_nn _))).trans c.2.2.1
  D i e he := by
    have hij : i ≠ (LN hC J).tgt e := fun h => (LN hC J).ne e (h.symm.trans ((LN hC J).mem_out.1 he).symm)
    obtain ⟨L, h1, h2, h3⟩ := model hC hij he
    have c := chk_real (vv_ne hC hij) h1
    have self : vv C ((LN hC J).tgt e) ((LN hC J).tgt e) = V1 := by unfold vv; rw [if_pos rfl]
    have hV : V1 ∈ L := self ▸ h2 e he
    obtain ⟨d1, d2, d3, d4⟩ := c.2.2.2 hV
    have er : ∀ F : ℕ → ℝ, (∀ w ∈ L, 0 ≤ F w) → ∑ e' ∈ ((LN hC J).out i).erase e,
        F (vv C ((LN hC J).tgt e') ((LN hC J).tgt e)) ≤ (L.map fun w => if w = V1 then 0 else F w).sum := by
      intro F hF
      have hF' : ∀ w ∈ L, 0 ≤ (fun w => if w = V1 then 0 else F w) w := fun w hw => by
        beta_reduce; split_ifs
        · exact le_rfl
        · exact hF w hw
      refine le_trans ?_ (h3 _ hF')
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun e' he' => ?_)) (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset e _) fun e' he' _ => hF' _ (h2 e' he'))
      have hne : (LN hC J).tgt e' ≠ (LN hC J).tgt e := fun h =>
        Finset.ne_of_mem_erase he' (tgt_inj hC (Finset.mem_of_mem_erase he') he h)
      beta_reduce; rw [if_neg (vv_ne hC hne)]
    refine ⟨d1, d2, ?_, ?_⟩
    · have a := er (Gr (vv C i ((LN hC J).tgt e))) fun w hw => add_nonneg (G0_nn (c.1 w hw).1 (c.1 w hw).2)
        (mul_nonneg (by norm_num) (TT_nn _))
      unfold Gr at a d3
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at a
      rw [← Finset.add_sum_erase _ _ he, self, TTV]
      linarith
    · have a := er (Wr (vv C i ((LN hC J).tgt e))) fun w hw => (c.1 w hw).1
      linarith

end YangMills.TrackMM
