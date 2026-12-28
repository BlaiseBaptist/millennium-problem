import YangMills.TrackBK.CertR
import YangMills.TrackBK.Cert
import YangMills.TrackSD.Lat

/-!
# Track BK (10): the certificate holds on the lattice

`cl i j` is the class of the displacement from `j` to `i`. The B- and C-links of a box form a net, and
`cl` passes the check at every pair of links: near `j` this is `cert`, and far from `j` all classes are
`0`. Missing plaquettes at the boundary only make the sums smaller.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Function YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

noncomputable section

namespace YangMills.TrackBK

open TrackD TrackSC TrackSD Dob Dob.Wilson Dob.Geom YangMills.TrackC

theorem good_co (c : Bool) : Good4 (co c) := by
  cases c
  · exact good_C
  · exact good_B

theorem co_ne : ∀ (c : Bool) (q : Fin 4 → Bool), co c q ≠ co (!c) q := by decide

theorem mem_ty : ∀ (μ : Fin 4) (t : Fin 4 × Bool), t.1 ≠ μ → t ∈ ty μ := by decide

theorem nodup_ty : ∀ μ, (ty μ).Nodup := by decide

section site

variable {Site : Type*} [Lattice4D Site] [DecidableEq Site] (C : Coord Site)

/-- Displacement of `i` from `j`. -/
def dis (i j : Link Site) : ML := (fun κ => (C.c κ i.site : ℤ) - C.c κ j.site, i.dir)

theorem rep_dis (i j : Link Site) : Rep C j.site i (dis C i j) :=
  ⟨fun κ => by simp [dis], rfl⟩

theorem rep_eq {i j : Link Site} {m : ML} (h : Rep C j.site i m) : m = dis C i j := by
  refine Prod.ext (funext fun κ => ?_) h.2.symm
  have := h.1 κ
  simp only [dis]; omega

theorem dis_self {j : Link Site} {c : Bool} (h : IsK C (co c) j) : dis C j j = bs (C.par j.site) c := by
  refine Prod.ext (funext fun κ => ?_) h.symm
  simp [dis, bs]

variable {C}

theorem eq_of_dis (hC : Sep C) {i j : Link Site} {c : Bool} (h : IsK C (co c) j)
    (e : dis C i j = bs (C.par j.site) c) : i = j := by
  obtain ⟨x, μ⟩ := i
  obtain ⟨y, ν⟩ := j
  have e2 : μ = ν := (congrArg Prod.snd e).trans h
  have e1 : x = y := hC _ _ fun κ => by
    have := congrFun (congrArg Prod.fst e) κ
    simp only [dis, bs, Pi.zero_apply] at this; omega
  rw [e1, e2]

theorem tp_ne {p : Plaquette Site} {ℓ : Link Site} (h : ℓ ∈ plaqSupp p) : (tp C p ℓ).1 ≠ ℓ.dir := by
  have hd : p.dir1 ≠ p.dir2 := p.h_lt.ne
  rw [mem_plaqSupp] at h
  unfold tp
  rcases h with h | h | h | h <;> rw [h] <;> simp [hd, hd.symm]

/-- The step to the link of the other colour. -/
theorem dis_step {p : Plaquette Site} (hn : NW C p) (c : Bool) (j : Link Site) :
    dis C (lk C (co !c) p) j
      = mnb (co !c) (C.par j.site) (dis C (lk C (co c) p) j) (tp C p (lk C (co c) p)) :=
  (rep_eq C (mnb_rep C (good_co _) hn (lk_spec C (good_co c) hn).1 (rep_dis C _ j))).symm

theorem dis_mem {p : Plaquette Site} (hn : NW C p) (c : Bool) (j : Link Site) :
    dis C (lk C (co !c) p) j ∈ nb (C.par j.site) c (dis C (lk C (co c) p) j) := by
  rw [dis_step hn]
  exact List.mem_map_of_mem (mem_ty _ _ (tp_ne (lk_spec C (good_co c) hn).1))

theorem col_dec {i : Link Site} (j : Link Site) {c : Bool} (h : IsK C (co c) i) :
    c = decide (patB (mpar (C.par j.site) (dis C i j).1) = (dis C i j).2) := by
  have e : C.par i.site = mpar (C.par j.site) (dis C i j).1 := (rep_dis C i j).1.par C
  rw [← e]
  cases c
  · symm; rw [decide_eq_false_iff_not]
    exact fun h' => ne_BC _ (h'.trans h.symm)
  · symm; rw [decide_eq_true_eq]; exact h

open Classical in
/-- The class of a pair of links. -/
def cl (C : Coord Site) (i j : Link Site) : ℕ :=
  if i = j then 1 else if IsK C patB j then cls (C.par j.site) true (dis C i j)
    else if IsK C patC j then cls (C.par j.site) false (dis C i j) else 0

theorem cl_col {j : Link Site} {c : Bool} (h : IsK C (co c) j) (i : Link Site) :
    cl C i j = cls (C.par j.site) c (dis C i j) := by
  unfold cl
  split_ifs with h1 h2 h3
  · subst h1; rw [dis_self C h, cls_bs]
  · cases c
    · exact absurd rfl (h2.ne C ne_BC h)
    · rfl
  · cases c
    · rfl
    · exact absurd h h2
  · cases c
    · exact absurd h h3
    · exact absurd h h2

end site

variable {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {C : Coord (RTorus T S)}
  {J : Finset (Link (RTorus T S))}

/-- The net of the B- and C-links of the box. -/
abbrev LN (hC : Sep C) (J : Finset (Link (RTorus T S))) : Net (Link (RTorus T S)) (PT C patC J) :=
  nt (lt_ok (J := J) pal_CD hC)

theorem src_eq (hC : Sep C) (e : PT C patC J × Bool) : (LN hC J).src e = lk C (co e.2) e.1.1 := by
  obtain ⟨p, c⟩ := e; cases c <;> rfl
theorem tgt_eq (hC : Sep C) (e : PT C patC J × Bool) : (LN hC J).tgt e = lk C (co !e.2) e.1.1 := by
  obtain ⟨p, c⟩ := e; cases c <;> rfl

theorem src_col (hC : Sep C) (e : PT C patC J × Bool) : IsK C (co e.2) ((LN hC J).src e) := by
  rw [src_eq]; exact (lk_spec C (good_co _) e.1.2.1).2.1
theorem tgt_col (hC : Sep C) (e : PT C patC J × Bool) : IsK C (co !e.2) ((LN hC J).tgt e) := by
  rw [tgt_eq]; exact (lk_spec C (good_co _) e.1.2.1).2.1

theorem out_col (hC : Sep C) {i : Link (RTorus T S)} {e e' : PT C patC J × Bool}
    (h : e ∈ (LN hC J).out i) (h' : e' ∈ (LN hC J).out i) : e.2 = e'.2 := by
  have a := src_col hC e
  have b := src_col hC e'
  rw [(LN hC J).mem_out.1 h] at a
  rw [(LN hC J).mem_out.1 h'] at b
  by_contra hne
  have : e'.2 = !e.2 := by cases h1 : e.2 <;> cases h2 : e'.2 <;> simp_all
  rw [this] at b
  exact co_ne e.2 _ (Eq.trans a (Eq.symm b))

theorem out_mem (hC : Sep C) {i : Link (RTorus T S)} {e : PT C patC J × Bool}
    (h : e ∈ (LN hC J).out i) : i ∈ plaqSupp e.1.1 := by
  rw [← (LN hC J).mem_out.1 h, src_eq]; exact (lk_spec C (good_co _) e.1.2.1).1

theorem out_inj (hC : Sep C) {i : Link (RTorus T S)} {e e' : PT C patC J × Bool}
    (h : e ∈ (LN hC J).out i) (h' : e' ∈ (LN hC J).out i) (ht : tp C e.1.1 i = tp C e'.1.1 i) : e = e' :=
  Prod.ext (Subtype.ext (tp_inj hC e.1.2.1 e'.1.2.1 (out_mem hC h) (out_mem hC h') ht)) (out_col hC h h')

theorem deg_LN (hC : Sep C) (i : Link (RTorus T S)) : ((LN hC J).out i).card ≤ 6 := by
  refine (Finset.card_le_card_of_injOn (fun e => tp C e.1.1 i) (t := (ty i.dir).toFinset) (fun e he => ?_)
    fun e he e' he' ht => out_inj hC he he' ht).trans ?_
  · exact List.mem_toFinset.2 (mem_ty _ _ (tp_ne (out_mem hC he)))
  · refine (List.toFinset_card_le _).trans ?_
    generalize i.dir = μ; revert μ; decide

/-- Sums over the plaquettes at `i` are at most the sums in the model. -/
theorem sum_out_le (hC : Sep C) {i j : Link (RTorus T S)} {c c' : Bool} (hj : IsK C (co c') j)
    (hc : ∀ e ∈ (LN hC J).out i, e.2 = c) (f : ℕ → ℕ) :
    ∑ e ∈ (LN hC J).out i, f (cl C ((LN hC J).tgt e) j)
      ≤ ((nb (C.par j.site) c (dis C i j)).map fun n => f (cls (C.par j.site) c' n)).sum := by
  classical
  have e0 : ((nb (C.par j.site) c (dis C i j)).map fun n => f (cls (C.par j.site) c' n)).sum
      = ∑ t ∈ (ty i.dir).toFinset, f (cls (C.par j.site) c' (mnb (co !c) (C.par j.site) (dis C i j) t)) := by
    rw [List.sum_toFinset _ (nodup_ty _)]
    unfold nb; rw [List.map_map]; rfl
  rw [e0]
  have e1 : ∀ e ∈ (LN hC J).out i, f (cl C ((LN hC J).tgt e) j)
      = (fun t => f (cls (C.par j.site) c' (mnb (co !c) (C.par j.site) (dis C i j) t))) (tp C e.1.1 i) := by
    intro e he
    have h1 := (LN hC J).mem_out.1 he
    rw [cl_col hj, tgt_eq, dis_step e.1.2.1, ← src_eq hC, h1, hc e he]
  rw [Finset.sum_congr rfl e1, ← Finset.sum_image (f := fun t => f (cls (C.par j.site) c'
    (mnb (co !c) (C.par j.site) (dis C i j) t))) (g := fun e : PT C patC J × Bool => tp C e.1.1 i)
    fun e he e' he' ht => out_inj hC he he' ht]
  refine Finset.sum_le_sum_of_subset fun t ht => ?_
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ht
  exact List.mem_toFinset.2 (mem_ty _ _ (tp_ne (out_mem hC he)))

/-- **The certificate on the lattice.** -/
theorem clsOK (hC : Sep C) : ClsOK (LN hC J) (cl C) where
  self i := by unfold cl; rw [if_pos rfl]
  adj i e he := by
    have hj := tgt_col hC e
    rw [cl_col hj, ← (LN hC J).mem_out.1 he]
    refine (chb_split (cert _ _)).1 _ ?_
    rw [← dis_self C hj, src_eq, tgt_eq]
    have := dis_mem e.1.2.1 (!e.2) (lk C (co !e.2) e.1.1)
    rwa [Bool.not_not] at this
  ineq i j hij := by
    by_cases hj : ∃ c', IsK C (co c') j
    · obtain ⟨c', hj⟩ := hj
      by_cases hn : ∃ e ∈ (LN hC J).out i, cl C ((LN hC J).tgt e) j ≠ 0
      · obtain ⟨e, he, h0⟩ := hn
        have hs := (LN hC J).mem_out.1 he
        have hc : ∀ e' ∈ (LN hC J).out i, e'.2 = e.2 := fun e' he' => out_col hC he' he
        rw [cl_col hj] at h0
        have hm : dis C i j ∈ nb (C.par j.site) (!e.2) (dis C ((LN hC J).tgt e) j) := by
          rw [← hs, src_eq, tgt_eq]
          have := dis_mem e.1.2.1 (!e.2) j
          rwa [Bool.not_not] at this
        have key := ineq_near (cert (C.par j.site) c') h0 (col_dec j (tgt_col hC e)) hm
          fun e => hij (eq_of_dis hC hj e)
        rw [Bool.not_not, ← cl_col hj] at key
        exact ineq_mono (sum_out_le hC hj hc tT) (sum_out_le hC hj hc tX) key
      · push Not at hn
        have b : ∀ f : ℕ → ℕ, ∑ e ∈ (LN hC J).out i, f (cl C ((LN hC J).tgt e) j) ≤ 6 * f 0 := fun f => by
          rw [Finset.sum_congr rfl fun e he => by rw [hn e he], Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (deg_LN hC i)
        exact ineq_far _ (b tT) (b tX)
    · have h0 : ∀ e ∈ (LN hC J).out i, cl C ((LN hC J).tgt e) j = 0 := by
        intro e _
        unfold cl
        rw [if_neg fun h => hj ⟨_, h ▸ tgt_col hC e⟩, if_neg fun h : IsK C patB j => hj ⟨true, h⟩,
          if_neg fun h : IsK C patC j => hj ⟨false, h⟩]
      have b : ∀ f : ℕ → ℕ, ∑ e ∈ (LN hC J).out i, f (cl C ((LN hC J).tgt e) j) ≤ 6 * f 0 := fun f => by
        rw [Finset.sum_congr rfl fun e he => by rw [h0 e he], Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (deg_LN hC i)
      exact ineq_far _ (b tT) (b tX)
  deg := deg_LN hC

end YangMills.TrackBK
