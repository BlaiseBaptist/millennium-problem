import YangMills.TrackSC.Colour
import YangMills.TrackSC.Stap
import YangMills.TrackSC.Block

/-!
# Track SC (8): the gauge-fixed SU(2) theory with the B-links integrated out

For a link `i`, off the frozen links and the B-links, `mw i` is its weight after the six B-links in
its plaquettes are integrated. `mw_update` writes it as `Π_p Z(r_p + β s)`, and `norm_rr_sub`
bounds the change of `r_p` when another link changes: `5β` for the partner in `p`, and `β` for each
link in the five other plaquettes of the B-link.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackSC

open TrackD Dob Dob.Wilson Dob.Geom YangMills.TrackC

variable {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] (C : Coord (RTorus T S))

local notation "Cfg" => GaugeConfig UGroup.su2 (RTorus T S)

theorem NW.nd {p : Plaquette (RTorus T S)} (h : NW C p) : ND p :=
  ⟨shift_ne' C (h _), shift_ne' C (h _)⟩

/-- The gauge-fixed configuration as a field of quaternions. -/
def fz (x : Cfg) : Link (RTorus T S) → ℍ[ℝ] := fun ℓ => qt (C.freeze x ℓ)

theorem norm_fz (x : Cfg) (ℓ : Link (RTorus T S)) : ‖fz C x ℓ‖ = 1 := norm_qt _

theorem fz_update {j : Link (RTorus T S)} (hj : ¬ C.Frozen j) (x : Cfg) (t : S2) :
    fz C (update x j t) = update (fz C x) j (qt t) := by
  funext ℓ
  unfold fz
  rw [C.freeze_update x hj]
  by_cases h : ℓ = j
  · subst h; simp
  · simp [update_of_ne h]

theorem fz_update_frozen {j : Link (RTorus T S)} (hj : C.Frozen j) (x : Cfg) (t : S2) :
    fz C (update x j t) = fz C x := by unfold fz; rw [C.freeze_update_frozen x hj]

theorem fz_apply {j : Link (RTorus T S)} (hj : ¬ C.Frozen j) (x : Cfg) : fz C x j = qt (x j) := by
  simp [fz, Coord.freeze, hj]

theorem continuous_fz (ℓ : Link (RTorus T S)) : Continuous fun x : Cfg => fz C x ℓ :=
  continuous_qt.comp ((continuous_apply ℓ).comp C.continuous_freeze)

theorem continuous_st {A : Type*} [TopologicalSpace A] (p : Plaquette (RTorus T S))
    (i : Link (RTorus T S)) {V : A → Link (RTorus T S) → ℍ[ℝ]} (hV : ∀ ℓ, Continuous fun a => V a ℓ) :
    Continuous fun a => st p i (V a) := by
  unfold st; split_ifs <;> fun_prop

/-- The plaquettes through a link. -/
def Pl (i : Link (RTorus T S)) : Finset (Plaquette (RTorus T S)) :=
  Finset.univ.filter fun p => i ∈ plaqSupp p

theorem mem_Pl {i : Link (RTorus T S)} {p : Plaquette (RTorus T S)} : p ∈ Pl i ↔ i ∈ plaqSupp p := by
  simp [Pl]

theorem card_Pl (i : Link (RTorus T S)) : (Pl i).card ≤ 6 := card_plaq_mem_le i

open Classical in
/-- The B-link of a plaquette. -/
def bl (p : Plaquette (RTorus T S)) : Link (RTorus T S) :=
  if h : ∃ b ∈ plaqSupp p, IsB C b then h.choose else ⟨p.site, p.dir1⟩

theorem bl_spec {p : Plaquette (RTorus T S)} (h : NW C p) :
    bl C p ∈ plaqSupp p ∧ IsB C (bl C p) ∧ ∀ b ∈ plaqSupp p, IsB C b → b = bl C p := by
  obtain ⟨b, hb, hB, hu⟩ := exists_unique_B C h
  have hex : ∃ b ∈ plaqSupp p, IsB C b := ⟨b, hb, hB⟩
  have e : bl C p = hex.choose := by unfold bl; rw [dif_pos hex]
  have hs := hex.choose_spec
  rw [e]
  exact ⟨hs.1, hs.2, fun b' hb' hB' => (hu b' hb' hB').trans (hu _ hs.1 hs.2).symm⟩

/-- Field on the link `b`. -/
def fld (β : ℝ) (b : Link (RTorus T S)) (x : Cfg) : ℍ[ℝ] := β • ∑ p ∈ Pl b, st p b (fz C x)

/-- Field on `b` without the plaquette `p`. -/
def oth (β : ℝ) (p : Plaquette (RTorus T S)) (b : Link (RTorus T S)) (x : Cfg) : ℍ[ℝ] :=
  β • ∑ p' ∈ (Pl b).erase p, st p' b (fz C x)

/-- The field of the B-link of `p`, seen from the link `i`. -/
def rr (β : ℝ) (i : Link (RTorus T S)) (x : Cfg) (p : Plaquette (RTorus T S)) : ℍ[ℝ] :=
  st p i (update (fz C x) (bl C p) (oth C β p (bl C p) x))

/-- Weight of the link `i` with its B-links integrated out. -/
def mw (β : ℝ) (i : Link (RTorus T S)) (x : Cfg) : ℝ := ∏ p ∈ Pl i, ze (fld C β (bl C p) x)

/-- A link that is updated: not frozen, not of colour B, and two steps away from the seam. -/
structure Good (i : Link (RTorus T S)) : Prop where
  nf : ¬ C.Frozen i
  nb : ¬ IsB C i
  nw : ∀ p ∈ Pl i, NW C p
  nw2 : ∀ p ∈ Pl i, ∀ p' ∈ Pl (bl C p), NW C p'

theorem continuous_fld (β : ℝ) (b : Link (RTorus T S)) : Continuous (fld C β b) := by
  have h : Continuous fun x : Cfg => ∑ p ∈ Pl b, st p b (fz C x) :=
    continuous_finsetSum _ fun p _ => continuous_st p b (continuous_fz C)
  exact h.const_smul β

theorem continuous_mw (β : ℝ) (i : Link (RTorus T S)) : Continuous (mw C β i) :=
  continuous_finsetProd _ fun _ _ => continuous_ze.comp (continuous_fld C β _)

theorem mw_pos (β : ℝ) (i : Link (RTorus T S)) (x : Cfg) : 0 < mw C β i x :=
  Finset.prod_pos fun _ _ => ze_pos _

variable {C}

theorem norm_st_fz {p : Plaquette (RTorus T S)} (h : NW C p) {b : Link (RTorus T S)}
    (hb : b ∈ plaqSupp p) (x : Cfg) : ‖st p b (fz C x)‖ = 1 := by
  rw [norm_st h.nd hb]; exact Finset.prod_eq_one fun l _ => norm_fz C x l

theorem norm_oth {β : ℝ} (hβ : 0 ≤ β) {p : Plaquette (RTorus T S)} {b : Link (RTorus T S)}
    (hp : p ∈ Pl b) (hb : ∀ p' ∈ Pl b, NW C p') (x : Cfg) : ‖oth C β p b x‖ ≤ 5 * β := by
  unfold oth
  rw [norm_smul, Real.norm_of_nonneg hβ, mul_comm]
  apply mul_le_mul_of_nonneg_right _ hβ
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_congr rfl fun p' hp' => norm_st_fz (hb p' (Finset.mem_of_mem_erase hp'))
    (mem_Pl.1 (Finset.mem_of_mem_erase hp')) x, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem hp]
  have := card_Pl b
  exact_mod_cast (by omega : (Pl b).card - 1 ≤ 5)

section

variable {β : ℝ} {i : Link (RTorus T S)} (hi : Good C i)
include hi

theorem Good.ne_bl {p : Plaquette (RTorus T S)} (hp : p ∈ Pl i) : i ≠ bl C p := by
  intro e
  exact hi.nb (e ▸ (bl_spec C (hi.nw p hp)).2.1)

theorem Good.mem_bl {p : Plaquette (RTorus T S)} (hp : p ∈ Pl i) : p ∈ Pl (bl C p) :=
  mem_Pl.2 (bl_spec C (hi.nw p hp)).1

/-- The other plaquettes of the B-link do not contain a link of `p` other than the B-link. -/
theorem Good.notMem {p p' : Plaquette (RTorus T S)} (hp : p ∈ Pl i) (hp' : p' ∈ (Pl (bl C p)).erase p)
    {j : Link (RTorus T S)} (hj : j ∈ plaqSupp p) (hjb : j ≠ bl C p) : j ∉ plaqSupp p' := by
  intro h
  have h1 := Finset.mem_of_mem_erase hp'
  exact Finset.ne_of_mem_erase hp' (plaq_unique C (hi.nw2 p hp p' h1) (hi.nw p hp) hjb h
    (mem_Pl.1 h1) hj (bl_spec C (hi.nw p hp)).1)

theorem Good.bl_inj {p p' : Plaquette (RTorus T S)} (hp : p ∈ Pl i) (hp' : p' ∈ Pl i)
    (h : bl C p = bl C p') : p = p' :=
  plaq_unique C (hi.nw p hp) (hi.nw p' hp') (hi.ne_bl hp) (mem_Pl.1 hp)
    (bl_spec C (hi.nw p hp)).1 (mem_Pl.1 hp') (h ▸ (bl_spec C (hi.nw p' hp')).1)

/-- **The weight of `i` as a product of `Z(r_p + β s)`.** -/
theorem mw_update (x : Cfg) (s : S2) :
    mw C β i (update x i s) = wt (Pl i) β (rr C β i x) s := by
  unfold mw wt
  refine Finset.prod_congr rfl fun p hp => ?_
  have hb := bl_spec C (hi.nw p hp)
  have h1 : fld C β (bl C p) (update x i s)
      = oth C β p (bl C p) x + β • st p (bl C p) (update (fz C x) i (qt s)) := by
    unfold fld oth
    rw [← Finset.sum_erase_add _ _ (hi.mem_bl hp), smul_add, fz_update C hi.nf]
    congr 2
    refine Finset.sum_congr rfl fun p' hp' => ?_
    have h2 := Finset.mem_of_mem_erase hp'
    exact st_update_of_notMem (hi.nw2 p hp p' h2).nd (mem_Pl.1 h2)
      (fun h => hi.notMem hp hp' (mem_Pl.1 hp) (hi.ne_bl hp) (Finset.mem_of_mem_erase h)) _ _
  rw [h1, ze_star (hi.nw p hp).nd (mem_Pl.1 hp) hb.1 (hi.ne_bl hp) _ (norm_fz C x)]
  rfl

theorem norm_rr (hβ : 0 ≤ β) (x : Cfg) {p : Plaquette (RTorus T S)} (hp : p ∈ Pl i) :
    ‖rr C β i x p‖ ≤ 5 * β := by
  have hb := bl_spec C (hi.nw p hp)
  unfold rr
  rw [norm_st (hi.nw p hp).nd (mem_Pl.1 hp),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨(hi.ne_bl hp).symm, hb.1⟩), update_self,
    Finset.prod_eq_one, mul_one]
  · exact norm_oth hβ (hi.mem_bl hp) (hi.nw2 p hp) x
  · intro l hl
    rw [update_of_ne (Finset.ne_of_mem_erase hl)]; exact norm_fz C x l

/-- Links of colour B, and frozen links, do not enter. -/
theorem rr_blind {j : Link (RTorus T S)} (hj : C.Frozen j ∨ IsB C j) (x : Cfg) (t : S2)
    {p : Plaquette (RTorus T S)} (hp : p ∈ Pl i) : rr C β i (update x j t) p = rr C β i x p := by
  by_cases hF : C.Frozen j
  · unfold rr oth; rw [fz_update_frozen C hF]
  · have hB : IsB C j := hj.resolve_left hF
    have hb := bl_spec C (hi.nw p hp)
    have ho : oth C β p (bl C p) (update x j t) = oth C β p (bl C p) x := by
      unfold oth
      congr 1
      refine Finset.sum_congr rfl fun p' hp' => ?_
      have h2 := Finset.mem_of_mem_erase hp'
      rw [fz_update C hF]
      refine st_update_of_notMem (hi.nw2 p hp p' h2).nd (mem_Pl.1 h2) (fun h => ?_) _ _
      have h3 := bl_spec C (hi.nw2 p hp p' h2)
      have e1 := h3.2.2 j (Finset.mem_of_mem_erase h) hB
      have e2 := h3.2.2 _ (mem_Pl.1 h2) hb.2.1
      exact Finset.ne_of_mem_erase h (e1.trans e2.symm)
    unfold rr
    rw [ho, fz_update C hF]
    refine st_congr (hi.nw p hp).nd (mem_Pl.1 hp) fun l hl => ?_
    by_cases hlb : l = bl C p
    · subst hlb; rw [update_self, update_self]
    · rw [update_of_ne hlb, update_of_ne hlb, update_of_ne]
      rintro rfl
      exact hlb (hb.2.2 l (Finset.mem_of_mem_erase hl) hB)

/-- Number of times the link `j` enters `r_p`, with weights. -/
def nn (C : Coord (RTorus T S)) (p : Plaquette (RTorus T S)) (j : Link (RTorus T S)) : ℝ :=
  (if j ∈ plaqSupp p then 5 else 0)
    + ∑ p' ∈ (Pl (bl C p)).erase p, if j ∈ plaqSupp p' then 1 else 0

/-- **Change of the field `r_p`.** -/
theorem norm_rr_sub (hβ : 0 ≤ β) {j : Link (RTorus T S)} (hji : j ≠ i) (hF : ¬ C.Frozen j)
    (hB : ¬ IsB C j) (x : Cfg) (t : S2) {p : Plaquette (RTorus T S)} (hp : p ∈ Pl i) :
    ‖rr C β i (update x j t) p - rr C β i x p‖ ≤ β * nn C p j * dq t (x j) := by
  have hb := bl_spec C (hi.nw p hp)
  have hjb : j ≠ bl C p := fun e => hB (e ▸ hb.2.1)
  have hd := dq_nonneg t (x j)
  have hs0 : 0 ≤ ∑ p' ∈ (Pl (bl C p)).erase p, (if j ∈ plaqSupp p' then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hdq : ‖qt t - fz C x j‖ = dq t (x j) := by rw [fz_apply C hF]; rfl
  by_cases hjp : j ∈ plaqSupp p
  · have ho : oth C β p (bl C p) (update x j t) = oth C β p (bl C p) x := by
      unfold oth
      congr 1
      refine Finset.sum_congr rfl fun p' hp' => ?_
      have h2 := Finset.mem_of_mem_erase hp'
      rw [fz_update C hF]
      exact st_update_of_notMem (hi.nw2 p hp p' h2).nd (mem_Pl.1 h2)
        (fun h => hi.notMem hp hp' hjp hjb (Finset.mem_of_mem_erase h)) _ _
    unfold rr
    rw [ho, fz_update C hF, update_comm hjb,
      norm_st_update (hi.nw p hp).nd (mem_Pl.1 hp) (Finset.mem_erase.2 ⟨hji, hjp⟩),
      update_of_ne hjb, hdq,
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hjb.symm, Finset.mem_erase.2
        ⟨(hi.ne_bl hp).symm, hb.1⟩⟩), update_self, Finset.prod_eq_one, mul_one]
    · have h5 := norm_oth hβ (hi.mem_bl hp) (hi.nw2 p hp) x
      unfold nn
      rw [if_pos hjp]
      calc _ ≤ dq t (x j) * (5 * β) := mul_le_mul_of_nonneg_left h5 hd
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hβ hs0) hd]
    · intro l hl
      rw [update_of_ne (Finset.ne_of_mem_erase hl)]; exact norm_fz C x l
  · have hV : rr C β i (update x j t) p
        = st p i (update (update (fz C x) (bl C p) (oth C β p (bl C p) x)) (bl C p)
          (oth C β p (bl C p) (update x j t))) := by
      unfold rr
      rw [update_idem, fz_update C hF]
      refine st_congr (hi.nw p hp).nd (mem_Pl.1 hp) fun l hl => ?_
      by_cases hlb : l = bl C p
      · subst hlb; rw [update_self, update_self]
      · rw [update_of_ne hlb, update_of_ne hlb, update_of_ne]
        rintro rfl; exact hjp (Finset.mem_of_mem_erase hl)
    rw [hV]
    unfold rr
    rw [norm_st_update (hi.nw p hp).nd (mem_Pl.1 hp)
      (Finset.mem_erase.2 ⟨(hi.ne_bl hp).symm, hb.1⟩), update_self, Finset.prod_eq_one, mul_one]
    · unfold oth nn
      rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg hβ, if_neg hjp,
        zero_add, mul_assoc, Finset.sum_mul]
      apply mul_le_mul_of_nonneg_left _ hβ
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p' hp' => ?_)
      have h2 := Finset.mem_of_mem_erase hp'
      rw [fz_update C hF]
      by_cases hjp' : j ∈ plaqSupp p'
      · rw [if_pos hjp', one_mul, norm_st_update (hi.nw2 p hp p' h2).nd (mem_Pl.1 h2)
          (Finset.mem_erase.2 ⟨hjb, hjp'⟩), hdq, Finset.prod_eq_one, mul_one]
        exact fun l _ => norm_fz C x l
      · rw [if_neg hjp', zero_mul, st_update_of_notMem (hi.nw2 p hp p' h2).nd (mem_Pl.1 h2)
          (fun h => hjp' (Finset.mem_of_mem_erase h)), sub_self, norm_zero]
    · intro l hl
      rw [update_of_ne (Finset.ne_of_mem_erase hl)]; exact norm_fz C x l

open Classical in
/-- A plaquette through the seamless region has at most two links that move, besides the B-link. -/
theorem sum_nn_le {p : Plaquette (RTorus T S)} (hp : p ∈ Pl i) :
    ∑ j ∈ Finset.univ.filter (fun j => ¬ (j = i ∨ C.Frozen j ∨ IsB C j)), nn C p j ≤ 15 := by
  set D := Finset.univ.filter (fun j => ¬ (j = i ∨ C.Frozen j ∨ IsB C j)) with hD
  have hmem : ∀ j ∈ D, j ≠ i ∧ ¬ C.Frozen j ∧ ¬ IsB C j := fun j hj => by
    have := (Finset.mem_filter.1 hj).2; tauto
  -- count in one plaquette
  have cnt : ∀ (p' : Plaquette (RTorus T S)), NW C p' → (D.filter fun j => j ∈ plaqSupp p').card ≤ 2 := by
    intro p' h'
    obtain ⟨f, hf, hfF⟩ := C.exists_frozen p' h'
    have hb := bl_spec C h'
    have hfb : bl C p' ≠ f := fun e => not_isB_of_frozen C hfF (e ▸ hb.2.1)
    calc _ ≤ (((plaqSupp p').erase f).erase (bl C p')).card := by
          apply Finset.card_le_card
          intro j hj
          obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
          have := hmem j hj1
          refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hj2⟩⟩
          · rintro rfl; exact this.2.2 hb.2.1
          · rintro rfl; exact this.2.1 hfF
      _ ≤ 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hfb, hb.1⟩), Finset.card_erase_of_mem hf]
          have := card_plaqSupp_le p'; omega
  have cnt1 : (D.filter fun j => j ∈ plaqSupp p).card ≤ 1 := by
    have h' := hi.nw p hp
    obtain ⟨f, hf, hfF⟩ := C.exists_frozen p h'
    have hb := bl_spec C h'
    have hfb : bl C p ≠ f := fun e => not_isB_of_frozen C hfF (e ▸ hb.2.1)
    have hif : i ≠ f := fun e => hi.nf (e ▸ hfF)
    calc _ ≤ ((((plaqSupp p).erase f).erase (bl C p)).erase i).card := by
          apply Finset.card_le_card
          intro j hj
          obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
          have := hmem j hj1
          refine Finset.mem_erase.2 ⟨this.1, Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hj2⟩⟩⟩
          · rintro rfl; exact this.2.2 hb.2.1
          · rintro rfl; exact this.2.1 hfF
      _ ≤ 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hi.ne_bl hp, Finset.mem_erase.2
              ⟨hif, mem_Pl.1 hp⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hfb, hb.1⟩), Finset.card_erase_of_mem hf]
          have := card_plaqSupp_le p; omega
  unfold nn
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have e1 : ∑ j ∈ D, (if j ∈ plaqSupp p then (5 : ℝ) else 0) ≤ 5 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : ((D.filter fun j => j ∈ plaqSupp p).card : ℝ) ≤ 1 := by exact_mod_cast cnt1
    linarith
  have e2 : ∑ p' ∈ (Pl (bl C p)).erase p, ∑ j ∈ D, (if j ∈ plaqSupp p' then (1 : ℝ) else 0) ≤ 10 := by
    calc _ ≤ ∑ p' ∈ (Pl (bl C p)).erase p, (2 : ℝ) := by
          refine Finset.sum_le_sum fun p' hp' => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast cnt p' (hi.nw2 p hp p' (Finset.mem_of_mem_erase hp'))
      _ ≤ 10 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (hi.mem_bl hp)]
          have : (Pl (bl C p)).card - 1 ≤ 5 := by have := card_Pl (bl C p); omega
          have : (((Pl (bl C p)).card - 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast this
          linarith
  linarith

end

end YangMills.TrackSC
