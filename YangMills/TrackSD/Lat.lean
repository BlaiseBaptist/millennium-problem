import YangMills.TrackSD.Cond
import YangMills.TrackSD.Colours
import YangMills.TrackSC.Obs

/-!
# Track SD (11): the lattice as a `Tri`

`f` is the colour that is updated together with the B-links, `h` the colour that is held fixed. `J` is
the finite set of links of colour `f` that are updated. `LT C f h J` is the coupling, `lt_ok` checks
`Tri.Ok`, and `block_step` is `Tri.Ok.one_step` for the gauge-fixed Wilson theory.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackSD

open TrackD TrackSC Dob Dob.Wilson Dob.Geom YangMills.TrackC

section staple

variable {X : Type*} [Lattice4D X] [DecidableEq X]

/-- The field that is `x` at `l`, `q` at `l'`, and `1` elsewhere. -/
def upd2 (l : Link X) (x : ℍ[ℝ]) (l' : Link X) (q : ℍ[ℝ]) : Link X → ℍ[ℝ] :=
  update (update (fun _ => 1) l x) l' q

theorem st_sub {p : Plaquette X} (hp : ND p) {i j : Link X} (hi : i ∈ plaqSupp p)
    (hj : j ∈ (plaqSupp p).erase i) (V : Link X → ℍ[ℝ]) (x y : ℍ[ℝ]) :
    st p i (update V j x) - st p i (update V j y) = st p i (update V j (x - y)) := by
  obtain ⟨a, b, c, f, g, k, hf, hg, hk, hab, hac, hbc, he, hst⟩ := st_form hp hi
  rw [he] at hj
  rw [hst, hst, hst]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · simp only [update_self, update_of_ne hab.symm, update_of_ne hac.symm]
    rw [← hf.sub, sub_mul, sub_mul]
  · simp only [update_self, update_of_ne hab, update_of_ne hbc.symm]
    rw [← hg.sub, mul_sub, sub_mul]
  · simp only [update_self, update_of_ne hac, update_of_ne hbc]
    rw [← hk.sub, mul_sub]

theorem biN_st {p : Plaquette X} (hp : ND p) {i j k : Link X} (hi : i ∈ plaqSupp p)
    (hj : j ∈ plaqSupp p) (hk : k ∈ plaqSupp p) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    BiN fun x q => st p i (upd2 j x k q) where
  sub_l x y q := by
    unfold upd2
    rw [update_comm hjk, update_comm hjk, update_comm hjk]
    exact st_sub hp hi (Finset.mem_erase.2 ⟨hij.symm, hj⟩) _ _ _
  sub_r x q r := st_sub hp hi (Finset.mem_erase.2 ⟨hik.symm, hk⟩) _ _ _
  norm x q := by
    rw [norm_st hp hi, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, hj⟩),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_erase.2 ⟨hik.symm, hk⟩⟩)]
    unfold upd2
    rw [update_self, update_of_ne hjk, update_self, Finset.prod_eq_one, mul_one]
    intro l hl
    have h1 := Finset.ne_of_mem_erase hl
    have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
    rw [update_of_ne h1, update_of_ne h2, norm_one]
  cont := by
    have cV : ∀ l, Continuous fun a : ℍ[ℝ] × ℍ[ℝ] => upd2 j a.1 k a.2 l := by
      intro l
      unfold upd2
      by_cases h1 : l = k
      · subst h1; simp only [update_self]; fun_prop
      · simp only [update_of_ne h1]
        by_cases h2 : l = j
        · subst h2; simp only [update_self]; fun_prop
        · simp only [update_of_ne h2]; fun_prop
    unfold st; split_ifs <;> fun_prop

theorem st_adj {p : Plaquette X} (hp : ND p) {i j k : Link X} (hi : i ∈ plaqSupp p)
    (hj : j ∈ plaqSupp p) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (y x q : ℍ[ℝ]) :
    ⟪y, st p i (upd2 j x k q)⟫_ℝ = ⟪st p j (upd2 i y k q), x⟫_ℝ := by
  have h1 := inner_st hp hi (update (upd2 j x k q) i y)
  have h2 := inner_st hp hj (update (upd2 j x k q) i y)
  rw [update_self, st_update_of_notMem hp hi (by simp)] at h1
  have e1 : update (upd2 j x k q) i y j = x := by
    unfold upd2; rw [update_of_ne hij.symm, update_of_ne hjk, update_self]
  have e2 : st p j (update (upd2 j x k q) i y) = st p j (upd2 i y k q) := by
    refine st_congr hp hj fun l hl => ?_
    have hlj := Finset.ne_of_mem_erase hl
    unfold upd2
    by_cases h1 : l = i
    · subst h1; rw [update_self, update_of_ne hik, update_self]
    · rw [update_of_ne h1]
      by_cases h2 : l = k
      · subst h2; rw [update_self, update_self]
      · rw [update_of_ne h2, update_of_ne h2, update_of_ne hlj, update_of_ne h1]
  rw [e1, e2] at h2
  rw [real_inner_comm, h1, h2]

end staple

/-- Facts on the colours `f` (updated) and `h` (fixed). -/
structure Pal (f h : (Fin 4 → Bool) → Fin 4) : Prop where
  gf : Good4 f
  gh : Good4 h
  Af : ∀ q, pat q ≠ f q
  Ah : ∀ q, pat q ≠ h q
  Bf : ∀ q, patB q ≠ f q
  Bh : ∀ q, patB q ≠ h q
  fh : ∀ q, f q ≠ h q
  ex : ∀ q μ, pat q = μ ∨ patB q = μ ∨ f q = μ ∨ h q = μ
  two : TwoCommon f patB

theorem pal_CD : Pal patC patD :=
  ⟨good_C, good_D, ne_AC, ne_AD, ne_BC, ne_BD, ne_CD, by decide, two_CB⟩
theorem pal_DC : Pal patD patC :=
  ⟨good_D, good_C, ne_AD, ne_AC, ne_BD, ne_BC, fun q => (ne_CD q).symm, by decide, two_DB⟩

variable {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] (C : Coord (RTorus T S))

local notation "Cfg" => GaugeConfig UGroup.su2 (RTorus T S)

/-- Plaquettes away from the seam whose `f`-link is updated. -/
abbrev PT (f : (Fin 4 → Bool) → Fin 4) (J : Finset (Link (RTorus T S))) :=
  {p : Plaquette (RTorus T S) // NW C p ∧ lk C f p ∈ J}

noncomputable instance (f : (Fin 4 → Bool) → Fin 4) (J : Finset (Link (RTorus T S))) :
    Fintype (PT C f J) := by classical infer_instance

/-- The coupling. -/
def LT (f h : (Fin 4 → Bool) → Fin 4) (J : Finset (Link (RTorus T S))) :
    Tri (Link (RTorus T S)) (PT C f J) where
  b p := lk C patB p.1
  c p := lk C f p.1
  N p x q := st p.1 (lk C patB p.1) (upd2 (lk C f p.1) x (lk C h p.1) q)
  N' p y q := st p.1 (lk C f p.1) (upd2 (lk C patB p.1) y (lk C h p.1) q)

/-- The third link. -/
def ld (f h : (Fin 4 → Bool) → Fin 4) (J : Finset (Link (RTorus T S))) (p : PT C f J) :
    Link (RTorus T S) := lk C h p.1

variable {C} {f h : (Fin 4 → Bool) → Fin 4} (hp : Pal f h) {J : Finset (Link (RTorus T S))}
include hp

theorem card_sub (Q : Plaquette (RTorus T S) → Prop) [DecidablePred Q] (i : Link (RTorus T S))
    (hQ : ∀ p, NW C p → Q p → i ∈ plaqSupp p) :
    (Finset.univ.filter fun p : PT C f J => Q p.1).card ≤ 6 := by
  classical
  refine le_trans ?_ (card_Pl i)
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro p hp'
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp'
    exact mem_Pl.2 (hQ p.1 p.2.1 hp')
  · exact fun _ _ _ _ e => Subtype.ext e

theorem lt_ok (hC : Sep C) : (LT C f h J).Ok where
  bc p p' := (lk_spec C good_B p.2.1).2.1.ne C hp.Bf (lk_spec C hp.gf p'.2.1).2.1
  bil p := by
    have b := lk_spec C good_B p.2.1
    have c := lk_spec C hp.gf p.2.1
    have d := lk_spec C hp.gh p.2.1
    exact biN_st p.2.1.nd b.1 c.1 d.1 (b.2.1.ne C hp.Bf c.2.1) (b.2.1.ne C hp.Bh d.2.1)
      (c.2.1.ne C hp.fh d.2.1)
  bil' p := by
    have b := lk_spec C good_B p.2.1
    have c := lk_spec C hp.gf p.2.1
    have d := lk_spec C hp.gh p.2.1
    exact biN_st p.2.1.nd c.1 b.1 d.1 (b.2.1.ne C hp.Bf c.2.1).symm (c.2.1.ne C hp.fh d.2.1)
      (b.2.1.ne C hp.Bh d.2.1)
  adj p y x q := by
    have b := lk_spec C good_B p.2.1
    have c := lk_spec C hp.gf p.2.1
    have d := lk_spec C hp.gh p.2.1
    exact st_adj p.2.1.nd b.1 c.1 (b.2.1.ne C hp.Bf c.2.1) (b.2.1.ne C hp.Bh d.2.1)
      (c.2.1.ne C hp.fh d.2.1) y x q
  degb i := card_sub hp (fun p => lk C patB p = i) i fun p h1 h2 => h2 ▸ (lk_spec C good_B h1).1
  degc i := card_sub hp (fun p => lk C f p = i) i fun p h1 h2 => h2 ▸ (lk_spec C hp.gf h1).1
  uniq p p' h1 h2 := by
    have b := lk_spec C good_B p.2.1
    have c := lk_spec C hp.gf p.2.1
    have b' := lk_spec C good_B p'.2.1
    have c' := lk_spec C hp.gf p'.2.1
    change lk C patB p.1 = lk C patB p'.1 at h1
    change lk C f p.1 = lk C f p'.1 at h2
    exact Subtype.ext (plaq_unique C p.2.1 p'.2.1 (b.2.1.ne C hp.Bf c.2.1) b.1 c.1
      (h1 ▸ b'.1) (h2 ▸ c'.1))
  mult i o hio := by
    classical
    set A := Finset.univ.filter fun p : PT C f J => (LT C f h J).c p = i with hA
    let R : PT C f J → Finset (PT C f J) := fun p => Finset.univ.filter fun p' =>
      (LT C f h J).b p' = (LT C f h J).b p ∧ (LT C f h J).c p' = o
    have h1 : ∀ p, (R p).card ≤ if (R p).Nonempty then 1 else 0 := by
      intro p
      split_ifs with hn
      · rw [Finset.card_le_one]
        intro x hx y hy
        have hx' := (Finset.mem_filter.1 hx).2
        have hy' := (Finset.mem_filter.1 hy).2
        have b := lk_spec C good_B x.2.1
        have c := lk_spec C hp.gf x.2.1
        have b' := lk_spec C good_B y.2.1
        have c' := lk_spec C hp.gf y.2.1
        have e1 : lk C patB x.1 = lk C patB y.1 := hx'.1.trans hy'.1.symm
        have e2 : lk C f x.1 = lk C f y.1 := hx'.2.trans hy'.2.symm
        exact Subtype.ext (plaq_unique C x.2.1 y.2.1 (b.2.1.ne C hp.Bf c.2.1) b.1 c.1
          (e1 ▸ b'.1) (e2 ▸ c'.1))
      · rw [Finset.not_nonempty_iff_eq_empty.1 hn]; simp
    refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
    rw [← Finset.card_filter]
    set X := (A.filter fun p => (R p).Nonempty).image Subtype.val with hX
    have e : (A.filter fun p => (R p).Nonempty).card = X.card :=
      (Finset.card_image_of_injective _ Subtype.val_injective).symm
    rw [e]
    rcases X.eq_empty_or_nonempty with h0 | ⟨p0, h0⟩
    · rw [h0]; simp
    have mem : ∀ p ∈ X, NW C p ∧ lk C f p = i ∧
        ∃ p', NW C p' ∧ lk C patB p' = lk C patB p ∧ lk C f p' = o := by
      intro p hp'
      obtain ⟨p1, h1, rfl⟩ := Finset.mem_image.1 hp'
      obtain ⟨h2, p2, h3⟩ := Finset.mem_filter.1 h1
      have h4 := (Finset.mem_filter.1 h3).2
      exact ⟨p1.2.1, (Finset.mem_filter.1 h2).2, p2.1, p2.2.1, h4.1, h4.2⟩
    obtain ⟨n0, i0, -⟩ := mem p0 h0
    refine common_le_two hp.gf good_B hp.two hC (i := i) (o := o)
      (i0 ▸ (lk_spec C hp.gf n0).2.1) hio X fun p hp' => ?_
    obtain ⟨n, e1, e2⟩ := mem p hp'
    exact ⟨n, e1 ▸ (lk_spec C hp.gf n).1, e2⟩

theorem ld_act (p : PT C f J) : ld C f h J p ∉ (LT C f h J).act := by
  have d := (lk_spec C hp.gh p.2.1).2.1
  intro hm
  rcases Finset.mem_union.1 hm with hm | hm
  · obtain ⟨p', -, e⟩ := Finset.mem_image.1 hm
    exact (lk_spec C good_B p'.2.1).2.1.ne C hp.Bh d e
  · obtain ⟨p', -, e⟩ := Finset.mem_image.1 hm
    exact (lk_spec C hp.gf p'.2.1).2.1.ne C hp.fh d e

omit hp in
theorem nf_of_K {g : (Fin 4 → Bool) → Fin 4} (hg : ∀ q, pat q ≠ g q) {ℓ : Link (RTorus T S)}
    (h1 : IsK C g ℓ) : ¬ C.Frozen ℓ := fun hF => hg _ (Eq.trans hF.1 (Eq.symm h1))

/-- The gauge-fixed configuration on a plaquette away from the seam. -/
theorem fz_eq {p : Plaquette (RTorus T S)} (hn : NW C p) {l l' : Link (RTorus T S)} (hll : l ≠ l')
    (x : Cfg) {i : Link (RTorus T S)} (hi : i ∈ plaqSupp p) (hl : ¬ C.Frozen l) (hl' : ¬ C.Frozen l')
    (H : ∀ k ∈ plaqSupp p, k ≠ i → k = lk C pat p ∨ k = l ∨ k = l') :
    st p i (fz C x) = st p i (upd2 l (qt (x l)) l' (qt (x l'))) := by
  refine st_congr hn.nd hi fun k hk => ?_
  unfold upd2
  by_cases h2 : k = l'
  · subst h2; rw [update_self, fz_apply C hl']
  rw [update_of_ne h2]
  by_cases h1 : k = l
  · subst h1; rw [update_self, fz_apply C hl]
  rw [update_of_ne h1]
  have h3 := (H k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)).resolve_right
    (by tauto)
  obtain ⟨a, ha, haF⟩ := C.exists_frozen p hn
  have : k = a := h3.trans ((lk_spec C good_A hn).2.2 a ha haF.1).symm
  subst this
  simp [fz, Coord.freeze, haF, qt_one]

theorem mem_four {p : Plaquette (RTorus T S)} (hn : NW C p) {k : Link (RTorus T S)}
    (hk : k ∈ plaqSupp p) : k = lk C pat p ∨ k = lk C patB p ∨ k = lk C f p ∨ k = lk C h p := by
  rcases hp.ex (C.par k.site) k.dir with e | e | e | e
  · exact Or.inl ((lk_spec C good_A hn).2.2 k hk e)
  · exact Or.inr (Or.inl ((lk_spec C good_B hn).2.2 k hk e))
  · exact Or.inr (Or.inr (Or.inl ((lk_spec C hp.gf hn).2.2 k hk e)))
  · exact Or.inr (Or.inr (Or.inr ((lk_spec C hp.gh hn).2.2 k hk e)))

theorem st_N (p : PT C f J) (x : Cfg) : st p.1 (lk C patB p.1) (fz C x)
    = (LT C f h J).N p (qt (x ((LT C f h J).c p))) (qf (ld C f h J) x p) := by
  have c := lk_spec C hp.gf p.2.1
  have d := lk_spec C hp.gh p.2.1
  refine fz_eq hp p.2.1 (c.2.1.ne C hp.fh d.2.1) x (lk_spec C good_B p.2.1).1
    (nf_of_K hp.Af c.2.1) (nf_of_K hp.Ah d.2.1) fun k hk hne => ?_
  rcases mem_four hp p.2.1 hk with e | e | e | e <;> tauto

theorem st_N' (p : PT C f J) (x : Cfg) : st p.1 (lk C f p.1) (fz C x)
    = (LT C f h J).N' p (qt (x ((LT C f h J).b p))) (qf (ld C f h J) x p) := by
  have b := lk_spec C good_B p.2.1
  have d := lk_spec C hp.gh p.2.1
  refine fz_eq hp p.2.1 (b.2.1.ne C hp.Bh d.2.1) x (lk_spec C hp.gf p.2.1).1
    (nf_of_K ne_AB b.2.1) (nf_of_K hp.Ah d.2.1) fun k hk hne => ?_
  rcases mem_four hp p.2.1 hk with e | e | e | e <;> tauto

omit hp in
open Classical in
theorem sum_PT {M : Type*} [AddCommMonoid M] (H : Plaquette (RTorus T S) → M) :
    ∑ p : PT C f J, H p.1 = ∑ p, if NW C p ∧ lk C f p ∈ J then H p else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) H).symm

/-- At an updated `f`-link the field is the full field. -/
theorem fi_c {β : ℝ} (hJN : ∀ i ∈ J, ∀ p ∈ Pl i, NW C p) (p0 : PT C f J) (x : Cfg) :
    (LT C f h J).fi (ld C f h J) β ((LT C f h J).c p0) x = TrackSC.fld C β ((LT C f h J).c p0) x := by
  classical
  have ok : ∀ p p' : PT C f J, (LT C f h J).b p ≠ (LT C f h J).c p' := fun p p' =>
    (lk_spec C good_B p.2.1).2.1.ne C hp.Bf (lk_spec C hp.gf p'.2.1).2.1
  unfold Tri.fi Tri.fld TrackSC.fld
  rw [if_neg (by simp)]
  congr 1
  rw [Finset.sum_eq_zero (fun p _ => if_neg (ok p p0)), zero_add]
  simp only [pw_empty, ← st_N' hp]
  refine (congrArg (· = _) (sum_PT (C := C) (f := f) (J := J) fun p : Plaquette (RTorus T S) =>
    if lk C f p = lk C f p0.1 then st p (lk C f p) (fz C x) else 0)).mpr ?_
  unfold Pl
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hc := (lk_spec C hp.gf p0.2.1).2.1
  by_cases hm : lk C f p0.1 ∈ plaqSupp p
  · have hn := hJN _ p0.2.2 p (mem_Pl.2 hm)
    have e2 := (lk_spec C hp.gf hn).2.2 _ hm hc
    have hm' : (LT C f h J).c p0 ∈ plaqSupp p := hm
    rw [if_pos ⟨hn, e2 ▸ p0.2.2⟩, if_pos e2.symm, if_pos hm', ← e2]; rfl
  · have hm' : (LT C f h J).c p0 ∉ plaqSupp p := hm
    rw [if_neg hm']
    split_ifs with h1 h2
    · exact absurd (h2 ▸ (lk_spec C hp.gf h1.1).1) hm
    · rfl
    · rfl

open Classical in
/-- Size of the boundary term. -/
def bdr (C : Coord (RTorus T S)) (f : (Fin 4 → Bool) → Fin 4) (J : Finset (Link (RTorus T S)))
    (i : Link (RTorus T S)) : ℝ :=
  if IsK C patB i ∧ ∃ p ∈ Pl i, lk C f p ∉ J then 0.675 else 0

/-- At an updated B-link the field is the full field, except near the boundary. -/
theorem fi_b {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 9 / 20) (p0 : PT C f J)
    (hN : ∀ p ∈ Pl ((LT C f h J).b p0), NW C p) (x : Cfg) :
    1 / 4 * ‖TrackSC.fld C β ((LT C f h J).b p0) x - (LT C f h J).fi (ld C f h J) β ((LT C f h J).b p0) x‖
      ≤ bdr C f J ((LT C f h J).b p0) := by
  classical
  have ok : ∀ p p' : PT C f J, (LT C f h J).b p ≠ (LT C f h J).c p' := fun p p' =>
    (lk_spec C good_B p.2.1).2.1.ne C hp.Bf (lk_spec C hp.gf p'.2.1).2.1
  have hb := (lk_spec C good_B p0.2.1).2.1
  set i := (LT C f h J).b p0 with hi
  have hib : IsK C patB i := hb
  have e0 : TrackSC.fld C β i x - (LT C f h J).fi (ld C f h J) β i x
      = β • ∑ p ∈ Pl i, if lk C f p ∈ J then 0 else st p i (fz C x) := by
    unfold Tri.fi Tri.fld TrackSC.fld
    rw [if_neg (by simp), ← smul_sub]
    congr 1
    rw [add_comm, Finset.sum_eq_zero (fun p _ => if_neg (ok p0 p).symm), zero_add]
    simp only [pw_empty, ← st_N hp]
    refine (congrArg (fun z => _ - z = _) (sum_PT (C := C) (f := f) (J := J)
      fun p : Plaquette (RTorus T S) =>
        if lk C patB p = i then st p (lk C patB p) (fz C x) else 0)).mpr ?_
    unfold Pl at hN ⊢
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hm : i ∈ plaqSupp p
    · have hn := hN p (by simpa using hm)
      have e2 := (lk_spec C good_B hn).2.2 _ hm hib
      rw [if_pos hm, if_pos hm, ← e2]
      by_cases h3 : lk C f p ∈ J
      · rw [if_pos ⟨hn, h3⟩, if_pos rfl, if_pos h3, sub_self]
      · rw [if_neg fun h => h3 h.2, if_neg h3, sub_zero]
    · rw [if_neg hm, if_neg hm]
      split_ifs with h1 h2
      · exact absurd (h2 ▸ (lk_spec C good_B h1.1).1) hm
      · simp
      · simp
  rw [e0]
  unfold bdr
  split_ifs with h1
  · rw [norm_smul, Real.norm_of_nonneg hβ]
    have : ‖∑ p ∈ Pl i, if lk C f p ∈ J then 0 else st p i (fz C x)‖ ≤ 6 := by
      refine (norm_sum_le_of_le _ (n := fun _ => 1) fun p hp' => ?_).trans ?_
      · split_ifs
        · simp
        · exact (norm_st_fz (hN p hp') (mem_Pl.1 hp') x).le
      · simpa using card_Pl i
    nlinarith
  · rw [Finset.sum_eq_zero fun p hp' => if_pos (by_contra fun h3 => h1 ⟨hib, p, hp', h3⟩)]
    simp

omit hp in
/-- Resampling with the gauge-fixed Wilson kernel. -/
theorem Kop_eq_Rs {β : ℝ} {i : Link (RTorus T S)} (hN : ∀ p ∈ Pl i, NW C p) (hF : ¬ C.Frozen i)
    (F : Cfg → ℝ) (x : Cfg) : Kop sig (C.fixK β i) i F x = Rs (TrackSC.fld C β i) i F x := by
  obtain ⟨c, hc, e2⟩ := exp_fA_update (β := β) hN hF x
  rw [← condK_fA C β hF]
  unfold Kop condK condZ Rs sm vN
  simp only [e2, ← mul_div_assoc]
  rw [integral_div, integral_const_mul]
  have e3 : ∀ s, F (update x i s) * (c * Real.exp ⟪TrackSC.fld C β i x, qt s⟫_ℝ)
      = c * (F (update x i s) * Real.exp ⟪TrackSC.fld C β i x, qt s⟫_ℝ) := fun s => by ring
  simp only [e3]
  rw [integral_const_mul, mul_div_mul_left _ _ hc.ne']
  simp only [one_mul]

/-- **One block step for the gauge-fixed Wilson theory.** -/
theorem block_step (hC : Sep C) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 9 / 20)
    (hJf : ∀ i ∈ J, IsK C f i) (hJN : ∀ i ∈ J, ∀ p ∈ Pl i, NW C p)
    (hJN2 : ∀ i ∈ J, ∀ p ∈ Pl i, ∀ p' ∈ Pl (lk C patB p), NW C p')
    {w : Link (RTorus T S) → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∀ p p', NW C p → NW C p' → lk C f p' ∈ J → lk C patB p = lk C patB p' →
      w (lk C f p) ≤ 1.001 * w (lk C f p') ∧ w (lk C h p) ≤ 1.001 * w (lk C f p'))
    (hw2 : ∀ i, IsK C f i → i ∉ J → 1 ≤ w i)
    {F : Cfg → ℝ} (cF : Continuous F) {δ : Link (RTorus T S) → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (hF : LipBound dq F δ) (hδb : ∀ i, IsK C patB i → δ i = 0) :
    ∃ (F' : Cfg → ℝ) (δ' : Link (RTorus T S) → ℝ), Continuous F' ∧ LipBound dq F' δ' ∧
      (∀ i, 0 ≤ δ' i) ∧ (∀ i, IsK C patB i → δ' i = 0) ∧ (∀ i ∈ J, δ' i = 0) ∧
      (∀ i ∉ J, δ i ≤ δ' i) ∧
      ∑ i ∈ Finset.univ \ J, w i * δ' i ≤ ∑ i ∈ Finset.univ \ J, w i * δ i + 0.975 * ∑ i ∈ J, w i * δ i ∧
      ∀ (μ : Measure Cfg) [IsProbabilityMeasure μ],
        (∀ i, (i ∈ J ∨ ∃ i' ∈ J, ∃ p ∈ Pl i', i = lk C patB p) → ∀ F : Cfg → ℝ, Continuous F →
          ∫ x, Kop sig (C.fixK β i) i F x ∂μ = ∫ x, F x ∂μ) →
        |∫ x, F x ∂μ - ∫ x, F' x ∂μ| ≤ ∑ i ∈ J, w i * δ i := by
  classical
  have ok := lt_ok (J := J) hp hC
  have hcJ : Finset.univ.image (LT C f h J).c = J := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, rfl⟩; exact p.2.2
    · intro hi
      obtain ⟨p, hpi⟩ : ∃ p : Plaquette (RTorus T S), i ∈ plaqSupp p := by
        obtain ⟨y, μ⟩ := i
        obtain ⟨ν, hν⟩ : ∃ ν : Fin 4, μ ≠ ν :=
          (by decide : ∀ μ : Fin 4, ∃ ν : Fin 4, μ ≠ ν) μ
        rcases lt_or_gt_of_ne hν with h1 | h1
        · exact ⟨⟨y, μ, ν, h1⟩, by simp [plaqSupp]⟩
        · exact ⟨⟨y, ν, μ, h1⟩, by simp [plaqSupp]⟩
      have hn := hJN i hi p (mem_Pl.2 hpi)
      have e := (lk_spec C hp.gf hn).2.2 i hpi (hJf i hi)
      exact ⟨⟨p, hn, e ▸ hi⟩, e.symm⟩
  have hbN : ∀ p0 : PT C f J, ∀ p ∈ Pl ((LT C f h J).b p0), NW C p := fun p0 p hp' =>
    hJN2 _ p0.2.2 p0.1 (mem_Pl.2 (lk_spec C hp.gf p0.2.1).1) p hp'
  have hbK : ∀ p : PT C f J, IsK C patB ((LT C f h J).b p) := fun p => (lk_spec C good_B p.2.1).2.1
  have hcK : ∀ p : PT C f J, IsK C f ((LT C f h J).c p) := fun p => (lk_spec C hp.gf p.2.1).2.1
  have hbc : ∀ p : PT C f J, bdr C f J ((LT C f h J).c p) = 0 := fun p =>
    if_neg fun h1 => h1.1.ne C hp.Bf (hcK p) rfl
  obtain ⟨F', κ, cF', hκ, hF', hs, hμ⟩ := ok.one_step (ld_act hp) hβ hβ1 hw
    (fun p p' e => (hw1 p.1 p'.1 p.2.1 p'.2.1 p'.2.2 e).1)
    (fun p p' e => (hw1 p.1 p'.1 p.2.1 p'.2.1 p'.2.2 e).2)
    (φ' := TrackSC.fld C β) (fun i => TrackSC.continuous_fld C β i) (ε := bdr C f J)
    (fun i => by unfold bdr; split_ifs <;> norm_num)
    (fun i hi x => by
      rcases Finset.mem_union.1 hi with hi | hi
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hi
        exact fi_b hp hβ hβ1 p (hbN p) x
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hi
        rw [fi_c hp hJN p x, sub_self, norm_zero, mul_zero, hbc])
    hbc
    (fun p => by
      have hw0 := hw ((LT C f h J).c p)
      unfold bdr
      split_ifs with h1
      · obtain ⟨-, p', hp', hJ'⟩ := h1
        have hn := hbN p p' hp'
        have e : lk C patB p' = lk C patB p.1 :=
          ((lk_spec C good_B hn).2.2 _ (mem_Pl.1 hp') (hbK p)).symm
        have h2 := (hw1 p' p.1 hn p.2.1 p.2.2 e).1
        have h3 := hw2 _ (lk_spec C hp.gf hn).2.1 hJ'
        have h4 : 1 ≤ 1.001 * w ((LT C f h J).c p) := h3.trans h2
        linarith
      · positivity)
    cF hδ hF (fun p => hδb _ (hbK p))
  rw [hcJ] at hs hμ
  have hactJ : J ⊆ (LT C f h J).act := fun i hi => Finset.mem_union_right _ (hcJ.symm ▸ hi)
  have hactB : ∀ i ∈ (LT C f h J).act, i ∉ J → IsK C patB i := by
    intro i hi hiJ
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hi; exact hbK p
    · rw [hcJ] at hi; exact absurd hi hiJ
  have hs0 : ∀ j, 0 ≤ ∑ p, if ld C f h J p = j then κ p else 0 := fun j =>
    Finset.sum_nonneg fun p _ => by split_ifs; exacts [hκ p, le_rfl]
  refine ⟨F', _, cF', hF', fun i => ?_, fun i hi => ?_, fun i hi => if_pos (hactJ hi), fun i hi => ?_,
    ?_, fun μ _ h1 => hμ μ fun i hi F cF => ?_⟩
  · beta_reduce; split_ifs
    · exact le_rfl
    · exact add_nonneg (hδ i) (hs0 i)
  · beta_reduce; split_ifs
    · rfl
    · rw [hδb i hi, zero_add]
      refine Finset.sum_eq_zero fun p _ => if_neg fun e => ?_
      exact hi.ne C hp.Bh (lk_spec C hp.gh p.2.1).2.1 e.symm
  · beta_reduce; split_ifs with h1
    · exact (hδb i (hactB i h1 hi)).le
    · exact le_add_of_nonneg_right (hs0 i)
  · have a1 : ∑ i ∈ Finset.univ \ J, w i * (if i ∈ (LT C f h J).act then 0 else
        δ i + ∑ p, if ld C f h J p = i then κ p else 0)
        ≤ ∑ i ∈ Finset.univ \ J, (w i * δ i + w i * ∑ p, if ld C f h J p = i then κ p else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_nonneg (hw i) (hδ i)
      have := mul_nonneg (hw i) (hs0 i)
      split_ifs
      · rw [mul_zero]; linarith
      · rw [mul_add]
    refine a1.trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add le_rfl (le_trans ?_ hs)
    calc _ ≤ ∑ i, w i * ∑ p, (if ld C f h J p = i then κ p else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
            mul_nonneg (hw i) (hs0 i)
      _ = ∑ p, κ p * w (ld C f h J p) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring
  · have key : ∀ i, (i ∈ J ∨ ∃ i' ∈ J, ∃ p ∈ Pl i', i = lk C patB p) → (∀ p ∈ Pl i, NW C p) →
        ¬ C.Frozen i → ∫ x, F x ∂μ = ∫ x, Rs (TrackSC.fld C β i) i F x ∂μ := by
      intro i h2 h3 h4
      rw [← h1 i h2 F cF]
      congr 1; funext x; exact Kop_eq_Rs h3 h4 F x
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hi
      exact key _ (Or.inr ⟨_, p.2.2, p.1, mem_Pl.2 (lk_spec C hp.gf p.2.1).1, rfl⟩) (hbN p)
        (nf_of_K ne_AB (hbK p))
    · rw [hcJ] at hi
      exact key i (Or.inl hi) (hJN i hi) (nf_of_K hp.Af (hJf i hi))

end YangMills.TrackSD
