import YangMills.TrackSC.TwoStep
import YangMills.TrackD.Staple

/-!
# Track SC (6): staples as products of quaternions

`st p i V` is the staple of the link `i` in the plaquette `p`, for a field `V` of arbitrary
quaternions. It is a product of the three other links (or their conjugates), so it is linear in each
of them. `ze_star` rewrites the integrated factor of a neighbour `b` of `i` as `Z(r + β s)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackSC

open TrackD Dob Dob.Wilson Dob.Geom

variable {X : Type*} [Lattice4D X] [DecidableEq X]

/-- The staple of `i` in `p`. -/
def st (p : Plaquette X) (i : Link X) (V : Link X → ℍ[ℝ]) : ℍ[ℝ] :=
  if i = ⟨p.site, p.dir1⟩ then V ⟨p.site, p.dir2⟩ * V ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩
    * star (V ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩)
  else if i = ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ then
    star (V ⟨p.site, p.dir1⟩) * V ⟨p.site, p.dir2⟩ * V ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩
  else if i = ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ then
    star (V ⟨p.site, p.dir2⟩) * V ⟨p.site, p.dir1⟩ * V ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩
  else V ⟨p.site, p.dir1⟩ * V ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩
    * star (V ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩)

/-- The real part of the plaquette product. -/
def Pq (p : Plaquette X) (V : Link X → ℍ[ℝ]) : ℝ :=
  (V ⟨p.site, p.dir1⟩ * V ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩
      * star (V ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩) * star (V ⟨p.site, p.dir2⟩)).re

/-- The identity or the conjugation. -/
def IS (f : ℍ[ℝ] → ℍ[ℝ]) : Prop := f = id ∨ f = star

theorem IS.norm {f : ℍ[ℝ] → ℍ[ℝ]} (h : IS f) (x : ℍ[ℝ]) : ‖f x‖ = ‖x‖ := by
  rcases h with rfl | rfl
  · rfl
  · exact Quaternion.norm_star x

theorem IS.sub {f : ℍ[ℝ] → ℍ[ℝ]} (h : IS f) (x y : ℍ[ℝ]) : f x - f y = f (x - y) := by
  rcases h with rfl | rfl
  · rfl
  · exact (star_sub x y).symm

/-- Nondegenerate plaquette. -/
def ND (p : Plaquette X) : Prop :=
  Lattice4D.shift p.site p.dir1 ≠ p.site ∧ Lattice4D.shift p.site p.dir2 ≠ p.site

/-- Normal form of the staple. -/
theorem st_form {p : Plaquette X} (hp : ND p) {i : Link X} (hi : i ∈ plaqSupp p) :
    ∃ (a b c : Link X) (f g h : ℍ[ℝ] → ℍ[ℝ]), IS f ∧ IS g ∧ IS h ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (plaqSupp p).erase i = {a, b, c} ∧ ∀ V, st p i V = f (V a) * g (V b) * h (V c) := by
  have hd : p.dir1 ≠ p.dir2 := p.h_lt.ne
  obtain ⟨hs1, hs2⟩ := hp
  set l1 : Link X := ⟨p.site, p.dir1⟩ with e1
  set l2 : Link X := ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ with e2
  set l3 : Link X := ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ with e3
  set l4 : Link X := ⟨p.site, p.dir2⟩ with e4
  have h12 : l1 ≠ l2 := fun h => hd (congrArg Link.dir h)
  have h13 : l1 ≠ l3 := fun h => hs2 (congrArg Link.site h).symm
  have h14 : l1 ≠ l4 := fun h => hd (congrArg Link.dir h)
  have h23 : l2 ≠ l3 := fun h => hd (congrArg Link.dir h).symm
  have h24 : l2 ≠ l4 := fun h => hs1 (congrArg Link.site h)
  have h34 : l3 ≠ l4 := fun h => hd (congrArg Link.dir h)
  have hS : plaqSupp p = {l1, l2, l3, l4} := rfl
  have i0 : IS id := Or.inl rfl
  have i1 : IS star := Or.inr rfl
  rw [mem_plaqSupp, ← e1, ← e2, ← e3, ← e4] at hi
  rw [hS]
  rcases hi with rfl | rfl | rfl | rfl
  · refine ⟨l4, l3, l2, id, id, star, i0, i0, i1, h34.symm, h24.symm, h23.symm, ?_, fun V => ?_⟩
    · ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · tauto
      · rintro (rfl | rfl | rfl)
        exacts [⟨h14.symm, by tauto⟩, ⟨h13.symm, by tauto⟩, ⟨h12.symm, by tauto⟩]
    · unfold st; rw [if_pos e1]; rfl
  · refine ⟨l1, l4, l3, star, id, id, i1, i0, i0, h14, h13, h34.symm, ?_, fun V => ?_⟩
    · ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · tauto
      · rintro (rfl | rfl | rfl)
        exacts [⟨h12, by tauto⟩, ⟨h24.symm, by tauto⟩, ⟨h23.symm, by tauto⟩]
    · unfold st; rw [if_neg h12.symm, if_pos e2]; rfl
  · refine ⟨l4, l1, l2, star, id, id, i1, i0, i0, h14.symm, h24.symm, h12, ?_, fun V => ?_⟩
    · ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · tauto
      · rintro (rfl | rfl | rfl)
        exacts [⟨h34.symm, by tauto⟩, ⟨h13, by tauto⟩, ⟨h23, by tauto⟩]
    · unfold st; rw [if_neg h13.symm, if_neg h23.symm, if_pos e3]; rfl
  · refine ⟨l1, l2, l3, id, id, star, i0, i0, i1, h12, h13, h23, ?_, fun V => ?_⟩
    · ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · tauto
      · rintro (rfl | rfl | rfl)
        exacts [⟨h14, by tauto⟩, ⟨h24, by tauto⟩, ⟨h34, by tauto⟩]
    · unfold st; rw [if_neg h14.symm, if_neg h24.symm, if_neg h34.symm]; rfl

/-- The plaquette is the inner product of the staple with the link. -/
theorem inner_st {p : Plaquette X} (hp : ND p) {i : Link X} (hi : i ∈ plaqSupp p)
    (V : Link X → ℍ[ℝ]) : ⟪st p i V, V i⟫_ℝ = Pq p V := by
  have hd : p.dir1 ≠ p.dir2 := p.h_lt.ne
  obtain ⟨hs1, hs2⟩ := hp
  have h12 : (⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ : Link X) ≠ ⟨p.site, p.dir1⟩ :=
    fun h => hd (congrArg Link.dir h).symm
  have h13 : (⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ : Link X) ≠ ⟨p.site, p.dir1⟩ :=
    fun h => hs2 (congrArg Link.site h)
  have h23 : (⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ : Link X)
      ≠ ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ := fun h => hd (congrArg Link.dir h)
  have h14 : (⟨p.site, p.dir2⟩ : Link X) ≠ ⟨p.site, p.dir1⟩ :=
    fun h => hd (congrArg Link.dir h).symm
  have h24 : (⟨p.site, p.dir2⟩ : Link X) ≠ ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ :=
    fun h => hs1 (congrArg Link.site h).symm
  have h34 : (⟨p.site, p.dir2⟩ : Link X) ≠ ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ :=
    fun h => hd (congrArg Link.dir h).symm
  rw [mem_plaqSupp] at hi
  unfold st Pq
  rcases hi with rfl | rfl | rfl | rfl
  · rw [if_pos rfl, inner_eq]
    simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star]; ring
  · rw [if_neg h12, if_pos rfl, inner_eq]
    simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star]; ring
  · rw [if_neg h13, if_neg h23, if_pos rfl, inner_eq]
    simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star]; ring
  · rw [if_neg h14, if_neg h24, if_neg h34, inner_eq]
    simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star]; ring

theorem st_congr {p : Plaquette X} (hp : ND p) {i : Link X} (hi : i ∈ plaqSupp p)
    {V V' : Link X → ℍ[ℝ]} (h : ∀ l ∈ (plaqSupp p).erase i, V l = V' l) : st p i V = st p i V' := by
  obtain ⟨a, b, c, f, g, k, -, -, -, -, -, -, he, hst⟩ := st_form hp hi
  rw [he] at h
  rw [hst, hst, h a (by simp), h b (by simp), h c (by simp)]

theorem norm_st {p : Plaquette X} (hp : ND p) {i : Link X} (hi : i ∈ plaqSupp p)
    (V : Link X → ℍ[ℝ]) : ‖st p i V‖ = ∏ l ∈ (plaqSupp p).erase i, ‖V l‖ := by
  obtain ⟨a, b, c, f, g, k, hf, hg, hk, hab, hac, hbc, he, hst⟩ := st_form hp hi
  rw [he, hst, norm_mul, norm_mul, hf.norm, hg.norm, hk.norm,
    Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
    Finset.prod_singleton, mul_assoc]

/-- Change of one link in a staple. -/
theorem norm_st_update {p : Plaquette X} (hp : ND p) {i j : Link X} (hi : i ∈ plaqSupp p)
    (hj : j ∈ (plaqSupp p).erase i) (V : Link X → ℍ[ℝ]) (z : ℍ[ℝ]) :
    ‖st p i (update V j z) - st p i V‖
      = ‖z - V j‖ * ∏ l ∈ ((plaqSupp p).erase i).erase j, ‖V l‖ := by
  obtain ⟨a, b, c, f, g, k, hf, hg, hk, hab, hac, hbc, he, hst⟩ := st_form hp hi
  rw [he] at hj ⊢
  rw [hst, hst]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · have : ({j, b, c} : Finset (Link X)).erase j = {b, c} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · tauto
      · rintro (rfl | rfl)
        exacts [⟨hab.symm, by tauto⟩, ⟨hac.symm, by tauto⟩]
    rw [this, update_self, update_of_ne hab.symm, update_of_ne hac.symm, ← sub_mul, ← sub_mul,
      norm_mul, norm_mul, hf.sub, hf.norm, hg.norm, hk.norm, Finset.prod_insert (by simp [hbc]),
      Finset.prod_singleton, mul_assoc]
  · have : ({a, j, c} : Finset (Link X)).erase j = {a, c} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · tauto
      · rintro (rfl | rfl)
        exacts [⟨hab, by tauto⟩, ⟨hbc.symm, by tauto⟩]
    rw [this, update_self, update_of_ne hab, update_of_ne hbc.symm, ← sub_mul, ← mul_sub,
      norm_mul, norm_mul, hg.sub, hf.norm, hg.norm, hk.norm, Finset.prod_insert (by simp [hac]),
      Finset.prod_singleton]
    ring
  · have : ({a, b, j} : Finset (Link X)).erase j = {a, b} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · tauto
      · rintro (rfl | rfl)
        exacts [⟨hac, by tauto⟩, ⟨hbc, by tauto⟩]
    rw [this, update_self, update_of_ne hac, update_of_ne hbc, ← mul_sub,
      norm_mul, norm_mul, hk.sub, hf.norm, hg.norm, hk.norm, Finset.prod_insert (by simp [hab]),
      Finset.prod_singleton]
    ring

theorem st_update_of_notMem {p : Plaquette X} (hp : ND p) {i j : Link X} (hi : i ∈ plaqSupp p)
    (hj : j ∉ (plaqSupp p).erase i) (V : Link X → ℍ[ℝ]) (z : ℍ[ℝ]) :
    st p i (update V j z) = st p i V :=
  st_congr hp hi fun l hl => update_of_ne (by rintro rfl; exact hj hl) _ _

theorem plaqTerm_Pq (U : GaugeConfig UGroup.su2 X) (p : Plaquette X) :
    plaqTerm U p = 1 - Pq p fun ℓ => qt (U ℓ) := plaqTerm_qt U p

/-- `Z(y + β · staple of b)`, as a function of the link `i`, is `Z(r + β s)`. -/
theorem ze_star {p : Plaquette X} (hp : ND p) {i b : Link X} (hi : i ∈ plaqSupp p)
    (hb : b ∈ plaqSupp p) (hib : i ≠ b) (V : Link X → ℍ[ℝ]) (hV : ∀ l, ‖V l‖ = 1) (y : ℍ[ℝ])
    {β : ℝ} (s : S2) :
    ze (y + β • st p b (update V i (qt s))) = ze (st p i (update V b y) + β • qt s) := by
  have hn1 : ‖st p b (update V i (qt s))‖ = 1 := by
    rw [norm_st hp hb]
    refine Finset.prod_eq_one fun l _ => ?_
    by_cases hl : l = i
    · subst hl; rw [update_self, norm_qt]
    · rw [update_of_ne hl, hV]
  have hn2 : ‖st p i (update V b y)‖ = ‖y‖ := by
    rw [norm_st hp hi, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hib.symm, hb⟩), update_self,
      Finset.prod_eq_one, mul_one]
    intro l hl
    rw [update_of_ne (Finset.ne_of_mem_erase hl), hV]
  have hd : ⟪y, st p b (update V i (qt s))⟫_ℝ = ⟪st p i (update V b y), qt s⟫_ℝ := by
    have h1 := inner_st hp hb (update (update V i (qt s)) b y)
    have h2 := inner_st hp hi (update (update V b y) i (qt s))
    rw [update_self, st_update_of_notMem hp hb (by simp)] at h1
    rw [update_self, st_update_of_notMem hp hi (by simp)] at h2
    rw [real_inner_comm, h1, h2, update_comm hib]
  apply ze_norm
  have : ‖y + β • st p b (update V i (qt s))‖ ^ 2 = ‖st p i (update V b y) + β • qt s‖ ^ 2 := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_smul_right, inner_smul_right, hd, hn2, norm_smul,
      norm_smul, hn1, norm_qt]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

end YangMills.TrackSC
