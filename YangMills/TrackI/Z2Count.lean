import YangMills.TrackI.Derivative

/-!
# Track I, item 3: ℤ₂ configurations on the boxes `1 × 2³` and `2⁴`

`z2 : UGroup 1` is `{1, −1}`. With `bit g = 0, 1` for `g = 1, −1`, the plaquette term is
`2 · (sum of the four bits mod 2)`.

* `act_gap_big`: on `2⁴`, `act U = 0` or `act U ≥ 12` (a nonflat configuration has at least six
  frustrated plaquettes);
* `exists_act_eight`: on `1 × 2³` some configuration has `act U = 8` (four frustrated plaquettes).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set
open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMillsMassGap.LSymm Dob.Seed Dob.Geom

namespace YangMills.TrackI

/-- The group `{1, −1}` in its one-dimensional representation. -/
def z2 : UGroup 1 where
  carrier :=
    { carrier := {1, -1}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> simp }
  le_unitary := by
    rintro A (rfl | rfl) <;> simp [Matrix.mem_unitaryGroup_iff]
  star_mem' := by
    rintro A (rfl | rfl)
    · left; simp
    · right; simp
  isClosed' := (Set.toFinite {(1 : Matrix (Fin 1) (Fin 1) ℂ), -1}).isClosed

theorem z2_cases (g : z2.carrier) : (g : Matrix (Fin 1) (Fin 1) ℂ) = 1 ∨
    (g : Matrix (Fin 1) (Fin 1) ℂ) = -1 := g.2

theorem one_ne_neg_one : (1 : Matrix (Fin 1) (Fin 1) ℂ) ≠ -1 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp at this
  norm_num [Complex.ext_iff] at this

/-- The sign bit. -/
noncomputable def bit (g : z2.carrier) : ZMod 2 :=
  open Classical in if (g : Matrix (Fin 1) (Fin 1) ℂ) = 1 then 0 else 1

/-- The element with a given bit. -/
def ofBit (b : ZMod 2) : z2.carrier := if b = 0 then 1 else ⟨-1, Or.inr rfl⟩

theorem bit_ofBit (b : ZMod 2) : bit (ofBit b) = b := by
  have h : b = 0 ∨ b = 1 := by revert b; decide
  rcases h with rfl | rfl
  · simp [bit, ofBit]
  · simp [bit, ofBit, one_ne_neg_one.symm]

section

variable {X : Type} [Lattice4D X]

/-- Plaquette bit of a bit field. -/
def pb (B : Link X → ZMod 2) (x : X) (μ ν : Fin 4) : ZMod 2 :=
  B ⟨x, μ⟩ + B ⟨Lattice4D.shift x μ, ν⟩ + B ⟨Lattice4D.shift x ν, μ⟩ + B ⟨x, ν⟩

theorem pterm_z2 (U : GaugeConfig z2 X) (x : X) (μ ν : Fin 4) :
    pterm U x μ ν = 2 * ((pb (fun ℓ => bit (U ℓ)) x μ ν).val : ℝ) := by
  unfold pterm pb
  simp only [Submonoid.coe_mul, UGroup.coe_inv, bit]
  have v2 : (1 + 1 : ZMod 2) = 0 := by decide
  have v1 : (1 : ZMod 2).val = 1 := rfl
  rcases z2_cases (U ⟨x, μ⟩) with h1 | h1 <;>
  rcases z2_cases (U ⟨Lattice4D.shift x μ, ν⟩) with h2 | h2 <;>
  rcases z2_cases (U ⟨Lattice4D.shift x ν, μ⟩) with h3 | h3 <;>
  rcases z2_cases (U ⟨x, ν⟩) with h4 | h4 <;>
  rw [h1, h2, h3, h4] <;>
  simp [one_ne_neg_one.symm, v2, v1] <;> norm_num

variable [Fintype X] [DecidableEq X]

/-- Number of frustrated ordered plaquettes. -/
def cnt (B : Link X → ZMod 2) : ℕ :=
  ∑ x, ∑ μ : Fin 4, ∑ ν : Fin 4, if μ = ν then 0 else (pb B x μ ν).val

theorem act_z2 (U : GaugeConfig z2 X) : act U = cnt (fun ℓ => bit (U ℓ)) := by
  have h := two_plaqSum U
  have h2 : ∑ x, ∑ μ : Fin 4, ∑ ν : Fin 4, (if μ = ν then 0 else pterm U x μ ν)
      = 2 * (cnt (fun ℓ => bit (U ℓ)) : ℝ) := by
    unfold cnt
    push_cast
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun ν _ => ?_
    split_ifs
    · simp
    · exact pterm_z2 U x μ ν
  unfold act
  linarith

end

/-! ## The small box -/

abbrev Xs := RTorus 1 (Ssp 1)
abbrev Xb := RTorus (2 * 1) (Ssp 1)

/-- The eight sites. -/
def offs (v : Fin 8) : Xs := (0, fun k => if v.val.testBit k.val then 1 else 0)

/-- One flipped space-like link. -/
def flipB : Link Xs → ZMod 2 := fun ℓ =>
  if ℓ.dir = 1 ∧ (ℓ.site.2 0).val = 0 ∧ (ℓ.site.2 1).val = 0 ∧ (ℓ.site.2 2).val = 0 then 1 else 0

theorem offs_inj : ∀ v w : Fin 8, offs v = offs w → v = w := by decide +kernel

theorem cnt_flipB : cnt flipB = 8 := by
  have hbij : Function.Bijective offs := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨offs_inj, ?_⟩
    simp [Fintype.card_prod, ZMod.card, Ssp, Fin.prod_univ_three]
  unfold cnt
  rw [← Function.Bijective.sum_comp hbij]
  decide +kernel

theorem exists_act_eight : ∃ U : GaugeConfig z2 Xs, act U = 8 := by
  refine ⟨fun ℓ => ofBit (flipB ℓ), ?_⟩
  rw [act_z2]
  simp only [bit_ofBit]
  have := cnt_flipB
  exact_mod_cast this

/-! ## The box `2⁴` -/

/-- Flip the `a`-th binary digit. -/
def fl (v : Fin 16) (a : Fin 4) : Fin 16 := ⟨(v.val ^^^ 2 ^ a.val) % 16, Nat.mod_lt _ (by norm_num)⟩

/-- Offset with binary digits `v` along the axes `τ 0, …, τ 3`. -/
def off (τ : Equiv.Perm (Fin 4)) (v : Fin 16) : Xb :=
  (if v.val.testBit (τ.symm 0).val then 1 else 0,
    fun k => if v.val.testBit (τ.symm k.succ).val then 1 else 0)

theorem off_fl : ∀ (τ : Equiv.Perm (Fin 4)) (v : Fin 16) (a : Fin 4),
    off τ (fl v a) = Lattice4D.shift (off τ v) (τ a) := by decide +kernel

theorem off_inj : ∀ (τ : Equiv.Perm (Fin 4)) (v w : Fin 16), off τ v = off τ w → v = w := by
  decide +kernel

/-- Plaquette bit in digit coordinates. -/
def qb (C : Fin 16 → Fin 4 → ZMod 2) (v : Fin 16) (a b : Fin 4) : ZMod 2 :=
  C v a + C (fl v a) b + C (fl v b) a + C v b

theorem pb_eq_qb (B : Link Xb → ZMod 2) (x₀ : Xb) (τ : Equiv.Perm (Fin 4)) (v : Fin 16)
    (a b : Fin 4) : pb B (off τ v + x₀) (τ a) (τ b)
      = qb (fun v a => B ⟨off τ v + x₀, τ a⟩) v a b := by
  unfold pb qb
  simp only [off_fl, shift_add]

theorem cnt_eq (B : Link Xb → ZMod 2) (x₀ : Xb) (τ : Equiv.Perm (Fin 4)) :
    cnt B = ∑ v, ∑ a : Fin 4, ∑ b : Fin 4,
      if a = b then 0 else (qb (fun v a => B ⟨off τ v + x₀, τ a⟩) v a b).val := by
  have hbij : Function.Bijective fun v => off τ v + x₀ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun v w h => off_inj τ v w (add_right_cancel h), ?_⟩
    simp [Fintype.card_prod, ZMod.card, Ssp, Fin.prod_univ_three]
  unfold cnt
  rw [← Function.Bijective.sum_comp hbij]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [τ.injective.eq_iff, pb_eq_qb]

theorem even4 : ∀ a b c d : ZMod 2, a + b + c + d = 0 →
    (a.val + b.val + c.val + d.val) % 2 = 0 := by decide

theorem even6 : ∀ a b c d e f : ZMod 2, a + b + c + d + e + f = 0 →
    (a.val + b.val + c.val + d.val + e.val + f.val) % 2 = 0 := by decide

theorem two_eq_zero' : (2 : ZMod 2) = 0 := rfl

/-- Each `(0,1)` plane carries an even number of frustrated plaquettes. -/
theorem plane_even (C : Fin 16 → Fin 4 → ZMod 2) (v : Fin 16) :
    ((qb C v 0 1).val + (qb C (fl v 0) 0 1).val + (qb C (fl v 1) 0 1).val
      + (qb C (fl (fl v 0) 1) 0 1).val) % 2 = 0 := by
  apply even4
  have e1 : ∀ v, fl (fl v 0) 0 = v := by decide
  have e2 : ∀ v, fl (fl v 1) 1 = v := by decide
  have e3 : ∀ v, fl (fl v 1) 0 = fl (fl v 0) 1 := by decide
  simp only [qb, e1, e2, e3]
  linear_combination (C v 0 + C (fl v 0) 1 + C (fl v 1) 0 + C v 1 + C (fl v 0) 0
    + C (fl v 1) 1 + C (fl (fl v 0) 1) 0 + C (fl (fl v 0) 1) 1) * two_eq_zero'

/-- Bianchi identity for the cube at `v` with axes `0, 1, c`. -/
theorem cube_even (C : Fin 16 → Fin 4 → ZMod 2) (v : Fin 16) (c : Fin 4) :
    ((qb C v 0 1).val + (qb C (fl v c) 0 1).val + (qb C v 0 c).val + (qb C (fl v 1) 0 c).val
      + (qb C v 1 c).val + (qb C (fl v 0) 1 c).val) % 2 = 0 := by
  apply even6
  have e3 : ∀ v a b, fl (fl v a) b = fl (fl v b) a := by decide
  simp only [qb, e3 v c 0, e3 v c 1, e3 v 1 0]
  linear_combination (C v 0 + C (fl v 0) 1 + C (fl v 1) 0 + C v 1 + C (fl v c) 0
    + C (fl v c) 1 + C (fl (fl v 0) c) 1 + C (fl (fl v 1) c) 0 + C v c + C (fl v 0) c
    + C (fl v 1) c + C (fl (fl v 0) 1) c) * two_eq_zero'

/-- Counting step, free of any lattice data: `f, g, h, k, l` count the frustrated plaquettes of
orientations `01, 02, 12, 03, 13`. -/
theorem count_six (f g h k l : Fin 16 → ℕ) (b0 : f 0 ≤ 1) (hf : 1 ≤ f 0) (b4 : f 4 ≤ 1)
    (b8 : f 8 ≤ 1) (p0 : (f 0 + f 1 + f 2 + f 3) % 2 = 0) (p1 : (f 4 + f 5 + f 6 + f 7) % 2 = 0)
    (p2 : (f 8 + f 9 + f 10 + f 11) % 2 = 0)
    (c0 : (f 0 + f 4 + g 0 + g 2 + h 0 + h 1) % 2 = 0)
    (c1 : (f 4 + f 0 + g 4 + g 6 + h 4 + h 5) % 2 = 0)
    (c2 : (f 0 + f 8 + k 0 + k 2 + l 0 + l 1) % 2 = 0)
    (c3 : (f 8 + f 0 + k 8 + k 10 + l 8 + l 9) % 2 = 0) :
    6 ≤ ∑ v, f v + ∑ v, g v + ∑ v, h v + ∑ v, k v + ∑ v, l v := by
  have sf : f 0 + f 1 + f 2 + f 3 + (f 4 + f 5 + f 6 + f 7) + (f 8 + f 9 + f 10 + f 11)
      ≤ ∑ v, f v := by
    have := Finset.sum_le_sum_of_subset (f := f)
      (Finset.subset_univ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} : Finset (Fin 16)))
    simpa [add_assoc] using this
  have sg : g 0 + g 2 + (g 4 + g 6) ≤ ∑ v, g v := by
    have := Finset.sum_le_sum_of_subset (f := g)
      (Finset.subset_univ ({0, 2, 4, 6} : Finset (Fin 16)))
    simpa [add_assoc] using this
  have sh : h 0 + h 1 + (h 4 + h 5) ≤ ∑ v, h v := by
    have := Finset.sum_le_sum_of_subset (f := h)
      (Finset.subset_univ ({0, 1, 4, 5} : Finset (Fin 16)))
    simpa [add_assoc] using this
  have sk : k 0 + k 2 + (k 8 + k 10) ≤ ∑ v, k v := by
    have := Finset.sum_le_sum_of_subset (f := k)
      (Finset.subset_univ ({0, 2, 8, 10} : Finset (Fin 16)))
    simpa [add_assoc] using this
  have sl : l 0 + l 1 + (l 8 + l 9) ≤ ∑ v, l v := by
    have := Finset.sum_le_sum_of_subset (f := l)
      (Finset.subset_univ ({0, 1, 8, 9} : Finset (Fin 16)))
    simpa [add_assoc] using this
  have r0 : 2 ≤ f 0 + f 1 + f 2 + f 3 := by clear * - p0 hf; omega
  have r1 : 2 ≤ (f 4 + f 5 + f 6 + f 7) + (g 0 + g 2 + h 0 + h 1) + (g 4 + g 6 + h 4 + h 5) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 b4 with h4 | h4
    · clear * - c0 c1 b0 hf h4; omega
    · clear * - p1 h4; omega
  have r2 : 2 ≤ (f 8 + f 9 + f 10 + f 11) + (k 0 + k 2 + l 0 + l 1)
      + (k 8 + k 10 + l 8 + l 9) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 b8 with h4 | h4
    · clear * - c2 c3 b0 hf h4; omega
    · clear * - p2 h4; omega
  clear * - sf sg sh sk sl r0 r1 r2
  linarith

/-- **At least six frustrated plaquettes** if one is frustrated (counted twice in `cnt`). -/
theorem cnt_ge (B : Link Xb → ZMod 2) (x₀ : Xb) (μ ν : Fin 4) (hμν : μ ≠ ν)
    (h : pb B x₀ μ ν ≠ 0) : 12 ≤ cnt B := by
  obtain ⟨τ, h0, h1⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 0 = μ ∧ τ 1 = ν := by
    clear h; revert hμν; revert μ ν; decide
  rw [cnt_eq B x₀ τ]
  set C : Fin 16 → Fin 4 → ZMod 2 := fun v a => B ⟨off τ v + x₀, τ a⟩ with hC
  have hoff : off τ 0 = 0 := by
    refine Prod.ext ?_ (funext fun k => ?_) <;> simp [off]
  have hq : qb C 0 0 1 ≠ 0 := by
    rw [hC, ← pb_eq_qb, hoff, zero_add, h0, h1]; exact h
  have hq1 : 1 ≤ (qb C 0 0 1).val := Nat.pos_of_ne_zero fun h => hq ((ZMod.val_eq_zero _).1 h)
  have hsymm : ∀ v a b, qb C v a b = qb C v b a := fun v a b => by unfold qb; ring
  have hsum : ∀ v, (∑ a : Fin 4, ∑ b : Fin 4, if a = b then 0 else (qb C v a b).val)
      = 2 * ((qb C v 0 1).val + (qb C v 0 2).val + (qb C v 0 3).val + (qb C v 1 2).val
        + (qb C v 1 3).val + (qb C v 2 3).val) := by
    intro v
    simp only [Fin.sum_univ_four]
    simp (config := { decide := true }) only [if_true, if_false]
    rw [hsymm v 1 0, hsymm v 2 0, hsymm v 3 0, hsymm v 2 1, hsymm v 3 1, hsymm v 3 2]
    ring
  simp only [hsum, ← Finset.mul_sum]
  have p0 := plane_even C 0
  have p1 := plane_even C 4
  have p2 := plane_even C 8
  have c0 := cube_even C 0 2
  have c1 := cube_even C 4 2
  have c2 := cube_even C 0 3
  have c3 := cube_even C 8 3
  have b0 : ∀ v, (qb C v 0 1).val ≤ 1 := fun v => Nat.lt_succ_iff.1 (ZMod.val_lt _)
  have b1 := b0 4
  have b2 := b0 8
  have b3 := b0 0
  simp only [show fl 0 0 = 1 by decide, show fl 0 1 = 2 by decide, show fl 1 1 = 3 by decide,
    show fl 4 0 = 5 by decide, show fl 4 1 = 6 by decide, show fl 5 1 = 7 by decide,
    show fl 8 0 = 9 by decide, show fl 8 1 = 10 by decide, show fl 9 1 = 11 by decide,
    show fl 0 2 = 4 by decide, show fl 4 2 = 0 by decide, show fl 0 3 = 8 by decide,
    show fl 8 3 = 0 by decide] at p0 p1 p2 c0 c1 c2 c3
  have key := count_six (fun v => (qb C v 0 1).val) (fun v => (qb C v 0 2).val)
    (fun v => (qb C v 1 2).val) (fun v => (qb C v 0 3).val) (fun v => (qb C v 1 3).val)
    b3 hq1 b1 b2 p0 p1 p2 c0 c1 c2 c3
  simp only [Finset.sum_add_distrib]
  have h23 := Nat.zero_le (∑ v, (qb C v 2 3).val)
  generalize (∑ v, (qb C v 2 3).val) = z at *
  generalize (∑ v, (qb C v 0 1).val) = z1 at *
  generalize (∑ v, (qb C v 0 2).val) = z2 at *
  generalize (∑ v, (qb C v 1 2).val) = z3 at *
  generalize (∑ v, (qb C v 0 3).val) = z4 at *
  generalize (∑ v, (qb C v 1 3).val) = z5 at *
  clear * - key
  omega

/-- **Action gap on `2⁴`**: a nonflat configuration has `act ≥ 12`. -/
theorem act_gap_big (U : GaugeConfig z2 Xb) : act U = 0 ∨ 12 ≤ act U := by
  rw [act_z2]
  by_cases h : ∃ x μ ν, μ ≠ ν ∧ pb (fun ℓ => bit (U ℓ)) x μ ν ≠ 0
  · obtain ⟨x, μ, ν, h1, h2⟩ := h
    right; exact_mod_cast cnt_ge _ x μ ν h1 h2
  · left
    push Not at h
    have : cnt (fun ℓ => bit (U ℓ)) = 0 := by
      unfold cnt
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun μ _ =>
        Finset.sum_eq_zero fun ν _ => ?_
      split_ifs with e
      · rfl
      · rw [h x μ ν e]; rfl
    rw [this]; norm_num

/-- The action is integer valued. -/
theorem act_gap_small (U : GaugeConfig z2 Xs) : act U = 0 ∨ 1 ≤ act U := by
  rw [act_z2]
  rcases Nat.eq_zero_or_pos (cnt fun ℓ => bit (U ℓ)) with h | h
  · left; rw [h]; norm_num
  · right; exact_mod_cast h

end YangMills.TrackI
