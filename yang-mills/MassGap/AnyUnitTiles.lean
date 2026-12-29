import MassGap.AnyUnitCells
import MassGap.GradedFluxCore

/-! # The sectors of a local rule, seen in cells of any size

**The mass gap is not proved.** The sectors keep their definition, in unit cells (`linkCell`). Only the criterion changes: it is asked for `Q ≤ P` cells
in each direction (`tile`), each a union of unit cells. `Q` need not divide `P`.

* `LocalSectors.Tiled`: the Markov property of the sectors for the new cells. The core lemmas need nothing else, and they take any cells;
* `CellRule.tiled`: **the sectors of a rule have it, for every `Q ≤ P`**;
* `LocalSector.GradedIn`, `LocalSectors.CalmIn`: the clauses of `GradedCore`, in the new cells;
* `LocalSectors.relax_in`, `agree_in`, `decay_in`, `estimate_of_decay`: the consequences on one torus. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Filter Finset Function
open YangMills.Transfer
open scoped ComplexConjugate InnerProductSpace Topology

variable {g : GaugeGroup}

/-! ## Cells made of unit cells -/

section Geometry
variable {P D Q : ℕ+}

/-- The new cell of a link. For `Q = P` it is `linkCell` (`tile_self`). -/
def tile (P D Q : ℕ+) (e : Site (P * D) × Axis) : Site Q := shareCell P Q (linkCell P D e)

theorem tile_self (P D : ℕ+) : tile P D P = linkCell P D := by funext e; exact shareCell_self P _

theorem tile_close (hQ : (Q : ℕ) ≤ P) : Close (fun x : Site (P * D) => shareCell P Q (cellOf P D x)) := fun p _ _ hx hy =>
  shareCell_near hQ (corners_close p hx hy)

/-- Distances shrink by `Q / P`, up to one cell. -/
theorem share_shrink (x y : ZMod P.val) : cdist (share P Q x) (share P Q y) ≤ cdist x y * (Q : ℕ) / (P : ℕ) + 1 := by
  set k : ℤ := (x - y).valMinAbs with hk
  have hy : y = (((y.val : ℕ) : ℤ) : ZMod P.val) := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hx : x = ((((y.val : ℕ) : ℤ) + k : ℤ) : ZMod P.val) := by
    rw [Int.cast_add, ← hy, hk, ZMod.coe_valMinAbs]; ring
  rw [share_intCast hx, share_intCast hy]
  refine (cdist_le_of_eq (Int.cast_sub _ _).symm).trans ?_
  set t : ℤ := ((y.val : ℕ) : ℤ)
  have hP : (0 : ℤ) < (P : ℕ) := by exact_mod_cast P.pos
  have q0 : (0 : ℤ) ≤ (Q : ℕ) := Nat.cast_nonneg _
  set n : ℕ := cdist x y * (Q : ℕ) / (P : ℕ) with hn
  have big : ((k.natAbs : ℕ) : ℤ) * (Q : ℕ) ≤ (P : ℕ) * ((n : ℤ) + 1) := by
    have : cdist x y * (Q : ℕ) < (P : ℕ) * (n + 1) := by rw [hn]; exact Nat.lt_mul_div_succ _ P.pos
    exact_mod_cast this.le
  have up : ∀ s : ℤ, (s + ((k.natAbs : ℕ) : ℤ)) * (Q : ℕ) / (P : ℕ) ≤ s * (Q : ℕ) / (P : ℕ) + (n + 1) := fun s => by
    have : (s + ((k.natAbs : ℕ) : ℤ)) * (Q : ℕ) / (P : ℕ) ≤ (s * (Q : ℕ) + (P : ℕ) * ((n : ℤ) + 1)) / (P : ℕ) :=
      Int.ediv_le_ediv hP (by linarith)
    rwa [Int.add_mul_ediv_left _ _ hP.ne'] at this
  have mono : ∀ s : ℤ, s * (Q : ℕ) / (P : ℕ) ≤ (s + ((k.natAbs : ℕ) : ℤ)) * (Q : ℕ) / (P : ℕ) := fun s =>
    Int.ediv_le_ediv hP (mul_le_mul_of_nonneg_right (by omega) q0)
  rcases Int.natAbs_eq k with h | h
  · have a1 := up t; have a2 := mono t
    rw [← h] at a1 a2
    omega
  · have a1 := up (t + k); have a2 := mono (t + k)
    rw [show t + k + ((k.natAbs : ℕ) : ℤ) = t by omega] at a1 a2
    omega

theorem shareCell_shrink {c x : Site P} {r : ℕ} (h : x ∈ ball c r) : shareCell P Q x ∈ ball (shareCell P Q c) (r * (Q : ℕ) / (P : ℕ) + 1) :=
  mem_ball.2 fun a => (share_shrink _ _).trans (Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.mul_le_mul_right _ (mem_ball.1 h a))) _)

theorem shareCell_zero : shareCell P Q 0 = 0 := by funext a; exact share_zero

theorem shareCell_half (even : 2 ∣ (P : ℕ)) : shareCell P Q (timeCell P ((P : ℕ) / 2)) = timeCell Q ((Q : ℕ) / 2) := by
  obtain ⟨m, hm⟩ := even
  have hm0 : 0 < m := by have := P.pos; omega
  funext a
  show share P Q (timeCell P ((P : ℕ) / 2) a) = _
  by_cases ha : a = timeAxis
  · subst ha
    rw [timeCell, timeCell, Pi.single_eq_same, Pi.single_eq_same, show (P : ℕ) / 2 = m by omega]
    exact share_half hm0 hm
  · rw [timeCell, timeCell, Pi.single_eq_of_ne ha, Pi.single_eq_of_ne ha, share_zero]

theorem share_surjective (hQ : (Q : ℕ) ≤ P) (v : ZMod Q.val) : ∃ u, share P Q u = v := by
  have hv : v.val < (Q : ℕ) := ZMod.val_lt v
  have q0 := Q.pos
  have p0 := P.pos
  set n := (v.val * (P : ℕ) + ((Q : ℕ) - 1)) / (Q : ℕ) with hn
  have n1 : n * (Q : ℕ) ≤ v.val * (P : ℕ) + ((Q : ℕ) - 1) := Nat.div_mul_le_self _ _
  have n2 : v.val * (P : ℕ) ≤ n * (Q : ℕ) := by
    have := Nat.lt_div_mul_add (a := v.val * (P : ℕ) + ((Q : ℕ) - 1)) q0
    rw [← hn] at this; omega
  have n3 : n < (P : ℕ) := by
    have h1 : (v.val + 1) * (P : ℕ) ≤ (Q : ℕ) * (P : ℕ) := Nat.mul_le_mul_right _ hv
    have h2 : n * (Q : ℕ) < (P : ℕ) * (Q : ℕ) := by rw [add_mul, one_mul] at h1; rw [mul_comm (P : ℕ)]; omega
    exact lt_of_mul_lt_mul_right h2 (Nat.zero_le _)
  refine ⟨((n : ℕ) : ZMod P.val), ?_⟩
  have : ((n : ℕ) : ZMod P.val).val = n := ZMod.val_natCast_of_lt n3
  rw [share, this, show n * (Q : ℕ) / (P : ℕ) = v.val from Nat.div_eq_of_lt_le n2 (by rw [Nat.succ_mul]; omega), ZMod.natCast_zmod_val]

/-- The unit cells in a set of new cells. -/
def pre (P : ℕ+) (Y : Finset (Site Q)) : Finset (Site P) := {z | shareCell P Q z ∈ Y}

theorem mem_pre {Y : Finset (Site Q)} {z : Site P} : z ∈ pre P Y ↔ shareCell P Q z ∈ Y := by simp [pre]

theorem cdist_le_half (a b : ZMod P.val) : cdist a b ≤ (P : ℕ) / 2 := ZMod.natAbs_valMinAbs_le _

/-- **A cube of new cells that does not wind around the torus lies in a cube of unit cells that does not either.** -/
theorem pre_ball (hQ : (Q : ℕ) ≤ P) (even : 2 ∣ (P : ℕ)) (c : Site Q) {r : ℕ} (hr : 2 * r + 4 ≤ (Q : ℕ)) :
    ∃ c' : Site P, pre P (ball c r) ⊆ ball c' ((P : ℕ) / 2 - 2) := by
  choose u hu using fun a => share_surjective (P := P) hQ (c a + ((r + 2 : ℕ) : ZMod Q.val))
  refine ⟨fun a => u a + (((P : ℕ) / 2 : ℕ) : ZMod P.val), fun z hz => mem_ball.2 fun a => ?_⟩
  have h1 : cdist (share P Q (z a)) (c a) ≤ r := mem_ball.1 (mem_pre.1 hz) a
  obtain ⟨m, hm⟩ := even
  have hP : (P : ℕ) / 2 = m := by omega
  rw [hP]
  have far : cdist (share P Q (u a)) (c a) = r + 2 := by
    unfold cdist
    rw [hu a, add_sub_cancel_left, ZMod.valMinAbs_natCast_of_le_half (show r + 2 ≤ Q.val / 2 by omega)]
    rfl
  set w : ℤ := (z a - u a).valMinAbs with hw
  have w1 : w.natAbs ≤ m := hP ▸ cdist_le_half (z a) (u a)
  have w2 : 2 ≤ w.natAbs := by
    by_contra hcon
    have hle : cdist (z a) (u a) ≤ 1 := by show w.natAbs ≤ 1; omega
    have := mem_ball.1 (shareCell_near hQ (x := fun _ : Axis => z a) (y := fun _ => u a) (mem_ball.2 fun _ => hle)) a
    have t := cdist_triangle (share P Q (u a)) (share P Q (z a)) (c a)
    rw [cdist_comm] at this
    have : cdist (share P Q (u a)) (share P Q (z a)) ≤ 1 := this
    omega
  have ew : z a - u a = (w : ZMod P.val) := (ZMod.coe_valMinAbs _).symm
  have zP : ((m : ℤ) : ZMod P.val) + ((m : ℤ) : ZMod P.val) = 0 := by
    have h0 : ((P : ℕ) : ZMod P.val) = 0 := ZMod.natCast_self _
    have h2 : ((P : ℕ) : ZMod P.val) = ((2 * m : ℕ) : ZMod P.val) := congrArg (Nat.cast (R := ZMod P.val)) hm
    rw [h2] at h0
    push_cast at h0 ⊢
    rw [← two_mul]; exact h0
  have e1 : z a - (u a + ((m : ℕ) : ZMod P.val)) = ((w - m : ℤ) : ZMod P.val) := by
    push_cast; rw [← ew]; ring
  rcases le_total 0 w with h | h
  · exact (cdist_le_of_eq e1).trans (by omega)
  · refine (cdist_le_of_eq (m := w + m) ?_).trans (by omega)
    rw [e1, Int.cast_sub, Int.cast_add, sub_eq_add_neg, neg_eq_of_add_eq_zero_left zP]

/-- A Markov property in unit cells is one in the new cells. -/
def Split.tile {X : Type*} [MeasurableSpace X] {w : (Site (P * D) × Axis → X) → ℝ} (hQ : (Q : ℕ) ≤ P) {Y : Finset (Site Q)}
    (s : Split (linkCell P D) w (pre P Y) (thick (pre P Y))) : Split (tile P D Q) w Y (thick Y) where
  inner := s.inner
  outer := s.outer
  inner_meas := s.inner_meas
  outer_meas := s.outer_meas
  inner_nonneg := s.inner_nonneg
  outer_nonneg := s.outer_nonneg
  inner_bdd := s.inner_bdd
  outer_bdd := s.outer_bdd
  eq := s.eq
  inner_local U V h := s.inner_local U V fun e he => h e (by
    obtain ⟨y, hy, hz⟩ := mem_thick.1 he
    exact mem_thick.2 ⟨_, mem_pre.1 hy, shareCell_near hQ hz⟩)
  outer_local U V h := s.outer_local U V fun e he => h e fun h' => he (mem_pre.2 h')

end Geometry

/-! ## The classes of a rule -/

namespace CellRule
variable {P D : ℕ+} (R : CellRule g P D)

/-- The windows that meet a set. -/
def MeetsSet (Y : Finset (Site P)) (b : Site P) : Prop := ∃ y ∈ Y, y ∈ window b

/-- Allowed in all windows that meet the set. This does not mention the class. -/
def insideSet (Y : Finset (Site P)) : Set (Configuration g (P * D)) := {U | ∀ b, MeetsSet Y b → U ∈ R.ok b}

/-- Allowed in the other windows, and equal outside the set to some member of the class. -/
def outsideSet (q : Quot R.Step) (Y : Finset (Site P)) : Set (Configuration g (P * D)) :=
  {U | (∀ b, ¬ MeetsSet Y b → U ∈ R.ok b) ∧ ∃ V ∈ R.cls q, ∀ e, linkCell P D e ∉ Y → U e = V e}

theorem isOpen_insideSet (Y : Finset (Site P)) : IsOpen (R.insideSet Y) := by
  have : R.insideSet Y = ⋂ b, ⋂ (_ : MeetsSet Y b), R.ok b := by ext; simp [insideSet]
  rw [this]
  exact isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun _ => R.isOpen b

theorem isOpen_outsideSet (h4 : 4 ≤ (P : ℕ)) (q : Quot R.Step) (Y : Finset (Site P)) : IsOpen (R.outsideSet q Y) := by
  have : R.outsideSet q Y = (⋂ b, ⋂ (_ : ¬ MeetsSet Y b), R.ok b) ∩
      ⋃ V ∈ R.cls q, (fun U => glue (linkCell P D) Y U V) ⁻¹' R.cls q := by
    ext U
    simp only [outsideSet, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage, exists_prop]
    refine and_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨V, hV, h⟩
      refine ⟨V, hV, ?_⟩
      have : glue (linkCell P D) Y U V = V := by
        funext e; unfold glue; split_ifs with he
        exacts [rfl, h e he]
      rwa [this]
    · rintro ⟨V, _, h⟩
      exact ⟨_, h, fun e he => by simp [glue, he]⟩
  rw [this]
  refine (isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun _ => R.isOpen b).inter
    (isOpen_biUnion fun V _ => (R.isOpen_cls h4 q).preimage (continuous_pi fun e => ?_))
  by_cases he : linkCell P D e ∈ Y
  · simpa [glue, he] using continuous_const
  · simpa [glue, he] using continuous_apply e

theorem cls_eq_set (q : Quot R.Step) {Y : Finset (Site P)} {c : Site P} {r : ℕ} (hr : 2 * r + 4 ≤ (P : ℕ)) (hY : Y ⊆ ball c r) :
    R.cls q = R.insideSet Y ∩ R.outsideSet q Y := by
  ext U
  constructor
  · rintro ⟨hU, hq⟩
    exact ⟨fun b _ => hU b, fun b _ => hU b, U, ⟨hU, hq⟩, fun _ _ => rfl⟩
  · rintro ⟨h1, h2, V, ⟨hV, hq⟩, h⟩
    have hU : U ∈ R.good := fun b => by
      by_cases hb : MeetsSet Y b
      exacts [h1 b hb, h2 b hb]
    exact ⟨hU, (Quot.sound ⟨hU, hV, c, r, hr, fun e he => h e fun h' => he (hY h')⟩ : Quot.mk R.Step U = _).trans hq⟩

/-- **The Markov property of a class** at every set of cells that lies in a cube which does not wind around the torus. The inner factor is the
same for all classes. The proof is that of `CellRule.split`. -/
def splitSet (q : Quot R.Step) {Y : Finset (Site P)} (hY : ∃ (c : Site P) (r : ℕ), 2 * r + 4 ≤ (P : ℕ) ∧ Y ⊆ ball c r) :
    Split (linkCell P D) ((R.cls q).indicator fun _ => (1 : ℝ)) Y (thick Y) where
  inner := (R.insideSet Y).indicator fun _ => 1
  outer := (R.outsideSet q Y).indicator fun _ => 1
  inner_meas := haveI := borel_configuration (g := g) (P * D)
    measurable_const.indicator (R.isOpen_insideSet Y).measurableSet
  outer_meas := haveI := borel_configuration (g := g) (P * D)
    measurable_const.indicator (R.isOpen_outsideSet (by obtain ⟨_, _, h, _⟩ := hY; omega) q Y).measurableSet
  inner_nonneg := Set.indicator_nonneg fun _ _ => zero_le_one
  outer_nonneg := Set.indicator_nonneg fun _ _ => zero_le_one
  inner_bdd := ⟨1, Set.indicator_le_self' fun _ _ => zero_le_one⟩
  outer_bdd := ⟨1, Set.indicator_le_self' fun _ _ => zero_le_one⟩
  eq U := by
    classical
    obtain ⟨c, r, hr, hY⟩ := hY
    rw [R.cls_eq_set q hr hY]
    by_cases h1 : U ∈ R.insideSet Y <;> by_cases h2 : U ∈ R.outsideSet q Y <;> simp [Set.indicator, h1, h2]
  inner_local U V h := by
    classical
    have key : ∀ U V : Configuration g (P * D), (∀ e, linkCell P D e ∈ thick Y → U e = V e) →
        U ∈ R.insideSet Y → V ∈ R.insideSet Y := fun U V h hU b hb => by
      obtain ⟨y, hy, hyb⟩ := hb
      exact R.loc b U V (fun e he => h e (mem_thick.2 ⟨y, hy, window_close hyb he⟩)) (hU b ⟨y, hy, hyb⟩)
    have : U ∈ R.insideSet Y ↔ V ∈ R.insideSet Y := ⟨key U V h, key V U fun e he => (h e he).symm⟩
    simp [Set.indicator, this]
  outer_local U V h := by
    classical
    have key : ∀ U V : Configuration g (P * D), (∀ e, linkCell P D e ∉ Y → U e = V e) →
        U ∈ R.outsideSet q Y → V ∈ R.outsideSet q Y := fun U V h hU =>
      ⟨fun b hb => R.loc b U V (fun e he => h e fun hy => hb ⟨_, hy, he⟩) (hU.1 b hb), by
        obtain ⟨W, hW, h'⟩ := hU.2
        exact ⟨W, hW, fun e he => (h e he).symm.trans (h' e he)⟩⟩
    have : U ∈ R.outsideSet q Y ↔ V ∈ R.outsideSet q Y := ⟨key U V h, key V U fun e he => (h e he).symm⟩
    simp [Set.indicator, this]

end CellRule

/-! ## Sectors in new cells -/

/-- The Markov property of all sectors for `Q` cells in each direction, with the same inner factors. -/
structure LocalSectors.Tiled {C : WilsonFamily g} {N p : ℕ} (S : LocalSectors C N p) (Q : ℕ+) where
  split : ∀ (j : S.J) (c : Site Q) (r : ℕ), 2 * r + 4 ≤ (Q : ℕ) →
    Split (tile (C.period p) (C.denominator N) Q) (S.sector j).chi (ball c r) (thick (ball c r))
  alike : ∀ i j c r h, (split i c r h).inner = (split j c r h).inner

/-- **The sectors of a rule have the Markov property in cells of every size.** -/
def CellRule.tiled {C : WilsonFamily g} {N p : ℕ} (R : CellRule g (C.period p) (C.denominator N)) (G : Set (Configuration g (side C N p)))
    {Q : ℕ+} (hQ : (Q : ℕ) ≤ (C.period p : ℕ)) (even : 2 ∣ (C.period p : ℕ)) : (R.sectors G).Tiled Q where
  split j c r hr := Split.tile hQ (R.splitSet j.1 (by
    obtain ⟨c', h⟩ := pre_ball hQ even c hr
    exact ⟨c', _, by omega, h⟩))
  alike _ _ _ _ _ := rfl

/-- The Markov property of the density of a sector. -/
def LocalSectors.Tiled.splits {C : WilsonFamily g} {N p : ℕ} {S : LocalSectors C N p} {Q : ℕ+} (T : S.Tiled Q)
    (hQ : (Q : ℕ) ≤ (C.period p : ℕ)) (j : S.J) (c : Site Q) {r : ℕ} (h : 2 * r + 4 ≤ (Q : ℕ)) :
    Split (tile (C.period p) (C.denominator N) Q) (S.sector j).weight.toFun (ball c r) (thick (ball c r)) :=
  (T.split j c r h).mul (splitCells (tile_close hQ) (C.beta N p) (ball c r))

/-- `LocalSector.Graded` for `Q` cells in each direction. For `Q = P` it is the same (`gradedIn_self`). -/
def LocalSector.GradedIn {C : WilsonFamily g} {N p : ℕ} (S : LocalSector C N p) (Q : ℕ+) (R : ℕ) (δ c₀ B φ₀ : ℝ)
    (h : Site Q → Configuration g (side C N p) → ℝ) : Prop :=
  (∀ y, Rough (h y)) ∧ ReadsNear (tile (C.period p) (C.denominator N) Q) h ∧
    GradedContracts C.haar (tile (C.period p) (C.denominator N) Q) S.density
      (fun i : Site Q => ball i R) (fun i => thick (ball i R)) (fun i => ball i (R + 2)) h δ φ₀ ∧
    Heals C.haar (tile (C.period p) (C.denominator N) Q) S.density (fun i : Site Q => ball i R)
      (touching R) (Reaches R) h B c₀

/-- `LocalSectors.Calm` for `Q` cells in each direction. -/
def LocalSectors.CalmIn {C : WilsonFamily g} {N p : ℕ} (S : LocalSectors C N p) (Q : ℕ+)
    (h : S.J → Site Q → Configuration g (side C N p) → ℝ) (q : ℕ) (L : ℝ) : Prop :=
  ∀ i j, ∃ U V, 0 < (S.sector i).density U ∧ 0 < (S.sector j).density V ∧
    (∀ e, tile (C.period p) (C.denominator N) Q e ∈ ball 0 q → U e = V e) ∧ ∀ y, h i y U ≤ L ∧ h j y V ≤ L

theorem gradedIn_self {C : WilsonFamily g} {N p : ℕ} (S : LocalSector C N p) (R : ℕ) (δ c₀ B φ₀ : ℝ)
    (h : Site (C.period p) → Configuration g (side C N p) → ℝ) : S.GradedIn (C.period p) R δ c₀ B φ₀ h ↔ S.Graded R δ c₀ B φ₀ h := by
  unfold LocalSector.GradedIn LocalSector.Graded; rw [tile_self]

theorem calmIn_self {C : WilsonFamily g} {N p : ℕ} (S : LocalSectors C N p) (h : S.J → Site (C.period p) → Configuration g (side C N p) → ℝ)
    (q : ℕ) (L : ℝ) : S.CalmIn (C.period p) h q L ↔ S.Calm h q L := by
  unfold LocalSectors.CalmIn LocalSectors.Calm; rw [tile_self]

/-- Every set of cells has positive partition function at every configuration of a sector. The proof is that of `corePositive_rule`. -/
theorem glue_pos_rule {C : WilsonFamily g} {N p : ℕ} (R : CellRule g (C.period p) (C.denominator N)) (G : Set (Configuration g (side C N p)))
    {K : Type*} [DecidableEq K] (cell : Site (side C N p) × Axis → K) (Y : Finset K) (j : (R.sectors G).J) (U : Configuration g (side C N p))
    (hU : 0 < ((R.sectors G).sector j).density U) :
    0 < ∫ W, ((R.sectors G).sector j).density (glue cell Y U W) ∂(Measure.pi fun _ => C.haar) := by
  haveI := C.probability; haveI := C.invariantHaar
  haveI := Transfer.secondCountable_image g
  haveI := borel_configuration (g := g) (side C N p)
  set w := ((R.sectors G).sector j).weight with hw
  have hUc := (density_pos_iff R G j U).1 hU
  let Γ : Configuration g (side C N p) → Configuration g (side C N p) := fun W => glue cell Y U W
  have cΓ : Continuous Γ := continuous_pi fun e => by
    by_cases he : cell e ∈ Y
    · simpa [Γ, glue, he] using continuous_apply e
    · simpa [Γ, glue, he] using continuous_const
  have n0 : ∀ W, 0 ≤ w.toFun (Γ W) := fun W => w.nonneg _
  have int : Integrable (fun W => w.toFun (Γ W)) (Measure.pi fun _ : Site (side C N p) × Axis => C.haar) := by
    obtain ⟨M, hM⟩ := w.bdd
    exact Integrable.of_bound (w.meas.comp cΓ.measurable).aestronglyMeasurable M (Eventually.of_forall fun W => by
      rw [Real.norm_of_nonneg (n0 W)]; exact hM _)
  show 0 < ∫ W, w.toFun (Γ W) ∂(Measure.pi fun _ : Site (side C N p) × Axis => C.haar)
  rw [integral_pos_iff_support_of_nonneg n0 int]
  have op : IsOpen (Γ ⁻¹' R.cls j.1) := (R.isOpen_cls j.2.1 j.1).preimage cΓ
  refine (op.measure_pos _ ⟨U, ?_⟩).trans_le (measure_mono fun W hW => ?_)
  · show Γ U ∈ R.cls j.1
    have : Γ U = U := by funext e; simp [Γ, glue]
    rwa [this]
  · exact ((density_pos_iff R G j (Γ W)).2 hW).ne'

/-! ## One torus -/

section Torus
variable {C : WilsonFamily g} {N p : ℕ} (S : LocalSectors C N p)

/-- Relaxation in one sector, for `Q` cells. -/
theorem LocalSectors.relax_in [IsProbabilityMeasure C.haar] {R : ℕ} {Q : ℕ+} (T : S.Tiled Q) (hQ : (Q : ℕ) ≤ (C.period p : ℕ))
    (hR : 2 * R + 4 ≤ (Q : ℕ)) (j : S.J)
    (pos : ∀ (i : Site Q) U, 0 < (S.sector j).density U →
      0 < ∫ W, (S.sector j).density (glue (tile (C.period p) (C.denominator N) Q) (ball i R) U W) ∂(Measure.pi fun _ => C.haar))
    {δ c₀ B φ₀ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1) (hB : 0 < B) (hφ : 0 ≤ φ₀)
    (small : amplify R c₀ * B * φ₀ ≤ δ) {h : Site Q → Configuration g (side C N p) → ℝ}
    (gr : (S.sector j).GradedIn Q R δ c₀ B φ₀ h) : Relaxes (S.sector j).weight (fun i => T.splits hQ j i hR) (healRate δ c₀) := by
  haveI := measurableEq_image g
  obtain ⟨rough, near, h1, h2⟩ := gr
  exact graded_torus (w := (S.sector j).weight) (by omega) (fun i => T.splits hQ j i hR) pos rough near hδ hc hc1 hB hφ small h1 h2

/-- **Decay in one sector**, between the averages over two cubes of unit cells, from relaxation in `Q` cells. -/
theorem LocalSectors.decay_in [IsProbabilityMeasure C.haar] {R : ℕ} {Q : ℕ+} (T : S.Tiled Q) (hQ : (Q : ℕ) ≤ (C.period p : ℕ))
    (even : 2 ∣ (C.period p : ℕ)) (hR : 2 * R + 4 ≤ (Q : ℕ)) (j : S.J)
    {δ : ℝ} (hδ : 0 < δ) (rel : Relaxes (S.sector j).weight (fun i => T.splits hQ j i hR) δ)
    {W : Configuration g (side C N p) → ℂ} (hW : W ∈ bounded _ g.image) {a r b d : ℕ} (hr : r ≤ a)
    (ha : 2 * r + 4 ≤ (C.period p : ℕ)) (ha' : 2 * a + 1 < (C.period p : ℕ) / 2) (hb : (a + 1) * (Q : ℕ) / (C.period p : ℕ) + 1 = b)
    (hd : (Q : ℕ) / 2 = 2 * b + d)
    (hA : ReadsCells (C.period p) (C.denominator N) (ball 0 a) (early C N p W))
    (hB : ReadsCells (C.period p) (C.denominator N) (ball (timeCell _ ((C.period p : ℕ) / 2)) a) (late C N p ((C.period p : ℕ) / 2) W)) :
    ‖((S.sector j).weight.mean fun U => conj (early C N p W U) * late C N p ((C.period p : ℕ) / 2) W U) -
        conj ((S.sector j).weight.mean (early C N p W)) * (S.sector j).weight.mean (late C N p ((C.period p : ℕ) / 2) W)‖ ≤
      (‖((S.sector j).splits 0 ha).map (S.sector j).weight ⟨early C N p W, early_mem hW⟩‖ ^ 2 +
        ‖((S.sector j).splits (timeCell _ ((C.period p : ℕ) / 2)) ha).map (S.sector j).weight
          ⟨late C N p ((C.period p : ℕ) / 2) W, late_mem hW _⟩‖ ^ 2) *
      ((Real.exp δ + (2 * b + 1) ^ 4) * Real.exp (-(boxRate R δ * d))) := by
  let w := (S.sector j).weight
  set s := (C.period p : ℕ) / 2 with hs
  have hp : 2 * s ≤ (C.period p : ℕ) := by omega
  let A : Obs w := ⟨early C N p W, early_mem hW⟩
  let B : Obs w := ⟨late C N p s W, late_mem hW s⟩
  let Λ : Bool → Finset (Site (C.period p)) := fun b => ball (if b then timeCell _ s else 0) r
  have loc := local_bath (linkCell (C.period p) (C.denominator N)) w Λ (fun b => thick (Λ b))
    (fun b => subset_thick _) fun b => (S.sector j).splits _ ha
  let κ : Bool → Obs w →ₗ[ℂ] Obs w := fun b => ((S.sector j).splits (if b then timeCell _ s else 0) ha).map w
  have mono : ∀ {Y Y' : Finset (Site (C.period p))} {F : Obs w}, Y ⊆ Y' →
      F ∈ reads (linkCell (C.period p) (C.denominator N)) w Y → F ∈ reads (linkCell (C.period p) (C.denominator N)) w Y' :=
    fun hY hF U V hUV => hF U V fun e he => hUV e (hY he)
  have dis : Disjoint (ball (0 : Site (C.period p)) (a + 1)) (ball (timeCell _ s) a) := ball_disjoint ha' hp
  have rA : A ∈ reads (linkCell (C.period p) (C.denominator N)) w (ball 0 a) := hA
  have rB : B ∈ reads (linkCell (C.period p) (C.denominator N)) w (ball (timeCell _ s) a) := hB
  have grow : ∀ c : Site (C.period p), ball c a ∪ thick (ball c r) ⊆ ball c (a + 1) := fun c =>
    union_subset (ball_mono (Nat.le_succ a)) ((thick_ball _ _).trans (ball_mono (by omega)))
  have rA' : κ false A ∈ reads (linkCell (C.period p) (C.denominator N)) w (ball 0 (a + 1)) :=
    mono (grow 0) (loc.grow false _ _ rA)
  have rB' : κ true B ∈ reads (linkCell (C.period p) (C.denominator N)) w (ball (timeCell _ s) (a + 1)) :=
    mono (grow _) (loc.grow true _ _ rB)
  have cA : κ false A ∈ reads (tile (C.period p) (C.denominator N) Q) w (ball 0 b) := fun U V h => rA' U V fun e he => h e (by
    have := shareCell_shrink (Q := Q) he
    rw [shareCell_zero, hb] at this; exact this)
  have cB : κ true B ∈ reads (tile (C.period p) (C.denominator N) Q) w (ball (timeCell Q ((Q : ℕ) / 2)) b) := fun U V h => rB' U V fun e he => h e (by
    have := shareCell_shrink (Q := Q) he
    rw [shareCell_half even, hb] at this; exact this)
  have f1 : κ false B = B := loc.fix false _ _ rB
    (disjoint_of_subset_left (ball_mono (by omega)) dis).symm
  have f2 : κ true (κ false A) = κ false A := loc.fix true _ _ rA' (disjoint_of_subset_right (ball_mono hr) dis)
  have pair : ⟪A, B⟫_ℂ = ⟪κ false A, κ true B⟫_ℂ := by
    calc ⟪A, B⟫_ℂ = ⟪A, κ false B⟫_ℂ := by rw [f1]
      _ = ⟪κ false A, B⟫_ℂ := (loc.sym false A B).symm
      _ = ⟪κ true (κ false A), B⟫_ℂ := by rw [f2]
      _ = _ := loc.sym true _ _
  have mean : ∀ b (F : Obs w), w.mean (κ b F) = w.mean F := fun b F => mean_bath w (subset_thick _) _ F
  have key := ball_mixing (w := w) (fun i => T.splits hQ j i hR) hδ rel (by omega) hd cA cB
  have e : ((S.sector j).weight.mean fun U => conj (early C N p W U) * late C N p s W U) -
        conj ((S.sector j).weight.mean (early C N p W)) * (S.sector j).weight.mean (late C N p s W) =
      (w.mean fun U => conj (κ false A U) * κ true B U) - conj (w.mean (κ false A)) * w.mean (κ true B) := by
    rw [mean, mean, ← Obs.inner_eq, ← pair]; rfl
  rw [e]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  show 2 * ‖κ false A‖ * ‖κ true B‖ ≤ ‖κ false A‖ ^ 2 + ‖κ true B‖ ^ 2
  nlinarith [sq_nonneg (‖κ false A‖ - ‖κ true B‖)]

/-- **Local means agree between the sectors**, with an explicit error, for `Q` cells. The proof is that of `graded_agree`. -/
theorem LocalSectors.agree_in [IsProbabilityMeasure C.haar] {R : ℕ} {Q : ℕ+} (T : S.Tiled Q) (hQ : (Q : ℕ) ≤ (C.period p : ℕ)) (hR : 2 * R + 4 ≤ (Q : ℕ))
    (pos : ∀ j (i : Site Q) U, 0 < (S.sector j).density U →
      0 < ∫ W, (S.sector j).density (glue (tile (C.period p) (C.denominator N) Q) (ball i R) U W)
        ∂(Measure.pi fun _ => C.haar))
    {δ c₀ B φ₀ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1) (hB : 0 < B) (hφ : 0 ≤ φ₀)
    (small : amplify R c₀ * B * φ₀ ≤ δ) {h : S.J → Site Q → Configuration g (side C N p) → ℝ}
    (gr : ∀ j, (S.sector j).GradedIn Q R δ c₀ B φ₀ (h j)) {q : ℕ} {L : ℝ} (hL : 0 ≤ L) (calm : S.CalmIn Q h q L) (m : ℕ) (i j)
    {H : Configuration g (side C N p) → ℂ} (hm : Measurable H) (hH : ∀ U, ‖H U‖ ≤ 1) {Y : Finset (Site Q)}
    (hY : ∀ U V : Configuration g (side C N p),
      (∀ e, tile (C.period p) (C.denominator N) Q e ∈ Y → U e = V e) → H U = H V) :
    ‖(S.sector i).weight.mean H - (S.sector j).weight.mean H‖ ≤
      2 * (2 * Fintype.card (Site Q) * Real.exp (-(healRate δ c₀ * m)) * (1 + L / B + 1 / (1 - c₀))) +
        2 * (∑ z ∈ Y, ψfar q z) * Real.exp (growth R * m) := by
  haveI := measurableEq_image g
  have hn : (0 : ℝ) < Fintype.card (Site Q) := by exact_mod_cast Fintype.card_pos
  have er : Real.exp (-(healRate δ c₀ / Fintype.card (Site Q))) ^ (Fintype.card (Site Q) * m) =
      Real.exp (-(healRate δ c₀ * m)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  have cen : ∀ j (o : Configuration g (side C N p)), 0 < (S.sector j).density o → (∀ y, h j y o ≤ L) →
      ∀ f : Obs (S.sector j).weight, (∀ U, ‖f U‖ ≤ 1) →
        ‖(S.sector j).weight.mean f - ((avg fun i => (T.splits hQ j i hR).map (S.sector j).weight) ^
          (Fintype.card (Site Q) * m)) f o‖ ≤
          2 * Fintype.card (Site Q) * Real.exp (-(healRate δ c₀ * m)) * (1 + L / B + 1 / (1 - c₀)) :=
    fun j o ho hh f hf => by
      obtain ⟨rough, near, h1, h2⟩ := gr j
      have := graded_center (w := (S.sector j).weight) (by omega) (fun i => T.splits hQ j i hR) (pos j) rough near
        hδ hc hc1 hB hφ small h1 h2 f zero_le_one hf (Fintype.card (Site Q) * m) ho hL hh
      rwa [er, mul_one] at this
  obtain ⟨U, V, hU, hV, hUV, hh⟩ := calm i j
  exact graded_means_agree (w := (S.sector i).weight) (w' := (S.sector j).weight) (fun c => T.splits hQ i c hR)
    (fun c => T.splits hQ j c hR) (fun c => by
      show (fun U => (T.split i c R hR).inner U * _) = fun U => (T.split j c R hR).inner U * _
      rw [T.alike i j c R hR]) hUV hm hH hY m (cen i U hU fun y => (hh y).1) (cen j V hV fun y => (hh y).2)

variable {S} {G : Set (Configuration g (side C N p))}

/-- `LocalSectors.graded_estimate` with the decay inside the sectors as a hypothesis (`dec`), at the rate `E`. Same proof. -/
theorem LocalSectors.estimate_of_decay [IsProbabilityMeasure C.haar] (hG : MeasurableSet G)
    (cov : ∀ U ∈ G, ∃ j, 0 < (S.sector j).density U)
    {W : Configuration g (side C N p) → ℂ} (hW : W ∈ bounded _ g.image) {b : ℝ} (hb1 : 1 ≤ b) (hb : ∀ U, ‖W U‖ ≤ b)
    {a r s : ℕ} (hr : r ≤ a) (ha : 2 * r + 4 ≤ (C.period p : ℕ))
    (hA : ReadsCells (C.period p) (C.denominator N) (ball 0 a) (early C N p W))
    {E : ℝ} (hE0 : 0 ≤ E) (dec : ∀ j, ‖((S.sector j).weight.mean fun U => conj (early C N p W U) * late C N p s W U) -
        conj ((S.sector j).weight.mean (early C N p W)) * (S.sector j).weight.mean (late C N p s W)‖ ≤
      (‖((S.sector j).splits 0 ha).map (S.sector j).weight ⟨early C N p W, early_mem hW⟩‖ ^ 2 +
        ‖((S.sector j).splits (timeCell _ s) ha).map (S.sector j).weight ⟨late C N p s W, late_mem hW s⟩‖ ^ 2) * E)
    {t : ℝ} (ht : 0 < t) (agree : ∀ i j, ∀ H : Configuration g (side C N p) → ℂ, Measurable H → (∀ U, ‖H U‖ ≤ 1) →
      (∀ U V : Configuration g (side C N p),
        (∀ e, linkCell (C.period p) (C.denominator N) e ∈ ball 0 (a + 1) → U e = V e) → H U = H V) →
          ‖(S.sector i).weight.mean H - (S.sector j).weight.mean H‖ ≤ t ^ 2 / 2)
    {e : ℝ} (he : b ^ 2 * offCore C N p G ≤ e) (he1 : e ≤ 1) {B : ℝ}
    (s1 : ∑ j, (S.sector j).share * meanSq C.haar (S.sector j).density
      ((S.sector j).average (ball 0 r) (early C N p W)) ≤ B)
    (s2 : ∑ j, (S.sector j).share * meanSq C.haar (S.sector j).density
      ((S.sector j).average (ball (timeCell _ s) r) (late C N p s W)) ≤ B) :
    ‖(wholeSector C N p).connected s W‖ ≤
      2 * B * E + e * (4 + 3 * B) +
        2 * t * B := by
  classical
  set ζ := 1 - ∑ j, (S.sector j).share with hζ
  have hζ0 : 0 ≤ ζ := sub_nonneg.2 (S.sum_share_le univ)
  have hζ1 : ζ ≤ offCore C N p G := LocalSectors.uncovered hG cov
  have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb1
  have hbb : b ≤ b ^ 2 := by nlinarith
  have hbζ : b ^ 2 * ζ ≤ e := (mul_le_mul_of_nonneg_left hζ1 (by positivity)).trans he
  have mX := early_mem (C := C) (N := N) (p := p) hW
  have mY := late_mem (C := C) (N := N) (p := p) hW s
  have hbX : ∀ U, ‖early C N p W U‖ ≤ b := fun U => hb _
  have hbY : ∀ U, ‖late C N p s W U‖ ≤ b := fun U => hb _
  have hP := S.leftover univ (conj_mul_mem mX mY) (b := b ^ 2) fun U => by
    rw [norm_mul, RCLike.norm_conj, sq]
    exact mul_le_mul (hbX U) (hbY U) (norm_nonneg _) (zero_le_one.trans hb1)
  have hXa := S.leftover univ mX hbX
  have hXb := S.leftover univ mY hbY
  have xx : (wholeSector C N p).weight.mean (late C N p s W) = (wholeSector C N p).weight.mean (early C N p W) := by
    rw [mean_whole, mean_whole, integral_early C N p hW.1, integral_late C N p s]
  rw [xx] at hXb
  have hbζ' : b * ζ ≤ e := (mul_le_mul_of_nonneg_right hbb hζ0).trans hbζ
  let κA : ∀ j, Obs (S.sector j).weight := fun j =>
    ((S.sector j).splits 0 ha).map (S.sector j).weight ⟨early C N p W, mX⟩
  let κB : ∀ j, Obs (S.sector j).weight := fun j =>
    ((S.sector j).splits (timeCell _ s) ha).map (S.sector j).weight ⟨late C N p s W, mY⟩
  have nA : ∀ j, ‖κA j‖ ^ 2 = meanSq C.haar (S.sector j).density
      ((S.sector j).average (ball 0 r) (early C N p W)) := fun j => norm_sq_bath _ _ _
  have nB : ∀ j, ‖κB j‖ ^ 2 = meanSq C.haar (S.sector j).density
      ((S.sector j).average (ball (timeCell _ s) r) (late C N p s W)) := fun j => norm_sq_bath _ _ _
  have eA : ∀ j, (S.sector j).weight.mean (κA j) = (S.sector j).weight.mean (early C N p W) :=
    fun j => mean_bath _ (subset_thick _) _ _
  have eB : ∀ j, (S.sector j).weight.mean (κB j) = (S.sector j).weight.mean (late C N p s W) :=
    fun j => mean_bath _ (subset_thick _) _ _
  have same : ∀ i j, ((S.sector i).splits 0 ha).inner = ((S.sector j).splits 0 ha).inner := fun i j => by
    show (fun U => ((S.sector i).split 0 r ha).inner U * _) = fun U => ((S.sector j).split 0 r ha).inner U * _
    rw [S.alike i j 0 r ha]
  have readA : ∀ j, κA j ∈ reads (linkCell (C.period p) (C.denominator N)) (S.sector j).weight (ball 0 (a + 1)) :=
    fun j U V hUV => by
      have loc := local_bath (linkCell (C.period p) (C.denominator N)) (S.sector j).weight
        (fun _ : Unit => ball 0 r) (fun _ => thick (ball 0 r)) (fun _ => subset_thick _) fun _ => (S.sector j).splits 0 ha
      exact loc.grow () (ball 0 a) ⟨early C N p W, mX⟩ hA U V fun e he => hUV e
        (union_subset (ball_mono (Nat.le_succ a)) ((thick_ball _ _).trans (ball_mono (by omega))) he)
  have mB : ∀ j, ‖(S.sector j).weight.mean (late C N p s W)‖ ^ 2 ≤ ‖κB j‖ ^ 2 := fun j => by
    rw [← eB j]; exact norm_mean_sq_le _ (κB j)
  have hab : ∀ i ∈ (univ : Finset S.J), ∀ j ∈ (univ : Finset S.J),
      ‖(S.sector i).weight.mean (early C N p W) - (S.sector j).weight.mean (early C N p W)‖ *
        ‖(S.sector i).weight.mean (late C N p s W) - (S.sector j).weight.mean (late C N p s W)‖ ≤
      2 * t / 2 * (‖κA i‖ ^ 2 + ‖κA j‖ ^ 2 + (‖κB i‖ ^ 2 + ‖κB j‖ ^ 2)) := fun i _ j _ => by
    have h1 : ‖(S.sector i).weight.mean (early C N p W) - (S.sector j).weight.mean (early C N p W)‖ ^ 2 ≤
        4 * (t ^ 2 / 2) * (‖κA i‖ ^ 2 + ‖κA j‖ ^ 2) := by
      rw [← eA i, ← eA j]
      exact meanSq_agree (by positivity) (agree i j) (κA i) (κA j)
        (fun U => congrFun (((S.sector i).splits 0 ha).bath_congr _ (same i j) _) U) (readA i)
    have h2 := norm_sub_le ((S.sector i).weight.mean (late C N p s W)) ((S.sector j).weight.mean (late C N p s W))
    have h3 := mB i
    have h4 := mB j
    set x := ‖(S.sector i).weight.mean (early C N p W) - (S.sector j).weight.mean (early C N p W)‖
    set y := ‖(S.sector i).weight.mean (late C N p s W) - (S.sector j).weight.mean (late C N p s W)‖
    set u := ‖(S.sector i).weight.mean (late C N p s W)‖
    set v := ‖(S.sector j).weight.mean (late C N p s W)‖
    have y0 : 0 ≤ y := norm_nonneg _
    have h5 : y ^ 2 ≤ 2 * (‖κB i‖ ^ 2 + ‖κB j‖ ^ 2) := by
      have := pow_le_pow_left₀ y0 h2 2
      nlinarith [sq_nonneg (u - v)]
    have h6 : t ^ 2 * y ^ 2 ≤ t ^ 2 * (2 * (‖κB i‖ ^ 2 + ‖κB j‖ ^ 2)) := mul_le_mul_of_nonneg_left h5 (sq_nonneg t)
    have h7 : 2 * t * (x * y) ≤ 2 * t * (t * (‖κA i‖ ^ 2 + ‖κA j‖ ^ 2 + (‖κB i‖ ^ 2 + ‖κB j‖ ^ 2))) := by
      nlinarith [sq_nonneg (x - t * y)]
    calc x * y ≤ t * (‖κA i‖ ^ 2 + ‖κA j‖ ^ 2 + (‖κB i‖ ^ 2 + ‖κB j‖ ^ 2)) :=
          le_of_mul_le_mul_left h7 (by positivity)
      _ = _ := by ring
  have sA : ∑ j, (S.sector j).share * ‖κA j‖ ^ 2 ≤ B := by simp_rw [nA]; exact s1
  have sB : ∑ j, (S.sector j).share * ‖κB j‖ ^ 2 ≤ B := by simp_rw [nB]; exact s2
  have main := mixture_error_pair univ (fun j _ => (S.sector j).share_pos.le)
    (by rw [hζ]; ring : ∑ j, (S.sector j).share = 1 - ζ) hζ0 ((le_mul_of_one_le_left hζ0 hb2).trans hbζ) he1
    (by positivity : 0 ≤ 2 * t) (hP.trans hbζ) (hXa.trans hbζ') (hXb.trans hbζ')
    (fun j _ => by rw [← eA j]; exact norm_mean_sq_le _ (κA j)) (fun j _ => mB j) hab sA sB
  have ec : (wholeSector C N p).connected s W =
      ((wholeSector C N p).weight.mean fun U => conj (early C N p W U) * late C N p s W U) -
        conj ((wholeSector C N p).weight.mean (early C N p W)) * (wholeSector C N p).weight.mean (early C N p W) := by
    have h : (wholeSector C N p).connected s W =
        ((wholeSector C N p).weight.mean fun U => conj (early C N p W U) * late C N p s W U) -
          conj ((wholeSector C N p).weight.mean (early C N p W)) * (wholeSector C N p).weight.mean (late C N p s W) := rfl
    rw [h, xx]
  rw [ec]
  refine main.trans (add_le_add_left (add_le_add_left ?_ _) _)
  have dec' : ∀ j ∈ (univ : Finset S.J), (S.sector j).share * ‖((S.sector j).weight.mean fun U =>
      conj (early C N p W U) * late C N p s W U) - conj ((S.sector j).weight.mean (early C N p W)) *
        (S.sector j).weight.mean (late C N p s W)‖ ≤
      ((S.sector j).share * ‖κA j‖ ^ 2 + (S.sector j).share * ‖κB j‖ ^ 2) * E := fun j _ =>
    (mul_le_mul_of_nonneg_left (dec j) (S.sector j).share_pos.le).trans_eq (by ring)
  refine (sum_le_sum dec').trans ?_
  rw [← sum_mul, sum_add_distrib]
  exact mul_le_mul_of_nonneg_right (by linarith) hE0

end Torus

end YangMills.LocalBox

#print axioms YangMills.LocalBox.CellRule.tiled
#print axioms YangMills.LocalBox.LocalSectors.agree_in
#print axioms YangMills.LocalBox.LocalSectors.decay_in
#print axioms YangMills.LocalBox.LocalSectors.estimate_of_decay
