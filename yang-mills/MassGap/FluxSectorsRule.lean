import MassGap.LocalBox

/-! # Sectors from a local rule, without `Joined`

A `CellRule` allows or forbids a configuration window by window, a window being `2⁴` cells. Two allowed
configurations are in the same **class** if they are joined by changes inside contractible cubes
(`2r + 4 ≤ P`) through allowed configurations. For the rule "no long monopole line" these classes are
the magnetic flux classes: a change inside such a cube cannot change a flux.

* `CellRule.split`: **every class has the Markov property at every such cube.** No homology is used:
  by definition the class of an allowed configuration can be read outside the cube;
* `CellRule.isOpen_class`, hence measurable, of positive weight if not empty;
* `CellRule.sectors`: the classes that meet a given set `G`, as `LocalSectors`.

`LocalSector` is `Sector` without the field `joined`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Finset
open YangMills.Transfer

variable {g : GaugeGroup}

/-! ## Rules and classes -/

section Rule
variable {P D : ℕ+}

/-- The `2⁴` cells with lowest corner `b`. -/
def window (b : Site P) : Finset (Site P) := {z | ∀ a, z a = b a ∨ z a = b a + 1}

theorem window_close {b y z : Site P} (hy : y ∈ window b) (hz : z ∈ window b) : z ∈ ball y 1 := by
  have hy' : ∀ a, y a = b a ∨ y a = b a + 1 := by simpa [window] using hy
  have hz' : ∀ a, z a = b a ∨ z a = b a + 1 := by simpa [window] using hz
  refine mem_ball.2 fun a => ?_
  have key : ∃ m : ℤ, m.natAbs ≤ 1 ∧ z a - y a = (m : ZMod P.val) := by
    rcases hy' a with h1 | h1 <;> rcases hz' a with h2 | h2 <;> rw [h1, h2]
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨-1, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
  obtain ⟨m, hm, h⟩ := key
  exact (cdist_le_of_eq h).trans hm

/-- An open condition for each window, which reads only the links of that window. -/
structure CellRule (g : GaugeGroup) (P D : ℕ+) where
  ok : Site P → Set (Configuration g (P * D))
  isOpen : ∀ b, IsOpen (ok b)
  loc : ∀ b U V, (∀ e, linkCell P D e ∈ window b → U e = V e) → U ∈ ok b → V ∈ ok b

namespace CellRule
variable (R : CellRule g P D)

/-- The allowed configurations. -/
def good : Set (Configuration g (P * D)) := {U | ∀ b, U ∈ R.ok b}

/-- A change inside one contractible cube, between allowed configurations. -/
def Step (U V : Configuration g (P * D)) : Prop :=
  U ∈ R.good ∧ V ∈ R.good ∧ ∃ (c : Site P) (r : ℕ), 2 * r + 4 ≤ (P : ℕ) ∧
    ∀ e, linkCell P D e ∉ ball c r → U e = V e

/-- A class of allowed configurations. -/
def cls (q : Quot R.Step) : Set (Configuration g (P * D)) := {U | U ∈ R.good ∧ Quot.mk R.Step U = q}

theorem isOpen_good : IsOpen R.good := by
  have : R.good = ⋂ b, R.ok b := by ext; simp [good]
  rw [this]; exact isOpen_iInter_of_finite R.isOpen

/-- Changing one cell inside the allowed set does not change the class. -/
theorem mk_eq_of_cell (h4 : 4 ≤ (P : ℕ)) {U V : Configuration g (P * D)} (hU : U ∈ R.good)
    (hV : V ∈ R.good) {y : Site P} (h : ∀ e, linkCell P D e ≠ y → U e = V e) :
    Quot.mk R.Step U = Quot.mk R.Step V :=
  Quot.sound ⟨hU, hV, y, 0, by omega, fun e he => h e fun hy => he (by
    rw [hy]; exact mem_ball.2 fun a => by simp [cdist])⟩

theorem isOpen_cls (h4 : 4 ≤ (P : ℕ)) (q : Quot R.Step) : IsOpen (R.cls q) := by
  classical
  rw [isOpen_pi_iff]
  rintro U ⟨hU, hq⟩
  obtain ⟨I, u, h1, h2⟩ := isOpen_pi_iff.1 R.isOpen_good U hU
  refine ⟨I, u, h1, fun V hV => ?_⟩
  have mix : ∀ Y : Finset (Site P), glue (linkCell P D) Y U V ∈ R.good := fun Y => h2 fun e he => by
    unfold glue
    split_ifs
    · exact hV e he
    · exact (h1 e he).2
  have key : ∀ Y : Finset (Site P),
      Quot.mk R.Step U = Quot.mk R.Step (glue (linkCell P D) Y U V) := fun Y => by
    induction Y using Finset.induction_on with
    | empty => congr 1
    | insert y Y _ ih =>
      refine ih.trans (R.mk_eq_of_cell h4 (mix _) (mix _) (y := y) fun e he => ?_)
      simp [glue, he]
  have hu : glue (linkCell P D) univ U V = V := by funext e; simp [glue]
  have hg := mix univ
  have hk := key univ
  rw [hu] at hg hk
  exact ⟨hg, hk ▸ hq⟩

/-- The windows that meet the cube. -/
def Meets (c : Site P) (r : ℕ) (b : Site P) : Prop := ∃ y ∈ ball c r, y ∈ window b

/-- Allowed in all windows that meet the cube. This does not mention the class. -/
def inside (c : Site P) (r : ℕ) : Set (Configuration g (P * D)) :=
  {U | ∀ b, Meets c r b → U ∈ R.ok b}

/-- Allowed in the other windows, and equal outside the cube to some member of the class. -/
def outside (q : Quot R.Step) (c : Site P) (r : ℕ) : Set (Configuration g (P * D)) :=
  {U | (∀ b, ¬ Meets c r b → U ∈ R.ok b) ∧
    ∃ V ∈ R.cls q, ∀ e, linkCell P D e ∉ ball c r → U e = V e}

theorem isOpen_inside (c : Site P) (r : ℕ) : IsOpen (R.inside c r) := by
  have : R.inside c r = ⋂ b, ⋂ (_ : Meets c r b), R.ok b := by ext; simp [inside]
  rw [this]
  exact isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun _ => R.isOpen b

theorem isOpen_outside (h4 : 4 ≤ (P : ℕ)) (q : Quot R.Step) (c : Site P) (r : ℕ) :
    IsOpen (R.outside q c r) := by
  have : R.outside q c r = (⋂ b, ⋂ (_ : ¬ Meets c r b), R.ok b) ∩
      ⋃ V ∈ R.cls q, (fun U => glue (linkCell P D) (ball c r) U V) ⁻¹' R.cls q := by
    ext U
    simp only [outside, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_preimage, exists_prop]
    refine and_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨V, hV, h⟩
      refine ⟨V, hV, ?_⟩
      have : glue (linkCell P D) (ball c r) U V = V := by
        funext e; unfold glue; split_ifs with he
        exacts [rfl, h e he]
      rwa [this]
    · rintro ⟨V, _, h⟩
      exact ⟨_, h, fun e he => by simp [glue, he]⟩
  rw [this]
  refine (isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun _ => R.isOpen b).inter
    (isOpen_biUnion fun V _ => (R.isOpen_cls h4 q).preimage (continuous_pi fun e => ?_))
  by_cases he : linkCell P D e ∈ ball c r
  · simpa [glue, he] using continuous_const
  · simpa [glue, he] using continuous_apply e

theorem cls_eq (q : Quot R.Step) (c : Site P) {r : ℕ} (hr : 2 * r + 4 ≤ (P : ℕ)) :
    R.cls q = R.inside c r ∩ R.outside q c r := by
  ext U
  constructor
  · rintro ⟨hU, hq⟩
    exact ⟨fun b _ => hU b, fun b _ => hU b, U, ⟨hU, hq⟩, fun _ _ => rfl⟩
  · rintro ⟨h1, h2, V, ⟨hV, hq⟩, h⟩
    have hU : U ∈ R.good := fun b => by
      by_cases hb : Meets c r b
      exacts [h1 b hb, h2 b hb]
    exact ⟨hU, (Quot.sound ⟨hU, hV, c, r, hr, h⟩ : Quot.mk R.Step U = _).trans hq⟩

/-- **The Markov property of a class** at every cube that does not wind around the torus. The inner
factor is the same for all classes. -/
def split (q : Quot R.Step) (c : Site P) (r : ℕ) (hr : 2 * r + 4 ≤ (P : ℕ)) :
    Split (linkCell P D) ((R.cls q).indicator fun _ => (1 : ℝ)) (ball c r) (thick (ball c r)) where
  inner := (R.inside c r).indicator fun _ => 1
  outer := (R.outside q c r).indicator fun _ => 1
  inner_meas := haveI := borel_configuration (g := g) (P * D)
    measurable_const.indicator (R.isOpen_inside c r).measurableSet
  outer_meas := haveI := borel_configuration (g := g) (P * D)
    measurable_const.indicator (R.isOpen_outside (by omega) q c r).measurableSet
  inner_nonneg := Set.indicator_nonneg fun _ _ => zero_le_one
  outer_nonneg := Set.indicator_nonneg fun _ _ => zero_le_one
  inner_bdd := ⟨1, Set.indicator_le_self' fun _ _ => zero_le_one⟩
  outer_bdd := ⟨1, Set.indicator_le_self' fun _ _ => zero_le_one⟩
  eq U := by
    classical
    rw [R.cls_eq q c hr]
    by_cases h1 : U ∈ R.inside c r <;> by_cases h2 : U ∈ R.outside q c r <;>
      simp [Set.indicator, h1, h2]
  inner_local U V h := by
    classical
    have key : ∀ U V : Configuration g (P * D), (∀ e, linkCell P D e ∈ thick (ball c r) → U e = V e) →
        U ∈ R.inside c r → V ∈ R.inside c r := fun U V h hU b hb => by
      obtain ⟨y, hy, hyb⟩ := hb
      exact R.loc b U V (fun e he => h e (mem_thick.2 ⟨y, hy, window_close hyb he⟩))
        (hU b ⟨y, hy, hyb⟩)
    have : U ∈ R.inside c r ↔ V ∈ R.inside c r :=
      ⟨key U V h, key V U fun e he => (h e he).symm⟩
    simp [Set.indicator, this]
  outer_local U V h := by
    classical
    have key : ∀ U V : Configuration g (P * D), (∀ e, linkCell P D e ∉ ball c r → U e = V e) →
        U ∈ R.outside q c r → V ∈ R.outside q c r := fun U V h hU =>
      ⟨fun b hb => R.loc b U V (fun e he => h e fun hy => hb ⟨_, hy, he⟩) (hU.1 b hb), by
        obtain ⟨W, hW, h'⟩ := hU.2
        exact ⟨W, hW, fun e he => (h e he).symm.trans (h' e he)⟩⟩
    have : U ∈ R.outside q c r ↔ V ∈ R.outside q c r :=
      ⟨key U V h, key V U fun e he => (h e he).symm⟩
    simp [Set.indicator, this]

/-- Changes of one cell in the allowed set stay in the class. -/
theorem linked_cls (h4 : 4 ≤ (P : ℕ)) {M : ℕ} {U V : Configuration g (P * D)}
    (h : ∃ path : ℕ → Configuration g (P * D), path 0 = U ∧ path M = V ∧ (∀ j, path j ∈ R.good) ∧
      ∀ j, ∃ y, ∀ e, linkCell P D e ≠ y → path j e = path (j + 1) e) {q : Quot R.Step}
    (hU : U ∈ R.cls q) : V ∈ R.cls q ∧ ∃ path : ℕ → Configuration g (P * D), path 0 = U ∧
      path M = V ∧ (∀ j, path j ∈ R.cls q) ∧
        ∀ j, ∃ y, ∀ e, linkCell P D e ≠ y → path j e = path (j + 1) e := by
  obtain ⟨path, p0, pM, pw, pj⟩ := h
  have key : ∀ j, path j ∈ R.cls q := fun j => by
    induction j with
    | zero => rw [p0]; exact hU
    | succ j ih =>
      obtain ⟨y, hy⟩ := pj j
      exact ⟨pw _, (R.mk_eq_of_cell h4 (pw j) (pw _) hy).symm.trans ih.2⟩
  exact ⟨pM ▸ key M, path, p0, pM, key, pj⟩

end CellRule
end Rule

/-! ## Sectors without `joined` -/

/-- `Sector` without the field `joined`, with values `0` and `1` only. -/
structure LocalSector (C : WilsonFamily g) (N p : ℕ) where
  chi : Configuration g (side C N p) → ℝ
  meas : Measurable chi
  sharp : ∀ U, chi U = 0 ∨ chi U = 1
  split : ∀ (c : Site (C.period p)) (r : ℕ), 2 * r + 4 ≤ (C.period p : ℕ) →
    Split (linkCell (C.period p) (C.denominator N)) chi (ball c r) (thick (ball c r))
  pos : 0 < ∫ U, chi U * boltzmann (C.beta N p) U ∂(Measure.pi fun _ => C.haar)

/-- Finitely many disjoint sectors with **the same local rule**: the inner factors agree. -/
structure LocalSectors (C : WilsonFamily g) (N p : ℕ) where
  J : Type
  [fintype : Fintype J]
  sector : J → LocalSector C N p
  disjoint : ∀ U, ∑ j, (sector j).chi U ≤ 1
  alike : ∀ i j c r h, ((sector i).split c r h).inner = ((sector j).split c r h).inner
attribute [instance] LocalSectors.fintype

section Classes
variable {C : WilsonFamily g} {N p : ℕ} (R : CellRule g (C.period p) (C.denominator N))

/-- A class that is not empty, as a sector. -/
def CellRule.sector (h4 : 4 ≤ (C.period p : ℕ)) (q : Quot R.Step) (hq : (R.cls q).Nonempty) :
    LocalSector C N p where
  chi := (R.cls q).indicator fun _ => 1
  meas := haveI := borel_configuration (g := g) (side C N p)
    measurable_const.indicator (R.isOpen_cls h4 q).measurableSet
  sharp U := by classical by_cases h : U ∈ R.cls q <;> simp [h]
  split := R.split q
  pos := by
    classical
    haveI := C.probability; haveI := C.invariantHaar
    haveI := borel_configuration (g := g) (side C N p)
    haveI := Transfer.secondCountable_image g
    have hm : MeasurableSet (R.cls q) := (R.isOpen_cls h4 q).measurableSet
    have hs : 0 < (Measure.pi fun _ : Site (side C N p) × Axis => C.haar) (R.cls q) :=
      (R.isOpen_cls h4 q).measure_pos _ hq
    have e : (fun U => (R.cls q).indicator (fun _ => (1 : ℝ)) U * boltzmann (C.beta N p) U) =
        (R.cls q).indicator (boltzmann (C.beta N p)) := by
      funext U; by_cases h : U ∈ R.cls q <;> simp [h]
    have hint : Integrable (boltzmann (g := g) (l := side C N p) (C.beta N p))
        (Measure.pi fun _ => C.haar) := by
      have := (wholeSector C N p).weight.integrable_self
      refine this.congr (Filter.Eventually.of_forall fun U => ?_)
      show (1 : ℝ) * _ = _
      rw [one_mul]
    rw [e, integral_indicator hm]
    refine (setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun U =>
      (Real.exp_pos _).le) hint.integrableOn).2 ?_
    have : Function.support (boltzmann (g := g) (l := side C N p) (C.beta N p)) = Set.univ :=
      Set.eq_univ_of_forall fun U => (Real.exp_pos _).ne'
    show 0 < (Measure.pi fun _ : Site (side C N p) × Axis => C.haar) (Function.support (boltzmann (g := g) (l := side C N p) (C.beta N p)) ∩ _)
    rwa [this, Set.univ_inter]

/-- The classes that meet `G`; none if there are infinitely many, or if the torus is too small. -/
def CellRule.Flux (G : Set (Configuration g (side C N p))) : Type :=
  {q : Quot R.Step // 4 ≤ (C.period p : ℕ) ∧ (∃ U ∈ G, U ∈ R.cls q) ∧
    Finite {q : Quot R.Step // ∃ U ∈ G, U ∈ R.cls q}}

instance (G : Set (Configuration g (side C N p))) : Finite (R.Flux G) := by
  by_cases h : Finite {q : Quot R.Step // ∃ U ∈ G, U ∈ R.cls q}
  · exact Finite.of_injective (β := {q : Quot R.Step // ∃ U ∈ G, U ∈ R.cls q})
      (fun q => ⟨q.1, q.2.2.1⟩) fun a b hab => Subtype.ext (by
        have := congrArg (fun x : {q : Quot R.Step // ∃ U ∈ G, U ∈ R.cls q} => x.1) hab
        exact this)
  · haveI : IsEmpty (R.Flux G) := ⟨fun q => h q.2.2.2⟩
    infer_instance

/-- **The sectors of a rule**: the classes that meet `G`. -/
def CellRule.sectors (G : Set (Configuration g (side C N p))) : LocalSectors C N p where
  J := R.Flux G
  fintype := Fintype.ofFinite _
  sector q := R.sector q.2.1 q.1 (q.2.2.1.imp fun _ h => h.2)
  disjoint U := by
    classical
    letI : Fintype (R.Flux G) := Fintype.ofFinite _
    by_cases h : ∃ q : R.Flux G, U ∈ R.cls q.1
    · obtain ⟨q, hq⟩ := h
      rw [Finset.sum_eq_single q]
      · show (R.cls q.1).indicator (fun _ => (1 : ℝ)) U ≤ 1
        simp [hq]
      · intro q' _ hne
        have : U ∉ R.cls q'.1 := fun h' => hne (Subtype.ext (h'.2.symm.trans hq.2))
        show (R.cls q'.1).indicator (fun _ => (1 : ℝ)) U = 0
        simp [this]
      · intro h'; exact absurd (mem_univ _) h'
    · push Not at h
      refine (Finset.sum_nonpos fun q _ => ?_).trans zero_le_one
      show (R.cls q.1).indicator (fun _ => (1 : ℝ)) U ≤ 0
      simp [h q]
  alike _ _ _ _ _ := rfl

end Classes

end YangMills.LocalBox

#print axioms YangMills.LocalBox.CellRule.split
#print axioms YangMills.LocalBox.CellRule.sectors
