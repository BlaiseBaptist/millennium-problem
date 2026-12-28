import Comparators.Existence.Solution
import Translation.Full
import Translation.Insertions
import MassGap.FluxSectorsRare

/-! # The published family of every simple group, and `SO(3)`

`jointExistence` says that some family exists and hides which one. `witness` names it, for every simple group: it
is the family of `YM.Independent.fundedRun`. As in `CalibrationWitness.lean`, `named_witness` reads this off the
compiled proof, and the kernel checks the result like any other proof.

* `exists_powerInsertions`: for every simple group there are `B` and `C` with `Strong.Realizes B C` and
  `PowerInsertions C`.
* `SO3.massGapStrong`: the strong goal for `SO(3)` from three clauses about **one named family**. The published
  theorem is no longer a hypothesis: its compiled proof is used. The three clauses are **open**. -/

set_option autoImplicit false
namespace YangMills.PublishedInsertions
open PerturbativeMatching LocalBox

/-- The published family of a simple group, chosen by `Classical.choose` in `YM/Independent/ConstructionRun`. -/
noncomputable def lattice (g : GaugeGroup) (hg : g.IsSimple) : YM.Family g.core :=
  (YM.Independent.fundedRun (GaugeGroup.coreSimple hg) one_pos).family

/-- The same, as a Wilson family. -/
noncomputable def family (g : GaugeGroup) (hg : g.IsSimple) : WilsonFamily g := wilsonFamily (lattice g hg)

theorem lattice_makes (g : GaugeGroup) (hg : g.IsSimple) : (lattice g hg).Makes :=
  (YM.Independent.fundedRun (GaugeGroup.coreSimple hg) one_pos).makes

open Lean Meta Elab Term in
/-- Carry the proof term `e` to the goal `target`: change the motive of each case split, and at the witness ask
for the extra clause by `rfl`. As in `CalibrationWitness.lean`. -/
private partial def strengthen (target : Expr) (e : Expr) : MetaM Expr := do
  match e with
  | .mdata _ b => strengthen target b
  | .letE n t v b nondep =>
    withLetDecl n t v (nondep := nondep) fun x => do
      mkLetFVars #[x] (← strengthen target (b.instantiate1 x)) (generalizeNondepLet := false)
  | _ =>
    let args := e.getAppArgs
    match e.getAppFn.constName?, args.size with
    | some ``Exists.casesOn, 5 | some ``And.casesOn, 5 =>
      let motive ← lambdaBoundedTelescope args[2]! 1 fun x _ => mkLambdaFVars x target
      let minor ← lambdaBoundedTelescope args[4]! 2 fun x b => do
        mkLambdaFVars x (← strengthen target b)
      return mkAppN e.getAppFn #[args[0]!, args[1]!, motive, args[3]!, minor]
    | some ``Exists.intro, 4 =>
      let inner := args[3]!.getAppArgs
      unless args[3]!.isAppOfArity ``Exists.intro 4 do throwError "unexpected proof term"
      let free := args[2]!
      let run := inner[2]!
      let proof := inner[3]!
      let some (_, p) := (← whnf target).app2? ``Exists | throwError "unexpected goal"
      let some (_, q) := (← whnf (p.beta #[free])).app2? ``Exists | throwError "unexpected goal"
      let some (_, extra) := (← whnf (q.beta #[run])).and? | throwError "unexpected goal"
      let some (_, lhs, _) := extra.eq? | throwError "unexpected goal"
      let last ← mkAppM ``And.intro #[proof, ← mkExpectedTypeHint (← mkEqRefl lhs) extra]
      mkAppOptM ``Exists.intro #[none, p, free, ← mkAppOptM ``Exists.intro #[none, q, run, last]]
    | _, _ => throwError "unexpected proof term {e.getAppFn}"

open Lean Meta Elab Term in
elab "named_witness" g:term:max hg:term:max : term <= target => do
  let some value := (← getConstInfo ``YangMills.jointExistence).value? (allowOpaque := true)
    | throwError "no proof term"
  strengthen target (value.beta #[← elabTerm g none, ← elabTerm hg none])

/-- **The family in the published existence proof, for every simple group.** -/
theorem witness (g : GaugeGroup) (hg : g.IsSimple) :
    ∃ (free : Maxwell.Reference g) (run : Wilson.Construction g),
      run.Realizes free ∧ run.family = wilsonFamily
        (YM.Independent.fundedRun (GaugeGroup.coreSimple hg) one_pos).family := named_witness g hg

/-- In our definitions. -/
theorem realizes (g : GaugeGroup) (hg : g.IsSimple) :
    ∃ B : Strong.Maxwell.Reference g, Strong.Realizes B (family g hg) := by
  obtain ⟨free, run, h, e⟩ := witness g hg
  have h2 := Translation.fullRealizes h
  rw [e] at h2
  exact ⟨Translation.reference free, h2⟩

/-- **`PowerInsertions` for the published family of every simple group.** -/
theorem family_powerInsertions (g : GaugeGroup) (hg : g.IsSimple) : PowerInsertions (family g hg) :=
  powerInsertions (lattice g hg) (lattice_makes g hg)

theorem exists_powerInsertions (g : GaugeGroup) (hg : g.IsSimple) :
    ∃ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C ∧ PowerInsertions C := by
  obtain ⟨B, h⟩ := realizes g hg
  exact ⟨B, _, h, family_powerInsertions g hg⟩

/-- **The strong goal for a group doubly covered by `SU(2)`**, from three **open** clauses about its published
family. -/
theorem massGapStrongFor (g : GaugeGroup) (hg : g.IsSimple) (d : DoubleCover g) {δ : ℝ} (hδ : 0 < δ)
    (box : CoreBox (family g hg) (smallSectors (family g hg) d δ))
    (smooth : CoreSmooth (family g hg) (smallSectors (family g hg) d δ))
    (reached : RuleReached (family g hg) (fluxRule (family g hg) d.toCover)
      (fluxCore (family g hg) (d.coverAt δ))) : YangMillsMassGapStrongFor g := by
  obtain ⟨B, h⟩ := realizes g hg
  exact ⟨B, _, h.withMassGap (localDecay_of_small d hδ h.upstream box smooth reached
    (family_powerInsertions g hg))⟩

/-- The published family of `SO(3)`. -/
noncomputable def SO3.family : WilsonFamily LocalBox.SO3.group :=
  PublishedInsertions.family LocalBox.SO3.group LocalBox.SO3.isSimple

/-- **The strong goal for `SO(3)`**, from three **open** clauses about one named family. -/
theorem SO3.massGapStrong {δ : ℝ} (hδ : 0 < δ)
    (box : CoreBox SO3.family (smallSectors SO3.family LocalBox.SO3.cover δ))
    (smooth : CoreSmooth SO3.family (smallSectors SO3.family LocalBox.SO3.cover δ))
    (reached : RuleReached SO3.family (fluxRule SO3.family LocalBox.SO3.cover.toCover)
      (fluxCore SO3.family (LocalBox.SO3.cover.coverAt δ))) :
    YangMillsMassGapStrongFor LocalBox.SO3.group :=
  massGapStrongFor _ LocalBox.SO3.isSimple LocalBox.SO3.cover hδ box smooth reached

end YangMills.PublishedInsertions

#print axioms YangMills.PublishedInsertions.witness
#print axioms YangMills.PublishedInsertions.exists_powerInsertions
#print axioms YangMills.PublishedInsertions.massGapStrongFor
#print axioms YangMills.PublishedInsertions.SO3.massGapStrong
