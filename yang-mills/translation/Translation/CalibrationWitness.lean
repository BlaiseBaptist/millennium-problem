import Comparators.Existence.Solution
import Translation.Calibration

/-! # The missing statements, asked of the published witness itself

`jointExistence` says that some family exists and hides which one. Its proof uses the family of
`YM.Independent.fundedRun`. `witness_term` below reads that off the compiled proof: it takes the
proof term of `jointExistence`, puts the stronger statement in place of the old one, and adds
`rfl` at the end. The kernel checks the result like any other proof, so nothing about the
elaborator has to be trusted.

**Calibration is not proved.** `exists_calibrated_of_missing` has two hypotheses, and neither is
proved here or in the published source. -/

set_option autoImplicit false
namespace YangMills.CouplingLaw
open PerturbativeMatching

/-- The published run for SU(2), chosen by `Classical.choose` in `YM/Independent/ConstructionRun`. -/
noncomputable def witnessRun : YM.PhysicalNext.Repeat.Legato.Run SU2.core :=
  YM.Independent.fundedRun (GaugeGroup.coreSimple Sanity.SU2_isSimple) one_pos

open Lean Meta Elab Term in
/-- Carry the proof term `e` to the goal `target`: change the motive of each case split, and at
the witness ask for the extra clause by `rfl`. -/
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
elab "witness_term" : term <= target => do
  let some value := (← getConstInfo ``YangMills.jointExistence).value? (allowOpaque := true)
    | throwError "no proof term"
  let simple ← mkConstWithFreshMVarLevels ``Sanity.SU2_isSimple
  strengthen target (value.beta #[mkConst ``Sanity.SU2, simple])

/-- **The family in the published existence proof is that of `witnessRun`.** -/
theorem published_witness : ∃ (free : Maxwell.Reference SU2) (run : Wilson.Construction SU2),
    run.Realizes free ∧ run.family = wilsonFamily witnessRun.family := witness_term

/-- In our definitions. -/
theorem witness_realizes :
    ∃ B : Strong.Maxwell.Reference SU2, Strong.Realizes B (wilsonFamily witnessRun.family) := by
  obtain ⟨free, run, h, e⟩ := published_witness
  exact ⟨Translation.reference free, e ▸ Translation.fullRealizes h⟩

/-- For the published family, calibration is a bounded sum of step errors. -/
theorem witness_calibrated_iff :
    (wilsonFamily witnessRun.family).Calibrated twoLoopLength ↔
      ∃ E : ℝ, ∀ᶠ p : ℕ in Filter.atTop, ∃ᶠ N : ℕ in Filter.atTop,
        excess witnessRun.family N p ≤ E :=
  calibrated_iff_excess witnessRun.family witnessRun.makes

/-- **A calibrated published family, from the two missing statements about its couplings.**
`one` and `two` are not proved. -/
theorem exists_calibrated_of_missing (one : OneLoopConstant witnessRun)
    (two : TwoLoopRemainder witnessRun) :
    ∃ (B : Strong.Maxwell.Reference SU2) (C : WilsonFamily SU2),
      Strong.Realizes B C ∧ C.Calibrated twoLoopLength := by
  obtain ⟨B, h⟩ := witness_realizes
  exact ⟨B, _, h, calibrated_of_missing witnessRun one two⟩

end YangMills.CouplingLaw
