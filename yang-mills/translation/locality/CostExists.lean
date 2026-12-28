import Comparators.Existence.Solution
import CostOwn

/-! # The published existence proof for a run of our own choice

The proof of `YangMills.jointExistence` picks one run and then only uses its `Pillars` and that it is `Funded`.
`for_any_run` reads this off the compiled proof: it takes the proof term, puts any run with these two properties in the
place of the chosen one, and adds `rfl` for the family. The kernel checks the result like any other proof. -/

set_option autoImplicit false
set_option maxRecDepth 8192
namespace YangMills.Locality.Source
open YM.PhysicalNext.Repeat.Legato YM.PhysicalNext.Repeat.Daisy.Charity.RG12

/-- What the published proof uses of its run. -/
def Usable {G : YM.Gauge} (R : Run G) : Prop :=
  ∃ (T : Campaign R) (_ : Campaign.Pillars R T), R.family.path.levels.clock.kernel.penalty = 1 ∧
    R2I.Funded (garment10 G) R T ∧ YM.Integration.ActualRunNativeComponentRecipe.Attached R

open Lean Meta Elab Term

/-- Replace the chosen run by `R` and its specification by `h`. -/
private def exchange (R h : Expr) (e : Expr) : Expr :=
  e.replace fun t =>
    if t.isAppOf ``YM.Independent.fundedRun then some R
    else if t.isAppOf ``Exists.choose && (t.getAppArgs.any (·.isAppOf ``YM.Independent.constructionRun)) then some R
    else if t.isAppOf ``Exists.choose_spec && (t.getAppArgs.any (·.isAppOf ``YM.Independent.constructionRun)) then some h
    else none

/-- Carry the proof term to the stronger goal: change the motive of each case split, and at the witness ask for the
extra clause by `rfl`. -/
private partial def strengthen (target : Expr) (e : Expr) : MetaM Expr := do
  match e with
  | .mdata _ b => strengthen target b
  | .letE _ _ v b _ => strengthen target (b.instantiate1 v)
  | _ =>
    let args := e.getAppArgs
    match e.getAppFn.constName?, args.size with
    | some ``Exists.casesOn, 5 | some ``And.casesOn, 5 =>
      let motive ← lambdaBoundedTelescope args[2]! 1 fun x _ => mkLambdaFVars x target
      let minor ← lambdaBoundedTelescope args[4]! 2 fun x b => do mkLambdaFVars x (← strengthen target b)
      return mkAppN e.getAppFn #[args[0]!, args[1]!, motive, args[3]!, minor]
    | some ``Exists.intro, 4 =>
      let inner := args[3]!.getAppArgs
      unless args[3]!.isAppOfArity ``Exists.intro 4 do throwError "unexpected proof term"
      let some (_, p) := (← whnf target).app2? ``Exists | throwError "unexpected goal"
      let some (_, q) := (← whnf (p.beta #[args[2]!])).app2? ``Exists | throwError "unexpected goal"
      let some (_, extra) := (← whnf (q.beta #[inner[2]!])).and? | throwError "unexpected goal"
      let some (_, lhs, _) := extra.eq? | throwError "unexpected goal"
      let last ← mkAppM ``And.intro #[inner[3]!, ← mkExpectedTypeHint (← mkEqRefl lhs) extra]
      mkAppOptM ``Exists.intro #[none, p, args[2]!, ← mkAppOptM ``Exists.intro #[none, q, inner[2]!, last]]
    | _, _ => throwError "unexpected proof term {e.getAppFn}"

elab "exchanged_term " g:term:max s:term:max R:term:max h:term:max : term <= target => do
  let some value := (← getConstInfo ``YangMills.jointExistence).value? (allowOpaque := true)
    | throwError "no proof term"
  let g ← elabTerm g none
  let s ← elabTerm s none
  let R ← elabTerm R none
  let h ← elabTerm h none
  strengthen target (exchange R h (value.beta #[g, s]))

/-- **The published existence theorem for any usable run**, with the family of that run. -/
theorem for_any_run (g : YangMills.GaugeGroup) (simple : g.IsSimple) (R : Run g.core) (h : Usable R) :
    ∃ (free : YangMills.Maxwell.Reference g) (run : YangMills.Wilson.Construction g),
      run.Realizes free ∧ run.family = YangMills.wilsonFamily R.family := exchanged_term g simple R h

/-- **One family for both.** For every simple group there is a run whose family is realized as in the published theorem
and whose constants grow slowly, so that `priced_cost` applies. -/
theorem priced_family (g : YangMills.GaugeGroup) (simple : g.IsSimple) :
    ∃ R : Run g.core, Priced R ∧ ∃ (free : YangMills.Maxwell.Reference g) (run : YangMills.Wilson.Construction g),
      run.Realizes free ∧ run.family = YangMills.wilsonFamily R.family := by
  obtain ⟨R, T, W, hp, hf, ha, h⟩ := own_run (GaugeGroup.coreSimple simple) one_pos
  exact ⟨R, h, for_any_run g simple R ⟨T, W, hp, hf, ha⟩⟩

end YangMills.Locality.Source

#print axioms YangMills.Locality.Source.for_any_run
#print axioms YangMills.Locality.Source.priced_family
