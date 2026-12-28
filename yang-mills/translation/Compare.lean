import Lean

/-! Checks that the translated build does not change the meaning of our definitions.

    lean --run Compare.lean ORIGINAL_PATH TRANSLATED_PATH MODULE,... ROOT,... OLD=NEW,...

It loads our unmodified project and the translated one, both compiled. For every constant that a
ROOT depends on, directly or not, and that is not from Lean, Mathlib or their dependencies, it
compares the two versions after elaboration, with all implicit arguments and instances: kind,
universe parameters, type, value of a definition, and constructors of a structure. OLD=NEW is the
renaming. A theorem is compared by its statement only.

Names that Lean generates from file names are written out first. The two versions must then be the same expression (up to names of bound variables) or, failing that,
be accepted as equal by definition by Lean's kernel. The second case is reported by name.
Anything else is an error. Dependencies are compared in the same way, so equality of the parts
gives equality of the whole. -/

open Lean

def kind : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

def rename (r : List (String × String)) (n : Name) : Name :=
  n.components.foldl (init := .anonymous) fun p c => match c with
    | .str _ s => .str p ((r.lookup s).getD s)
    | .num _ k => .num p k
    | .anonymous => p

/-- Applies `f` to the names of constants. Where `inline` gives a value, the value is written out. -/
partial def renameExpr (f : Name → Name) (inline : Name → Option ConstantInfo) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => match inline n with
      | some c => some (renameExpr f inline (c.instantiateValueLevelParams! us (allowOpaque := true)))
      | none => some (.const (f n) us)
    | .proj s i b => some (.proj (f s) i (renameExpr f inline b))
    | .mdata _ b => some (renameExpr f inline b)
    | _ => none

unsafe def main (args : List String) : IO Unit := do
  let [pathA, pathB, mods, roots, renames] := args
    | throw (.userError "usage: ORIGINAL_PATH TRANSLATED_PATH MODULES ROOTS OLD=NEW,...")
  let split (s : String) (c : String) := (s.splitOn c).filter (· ≠ "")
  let r := (split renames ",").filterMap fun s => match s.splitOn "=" with
    | [a, b] => some (a, b)
    | _ => none
  let load (path : String) : IO Environment := do
    initSearchPath (← findSysroot) ((split path ":").map System.FilePath.mk)
    importModules ((split mods ",").map fun m => { module := m.toName }).toArray {}
  let A ← load pathA
  let B ← load pathB
  let project := ["PublicTheory", "PublicWilson", "ChallengeSpec", "MassGap", "YangMillsMassGap",
    "YangMills", "Translation", "Comparators"]
  let moduleOf (env : Environment) (n : Name) : Name :=
    ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!).getD .anonymous
  let mine (env : Environment) (n : Name) : Bool :=
    project.contains (moduleOf env n).getRoot.toString
  let f (n : Name) : Name := if mine A n then rename r n else n
  -- Instances and lemmas that Lean names itself, after the file they are in, are written out.
  let inline (n : Name) : Option ConstantInfo :=
    if mine A n && (B.find? (f n)).isNone then (A.find? n).filter (·.hasValue (allowOpaque := true)) else none
  let left := renameExpr f inline
  let right := renameExpr id fun _ => none
  let mut todo := (split roots ",").map String.toName
  let mut seen : NameSet := {}
  let mut same := 0
  let mut published := 0
  let mut equal := 0
  let mut bad := 0
  while true do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n || !(mine A n) then continue
    seen := seen.insert n
    let some a := A.find? n | throw (.userError s!"unknown constant {n}")
    todo := a.type.getUsedConstants.toList ++ (match a with
      | .defnInfo d => d.value.getUsedConstants.toList
      | .opaqueInfo d => d.value.getUsedConstants.toList
      | .thmInfo d => if (inline n).isSome then d.value.getUsedConstants.toList else []
      | .inductInfo d => d.ctors
      | _ => []) ++ todo
    if (inline n).isSome then
      IO.println s!"no such name in the translation, written out where used: {n}"; continue
    let some b := B.find? (f n)
      | IO.println s!"MISSING: {n}"; bad := bad + 1; continue
    if (moduleOf B (f n)).getRoot == `YangMills then published := published + 1
    unless kind a == kind b && a.levelParams == b.levelParams && mine B (f n) do
      IO.println s!"DIFFERENT KIND: {n}"; bad := bad + 1; continue
    let mut pairs := #[(left a.type, right b.type)]
    let mut shape := true
    match a, b with
    | .defnInfo x, .defnInfo y => pairs := pairs.push (left x.value, right y.value)
    | .opaqueInfo x, .opaqueInfo y => pairs := pairs.push (left x.value, right y.value)
    | .inductInfo x, .inductInfo y =>
      shape := x.numParams == y.numParams && x.numIndices == y.numIndices && x.ctors.map f == y.ctors
    | .ctorInfo x, .ctorInfo y =>
      shape := x.numParams == y.numParams && x.numFields == y.numFields && f x.induct == y.induct
    | _, _ => pure ()
    if !shape then
      IO.println s!"DIFFERENT SHAPE: {n}"; bad := bad + 1
    else if pairs.all fun (x, y) => x == y then same := same + 1
    else
      let ok := pairs.all fun (x, y) => match Kernel.isDefEq B {} x y with
        | .ok v => v
        | .error _ => false
      if ok then
        IO.println s!"equal by definition, elaborated differently: {n} ({kind a})"; equal := equal + 1
      else
        IO.println s!"DIFFERENT: {n} ({kind a})"; bad := bad + 1
  IO.println s!"{same + equal + bad} constants: {same} identical, {equal} equal by definition, {bad} different"
  IO.println s!"{published} of them are now taken from the published modules"
  if bad > 0 || same < 100 then
    IO.eprintln "FAIL: a definition changed"
    IO.Process.exit 1
  IO.println "SAME MEANING"
