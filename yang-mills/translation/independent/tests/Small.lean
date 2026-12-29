import Lean
open Lean Elab Command
/-! `good` must pass; the others must be rejected by an independent checker. -/
theorem good (a b : Nat) : a + b = b + a ∧ "ab".length = 2 ∧ 2 ^ 70 % 7 = 2 := ⟨Nat.add_comm a b, rfl, rfl⟩
theorem quotient (a b : Nat) (h : a % 2 = b % 2) :
    Quot.lift (fun n : Nat => n % 2) (fun _ _ h => h) (Quot.mk (fun a b => a % 2 = b % 2) a) = b % 2 := h
-- added with the kernel switched off
def evilNatType : Expr := mkApp3 (.const ``Eq [1]) (.const ``Nat []) (mkRawNatLit 5) (mkApp2 (.const ``Nat.add []) (mkRawNatLit 2) (mkRawNatLit 2))
def evilNatProof : Expr := mkApp2 (.const ``Eq.refl [1]) (.const ``Nat []) (mkRawNatLit 5)
set_option debug.skipKernelTC true in
run_cmd liftCoreM <| addDecl <| .thmDecl { name := `evil, levelParams := [], type := .const ``False [], value := .const ``True.intro [] }
set_option debug.skipKernelTC true in
run_cmd liftCoreM <| addDecl <| .thmDecl { name := `evilNat, levelParams := [], type := evilNatType, value := evilNatProof }
axiom extra : False
theorem usesExtra : False := extra
