import YangMillsMassGap.R5_Wilson
import DobSeed

/-!
# The target (frozen: tracks must not edit this file)

`defect G β L = 2 log Z(L × (2L)³) − log Z((2L)⁴)` for Wilson lattice gauge theory.

Nothing here asserts that a target holds. They are `Prop`s, and all three are open.

The reduction from the seed to a mass gap for the continuum theory is NOT in this repository.
It is claimed, for the upstream construction, by JoseClaudioSJr/yang-mills-mass-gap-lean, whose
seed is stated along the bare couplings of that construction. `SU2ScalingSeed` is our
fixed-coupling analogue of it, and we have no Lean proof that it implies theirs.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YangMillsMassGap

/-- The rectangular defect of the Wilson theory with gauge group `G`. -/
def defect {d : ℕ} (G : G5A.UGroup d) (β : ℝ) (L : ℕ) : ℝ :=
  E8.seed0 (R5.FwG G β) L

/-- The seed at coupling `β` and scale `L`. -/
def SeedAt {d : ℕ} (G : G5A.UGroup d) (β : ℝ) (L : ℕ) : Prop :=
  256 ≤ L ∧ defect G β L ≤ 0.058

/-- **T1.** The seed at every coupling in `[0, β₁]`. -/
def SeedUpTo {d : ℕ} (G : G5A.UGroup d) (β₁ : ℝ) : Prop :=
  ∀ β, 0 ≤ β → β ≤ β₁ → ∃ L, SeedAt G β L

/-- **T2.** SU(2) has the seed at every coupling (a lattice gap for all `β`). -/
def SU2AllCouplings : Prop :=
  ∀ β, 0 ≤ β → ∃ L, SeedAt G5A.UGroup.su2 β L

/-- The two-loop length for SU(2), in lattice units, `β = 4/g²`:
`(6π²β/11)^(−51/121) · exp(3π²β/11)`. -/
def twoLoopLength (β : ℝ) : ℝ :=
  (6 * Real.pi ^ 2 * β / 11) ^ (-(51 / 121 : ℝ)) * Real.exp (3 * Real.pi ^ 2 * β / 11)

/-- **T3.** The seed at a scale bounded in physical units as `β → ∞`. -/
def SU2ScalingSeed : Prop :=
  ∃ K β₀ : ℝ, 0 < K ∧ 0 < β₀ ∧ ∀ β, β₀ ≤ β →
    ∃ L : ℕ, SeedAt G5A.UGroup.su2 β L ∧ (L : ℝ) ≤ K * twoLoopLength β

end YangMills
