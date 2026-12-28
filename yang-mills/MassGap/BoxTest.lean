import PublicWilson

/-! The one-box test on Wilson partition functions.

If `Z(n; w) = ∑ᵢ λᵢⁿ` and `pᵢ = λᵢⁿ / Z`, then
`2 log Z(n; w) - log Z(2n; w) = -log ∑ᵢ pᵢ²`, which is small exactly when one
transfer-matrix state dominates. Definitions only; the test is not proved here. -/

noncomputable section
namespace YangMills
open MeasureTheory Filter

/-- Sites of a periodic box with side `L i` in direction `i`. -/
abbrev BoxSite (L : Axis → ℕ+) := (i : Axis) → ZMod (L i).val

abbrev BoxConfiguration (g : GaugeGroup) (L : Axis → ℕ+) := (BoxSite L × Axis) → g.image

def boxPlaquette {g : GaugeGroup} {L : Axis → ℕ+} (U : BoxConfiguration g L)
    (x : BoxSite L) (i j : Axis) : g.image :=
  U (x, i) * (U (x + Pi.single i 1, j) * ((U (x + Pi.single j 1, i))⁻¹ * (U (x, j))⁻¹))

/-- `wilsonEnergy` on a box with unequal sides. -/
def boxEnergy {g : GaugeGroup} {L : Axis → ℕ+} (U : BoxConfiguration g L) : ℝ :=
  ∑ p : BoxSite L × Directions,
    (1 - ((boxPlaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re / ((g.n + 1 : ℕ) : ℝ))

/-- On a cubic box this is the energy used by the construction. -/
theorem boxEnergy_const {g : GaugeGroup} (l : ℕ+) (U : Configuration g l) :
    boxEnergy (L := fun _ => l) U = wilsonEnergy U := rfl

def partitionFunction (g : GaugeGroup) (haar : Measure g.image) (β : ℝ)
    (L : Axis → ℕ+) : ℝ :=
  ∫ U : BoxConfiguration g L, Real.exp (-β * boxEnergy U) ∂(Measure.pi fun _ => haar)

/-- Time side `n`, transverse sides `w`. -/
def slab (n w : ℕ+) : Axis → ℕ+ := fun i => if i = timeAxis then n else w

/-- `2 log Z(n; (2n)³) - log Z(2n; (2n)³) ≤ 0.058`. -/
def BoxTest (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (n : ℕ+) : Prop :=
  2 * Real.log (partitionFunction g haar β (slab n (2 * n)))
    - Real.log (partitionFunction g haar β (slab (2 * n) (2 * n))) ≤ 0.058

/-- A box of one physical size `R` passes at arbitrarily fine spacing, at the bare
coupling belonging to each large period. -/
def WilsonFamily.BoxPasses {g : GaugeGroup} (C : WilsonFamily g) : Prop :=
  ∃ R : ℕ+, ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
    BoxTest g C.haar (C.beta N p) (R * C.denominator N)

end YangMills
