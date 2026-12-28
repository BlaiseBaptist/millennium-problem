import YangMills.TrackZ.ScaleSum
import YangMills.TrackI.Derivative

/-!
# Track Z: the scale bound as an inequality between plaquette expectations

`TrackI.plaqDiff G L β = Σ_o (P_{(2L)⁴}(o) − P_{L×(2L)³}(o))`, the sum over the six orientations of
the difference of the mean plaquette `⟨1 − Re tr U_p / d⟩` between the two boxes of the defect.
By Track I, `∂_β defect(β, L) = 16 L⁴ plaqDiff G L β` for `β ≥ 0`.

* `IsCritical.plaquette_shift`: what the plaquette shift must do near a critical coupling.
* `su2AllCouplings_of_plaquetteBound`: **the one conditional theorem.** Its hypothesis
  `PlaquetteBound su2` is not proved; see `docs/tracks/Z.md` under "Assumes".
-/

set_option autoImplicit false

noncomputable section

open YangMillsMassGap Set
open YangMills.TrackB

namespace YangMills.TrackZ

variable {d : ℕ} (G : G5A.UGroup d)

theorem deriv_defect_eq (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) :
    deriv (fun b => defect G b L) β = 16 * (L : ℝ) ^ 4 * TrackI.plaqDiff G L β :=
  (TrackI.hasDerivAt_defect hβ).deriv

/-- **The missing inequality.** On each `[0, B]` there are `C` and `L₁` with, for all `L ≥ L₁`,
`16 (2L)⁴ · plaqDiff(2L) ≤ C · (defect(L) + defect(2L))`: the finite-size shift of the mean
plaquette at scale `2L`, times the volume, is bounded by the defects at scales `L` and `2L`. -/
def PlaquetteBound : Prop :=
  ∀ B : ℝ, ∃ (C : ℝ) (L₁ : ℕ), ∀ β, 0 ≤ β → β ≤ B → ∀ L, L₁ ≤ L → ∀ [NeZero (2 * L)],
    16 * ((2 * L : ℕ) : ℝ) ^ 4 * TrackI.plaqDiff G (2 * L) β
      ≤ C * (defect G β L + defect G β (2 * L))

theorem scaleBound_of_plaquetteBound (h : PlaquetteBound G) : ScaleBound G := by
  intro B
  obtain ⟨C, L₁, hC⟩ := h B
  refine ⟨C, max L₁ 1, fun β h0 hB L hL => ?_⟩
  haveI : NeZero (2 * L) := ⟨by have := le_max_right L₁ 1; omega⟩
  rw [deriv_defect_eq G (2 * L) h0]
  exact hC β h0 hB L ((le_max_left _ _).trans hL)

variable {G}

/-- Near a critical coupling the plaquette shift is not bounded by the defects: for each
`β₀ < βc`, `C` and `L₁` there are `β ∈ [β₀, βc]` and `L ≥ max L₁ 1` with
`16 (2L)⁴ · plaqDiff(2L) > C · (defect(L) + defect(2L))`. -/
theorem IsCritical.plaquette_shift {βc : ℝ} (h : IsCritical G βc) {β₀ : ℝ} (h0 : 0 ≤ β₀)
    (hlt : β₀ < βc) (C : ℝ) (L₁ : ℕ) :
    ∃ β ∈ Icc β₀ βc, ∃ L, L₁ ≤ L ∧ ∃ _ : NeZero (2 * L),
      C * (defect G β L + defect G β (2 * L))
        < 16 * ((2 * L : ℕ) : ℝ) ^ 4 * TrackI.plaqDiff G (2 * L) β := by
  obtain ⟨β, hβ, L, hL, hd⟩ := IsCritical.scale_derivative h h0 hlt C (max L₁ 1)
  haveI : NeZero (2 * L) := ⟨by have := le_max_right L₁ 1; omega⟩
  refine ⟨β, hβ, L, (le_max_left _ _).trans hL, inferInstance, ?_⟩
  rwa [deriv_defect_eq G (2 * L) (h0.trans hβ.1)] at hd

/-- **Conditional theorem: the plaquette bound for SU(2) implies T2.** -/
theorem su2AllCouplings_of_plaquetteBound (h : PlaquetteBound G5A.UGroup.su2) :
    SU2AllCouplings :=
  allCouplings_of_scaleBound _ (scaleBound_of_plaquetteBound _ h)

end YangMills.TrackZ

#print axioms YangMills.TrackZ.IsCritical.plaquette_shift
#print axioms YangMills.TrackZ.su2AllCouplings_of_plaquetteBound
