import YangMills.TrackTD.Budget
import YangMills.TrackTD.Tune

/-!
# Track TD, part 3: the one-step inequality and the end of the flow

EXCERPT. Copied unchanged from `YangMills/TrackTD/Main.lean` of the lattice project: `plaq`, `endWidth`, `StepAt` and
three lemmas. The orbit and its schedule are not copied: `MassGap/TunedAlong.lean` uses another schedule.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMills.TrackF
  YangMills.TrackME

namespace YangMills.TrackTD

variable {d : ℕ}

/-- Plaquette count entering the defect of the box `L₀`. -/
def plaq (L₀ : ℕ) : ℝ :=
  2 * nP ![L₀, 2 * L₀, 2 * L₀, 2 * L₀] + nP ![2 * L₀, 2 * L₀, 2 * L₀, 2 * L₀]

/-- A width at which the box `L₀` passes trivially. -/
def endWidth (L₀ : ℕ) : ℝ := 0.0385 / (Real.pi ^ 2 * (plaq L₀ + 1))

/-- **One step for one weight `g`, one target width `κ'` and one pair of boxes.** -/
def StepAt (G : UGroup d) (T : MaxTorus G.carrier) (δ : ℝ) (g : G.carrier → ℝ) (κ' : ℝ) (L : ℕ) :
    Prop := defectW G g (2 * L) ≤ max (defectW G (tune (haarG G) T g κ') L) δ

theorem plaq_nonneg (L₀ : ℕ) : 0 ≤ plaq L₀ := by
  have := nP_nonneg ![L₀, 2 * L₀, 2 * L₀, 2 * L₀]
  have := nP_nonneg ![2 * L₀, 2 * L₀, 2 * L₀, 2 * L₀]
  unfold plaq; positivity

theorem endWidth_pos (L₀ : ℕ) : 0 < endWidth L₀ := by
  have := plaq_nonneg L₀
  unfold endWidth; positivity

theorem endWidth_lt_one (L₀ : ℕ) : endWidth L₀ < 1 := by
  have h := plaq_nonneg L₀
  have hp := Real.pi_gt_three
  unfold endWidth
  rw [div_lt_one (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg Real.pi) h]

end YangMills.TrackTD
