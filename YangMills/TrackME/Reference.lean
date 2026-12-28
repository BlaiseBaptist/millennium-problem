import YangMills.TrackME.SmallBox
import YangMills.TrackBE.Real

/-!
# Track ME, part 2: one fine reference box, and why a lossy exponent is enough

`ξ β = twoLoopLength β`. **Unproved inputs**, as `Prop`s:

* `TwoSpacing C α b K`: a box of side `L ≥ ξ βr` at a reference coupling `βr ≥ b` bounds, at every finer
  coupling `β ≥ βr`, the defect of some box of comparable physical size, up to the error
  `C (L/ξ βr)⁴ (ξ βr)^(-α)`. This is an ultraviolet statement: it does not say that any box passes.
  It is one-sided, so that `L'` may be rounded up, and it is restricted to `L ≥ ξ βr`, since smaller
  boxes have lattice errors of order `L^(-2)`, which `(ξ βr)^(-α)` would not cover.
* `LossySeed s`: at arbitrarily large couplings some box of side `max 8 ξ ≤ L ≤ ξ^s` has defect `≤ 0.02`.
  For `s > 1` this is weaker than a seed at the physical scale.

`su2ScalingSeed_of_lossy`: `TwoSpacing` and `LossySeed s` with `4 (s - 1) < α` give T3.
With `α` near `2` this allows `s` up to `3/2`. The idea that the exponent may be off by `3/2` is
taken from the public notes of arhancanli (yang-mills-mass-gap, paper, Form 2); the Lean is ours.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology YangMillsMassGap YangMillsMassGap.G5A

namespace YangMills.TrackME

/-- **UNPROVED INPUT (ultraviolet).** Comparison of two lattice spacings at equal physical size. -/
def TwoSpacing (C α b K : ℝ) : Prop :=
  ∀ βr, b ≤ βr → ∀ L : ℕ, 8 ≤ L → twoLoopLength βr ≤ L → ∀ β, βr ≤ β → ∃ L' : ℕ, L ≤ L' ∧
    (L' : ℝ) ≤ K * (L / twoLoopLength βr) * twoLoopLength β ∧
    defect UGroup.su2 β L' ≤ defect UGroup.su2 βr L +
      C * (L / twoLoopLength βr) ^ (4 : ℝ) * twoLoopLength βr ^ (-α)

/-- **UNPROVED INPUT (infrared).** At arbitrarily large couplings a box of side at most `ξ^s` passes. -/
def LossySeed (s : ℝ) : Prop :=
  ∃ᶠ β in atTop, ∃ L : ℕ, 8 ≤ L ∧ defect UGroup.su2 β L ≤ 0.02 ∧
    twoLoopLength β ≤ L ∧ (L : ℝ) ≤ twoLoopLength β ^ s

theorem twoLoopLength_pos {β : ℝ} (hβ : 0 < β) : 0 < twoLoopLength β := by
  unfold twoLoopLength; positivity

/-- **One reference box gives T3.** A single coupling and a single box, with room for the
comparison error. -/
theorem su2ScalingSeed_of_oneBox {C α b K βr : ℝ} {L : ℕ} (hK : 0 < K) (hb : 0 < b)
    (h2 : TwoSpacing C α b K) (hβr : b ≤ βr) (hL : 8 ≤ L)
    (hξL : twoLoopLength βr ≤ L)
    (hbox : defect UGroup.su2 βr L +
      C * (L / twoLoopLength βr) ^ (4 : ℝ) * twoLoopLength βr ^ (-α) ≤ 0.0385) :
    SU2ScalingSeed := by
  have hr : 0 < βr := hb.trans_le hβr
  have hξ := twoLoopLength_pos hr
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨32 * (K * (L / twoLoopLength βr)), βr, by positivity, hr, fun β hβ => ?_⟩
  obtain ⟨L', hLL, hup, hd⟩ := h2 βr hβr L hL hξL β hβ
  refine ⟨32 * L', seedAt_of_8 (hr.le.trans hβ) (hL.trans hLL) ?_, ?_⟩
  · exact hd.trans hbox
  · push_cast; nlinarith

theorem tendsto_twoLoopLength : Tendsto twoLoopLength atTop atTop := by
  have hc : (0 : ℝ) < 6 * Real.pi ^ 2 / 11 := by positivity
  have h := (tendsto_exp_mul_div_rpow_atTop (51 / 121) (1 / 2) (by norm_num)).comp
    (tendsto_id.const_mul_atTop hc)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  have hp : 0 < 6 * Real.pi ^ 2 / 11 * β := by positivity
  simp only [Function.comp, id, twoLoopLength]
  rw [show 6 * Real.pi ^ 2 * β / 11 = 6 * Real.pi ^ 2 / 11 * β by ring, Real.rpow_neg hp.le,
    show 1 / 2 * (6 * Real.pi ^ 2 / 11 * β) = 3 * Real.pi ^ 2 * β / 11 by ring]
  field_simp

/-- **T3 from the two-spacing comparison and a lossy seed**, if `4 (s - 1) < α`. -/
theorem su2ScalingSeed_of_lossy {C α b K s : ℝ} (hC : 0 ≤ C) (hK : 0 < K) (hb : 0 < b)
    (hs : 4 * (s - 1) < α) (h2 : TwoSpacing C α b K) (hl : LossySeed s) : SU2ScalingSeed := by
  have hlim : Tendsto (fun β => C * twoLoopLength β ^ (-(α - 4 * (s - 1)))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (sub_pos.2 hs)).comp tendsto_twoLoopLength).const_mul C
  obtain ⟨β, ⟨L, hL, hd, hξL, hLs⟩, hsmall, hβ⟩ := (hl.and_eventually
    ((hlim.eventually_le_const (show (0 : ℝ) < 0.0185 by norm_num)).and
      (eventually_ge_atTop b))).exists
  have hξ := twoLoopLength_pos (hb.trans_le hβ)
  refine su2ScalingSeed_of_oneBox hK hb h2 hβ hL hξL ?_
  have h1 : (L / twoLoopLength β : ℝ) ≤ twoLoopLength β ^ (s - 1) := by
    rw [Real.rpow_sub_one hξ.ne']; gcongr
  have h3 : (L / twoLoopLength β : ℝ) ^ (4 : ℝ) ≤ twoLoopLength β ^ (4 * (s - 1)) := by
    rw [mul_comm, Real.rpow_mul hξ.le]
    exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h4 : C * (L / twoLoopLength β) ^ (4 : ℝ) * twoLoopLength β ^ (-α) ≤
      C * twoLoopLength β ^ (-(α - 4 * (s - 1))) := by
    rw [show -(α - 4 * (s - 1)) = 4 * (s - 1) + -α by ring, Real.rpow_add hξ, ← mul_assoc]
    gcongr
  linarith

end YangMills.TrackME

#print axioms YangMills.TrackME.su2ScalingSeed_of_oneBox
#print axioms YangMills.TrackME.su2ScalingSeed_of_lossy
