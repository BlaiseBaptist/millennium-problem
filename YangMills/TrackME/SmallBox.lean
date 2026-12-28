import YangMills.TrackX.Wilson
import YangMills.TrackG.Reduction

/-!
# Track ME, part 1: seeds from small boxes

`TrackX.purity_general` works from every `L ≥ 2`. Read at small `L`, it says that the box test may be
made on a small box, at the price of a smaller threshold: `0.0105` at `L ≥ 2`, `0.025` at `L ≥ 4`,
`0.0385` at `L ≥ 8`. This matters for a computer-assisted reference box.

Nothing here proves that any box passes at weak coupling.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackME

open YangMillsMassGap YangMills.TrackX

variable {d : ℕ} {G : G5A.UGroup d} {β : ℝ}

lemma exp_row2 : Real.exp ((1 / 500 : ℝ) + q0 + q0 / (2 : ℕ)) ≤ 188 := by
  have h3 := exp_three_upper
  have h := Real.exp_bound' (x := 0.7436666666666667) (by norm_num) (by norm_num) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have e : Real.exp ((1 / 500 : ℝ) + q0 + q0 / (2 : ℕ)) ≤
      Real.exp 3 * (Real.exp 0.7436666666666667 * Real.exp 0.7436666666666667 *
        Real.exp 0.7436666666666667) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    unfold q0; norm_num
  have h' : Real.exp 0.7436666666666667 ≤ 2.1037 := by norm_num at h ⊢; linarith
  refine e.trans ?_
  calc _ ≤ 20.085537 * (2.1037 * 2.1037 * 2.1037 : ℝ) := by gcongr
    _ ≤ 188 := by norm_num

lemma exp_row4 : Real.exp ((1 / 500 : ℝ) + q0 + q0 / (4 : ℕ)) ≤ 78.5 := by
  have h3 := exp_three_upper
  have h := Real.exp_bound' (x := 0.67975) (by norm_num) (by norm_num) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have e : Real.exp ((1 / 500 : ℝ) + q0 + q0 / (4 : ℕ)) =
      Real.exp 3 * (Real.exp 0.67975 * Real.exp 0.67975) := by
    rw [← Real.exp_add, ← Real.exp_add]; unfold q0; norm_num
  have h' : Real.exp 0.67975 ≤ 1.9736 := by norm_num at h ⊢; linarith
  rw [e]
  calc _ ≤ 20.085537 * (1.9736 * 1.9736 : ℝ) := by gcongr
    _ ≤ 78.5 := by norm_num

lemma exp_row8 : Real.exp ((1 / 500 : ℝ) + q0 + q0 / (8 : ℕ)) ≤ 50.7 := by
  have h3 := exp_three_upper
  have h := Real.exp_bound' (x := 0.92375) (by norm_num) (by norm_num) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have e : Real.exp ((1 / 500 : ℝ) + q0 + q0 / (8 : ℕ)) = Real.exp 3 * Real.exp 0.92375 := by
    rw [← Real.exp_add]; unfold q0; norm_num
  have h' : Real.exp 0.92375 ≤ 2.5188 := by norm_num at h ⊢; linarith
  rw [e]
  calc _ ≤ 20.085537 * (2.5188 : ℝ) := by gcongr
    _ ≤ 50.7 := by norm_num

/-- A row for the Wilson theory: the test at `L ≥ L0` with the threshold `thr` gives the seed at every
`k L ≥ 256`, `k ≥ 28`. -/
theorem seedAt_of_row (hβ : 0 ≤ β) {L0 L k : ℕ} {thr U : ℝ} (hL2 : 2 ≤ L0) (hL : L0 ≤ L)
    (hU : Real.exp ((1 / 500 : ℝ) + q0 + q0 / L0) ≤ U) (hthr : thr ≤ 2 / U - 2 / U ^ 2)
    (h : defect G β L ≤ thr) (hk : 28 ≤ k) (hkL : 256 ≤ k * L) : SeedAt G β (k * L) := by
  have hk' : (28 : ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨hkL, seed_at_mul (TrackA.symSpec G hβ) (by omega) (by norm_num)
    (row_base (Z := fun a b c d => R5.ZqG G β ![a, b, c, d]) (κ := 1 / 500) (by omega) hL
      (by norm_num) hU hthr h) (by omega) (by linarith)⟩

/-- Defect at most `0.0105` at some `L ≥ 2` gives the seed at `128 L`. -/
theorem seedAt_of_2 (hβ : 0 ≤ β) {L : ℕ} (hL : 2 ≤ L) (h : defect G β L ≤ 0.0105) :
    SeedAt G β (128 * L) :=
  seedAt_of_row hβ le_rfl hL exp_row2 (by norm_num) h (by norm_num) (by omega)

/-- Defect at most `0.025` at some `L ≥ 4` gives the seed at `64 L`. -/
theorem seedAt_of_4 (hβ : 0 ≤ β) {L : ℕ} (hL : 4 ≤ L) (h : defect G β L ≤ 0.025) :
    SeedAt G β (64 * L) :=
  seedAt_of_row hβ (by norm_num) hL exp_row4 (by norm_num) h (by norm_num) (by omega)

/-- Defect at most `0.0385` at some `L ≥ 8` gives the seed at `32 L`. -/
theorem seedAt_of_8 (hβ : 0 ≤ β) {L : ℕ} (hL : 8 ≤ L) (h : defect G β L ≤ 0.0385) :
    SeedAt G β (32 * L) :=
  seedAt_of_row hβ (by norm_num) hL exp_row8 (by norm_num) h (by norm_num) (by omega)

end YangMills.TrackME

#print axioms YangMills.TrackME.seedAt_of_2
#print axioms YangMills.TrackME.seedAt_of_4
#print axioms YangMills.TrackME.seedAt_of_8
