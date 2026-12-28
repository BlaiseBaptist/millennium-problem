import YangMills.TrackME.Orbit

/-!
# Track OS, part 1: one-step domination with a free scale factor and a free stopping step

`TrackME.OneStep` compares a doubling with one decimation step (`b = 2`) for all `n + m + 1 ≤ A β`. To be
useful it needs `A ≥ 4` (numerically), and then it reaches weights at coupling of order one. The
numerics of `docs/tracks/OS.md` put it in doubt there. This file gives the same reduction for weaker inputs.

**Unproved inputs**, as `Prop`s, with `f_n = decW su2 b β n`:

* `StepTo b δ L₀ N`: the one-step inequality at scale factor `b`, for `n + m + 1 ≤ N β` only.
* `Terminal b ε L₀ N`: the weight at the stopping step `N β` has defect at most `ε` on the box `L₀`.

`N : ℝ → ℕ` is free. If it stops while the weight is still at a fixed weak coupling, `StepTo` is a statement
about weak coupling only, and the strong-coupling content moves to `Terminal`: one finite box, for
weights in a compact family. `su2ScalingSeed_of_stepTo`: with `TwoSpacing` they give T3.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMills.TrackF YangMills.TrackME

namespace YangMills.TrackOS

/-- **UNPROVED INPUT.** One decimation step dominates one rescaling by `b`, up to the step `N β`. -/
def StepTo (b : ℕ) (δ : ℝ) (L₀ : ℕ) (N : ℝ → ℕ) : Prop :=
  ∀ᶠ β in atTop, ∀ n m : ℕ, n + m + 1 ≤ N β →
    defectW UGroup.su2 (decW UGroup.su2 b β n) (b ^ (m + 1) * L₀) ≤
      max (defectW UGroup.su2 (decW UGroup.su2 b β (n + 1)) (b ^ m * L₀)) δ

/-- **UNPROVED INPUT.** The weight at the stopping step passes on one fixed box. -/
def Terminal (b : ℕ) (ε : ℝ) (L₀ : ℕ) (N : ℝ → ℕ) : Prop :=
  ∀ᶠ β in atTop, defectW UGroup.su2 (decW UGroup.su2 b β (N β)) L₀ ≤ ε

/-- The stopping step grows linearly: `lo β - B ≤ N β log b ≤ hi β + B`. -/
def Rate (b : ℕ) (N : ℝ → ℕ) (lo hi : ℝ) : Prop :=
  ∃ B : ℝ, ∀ᶠ β in atTop, lo * β - B ≤ N β * Real.log b ∧ N β * Real.log b ≤ hi * β + B

/-- Telescoping at any scale factor. -/
theorem telescope {W : ℕ → ℕ → ℝ} {δ : ℝ} {b L₀ N : ℕ}
    (h : ∀ n m, n + m + 1 ≤ N → W n (b ^ (m + 1) * L₀) ≤ max (W (n + 1) (b ^ m * L₀)) δ) :
    ∀ m n, n + m = N → W n (b ^ m * L₀) ≤ max (W N L₀) δ := by
  intro m
  induction m with
  | zero => rintro n rfl; simp
  | succ m ih =>
    intro n hn
    exact (h n m (by omega)).trans (max_le (ih (n + 1) (by omega)) (le_max_right _ _))

/-- The true defect at the side `b ^ N β * L₀`. -/
theorem defect_le_of_stepTo {b L₀ : ℕ} {δ ε : ℝ} {N : ℝ → ℕ} (h1 : StepTo b δ L₀ N)
    (h2 : Terminal b ε L₀ N) :
    ∀ᶠ β in atTop, defect UGroup.su2 β (b ^ N β * L₀) ≤ max ε δ := by
  filter_upwards [h1, h2] with β a1 a2
  have h := telescope (W := fun n L => defectW UGroup.su2 (decW UGroup.su2 b β n) L)
    (N := N β) a1 (N β) 0 (by omega)
  rw [← defectW_wilson]
  exact h.trans (max_le_max_right _ a2)

/-- A lossy seed from the weaker inputs. -/
theorem lossySeed_of_stepTo {b L₀ : ℕ} {δ ε lo hi s : ℝ} {N : ℝ → ℕ} (hb : 2 ≤ b) (hL₀ : 8 ≤ L₀)
    (hs : 0 < s) (hR : Rate b N lo hi) (hlo : c₀ < lo) (hhi : hi < s * c₀) (hδ : δ ≤ 0.02)
    (hε : ε ≤ 0.02) (h1 : StepTo b δ L₀ N) (h2 : Terminal b ε L₀ N) : LossySeed s := by
  obtain ⟨B, hB⟩ := hR
  have hL : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  have hL1 : (1 : ℝ) ≤ L₀ := by exact_mod_cast (by omega : 1 ≤ L₀)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  refine Eventually.frequently ?_
  filter_upwards [defect_le_of_stepTo h1 h2, hB, eventually_exp_le (M := Real.log L₀ + B) hs hhi,
    eventually_le_exp (M := B) hlo] with β hd ⟨hB1, hB2⟩ hup hdn
  have e2 : ((b ^ N β : ℕ) : ℝ) = Real.exp (N β * Real.log b) := by
    push_cast; rw [Real.exp_nat_mul, Real.exp_log hb0]
  refine ⟨b ^ N β * L₀, hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity)),
    hd.trans (max_le hε hδ), hdn.trans ?_, le_trans ?_ hup⟩
  · rw [Nat.cast_mul, e2]
    exact le_trans (Real.exp_le_exp.2 hB1) (le_mul_of_one_le_right (Real.exp_pos _).le hL1)
  · rw [Nat.cast_mul, e2, show Real.log L₀ + B + hi * β = (hi * β + B) + Real.log L₀ by ring,
      Real.exp_add, Real.exp_log hL]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hB2) hL.le

/-- **T3 from the weaker one-step inequality, a terminal box and the two-spacing comparison.**
All three inputs are open. -/
theorem su2ScalingSeed_of_stepTo {b L₀ : ℕ} {δ ε lo hi C α b' K : ℝ} {N : ℝ → ℕ} (hb : 2 ≤ b)
    (hL₀ : 8 ≤ L₀) (hC : 0 ≤ C) (hK : 0 < K) (hb' : 0 < b') (hR : Rate b N lo hi)
    (hlo : c₀ < lo) (hhi : hi < (1 + α / 4) * c₀) (hpos : 0 < hi) (hδ : δ ≤ 0.02) (hε : ε ≤ 0.02)
    (h1 : StepTo b δ L₀ N) (h2 : Terminal b ε L₀ N) (h3 : TwoSpacing C α b' K) :
    SU2ScalingSeed := by
  have hc := c₀_pos
  obtain ⟨s, hs1, hs2⟩ := exists_between ((div_lt_iff₀ hc).2 hhi)
  have hs0 : 0 < s := lt_trans (div_pos hpos hc) hs1
  exact su2ScalingSeed_of_lossy hC hK hb' (by linarith) h3
    (lossySeed_of_stepTo hb hL₀ hs0 hR hlo ((div_lt_iff₀ hc).1 hs1) hδ hε h1 h2)

/-- The inequality of Track ME is the case `b = 2`, `N β = ⌊A β⌋`. -/
theorem stepTo_of_oneStep {δ A : ℝ} {L₀ : ℕ} (hA : 0 ≤ A) (h : OneStep δ L₀ A) :
    StepTo 2 δ L₀ fun β => ⌊A * β⌋₊ := by
  filter_upwards [h, eventually_ge_atTop 0] with β h1 hβ n m hnm
  exact h1 n m ((Nat.cast_le.2 hnm).trans (Nat.floor_le (by positivity)))

/-- Stopping earlier asks for less. -/
theorem StepTo.anti {b L₀ : ℕ} {δ : ℝ} {N N' : ℝ → ℕ} (h : StepTo b δ L₀ N)
    (hN : ∀ᶠ β in atTop, N' β ≤ N β) : StepTo b δ L₀ N' := by
  filter_upwards [h, hN] with β h1 h2 n m hnm
  exact h1 n m (hnm.trans h2)

/-- **Partial result.** The one-step inequality holds at a weight so close to `1` that the box is already
trivial: `|log f| ≤ ε'` with `(2 P₁ + P₂) ε' ≤ δ`, `P` the plaquette numbers of the two boxes. This is
strong coupling at a fixed box; it has no content at weak coupling. -/
theorem step_of_small {b L : ℕ} {β δ ε' : ℝ} {n : ℕ} (hε : 0 ≤ ε')
    (h : ∀ x, |Real.log (decW UGroup.su2 b β n x)| ≤ ε')
    (hδ : (2 * nP ![L, 2 * L, 2 * L, 2 * L] + nP ![2 * L, 2 * L, 2 * L, 2 * L]) * ε' ≤ δ) (y : ℝ) :
    defectW UGroup.su2 (decW UGroup.su2 b β n) L ≤ max y δ := by
  have hc := decW_cont_pos UGroup.su2 b β n
  have h1 := abs_le.1 (abs_log_ZW_le hc.1 hc.2 hε h 1 ![L, 2 * L, 2 * L, 2 * L])
  have h2 := abs_le.1 (abs_log_ZW_le hc.1 hc.2 hε h 1 ![2 * L, 2 * L, 2 * L, 2 * L])
  refine le_max_of_le_right (le_trans ?_ hδ)
  unfold defectW E8.seed0
  linarith [h1.2, h2.1]

/-! ## The one-loop margins

On paper (docs/tracks/OS.md) one decimation step with factor `b` lowers the inverse coupling by
`(1 - b⁻²)/3` at weak coupling, and one true rescaling by `11 log b / (3π²)`. The lemmas below are the numbers
only, not the two expansions. -/

/-- `b = 2`: `1/4 < 0.2575`, and the ratio is above `0.97`. -/
theorem margin_two : (1 - 1 / 2 ^ 2) / 3 < 11 * Real.log 2 / (3 * Real.pi ^ 2) ∧
    0.97 * (11 * Real.log 2 / (3 * Real.pi ^ 2)) < (1 - 1 / 2 ^ 2) / 3 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  have hp : 0 < 3 * Real.pi ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [mul_div_assoc', div_lt_iff₀ hp]; nlinarith

/-- `b = 3`: the decimated drop is less than `3/4` of the true one, and the resulting exponent
`(27/8) log 3` lies between `c₀` and `(1 + α/4) c₀` for `α ≥ 1.55`. -/
theorem margin_three : (1 - 1 / 3 ^ 2) / 3 < 3 / 4 * (11 * Real.log 3 / (3 * Real.pi ^ 2)) ∧
    c₀ < 27 / 8 * Real.log 3 ∧ 27 / 8 * Real.log 3 < (1 + 1.55 / 4 : ℝ) * c₀ := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have h4 := Real.log_two_lt_d9
  have h3 := Real.log_two_gt_d9
  have hp : 0 < 3 * Real.pi ^ 2 := by positivity
  have e : 2 * Real.log 3 = 3 * Real.log 2 + Real.log (9 / 8) := by
    rw [show (9 / 8 : ℝ) = 3 ^ 2 / 2 ^ 3 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]; push_cast; ring
  have a1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
  have a2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
  norm_num at a1 a2
  unfold c₀
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_div_assoc', lt_div_iff₀ hp]; nlinarith
  · nlinarith
  · nlinarith

end YangMills.TrackOS

#print axioms YangMills.TrackOS.su2ScalingSeed_of_stepTo
#print axioms YangMills.TrackOS.step_of_small
#print axioms YangMills.TrackOS.margin_two
#print axioms YangMills.TrackOS.margin_three
