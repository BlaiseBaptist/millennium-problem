import YangMills.TrackWC.Compare
import YangMills.TrackOS.Loss

/-!
# Track WC, part 25: the step inequality at fixed boxes and weak coupling

For a fixed number of steps and fixed boxes, and `β → ∞`:

* `step_limit`: `D(f_n, b L) - D(f_n', L) → hS (b L) - hS L`, for every `b ≥ 2`, `n`, `n'`, `L ≥ 1`.
* `step_bounded`: the step inequality `D(f_n, b^(m+1) L₀) < D(f_(n+1), b^m L₀)`, strict and without `δ`, for all
  `n, m ≤ K`, `β ≥ β₀(K, L₀)`. For `b = 2, 3` and `L₀ ≥ 8`; for the other `b` when `Big b L₀`.
* `stepTo_bounded`: `StepTo b δ L₀ N` for every bounded `N`.

**What this does not give**: `β₀` depends on `K`. T3 needs `n` and `m` up to order `β`, that is boxes up to the
correlation length. The argument uses only the Gaussian fluctuations and the constant modes. It says nothing about
confinement.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMills.TrackD YangMills.TrackF YangMills.TrackOS

namespace YangMills.TrackWC

/-- **The limit of one step** at fixed boxes, for the decimated weights. -/
theorem step_limit {b : ℕ} (hb : 2 ≤ b) (a n n' L : ℕ) [NeZero a] [NeZero L] [NeZero (a * L)] :
    Tendsto (fun β => defectW UGroup.su2 (decW UGroup.su2 b β n) (a * L) -
      defectW UGroup.su2 (decW UGroup.su2 b β n') L) atTop (𝓝 (hS (a * L) - hS L)) := by
  have h1 := (AW_decW hb n).defect (a * L)
  have h2 := (AW_decW hb n').defect L
  have h := (h1.sub h2).add (Dz_limit (b := a) (L := L))
  rw [sub_zero, zero_add] at h
  refine h.congr fun β => ?_
  ring

/-- Boxes for which the constant decreases under the scale factor `b`. -/
def Dec (b L₀ : ℕ) : Prop := ∀ L : ℕ, L₀ ≤ L → ∀ (_ : NeZero L) (_ : NeZero (b * L)), hS (b * L) < hS L

theorem dec_two : Dec 2 8 := fun _ h _ _ => hS_two h
theorem dec_three : Dec 3 8 := fun _ h _ _ => hS_three h

/-- A size that is enough for a general scale factor. -/
def Big (b L₀ : ℕ) : Prop := 8 ≤ L₀ ∧ 192 * (b : ℝ) ^ 3 * (L₀ : ℝ) ^ 5 < 6 ^ (L₀ - 1)

theorem dec_big {b L₀ : ℕ} (hb : 2 ≤ b) (h : Big b L₀) : Dec b L₀ := fun L hL _ _ => by
  refine hS_lt hb (by have := h.1; omega) ?_
  have ha : (0 : ℝ) ≤ 192 * (b : ℝ) ^ 3 := by positivity
  induction L, hL using Nat.le_induction with
  | base => exact h.2
  | succ n hn ih =>
    have hn0 : NeZero n := ⟨by have := h.1; omega⟩
    have hbn : NeZero (b * n) := ⟨Nat.mul_ne_zero (by omega) hn0.ne⟩
    have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast h.1.trans hn
    have h1 : ((n + 1 : ℕ) : ℝ) ^ 5 ≤ 6 * (n : ℝ) ^ 5 := by
      have : ((n + 1 : ℕ) : ℝ) ≤ 9 / 8 * n := by push_cast; linarith
      calc _ ≤ (9 / 8 * (n : ℝ)) ^ 5 := pow_le_pow_left₀ (by positivity) this 5
        _ = (9 / 8) ^ 5 * (n : ℝ) ^ 5 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have e : n + 1 - 1 = (n - 1) + 1 := by have := h.1; omega
    rw [e, pow_succ]
    calc _ ≤ 192 * (b : ℝ) ^ 3 * (6 * (n : ℝ) ^ 5) := mul_le_mul_of_nonneg_left h1 ha
      _ = 192 * (b : ℝ) ^ 3 * (n : ℝ) ^ 5 * 6 := by ring
      _ < _ := mul_lt_mul_of_pos_right (ih hn0 hbn) (by norm_num)

/-- Products of admissible scale factors. -/
theorem Dec.mul {a b L₀ : ℕ} (hb : 1 ≤ b) (ha : 1 ≤ a) (h1 : Dec a L₀) (h2 : Dec b L₀) : Dec (a * b) L₀ :=
  fun L hL h3 h4 => by
    have h5 : NeZero (b * L) := ⟨Nat.mul_ne_zero (by omega) h3.ne⟩
    have h6 : NeZero (a * (b * L)) := ⟨Nat.mul_ne_zero (by omega) h5.ne⟩
    have h7 : L₀ ≤ b * L := hL.trans (Nat.le_mul_of_pos_left L hb)
    have h8 := (h1 (b * L) h7 h5 h6).trans (h2 L hL h3 h5)
    have e : a * b * L = a * (b * L) := mul_assoc a b L
    simp only [e]
    exact h8

theorem Dec.pow {b L₀ : ℕ} (hb : 1 ≤ b) (h : Dec b L₀) (k : ℕ) : Dec (b ^ (k + 1)) L₀ := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ]; exact ih.mul hb (Nat.one_le_pow _ _ hb) h

/-- **The step inequality at bounded `n`, `m`**, also with losses `k ≤ K`: strict, and without `δ`. -/
theorem step_loss_bounded {b L₀ : ℕ} (hb : 2 ≤ b) (hL₀ : 1 ≤ L₀) (h : Dec b L₀) (K : ℕ) :
    ∀ᶠ β in atTop, ∀ n ≤ K, ∀ m ≤ K, ∀ k ≤ K,
      defectW UGroup.su2 (decW UGroup.su2 b β n) (b ^ (m + 1 + k) * L₀) <
        defectW UGroup.su2 (decW UGroup.su2 b β (n + 1)) (b ^ m * L₀) := by
  have key : ∀ n m k : ℕ, ∀ᶠ β in atTop,
      defectW UGroup.su2 (decW UGroup.su2 b β n) (b ^ (m + 1 + k) * L₀) <
        defectW UGroup.su2 (decW UGroup.su2 b β (n + 1)) (b ^ m * L₀) := fun n m k => by
    have hbp : ∀ j, 1 ≤ b ^ j := fun j => Nat.one_le_pow _ _ (by omega)
    have i1 : NeZero (b ^ (k + 1)) := ⟨by have := hbp (k + 1); omega⟩
    have i2 : NeZero (b ^ m * L₀) := ⟨Nat.mul_ne_zero (by have := hbp m; omega) (by omega)⟩
    have i3 : NeZero (b ^ (k + 1) * (b ^ m * L₀)) := ⟨Nat.mul_ne_zero i1.ne i2.ne⟩
    have h1 := (h.pow (by omega) k) (b ^ m * L₀) (Nat.le_mul_of_pos_left L₀ (hbp m)) i2 i3
    have h2 := (step_limit hb (b ^ (k + 1)) n (n + 1) (b ^ m * L₀)).eventually_lt_const (sub_neg.2 h1)
    have e : b ^ (m + 1 + k) * L₀ = b ^ (k + 1) * (b ^ m * L₀) := by ring
    rw [e]
    filter_upwards [h2] with β hβ using sub_neg.1 hβ
  have h1 : ∀ n ∈ Set.Iic K, ∀ᶠ β in atTop, ∀ m ∈ Set.Iic K, ∀ k ∈ Set.Iic K,
      defectW UGroup.su2 (decW UGroup.su2 b β n) (b ^ (m + 1 + k) * L₀) <
        defectW UGroup.su2 (decW UGroup.su2 b β (n + 1)) (b ^ m * L₀) := fun n _ =>
    (eventually_all_finite (Set.finite_Iic K)).2 fun m _ => (eventually_all_finite (Set.finite_Iic K)).2 fun k _ => key n m k
  filter_upwards [(eventually_all_finite (Set.finite_Iic K)).2 h1] with β hβ n hn m hm k hk using hβ n hn m hm k hk

/-- **The step inequality for SU(2) in four dimensions at weak coupling, bounded `n` and `m`.** -/
theorem step_bounded {b L₀ : ℕ} (hb : 2 ≤ b) (hL₀ : 1 ≤ L₀) (h : Dec b L₀) (K : ℕ) :
    ∀ᶠ β in atTop, ∀ n ≤ K, ∀ m ≤ K,
      defectW UGroup.su2 (decW UGroup.su2 b β n) (b ^ (m + 1) * L₀) <
        defectW UGroup.su2 (decW UGroup.su2 b β (n + 1)) (b ^ m * L₀) := by
  filter_upwards [step_loss_bounded hb hL₀ h K] with β hβ n hn m hm using hβ n hn m hm 0 (Nat.zero_le _)

/-- Scale factor 2, every box `L₀ ≥ 8`. -/
theorem step_two {L₀ : ℕ} (hL₀ : 8 ≤ L₀) (K : ℕ) : ∀ᶠ β in atTop, ∀ n ≤ K, ∀ m ≤ K,
    defectW UGroup.su2 (decW UGroup.su2 2 β n) (2 ^ (m + 1) * L₀) <
      defectW UGroup.su2 (decW UGroup.su2 2 β (n + 1)) (2 ^ m * L₀) :=
  step_bounded le_rfl (by omega) (fun L h => dec_two L (hL₀.trans h)) K

/-- Scale factor 3, every box `L₀ ≥ 8`. -/
theorem step_three {L₀ : ℕ} (hL₀ : 8 ≤ L₀) (K : ℕ) : ∀ᶠ β in atTop, ∀ n ≤ K, ∀ m ≤ K,
    defectW UGroup.su2 (decW UGroup.su2 3 β n) (3 ^ (m + 1) * L₀) <
      defectW UGroup.su2 (decW UGroup.su2 3 β (n + 1)) (3 ^ m * L₀) :=
  step_bounded (by norm_num) (by omega) (fun L h => dec_three L (hL₀.trans h)) K

/-- The case of a bounded stopping step of the open input `StepTo`. -/
theorem stepTo_bounded {b L₀ : ℕ} (hb : 2 ≤ b) (hL₀ : 1 ≤ L₀) (h : Dec b L₀) (δ : ℝ) (K : ℕ) {N : ℝ → ℕ}
    (hN : ∀ β, N β ≤ K) : StepTo b δ L₀ N := by
  filter_upwards [step_bounded hb hL₀ h K] with β hβ n m hnm
  have := hN β
  exact (hβ n (by omega) m (by omega)).le.trans (le_max_left _ _)

/-- The defect of the theory itself falls under a rescaling of a fixed box, at weak coupling. -/
theorem defect_lt {b L : ℕ} [NeZero b] [NeZero L] [NeZero (b * L)] (h : hS (b * L) < hS L) :
    ∀ᶠ β in atTop, defect UGroup.su2 β (b * L) < defect UGroup.su2 β L := by
  filter_upwards [(defect_limit (b := b) (L := L)).eventually_lt_const (sub_neg.2 h)] with β hβ using sub_neg.1 hβ

end YangMills.TrackWC
