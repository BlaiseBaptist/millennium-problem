import Mathlib

/-!
# Track S3: the line that ends in a seed never enters the region `L ≤ ε κ`

`κ n` is the width of the weight after `n` decimations and `L n` the side of its box, so `L (n+1) = L n / b`.
In three dimensions the width falls by `b` up to a bounded loss `s` (plain Migdal-Kadanoff, `b = 2`: `s = 1/4`;
tuned with slack: `s = 0`). Then `L / (κ + σ)` never falls along the flow.
-/

namespace TrackS3

variable {κ L : ℕ → ℝ} {b s σ ε : ℝ}

/-- If one step has its box in the region `L ≤ ε κ`, so has every later box, up to the shift `σ`. -/
theorem ratio_forward (hb : 1 < b) (hσ : s ≤ σ * (1 - 1 / b)) (hε : 0 ≤ ε) (h0 : 0 ≤ σ)
    (hκ : ∀ n, κ n / b - s ≤ κ (n + 1)) (hL : ∀ n, L (n + 1) = L n / b)
    {n : ℕ} (h : L n ≤ ε * κ n) (m : ℕ) : L (n + m) ≤ ε * (κ (n + m) + σ) := by
  have hb0 : 0 < b := by linarith
  induction m with
  | zero => simp only [Nat.add_zero]; nlinarith [mul_nonneg hε h0]
  | succ m ih =>
    rw [← Nat.add_assoc, hL]
    have h1 : L (n + m) / b ≤ ε * (κ (n + m) + σ) / b := by gcongr
    have h2 : (κ (n + m) + σ) / b ≤ κ (n + m + 1) + σ := by
      have := hκ (n + m)
      have e : (κ (n + m) + σ) / b = κ (n + m) / b - s + (s - σ * (1 - 1 / b)) + σ := by ring
      linarith
    calc L (n + m) / b ≤ ε * ((κ (n + m) + σ) / b) := by rw [← mul_div_assoc]; exact h1
      _ ≤ _ := by gcongr

/-- **A weak-coupling theorem for `L ≤ ε κ` covers no step at all** of an orbit whose last box has
`L N > ε (κ N + σ)`. -/
theorem no_step_covered (hb : 1 < b) (hσ : s ≤ σ * (1 - 1 / b)) (hε : 0 ≤ ε) (h0 : 0 ≤ σ)
    (hκ : ∀ n, κ n / b - s ≤ κ (n + 1)) (hL : ∀ n, L (n + 1) = L n / b)
    {N : ℕ} (hN : ε * (κ N + σ) < L N) {n : ℕ} (hn : n ≤ N) : ε * κ n < L n := by
  by_contra h
  have := ratio_forward hb hσ hε h0 hκ hL (not_lt.mp h) (N - n)
  rw [Nat.add_sub_cancel' hn] at this
  linarith

/-- Margins of order `1/κ` are affordable when the width falls by a fixed factor `q < 1` per step, as in three
dimensions: their sum is bounded by the last width alone. (In four dimensions it grows like `log β`.) -/
theorem budget {q w : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) (hw : 0 ≤ w) {N : ℕ}
    (h : ∀ n, n < N → κ (n + 1) ≤ q * κ n) (hpos : ∀ n, 0 < κ n) :
    ∑ n ∈ Finset.range N, w / κ n ≤ w * q / ((1 - q) * κ N) := by
  have h1q : 0 < 1 - q := by linarith
  have main : ∀ m, m ≤ N → ∑ n ∈ Finset.range m, w / κ n ≤ w * q / ((1 - q) * κ m) := by
    intro m
    induction m with
    | zero => intro _; simp only [Finset.range_zero, Finset.sum_empty]; have := hpos 0; positivity
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ]
      have a := ih (by omega)
      have k0 := hpos m
      have k1 := hpos (m + 1)
      have c := h m (by omega)
      have e : w * q / ((1 - q) * κ m) + w / κ m = w / ((1 - q) * κ m) := by
        field_simp; ring
      have g : w / ((1 - q) * κ m) ≤ w * q / ((1 - q) * κ (m + 1)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left c (mul_nonneg hw h1q.le)
        nlinarith
      linarith
  exact main N le_rfl

end TrackS3
