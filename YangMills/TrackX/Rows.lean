import YangMills.TrackX.General

/-!
# Track X, part 2: three new rows of the purity theorem

The barrier constant `q = 3.486` is admissible with no margin (`barrier_q0`), against
`c = 3.4835` with margin `0.01` in `Syl.purity_abstract`.  With `purity_general` this gives, for
an abstract `Z` with `Syl.SymSpec`:

| row | hypothesis at `L`            | conclusion for all `S ≥ L`          | seed `≤ 0.058` at |
|-----|------------------------------|-------------------------------------|-------------------|
| 160 | `L ≥ 160`,  `a(L) ≤ 0.058`   | `a(S) ≤ 2 exp(-S/(500 L))`          | `28 L`            |
| 1024| `L ≥ 1024`, `a(L) ≤ 0.059`   | `a(S) ≤ 2 exp(-3S/(1000 L))`        | `19 L`            |
| 4096| `L ≥ 4096`, `a(L) ≤ 0.0592`  | `a(S) ≤ 2 exp(-S/(500 L))`          | `28 L`            |

The supremum of thresholds reachable this way is `φ(e^{-q*}) ≈ 0.0594`, `q*` the fixed point
of `q = 3 C(e^{-q})`; that is the optimum stated in SEED_CHALLENGE section 2, so these rows do
not pass it.
-/

set_option autoImplicit false

open Real

namespace YangMills.TrackX

open Syl

/-- The barrier constant used in this file. -/
def q0 : ℝ := 3.486

lemma exp_three_lower : (20.085536 : ℝ) ≤ Real.exp 3 := by
  have e1 := Real.exp_one_gt_d9
  have : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  rw [this]
  calc (20.085536 : ℝ) ≤ 2.7182818283 * 2.7182818283 * 2.7182818283 := by norm_num
    _ ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 := by gcongr

lemma exp_three_upper : Real.exp 3 ≤ (20.085537 : ℝ) := by
  have e1 := Real.exp_one_lt_d9
  have : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  rw [this]
  calc Real.exp 1 * Real.exp 1 * Real.exp 1
      ≤ 2.7182818286 * 2.7182818286 * 2.7182818286 := by gcongr
    _ ≤ 20.085537 := by norm_num

lemma exp_q0_lower : (32.65 : ℝ) ≤ Real.exp q0 := by
  have h3 := exp_three_lower
  have h4 := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.486) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h4
  have : Real.exp q0 = Real.exp 3 * Real.exp 0.486 := by
    rw [← Real.exp_add]; unfold q0; norm_num
  rw [this]
  calc (32.65 : ℝ) ≤ 20.085536 * 1.6257 := by norm_num
    _ ≤ Real.exp 3 * Real.exp 0.486 := by gcongr; linarith

lemma exp_neg_q0_le : Real.exp (-q0) ≤ 0.030628 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  exact le_trans (by norm_num) exp_q0_lower

/-- **`q = 3.486` is an admissible barrier constant, with no margin.** -/
theorem barrier_q0 : Barrier q0 := by
  refine ⟨by unfold q0; norm_num, exp_neg_q0_le.trans (by norm_num), ?_⟩
  intro r hr hrb
  unfold HypC
  have hb := exp_neg_q0_le
  have h1 := one_add_mul_log_le hr.le
  have h2 := negMulLog_le hr hrb (Real.exp_le_exp.2 (by unfold q0; norm_num))
  rw [Real.log_exp] at h2
  have hbq : Real.exp (-q0) * q0 ≤ 0.030628 * 3.486 := by
    have : q0 = 3.486 := rfl
    rw [this] at hb ⊢; nlinarith
  have hrl : r * (-Real.log r) ≤ 0.030628 * 3.486 := by nlinarith
  have hr' : r ≤ 0.030628 := hrb.trans hb
  have e1 : (1 + r) * (1 + r ^ 2) * Real.log (1 + r) ≤ (1 + r ^ 2) * (r + r ^ 2 / 2) := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 1 + r ^ 2)
    nlinarith
  have e2 : (1 + r) * r ^ 2 * (-Real.log r) ≤ (1 + r) * r * (0.030628 * 3.486) := by
    have := mul_le_mul_of_nonneg_left hrl (by positivity : (0:ℝ) ≤ (1 + r) * r)
    nlinarith
  unfold q0
  nlinarith [mul_pos hr hr, mul_pos (mul_pos hr hr) hr]

/-- `thr ≤ φ(B)` from an upper bound `U` for `1/B`. -/
lemma thr_le_phi {x U thr B : ℝ} (hU : Real.exp x ≤ U) (hthr : thr ≤ 2 / U - 2 / U ^ 2)
    (hB : Real.exp (-x) ≤ B) (hB4 : B ≤ 1 / 4) : thr ≤ phi B := by
  have hU0 : 0 < U := (Real.exp_pos x).trans_le hU
  have h1 : 1 / U ≤ B := by
    refine le_trans ?_ hB
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) hU
  have hu0 : 0 < 1 / U := by positivity
  have hlin := phi_ge_lin (by linarith) hB4
  have e : 2 / U - 2 / U ^ 2 = 2 * (1 / U) - 2 * (1 / U) ^ 2 := by field_simp
  rw [e] at hthr
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : (0:ℝ) ≤ 1 - B - 1 / U)]

variable {Z : ℕ → ℕ → ℕ → ℕ → ℝ}

/-- A row: the hypothesis `a(L) ≤ thr` in the form `purity_general` needs. -/
lemma row_base {L0 L : ℕ} {κ thr U : ℝ} (hL0 : 1 ≤ L0) (hL : L0 ≤ L) (hκ : 0 ≤ κ)
    (hU : Real.exp (κ + q0 + q0 / L0) ≤ U) (hthr : thr ≤ 2 / U - 2 / U ^ 2)
    (h0 : A4 Z L (2 * L) (2 * L) (2 * L) ≤ thr) :
    A4 Z L (2 * L) (2 * L) (2 * L) ≤ phi (Real.exp (-(κ + q0 + q0 / L))) := by
  have hq := barrier_q0
  have hL00 : (0:ℝ) < L0 := by exact_mod_cast (by omega : 0 < L0)
  have hLL : (L0:ℝ) ≤ L := by exact_mod_cast hL
  have hL0' : (0:ℝ) < L := by linarith
  refine h0.trans (thr_le_phi hU hthr (Real.exp_le_exp.2 ?_) ?_)
  · have : q0 / (L:ℝ) ≤ q0 / L0 := div_le_div_of_nonneg_left hq.1.le hL00 hLL
    linarith
  · refine le_trans (Real.exp_le_exp.2 ?_) hq.2.1
    have : 0 < q0 / (L:ℝ) := div_pos hq.1 hL0'
    linarith

lemma exp_row160 : Real.exp ((1 / 500 : ℝ) + q0 + q0 / (160 : ℕ)) ≤ 33.445 := by
  have h3 := exp_three_upper
  have h := Real.exp_bound' (x := 0.5097875) (by norm_num) (by norm_num) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have : Real.exp ((1 / 500 : ℝ) + q0 + q0 / (160 : ℕ)) = Real.exp 3 * Real.exp 0.5097875 := by
    rw [← Real.exp_add]; unfold q0; norm_num
  rw [this]
  calc Real.exp 3 * Real.exp 0.5097875 ≤ 20.085537 * 1.66494 := by gcongr; linarith
    _ ≤ 33.445 := by norm_num

lemma exp_row1024 : Real.exp ((3 / 1000 : ℝ) + q0 + q0 / (1024 : ℕ)) ≤ 32.866 := by
  have h3 := exp_three_upper
  have h := Real.exp_bound' (x := 0.492404296875) (by norm_num) (by norm_num) (n := 7)
    (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have : Real.exp ((3 / 1000 : ℝ) + q0 + q0 / (1024 : ℕ)) =
      Real.exp 3 * Real.exp 0.492404296875 := by
    rw [← Real.exp_add]; unfold q0; norm_num
  rw [this]
  calc Real.exp 3 * Real.exp 0.492404296875 ≤ 20.085537 * 1.63625 := by gcongr; linarith
    _ ≤ 32.866 := by norm_num

lemma exp_row4096 : Real.exp ((1 / 500 : ℝ) + q0 + q0 / (4096 : ℕ)) ≤ 32.75 := by
  have h3 := exp_three_upper
  have h := Real.exp_bound' (x := 0.48885107421875) (by norm_num) (by norm_num) (n := 7)
    (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have : Real.exp ((1 / 500 : ℝ) + q0 + q0 / (4096 : ℕ)) =
      Real.exp 3 * Real.exp 0.48885107421875 := by
    rw [← Real.exp_add]; unfold q0; norm_num
  rw [this]
  calc Real.exp 3 * Real.exp 0.48885107421875 ≤ 20.085537 * 1.63045 := by gcongr; linarith
    _ ≤ 32.75 := by norm_num

/-- `2 e^{-x} ≤ 0.058` for `x ≥ 3.542`. -/
lemma two_exp_le {x : ℝ} (hx : 3.542 ≤ x) : 2 * Real.exp (-x) ≤ 0.058 := by
  have h3 := exp_three_lower
  have h4 := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.542) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h4
  have e : Real.exp 3.542 = Real.exp 3 * Real.exp 0.542 := by
    rw [← Real.exp_add]; norm_num
  have hl : (34.49 : ℝ) ≤ Real.exp x := by
    refine le_trans ?_ (Real.exp_le_exp.2 hx)
    rw [e]
    calc (34.49 : ℝ) ≤ 20.085536 * 1.7194 := by norm_num
      _ ≤ Real.exp 3 * Real.exp 0.542 := by gcongr; linarith
  have : Real.exp (-x) ≤ 1 / 34.49 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hl
  linarith

/-- From the conclusion of `purity_general`: the seed bound `0.058` at `S = k L` once
`κ k ≥ 0.056`. -/
lemma seed_at_mul (hZ : SymSpec Z) {L : ℕ} (hL : 2 ≤ L) {κ : ℝ} (hκ : 0 ≤ κ)
    (h0 : A4 Z L (2 * L) (2 * L) (2 * L) ≤ phi (Real.exp (-(κ + q0 + q0 / L))))
    {k : ℕ} (hk : 1 ≤ k) (hκk : 0.056 ≤ κ * k) :
    A4 Z (k * L) (2 * (k * L)) (2 * (k * L)) (2 * (k * L)) ≤ 0.058 := by
  have h := purity_general barrier_q0 hZ hL hκ h0 (k * L) (Nat.le_mul_of_pos_left L (by omega))
  refine h.trans ((phi_le_two_mul (Real.exp_pos _).le).trans (two_exp_le ?_))
  have hL0 : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have e : κ * ((k * L : ℕ) : ℝ) / L = κ * k := by push_cast; field_simp
  have : 0 < q0 / ((k * L : ℕ) : ℝ) := div_pos barrier_q0.1 (by push_cast; positivity)
  rw [e]
  have : q0 = 3.486 := rfl
  linarith

/-- **Row 160: the constant `0.058` already from `L ≥ 160`** (instead of `256`). -/
theorem purity_160 (hZ : SymSpec Z) {L : ℕ} (hL : 160 ≤ L)
    (h0 : A4 Z L (2 * L) (2 * L) (2 * L) ≤ 0.058) :
    ∀ S, L ≤ S → A4 Z S (2 * S) (2 * S) (2 * S) ≤ 2 * Real.exp (-((S : ℝ) / (500 * L))) := by
  intro S hS
  have hb := row_base (Z := Z) (κ := 1 / 500) (by norm_num) hL (by norm_num) exp_row160
    (by norm_num) h0
  have h := purity_decay barrier_q0 hZ (by omega) (by norm_num) hb S hS
  have hL0 : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have e : (1 / 500 : ℝ) * S / L = S / (500 * L) := by field_simp
  rwa [e] at h

/-- Row 160 returns the seed bound at `28 L`. -/
theorem seed_160 (hZ : SymSpec Z) {L : ℕ} (hL : 160 ≤ L)
    (h0 : A4 Z L (2 * L) (2 * L) (2 * L) ≤ 0.058) :
    A4 Z (28 * L) (2 * (28 * L)) (2 * (28 * L)) (2 * (28 * L)) ≤ 0.058 :=
  seed_at_mul hZ (by omega) (by norm_num)
    (row_base (Z := Z) (κ := 1 / 500) (by norm_num) hL (by norm_num) exp_row160 (by norm_num) h0)
    (by norm_num) (by norm_num)

/-- **Row 1024: the constant `0.059`.** -/
theorem purity_1024 (hZ : SymSpec Z) {L : ℕ} (hL : 1024 ≤ L)
    (h0 : A4 Z L (2 * L) (2 * L) (2 * L) ≤ 0.059) :
    ∀ S, L ≤ S →
      A4 Z S (2 * S) (2 * S) (2 * S) ≤ 2 * Real.exp (-(3 * (S : ℝ) / (1000 * L))) := by
  intro S hS
  have hb := row_base (Z := Z) (κ := 3 / 1000) (by norm_num) hL (by norm_num) exp_row1024
    (by norm_num) h0
  have h := purity_decay barrier_q0 hZ (by omega) (by norm_num) hb S hS
  have hL0 : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have e : (3 / 1000 : ℝ) * S / L = 3 * S / (1000 * L) := by field_simp
  rwa [e] at h

/-- Row 1024 returns the seed bound at `19 L`. -/
theorem seed_1024 (hZ : SymSpec Z) {L : ℕ} (hL : 1024 ≤ L)
    (h0 : A4 Z L (2 * L) (2 * L) (2 * L) ≤ 0.059) :
    A4 Z (19 * L) (2 * (19 * L)) (2 * (19 * L)) (2 * (19 * L)) ≤ 0.058 :=
  seed_at_mul hZ (by omega) (by norm_num)
    (row_base (Z := Z) (κ := 3 / 1000) (by norm_num) hL (by norm_num) exp_row1024
      (by norm_num) h0)
    (by norm_num) (by norm_num)

/-- **Row 4096: the constant `0.0592`.** -/
theorem purity_4096 (hZ : SymSpec Z) {L : ℕ} (hL : 4096 ≤ L)
    (h0 : A4 Z L (2 * L) (2 * L) (2 * L) ≤ 0.0592) :
    ∀ S, L ≤ S → A4 Z S (2 * S) (2 * S) (2 * S) ≤ 2 * Real.exp (-((S : ℝ) / (500 * L))) := by
  intro S hS
  have hb := row_base (Z := Z) (κ := 1 / 500) (by norm_num) hL (by norm_num) exp_row4096
    (by norm_num) h0
  have h := purity_decay barrier_q0 hZ (by omega) (by norm_num) hb S hS
  have hL0 : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have e : (1 / 500 : ℝ) * S / L = S / (500 * L) := by field_simp
  rwa [e] at h

/-- Row 4096 returns the seed bound at `28 L`. -/
theorem seed_4096 (hZ : SymSpec Z) {L : ℕ} (hL : 4096 ≤ L)
    (h0 : A4 Z L (2 * L) (2 * L) (2 * L) ≤ 0.0592) :
    A4 Z (28 * L) (2 * (28 * L)) (2 * (28 * L)) (2 * (28 * L)) ≤ 0.058 :=
  seed_at_mul hZ (by omega) (by norm_num)
    (row_base (Z := Z) (κ := 1 / 500) (by norm_num) hL (by norm_num) exp_row4096
      (by norm_num) h0)
    (by norm_num) (by norm_num)

end YangMills.TrackX

#print axioms YangMills.TrackX.barrier_q0
#print axioms YangMills.TrackX.purity_160
#print axioms YangMills.TrackX.seed_160
#print axioms YangMills.TrackX.purity_1024
#print axioms YangMills.TrackX.seed_1024
#print axioms YangMills.TrackX.purity_4096
#print axioms YangMills.TrackX.seed_4096
