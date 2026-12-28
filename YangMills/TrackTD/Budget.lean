import YangMills.TrackME.Orbit

/-!
# Track TD, part 1: how much slack a decimation may have

`Psi κ = c₀ κ - (51/121) log (1 + κ)` is the logarithm of the two-loop length up to a bounded amount. If a decimation
takes the width from `κ` to `κ'` in one step, its **margin** is `log 2 - (Psi κ - Psi κ')`: the doubling of the box, minus
the change of the true logarithmic length.

* `margin_sum`: the margins add up to `N log 2 - (Psi β - Psi κ_N)`, exactly.
* `budget_necessary`: a box `2^N ≤ K ξ(β)` forces the sum of all margins to be at most `log K + c₀ κ_N`.
* `minimax`: so no scheme has margin `ω/(1 + κ)` at every scale with `ω` larger than a constant over `log β`.
* `Pot`: a potential with extra slack `M · Slk`; `Slk` is increasing in `κ` and at most `2`.
* `margin_ge`: a step that lowers `Pot` by `log 2` has margin at least `log 2 · M g/(c₀ + M g)`, `g = dens β κ`.
  The third term of `dens` is of the best possible order by `minimax`.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMills.TrackME

namespace YangMills.TrackTD

/-- The logarithm of the two-loop length, up to a bounded amount. -/
def Psi (κ : ℝ) : ℝ := c₀ * κ - 51 / 121 * Real.log (1 + κ)

theorem c₀_gt : (2.69 : ℝ) < c₀ := by unfold c₀; nlinarith [Real.pi_gt_d4]

theorem c₀_lt : c₀ < 2.7 := by unfold c₀; nlinarith [Real.pi_lt_d4, Real.pi_pos]

/-- `log x - log y ≤ (x - y)/y`. -/
theorem log_sub_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log x - Real.log y ≤ (x - y) / y := by
  rw [← Real.log_div hx.ne' hy.ne', sub_div, div_self hy.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hx hy)

theorem le_log_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : (x - y) / x ≤ Real.log x - Real.log y := by
  have := log_sub_le hy hx
  have e : (y - x) / x = -((x - y) / x) := by ring
  linarith

theorem Psi_diff_le {κ κ' : ℝ} (h' : 0 ≤ κ') (h : κ' ≤ κ) : Psi κ - Psi κ' ≤ c₀ * (κ - κ') := by
  have := Real.log_le_log (show 0 < 1 + κ' by linarith) (show 1 + κ' ≤ 1 + κ by linarith)
  unfold Psi; linarith

theorem le_Psi_diff {κ κ' : ℝ} (h' : 0 ≤ κ') (h : κ' ≤ κ) :
    (c₀ - 51 / 121 / (1 + κ')) * (κ - κ') ≤ Psi κ - Psi κ' := by
  have := log_sub_le (show 0 < 1 + κ by linarith) (show 0 < 1 + κ' by linarith)
  have e : (1 + κ - (1 + κ')) / (1 + κ') = 1 / (1 + κ') * (κ - κ') := by ring
  rw [e] at this
  have e2 : (c₀ - 51 / 121 / (1 + κ')) * (κ - κ') =
    c₀ * (κ - κ') - 51 / 121 * (1 / (1 + κ') * (κ - κ')) := by ring
  unfold Psi; rw [e2]; linarith

theorem le_Psi_diff' {κ κ' : ℝ} (h' : 0 ≤ κ') (h : κ' ≤ κ) : 2.2 * (κ - κ') ≤ Psi κ - Psi κ' := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 h)) (le_Psi_diff h' h)
  have : 51 / 121 / (1 + κ') ≤ (51 / 121 : ℝ) := div_le_self (by norm_num) (by linarith)
  linarith [c₀_gt]

/-- `Psi` is the logarithm of the two-loop length up to a constant. -/
theorem exp_Psi_le {β : ℝ} (hβ : 0 < β) :
    Real.exp (Psi β) ≤ (2 * c₀) ^ (51 / 121 : ℝ) * twoLoopLength β := by
  have hc := c₀_pos
  have e : 6 * Real.pi ^ 2 * β / 11 = 2 * c₀ * β := by unfold c₀; ring
  have e2 : 3 * Real.pi ^ 2 * β / 11 = c₀ * β := by unfold c₀; ring
  unfold twoLoopLength Psi
  rw [e, e2, Real.mul_rpow (by positivity) hβ.le, sub_eq_add_neg, Real.exp_add, ← mul_assoc,
    ← mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul,
    mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [Real.rpow_def_of_pos hβ]
  refine Real.exp_le_exp.2 ?_
  have := Real.log_le_log hβ (show β ≤ 1 + β by linarith)
  linarith

theorem log_twoLoop_le {β : ℝ} (hβ : 1 ≤ β) : Real.log (twoLoopLength β) ≤ Psi β := by
  have h0 : 0 < β := by linarith
  have hc := c₀_gt
  have e : 6 * Real.pi ^ 2 * β / 11 = 2 * c₀ * β := by unfold c₀; ring
  have e2 : 3 * Real.pi ^ 2 * β / 11 = c₀ * β := by unfold c₀; ring
  unfold twoLoopLength Psi
  rw [e, e2, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_rpow (by positivity)]
  have := Real.log_le_log (show 0 < 1 + β by linarith) (show 1 + β ≤ 2 * c₀ * β by nlinarith)
  linarith

/-! ## The budget -/

/-- The margin of a step from `κ` to `κ'`, in units of the logarithm of the length. -/
def margin (κ κ' : ℝ) : ℝ := Real.log 2 - (Psi κ - Psi κ')

/-- **The margins add up to the excess of the box over the true length.** -/
theorem margin_sum (κ : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, margin (κ n) (κ (n + 1)) = N * Real.log 2 - (Psi (κ 0) - Psi (κ N)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; unfold margin; push_cast; ring

/-- **A box of bounded physical size has a bounded total margin**, for every decimation. -/
theorem budget_necessary {κ : ℕ → ℝ} {N : ℕ} {β K : ℝ} (hβ : 1 ≤ β) (hK : 0 < K) (h0 : κ 0 = β)
    (hN : 0 ≤ κ N) (hbox : (2 : ℝ) ^ N ≤ K * twoLoopLength β) :
    ∑ n ∈ Finset.range N, margin (κ n) (κ (n + 1)) ≤ Real.log K + c₀ * κ N := by
  have hξ := twoLoopLength_pos (show 0 < β by linarith)
  have h1 := Real.log_le_log (by positivity) hbox
  rw [Real.log_pow, Real.log_mul hK.ne' hξ.ne'] at h1
  have h2 := log_twoLoop_le hβ
  have h3 := Psi_diff_le le_rfl hN
  have e : Psi 0 = 0 := by simp [Psi]
  rw [margin_sum, h0]
  rw [e] at h3
  linarith

/-- **The best margin at every scale at once is `O(1/(κ log β))`.** -/
theorem minimax {κ : ℕ → ℝ} {N : ℕ} {β K ω : ℝ} (hβ : 1 ≤ β) (hK : 0 < K) (h0 : κ 0 = β)
    (hpos : ∀ n, 0 ≤ κ n) (hanti : ∀ n, κ (n + 1) ≤ κ n) (hω : 0 ≤ ω)
    (hbox : (2 : ℝ) ^ N ≤ K * twoLoopLength β)
    (hm : ∀ n < N, ω / (1 + κ n) ≤ margin (κ n) (κ (n + 1))) :
    ω * (Real.log (1 + β) - Real.log (1 + κ N)) ≤ Real.log K + c₀ * κ N := by
  refine le_trans ?_ (budget_necessary hβ hK h0 (hpos N) hbox)
  refine le_trans ?_ (Finset.sum_le_sum fun n hn => hm n (Finset.mem_range.1 hn))
  have key : ∀ n < N, ω * (Real.log (1 + κ n) - Real.log (1 + κ (n + 1))) ≤ ω / (1 + κ n) := by
    intro n hn
    have p1 := hpos n
    have p2 := hpos (n + 1)
    have h1 : 0 ≤ margin (κ n) (κ (n + 1)) := le_trans (by positivity) (hm n hn)
    have h2 := le_Psi_diff' p2 (hanti n)
    unfold margin at h1
    have hd : κ n - κ (n + 1) ≤ 0.32 := by linarith [Real.log_two_lt_d9]
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ((log_sub_le (by linarith) (by linarith)).trans ?_) hω
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [hanti n]
  have tel : ∀ k ≤ N, ω * (Real.log (1 + κ 0) - Real.log (1 + κ k)) ≤
      ∑ n ∈ Finset.range k, ω / (1 + κ n) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), key k (by omega)]
  rw [← h0]; exact tel N le_rfl

/-! ## The potential with slack -/

/-- The slack: increasing in the width, and at most `2` for `κ ≤ β`. -/
def Slk (β κ : ℝ) : ℝ :=
  Real.log (κ / (1 + κ)) - 1 / Real.log (3 + κ) + Real.log (1 + κ) / Real.log (3 + β) + κ / (1 + β)

/-- The potential that one step of the tuned decimation lowers by `log 2`. -/
def Pot (M β κ : ℝ) : ℝ := Psi κ + M * Slk β κ

/-- The density of the slack. -/
def dens (β κ : ℝ) : ℝ :=
  1 / (κ * (1 + κ)) + 1 / ((3 + κ) * Real.log (3 + κ) ^ 2) + 1 / ((1 + κ) * Real.log (3 + β)) +
    1 / (1 + β)

theorem one_le_log {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.log (3 + x) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

theorem dens_pos {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 < κ) : 0 < dens β κ := by
  have := one_le_log hβ
  have := one_le_log hκ.le
  unfold dens; positivity

theorem Slk_diff {β κ κ' : ℝ} (hβ : 0 ≤ β) (h' : 0 < κ') (h : κ' ≤ κ) :
    dens β κ * (κ - κ') ≤ Slk β κ - Slk β κ' := by
  have hκ : 0 < κ := h'.trans_le h
  have hd : 0 ≤ κ - κ' := sub_nonneg.2 h
  have l0 := one_le_log hβ
  have l1 := one_le_log hκ.le
  have l2 := one_le_log h'.le
  have a1 : 1 / (κ * (1 + κ)) * (κ - κ') ≤ Real.log (κ / (1 + κ)) - Real.log (κ' / (1 + κ')) := by
    refine le_trans ?_ (le_log_sub (div_pos hκ (by linarith)) (div_pos h' (by linarith)))
    have e : (κ / (1 + κ) - κ' / (1 + κ')) / (κ / (1 + κ)) = (κ - κ') / (κ * (1 + κ')) := by
      field_simp; ring
    rw [e, one_div_mul_eq_div]
    gcongr
  have a2 : 1 / ((3 + κ) * Real.log (3 + κ) ^ 2) * (κ - κ') ≤
      1 / Real.log (3 + κ') - 1 / Real.log (3 + κ) := by
    have h1 := le_log_sub (show 0 < 3 + κ by linarith) (show 0 < 3 + κ' by linarith)
    have h2 : Real.log (3 + κ') ≤ Real.log (3 + κ) := Real.log_le_log (by linarith) (by linarith)
    have e : 1 / Real.log (3 + κ') - 1 / Real.log (3 + κ) =
        (Real.log (3 + κ) - Real.log (3 + κ')) / (Real.log (3 + κ') * Real.log (3 + κ)) := by
      field_simp
    have e' : 1 / ((3 + κ) * Real.log (3 + κ) ^ 2) * (κ - κ') =
        ((3 + κ - (3 + κ')) / (3 + κ)) / (Real.log (3 + κ) * Real.log (3 + κ)) := by
      field_simp; ring
    rw [e, e']
    refine div_le_div₀ (by linarith) h1 (by positivity) ?_
    exact mul_le_mul_of_nonneg_right h2 (by linarith)
  have a3 : 1 / ((1 + κ) * Real.log (3 + β)) * (κ - κ') ≤
      Real.log (1 + κ) / Real.log (3 + β) - Real.log (1 + κ') / Real.log (3 + β) := by
    have h1 := le_log_sub (show 0 < 1 + κ by linarith) (show 0 < 1 + κ' by linarith)
    rw [← sub_div]
    have e : 1 / ((1 + κ) * Real.log (3 + β)) * (κ - κ') =
        ((1 + κ - (1 + κ')) / (1 + κ)) / Real.log (3 + β) := by field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right h1 (by linarith)
  have a4 : 1 / (1 + β) * (κ - κ') = κ / (1 + β) - κ' / (1 + β) := by ring
  unfold dens Slk
  rw [add_mul, add_mul, add_mul, a4]
  linarith

theorem Slk_le_two {β κ : ℝ} (hκ : 0 < κ) (h : κ ≤ β) :
    Slk β κ ≤ Real.log (κ / (1 + κ)) + 2 := by
  have hβ : 0 < β := hκ.trans_le h
  have l0 := one_le_log hβ.le
  have l1 := one_le_log hκ.le
  have a1 : Real.log (1 + κ) / Real.log (3 + β) ≤ 1 :=
    (div_le_one (by linarith)).2 (Real.log_le_log (by linarith) (by linarith))
  have a2 : κ / (1 + β) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have a3 : 0 ≤ 1 / Real.log (3 + κ) := by positivity
  unfold Slk; linarith

theorem log_ratio_nonpos {κ : ℝ} (hκ : 0 < κ) : Real.log (κ / (1 + κ)) ≤ 0 :=
  Real.log_nonpos (by positivity) ((div_le_one (by linarith)).2 (by linarith))

theorem le_Slk {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 < κ) : Real.log (κ / (1 + κ)) - 1 ≤ Slk β κ := by
  have l0 := one_le_log hβ
  have l1 := one_le_log hκ.le
  have a1 : 0 ≤ Real.log (1 + κ) / Real.log (3 + β) :=
    div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  have a2 : 0 ≤ κ / (1 + β) := by positivity
  have a3 : 1 / Real.log (3 + κ) ≤ 1 := (div_le_one (by linarith)).2 l1
  unfold Slk; linarith

theorem Pot_lt {M β κ κ' : ℝ} (hM : 0 ≤ M) (hβ : 0 ≤ β) (h' : 0 < κ') (h : κ' < κ) :
    Pot M β κ' < Pot M β κ := by
  have h1 := Slk_diff hβ h' h.le
  have h2 := (mul_nonneg (dens_pos hβ (h'.trans h)).le (sub_nonneg.2 h.le)).trans h1
  have h3 := le_Psi_diff' h'.le h.le
  have := mul_nonneg hM h2
  unfold Pot; nlinarith

theorem le_of_Pot_le {M β κ κ' : ℝ} (hM : 0 ≤ M) (hβ : 0 ≤ β) (h : 0 < κ)
    (hP : Pot M β κ' ≤ Pot M β κ) : κ' ≤ κ := by
  by_contra! hc
  exact absurd (Pot_lt hM hβ h hc) (not_lt.2 hP)

theorem Pot_inj {M β κ κ' : ℝ} (hM : 0 ≤ M) (hβ : 0 ≤ β) (h : 0 < κ) (h' : 0 < κ')
    (hP : Pot M β κ = Pot M β κ') : κ = κ' :=
  le_antisymm (le_of_Pot_le hM hβ h' hP.le) (le_of_Pot_le hM hβ h hP.ge)

theorem continuousOn_Pot {M β : ℝ} : ContinuousOn (Pot M β) (Set.Ioi 0) := by
  intro κ hκ
  have hκ : 0 < κ := hκ
  have l1 := one_le_log hκ.le
  have n1 : 1 + κ ≠ 0 := by positivity
  have n2 : 3 + κ ≠ 0 := by positivity
  have n3 : κ / (1 + κ) ≠ 0 := by positivity
  have n4 : Real.log (3 + κ) ≠ 0 := by linarith
  refine ContinuousAt.continuousWithinAt ?_
  unfold Pot Psi Slk
  have c1 : ContinuousAt (fun κ : ℝ => Real.log (1 + κ)) κ :=
    ContinuousAt.log (by fun_prop) n1
  have c2 : ContinuousAt (fun κ : ℝ => Real.log (3 + κ)) κ :=
    ContinuousAt.log (by fun_prop) n2
  have c3 : ContinuousAt (fun κ : ℝ => Real.log (κ / (1 + κ))) κ :=
    ContinuousAt.log (continuousAt_id.div (by fun_prop) n1) n3
  have c4 : ContinuousAt (fun κ : ℝ => 1 / Real.log (3 + κ)) κ := continuousAt_const.div c2 n4
  fun_prop

/-- Every value below `Pot β` is taken at a width in `(0, β]`. -/
theorem exists_width {M β y : ℝ} (hM : 0 < M) (hβ : 0 < β) (hy : y ≤ Pot M β β) :
    ∃ κ, 0 < κ ∧ κ ≤ β ∧ Pot M β κ = y := by
  set s := min β (Real.exp ((y - c₀ * β) / M - 2)) with hs
  have hs0 : 0 < s := lt_min hβ (Real.exp_pos _)
  have hsβ : s ≤ β := min_le_left _ _
  have hlow : Pot M β s ≤ y := by
    have h1 := Slk_le_two hs0 hsβ
    have h2 : Real.log (s / (1 + s)) ≤ (y - c₀ * β) / M - 2 := by
      rw [← Real.log_exp ((y - c₀ * β) / M - 2)]
      refine Real.log_le_log (by positivity) ((div_le_self hs0.le (by linarith)).trans ?_)
      exact min_le_right _ _
    have h3 : M * Slk β s ≤ y - c₀ * β := by
      calc M * Slk β s ≤ M * ((y - c₀ * β) / M) := by gcongr; linarith
        _ = _ := by field_simp
    have h4 : Psi s ≤ c₀ * β := by
      have := Psi_diff_le le_rfl hs0.le
      have e : Psi 0 = 0 := by simp [Psi]
      have := mul_le_mul_of_nonneg_left hsβ c₀_pos.le
      linarith
    unfold Pot; linarith
  obtain ⟨κ, hκ, h⟩ := intermediate_value_Icc hsβ
    (continuousOn_Pot.mono fun x hx => hs0.trans_le hx.1) ⟨hlow, hy⟩
  exact ⟨κ, hs0.trans_le hκ.1, hκ.2, h⟩

/-- **The margin of one step of the potential.** With `q = M · dens β κ / c₀` it is at least
`log 2 · q/(1 + q)`: close to `100%` when `q` is large, and `M dens/c₀` at weak coupling. -/
theorem margin_ge {M β κ κ' : ℝ} (hM : 0 ≤ M) (hβ : 0 ≤ β) (h' : 0 < κ') (h : κ' ≤ κ)
    (hP : Pot M β κ' = Pot M β κ - Real.log 2) :
    Real.log 2 * (M * dens β κ / (c₀ + M * dens β κ)) ≤ margin κ κ' := by
  have hc := c₀_pos
  have hg := dens_pos hβ (h'.trans_le h)
  have h1 := mul_le_mul_of_nonneg_left (Slk_diff hβ h' h) hM
  have h2 := Psi_diff_le h'.le h
  have e : margin κ κ' = M * (Slk β κ - Slk β κ') := by
    unfold Pot at hP; unfold margin; linarith
  have h3 : Real.log 2 - margin κ κ' ≤ c₀ * (κ - κ') := by unfold margin; linarith
  have hq : 0 ≤ M * dens β κ := by positivity
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  have h4 := mul_le_mul_of_nonneg_left h3 hq
  have h5 := mul_le_mul_of_nonneg_left (h1.trans e.ge) hc.le
  nlinarith

end YangMills.TrackTD

#print axioms YangMills.TrackTD.budget_necessary
#print axioms YangMills.TrackTD.minimax
#print axioms YangMills.TrackTD.margin_ge
