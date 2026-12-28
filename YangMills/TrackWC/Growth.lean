import YangMills.TrackWC.CompareQ
import YangMills.TrackWC.WeightsQ
import YangMills.TrackWC.Gap
import YangMills.TrackWC.Main

/-!
# Track WC, part 34: the step inequality for a number of steps that grows with `β`

* `box_step`: for `β` large, all `n, n' ≤ log log β` and all boxes with `(a L)^225 ≤ log β`,
  `D(f_n, a L) < D(f_n', L)`, as soon as the constants of the two boxes have the gap `1 / (20 L²)`.
* `step_growth`: the step inequality for all `n, m ≤ K β`, and losses `k ≤ K β`, with `K β = ⌊log log β / 500⌋`.
  For `b = 2, 3` and even `L₀ ≥ 8`.

**What this does not give**: T3 needs `n` and `m` up to order `β`. Here the boxes are at most a power of `log β`, far
below the correlation length. See `docs/tracks/WC.md` for what stops the method. It says nothing about confinement.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMills.TrackD YangMills.TrackF
  YangMills.TrackOS

namespace YangMills.TrackWC

/-- **Boxes up to a power of `log β`.** -/
theorem box_step {b : ℕ} (hb : 2 ≤ b) : ∀ᶠ β : ℝ in atTop, ∀ n n' : ℕ, (n : ℝ) ≤ Real.log (Real.log β) →
    (n' : ℝ) ≤ Real.log (Real.log β) → ∀ (a L : ℕ) [NeZero a] [NeZero L] [NeZero (a * L)], Even L →
      hS (a * L) + 1 / (20 * (L : ℝ) ^ 2) ≤ hS L → ((a * L : ℕ) : ℝ) ^ 225 ≤ Real.log β →
        defectW UGroup.su2 (decW UGroup.su2 b β n) (a * L) < defectW UGroup.su2 (decW UGroup.su2 b β n') L := by
  obtain ⟨k, hk, h⟩ := defect_q
  have hk0 : 0 < k := by linarith
  set C := k * (2 ^ 31) ^ 28 with hC
  have hC0 : 0 < C := by positivity
  have hlog := (Real.isLittleO_pow_log_id_atTop (n := 11)).bound (inv_pos.2 hk0)
  filter_upwards [weights_q hb, hlog, Real.tendsto_log_atTop.eventually_ge_atTop (C ^ 225),
    Real.tendsto_log_atTop.eventually_gt_atTop 0, eventually_gt_atTop 0] with β hW hl hCy hy0 hβ
    n n' hn hn' a L _ _ _ hL hgap hbox
  have hexp : k * Real.log β ^ 11 ≤ β := by
    rw [Real.norm_of_nonneg (by positivity), id, Real.norm_of_nonneg hβ.le, inv_mul_eq_div, le_div_iff₀ hk0] at hl
    linarith
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hLM : (L : ℝ) ≤ ((a * L : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left L (Nat.pos_of_ne_zero (NeZero.ne a))
  have hq1 : ∀ x : ℕ, (1 : ℝ) ≤ x → 1 ≤ qL x := fun x hx => by
    unfold qL; linarith [one_le_pow₀ hx (n := 8)]
  have good : ∀ x : ℕ, (1 : ℝ) ≤ x → (x : ℝ) ≤ ((a * L : ℕ) : ℝ) → Good k (qL x) β := fun x hx hxM => by
    refine ⟨hβ, ?_, hexp⟩
    have e : k * qL x ^ 28 = C * (x : ℝ) ^ 224 := by
      unfold qL; rw [hC, mul_pow, ← pow_mul (x : ℝ), mul_assoc]
    rw [e]
    by_cases hc : (x : ℝ) ≤ C
    · refine le_trans ?_ hCy
      calc C * (x : ℝ) ^ 224 ≤ C * C ^ 224 := by gcongr
        _ = C ^ 225 := by rw [← pow_succ']
    · refine le_trans ?_ hbox
      calc C * (x : ℝ) ^ 224 ≤ x * (x : ℝ) ^ 224 := by gcongr; exact (not_le.1 hc).le
        _ = (x : ℝ) ^ 225 := by rw [← pow_succ']
        _ ≤ _ := by gcongr
  have small : ∀ x : ℕ, (1 : ℝ) ≤ x → Good k (qL x) β → 1 / Real.log β ≤ 1 / qL x ^ 2 := fun x hx g => by
    have h1 := hq1 x hx
    refine one_div_le_one_div_of_le (by positivity) (le_trans ?_ g.box)
    calc qL x ^ 2 ≤ qL x ^ 28 := pow_le_pow_right₀ h1 (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)
  obtain ⟨c, hc, hB⟩ := hW n hn
  obtain ⟨c', hc', hB'⟩ := hW n' hn'
  obtain ⟨f1, f2⟩ := decW_cont hb β n
  obtain ⟨f1', f2'⟩ := decW_cont hb β n'
  have g1 := good (a * L) (hL1.trans hLM) le_rfl
  have g2 := good L hL1 hLM
  obtain ⟨p1, p2, p3⟩ := h (a * L) (hL.mul_left a) β _ _ g1 (by positivity) (small _ (hL1.trans hLM) g1) le_rfl _ c
    f1 f2 hc hB
  obtain ⟨r1, r2, r3⟩ := h L hL β _ _ g2 (by positivity) (small _ hL1 g2) le_rfl _ c' f1' f2' hc' hB'
  have hD := Dw_sub_q (b := a) (L := L) hβ r1 r2 p1 p2
  have e1 : 33 / qL (a * L) ≤ 33 / qL L := by
    unfold qL
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
  have e2 : 66 / qL L < 1 / (20 * (L : ℝ) ^ 2) := by
    have h28 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 8 := pow_le_pow_right₀ hL1 (by norm_num)
    have h2 : 0 < (L : ℝ) ^ 2 := by positivity
    unfold qL
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have e3 : 66 / qL L = 33 / qL L + 33 / qL L := by ring
  have h3 := (abs_le.1 p3).2
  have h4 := (abs_le.1 r3).1
  linarith

/-- The number of steps. -/
def Kg (β : ℝ) : ℕ := ⌊Real.log (Real.log β) / 500⌋₊

theorem Kg_tendsto : Tendsto Kg atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).atTop_div_const (by norm_num))

/-- **The step inequality for SU(2) in four dimensions, with a number of steps that grows with `β`**: strict, without
`δ`, and also with losses `k`. -/
theorem step_growth {b L₀ : ℕ} (hb : 2 ≤ b) (hb3 : b ≤ 3) (hL₀ : 1 ≤ L₀) (he : Even L₀) (h : Gap b L₀) :
    ∀ᶠ β in atTop, ∀ n ≤ Kg β, ∀ m ≤ Kg β, ∀ k ≤ Kg β,
      defectW UGroup.su2 (decW UGroup.su2 b β n) (b ^ (m + 1 + k) * L₀) <
        defectW UGroup.su2 (decW UGroup.su2 b β (n + 1)) (b ^ m * L₀) := by
  have hT : Tendsto (fun β : ℝ => Real.log (Real.log β)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL0 : (0 : ℝ) < L₀ := by exact_mod_cast hL₀
  filter_upwards [box_step hb, hT.eventually_ge_atTop (100 * (225 * (1.1 + Real.log L₀))), hT.eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with β hβ ht ht2 hy n hn m hm k hk
  set t := Real.log (Real.log β) with htd
  have hK : (Kg β : ℝ) ≤ t / 500 := Nat.floor_le (by linarith)
  have hn' : (n : ℝ) ≤ Kg β := by exact_mod_cast hn
  have hm' : (m : ℝ) ≤ Kg β := by exact_mod_cast hm
  have hk' : (k : ℝ) ≤ Kg β := by exact_mod_cast hk
  have hbp : ∀ j, 1 ≤ b ^ j := fun j => Nat.one_le_pow _ _ (by omega)
  have i1 : NeZero (b ^ (k + 1)) := ⟨by have := hbp (k + 1); omega⟩
  have i2 : NeZero (b ^ m * L₀) := ⟨Nat.mul_ne_zero (by have := hbp m; omega) (by omega)⟩
  have i3 : NeZero (b ^ (k + 1) * (b ^ m * L₀)) := ⟨Nat.mul_ne_zero i1.ne i2.ne⟩
  have e : b ^ (m + 1 + k) * L₀ = b ^ (k + 1) * (b ^ m * L₀) := by ring
  have hbox : ((b ^ (k + 1) * (b ^ m * L₀) : ℕ) : ℝ) ^ 225 ≤ Real.log β := by
    rw [← e]
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have hlb : Real.log b ≤ 1.1 := by
      have h3 : (b : ℝ) ≤ 3 := by exact_mod_cast hb3
      linarith [Real.log_le_log hb0 h3, Real.log_three_lt_d9]
    rw [← Real.log_le_log_iff (by positivity) hy, Real.log_pow]
    push_cast
    rw [Real.log_mul (by positivity) hL0.ne', Real.log_pow]
    push_cast
    have h1 : ((m : ℝ) + 1 + k) * Real.log b ≤ (2 * (t / 500) + 1) * 1.1 :=
      mul_le_mul (by linarith) hlb (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))) (by linarith)
    linarith
  simp only [e]
  exact hβ n (n + 1) (by linarith) (by push_cast; linarith) (b ^ (k + 1)) (b ^ m * L₀) (he.mul_left _)
    ((h.pow (by omega) k) (b ^ m * L₀) (Nat.le_mul_of_pos_left L₀ (hbp m)) i2 i3) hbox

/-- Scale factor 3, every even `L₀ ≥ 8`. -/
theorem step_growth_three {L₀ : ℕ} (hL₀ : 8 ≤ L₀) (he : Even L₀) : ∀ᶠ β in atTop, ∀ n ≤ Kg β, ∀ m ≤ Kg β,
    defectW UGroup.su2 (decW UGroup.su2 3 β n) (3 ^ (m + 1) * L₀) <
      defectW UGroup.su2 (decW UGroup.su2 3 β (n + 1)) (3 ^ m * L₀) := by
  filter_upwards [step_growth (by norm_num) le_rfl (by omega) he fun L h => gap_three L (hL₀.trans h)]
    with β hβ n hn m hm using hβ n hn m hm 0 (Nat.zero_le _)

/-- Scale factor 2, every even `L₀ ≥ 8`. -/
theorem step_growth_two {L₀ : ℕ} (hL₀ : 8 ≤ L₀) (he : Even L₀) : ∀ᶠ β in atTop, ∀ n ≤ Kg β, ∀ m ≤ Kg β,
    defectW UGroup.su2 (decW UGroup.su2 2 β n) (2 ^ (m + 1) * L₀) <
      defectW UGroup.su2 (decW UGroup.su2 2 β (n + 1)) (2 ^ m * L₀) := by
  filter_upwards [step_growth le_rfl (by norm_num) (by omega) he fun L h => gap_two L (hL₀.trans h)]
    with β hβ n hn m hm using hβ n hn m hm 0 (Nat.zero_le _)

/-- The open input `StepTo`, for a stopping step `N ≤ K`. -/
theorem stepTo_growth {b L₀ : ℕ} (hb : 2 ≤ b) (hb3 : b ≤ 3) (hL₀ : 1 ≤ L₀) (he : Even L₀) (h : Gap b L₀) (δ : ℝ)
    {N : ℝ → ℕ} (hN : ∀ β, N β ≤ Kg β) : StepTo b δ L₀ N := by
  filter_upwards [step_growth hb hb3 hL₀ he h] with β hβ n m hnm
  have := hN β
  exact (hβ n (by omega) m (by omega) 0 (Nat.zero_le _)).le.trans (le_max_left _ _)

end YangMills.TrackWC
