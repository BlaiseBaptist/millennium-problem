import YangMills.TrackOS.Boxes

/-!
# Track OS, part 3: exceptional steps with a bounded loss

`StepLoss b δ L₀ A J`: the one-step inequality, where the real box at step `n` may need `k n` further factors
`b`, and the losses add up to at most `J` along the whole orbit, with `J` independent of `β`. The losses may
depend on `β` and sit anywhere (first steps, or the crossover).

`su2ScalingSeed_of_stepLoss`: it still gives T3 with `TwoSpacing`. The rate is unchanged, since the
side grows only by the constant `b ^ J`. `StepLoss` is **open**; `OneStep` is the case `J = 0`.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMills.TrackF YangMills.TrackME

namespace YangMills.TrackOS

/-- **UNPROVED INPUT.** One-step domination with losses `k n` of total at most `J`. -/
def StepLoss (b : ℕ) (δ : ℝ) (L₀ : ℕ) (A : ℝ) (J : ℕ) : Prop :=
  ∀ᶠ β in atTop, ∃ k : ℕ → ℕ, (∑ i ∈ Finset.range ⌊A * β⌋₊, k i) ≤ J ∧
    ∀ n m : ℕ, n + 1 ≤ ⌊A * β⌋₊ → n + m + 1 ≤ ⌊A * β⌋₊ + J →
      defectW UGroup.su2 (decW UGroup.su2 b β n) (b ^ (m + 1 + k n) * L₀) ≤
        max (defectW UGroup.su2 (decW UGroup.su2 b β (n + 1)) (b ^ m * L₀)) δ

/-- Telescoping with losses: the side at step `n` is `b ^ (r + Σ_{n ≤ i < N} k i)`, `r = N - n`. -/
theorem telescope_loss {W : ℕ → ℕ → ℝ} {δ : ℝ} {b L₀ N J : ℕ} {k : ℕ → ℕ}
    (hk : ∑ i ∈ Finset.range N, k i ≤ J)
    (h : ∀ n m, n + 1 ≤ N → n + m + 1 ≤ N + J →
      W n (b ^ (m + 1 + k n) * L₀) ≤ max (W (n + 1) (b ^ m * L₀)) δ) :
    ∀ r n, n + r = N → W n (b ^ (r + ∑ i ∈ Finset.Ico n N, k i) * L₀) ≤ max (W N L₀) δ := by
  intro r
  induction r with
  | zero => rintro n rfl; simp
  | succ r ih =>
    intro n hn
    have hsum : ∑ i ∈ Finset.Ico n N, k i = k n + ∑ i ∈ Finset.Ico (n + 1) N, k i :=
      Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    have hle : ∑ i ∈ Finset.Ico (n + 1) N, k i ≤ J := by
      refine le_trans (Finset.sum_le_sum_of_subset fun i hi => ?_) hk
      simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
    have h1 := h n (r + ∑ i ∈ Finset.Ico (n + 1) N, k i) (by omega) (by omega)
    rw [hsum, show r + 1 + (k n + ∑ i ∈ Finset.Ico (n + 1) N, k i) =
      r + ∑ i ∈ Finset.Ico (n + 1) N, k i + 1 + k n by ring]
    exact h1.trans (max_le (ih (n + 1) (by omega)) (le_max_right _ _))

/-- `OneStep`, asked at a slightly larger rate, is the case without loss. -/
theorem stepLoss_of_oneStep {δ A : ℝ} {L₀ : ℕ} (hA : 0 ≤ A) (h : OneStep δ L₀ A) :
    StepLoss 2 δ L₀ A 0 := by
  filter_upwards [h, eventually_ge_atTop 0] with β h1 hβ
  refine ⟨fun _ => 0, by simp, fun n m _ hnm => ?_⟩
  exact h1 n m ((Nat.cast_le.2 (by simpa using hnm)).trans (Nat.floor_le (by positivity)))

/-- **T3 from the one-step inequality with bounded total loss.** `StepLoss` and `TwoSpacing` are open;
the terminal input is proved for `A > 1 / c0 b`. -/
theorem su2ScalingSeed_of_stepLoss {b L₀ J : ℕ} {δ A C α b' K : ℝ} (hb : 2 ≤ b) (hL₀ : 8 ≤ L₀)
    (hC : 0 ≤ C) (hK : 0 < K) (hb' : 0 < b') (hA : 1 / TrackSF.c0 b < A)
    (hlo : c₀ < A * Real.log b) (hhi : A * Real.log b < (1 + α / 4) * c₀) (hδ : δ ≤ 0.02)
    (h1 : StepLoss b δ L₀ A J) (h3 : TwoSpacing C α b' K) : SU2ScalingSeed := by
  have hcb := TrackSF.c0_pos hb
  have hA0 : 0 < A := lt_trans (by positivity) hA
  have h2 : Terminal b 0.02 L₀ fun β => ⌊A * β⌋₊ :=
    terminal_of_rate hb hA hcb (TrackSF.h0_pos b).le (by norm_num)
  have hc := c₀_pos
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hl : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hL : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  have hL1 : (1 : ℝ) ≤ L₀ := by exact_mod_cast (by omega : 1 ≤ L₀)
  obtain ⟨s, hs1, hs2⟩ := exists_between ((div_lt_iff₀ hc).2 hhi)
  have hs0 : 0 < s := lt_trans (div_pos (hc.trans hlo) hc) hs1
  refine su2ScalingSeed_of_lossy hC hK hb' (by linarith) h3 (Eventually.frequently ?_)
  filter_upwards [h1, h2, eventually_ge_atTop 0,
    eventually_exp_le (M := Real.log L₀ + J * Real.log b) hs0 ((div_lt_iff₀ hc).1 hs1),
    eventually_le_exp (M := Real.log b) hlo] with β ⟨k, hk, a1⟩ a2 hβ hup hdn
  set N := ⌊A * β⌋₊ with hN
  have hfl : (N : ℝ) ≤ A * β := Nat.floor_le (by positivity)
  have hfl' : A * β < N + 1 := Nat.lt_floor_add_one _
  set S := ∑ i ∈ Finset.Ico 0 N, k i with hS
  have hSJ : S ≤ J := by rw [hS, ← Finset.range_eq_Ico]; exact hk
  have ht := telescope_loss (W := fun n L => defectW UGroup.su2 (decW UGroup.su2 b β n) L)
    hk a1 N 0 (by omega)
  have e2 : ((b ^ (N + S) : ℕ) : ℝ) = Real.exp (((N + S : ℕ) : ℝ) * Real.log b) := by
    push_cast; rw [show ((N : ℝ) + S) * Real.log b = ((N + S : ℕ) : ℝ) * Real.log b by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hb0]
  have hSJ' : (S : ℝ) ≤ J := by exact_mod_cast hSJ
  refine ⟨b ^ (N + S) * L₀, hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity)), ?_, hdn.trans ?_,
    le_trans ?_ hup⟩
  · rw [← defectW_wilson]; exact ht.trans (max_le a2 hδ)
  · rw [Nat.cast_mul, e2]
    refine le_trans (Real.exp_le_exp.2 ?_) (le_mul_of_one_le_right (Real.exp_pos _).le hL1)
    have : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    push_cast; nlinarith
  · rw [Nat.cast_mul, e2, show Real.log L₀ + J * Real.log b + A * Real.log b * β =
      (J * Real.log b + A * Real.log b * β) + Real.log L₀ by ring, Real.exp_add, Real.exp_log hL]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hL.le
    push_cast; nlinarith

/-- The case `b = 2`, `A = 4.1`: any bounded total loss is allowed. -/
theorem su2ScalingSeed_of_stepLoss_two {L₀ J : ℕ} {δ C α b' K : ℝ} (hL₀ : 8 ≤ L₀) (hC : 0 ≤ C)
    (hK : 0 < K) (hb' : 0 < b') (hα : 1 / 4 ≤ α) (hδ : δ ≤ 0.02) (h1 : StepLoss 2 δ L₀ 4.1 J)
    (h3 : TwoSpacing C α b' K) : SU2ScalingSeed := by
  have hlo : c₀ < 4.1 * Real.log 2 := by
    have := rate_four_admissible.1
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  refine su2ScalingSeed_of_stepLoss le_rfl hL₀ hC hK hb' (by rw [TrackSF.c0_two]; norm_num)
    (by exact_mod_cast hlo) (by exact_mod_cast TrackSF.rate_admissible hα) hδ h1 h3

end YangMills.TrackOS

#print axioms YangMills.TrackOS.stepLoss_of_oneStep
#print axioms YangMills.TrackOS.su2ScalingSeed_of_stepLoss
#print axioms YangMills.TrackOS.su2ScalingSeed_of_stepLoss_two
