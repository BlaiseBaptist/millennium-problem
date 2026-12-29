import YangMills.Decimation

/-!
# Track OS: the one-step inequality with losses, and the end of the flow at any scale factor

EXCERPT. Copied unchanged from `YangMills/TrackOS/{Stop,Boxes,Loss}.lean` of the lattice project: `Terminal` (`Stop`), `V`,
`V_nonneg`, `terminal_of_rate` (`Boxes`), `StepLoss`, `telescope_loss`, `stepLoss_of_oneStep` (`Loss`). Left out: everything
that uses `TwoSpacing` or the lattice target T3.

`StepLoss` is **open**. `Terminal` is proved here for `A > 1 / c0 b` (`terminal_of_rate`).
-/

set_option autoImplicit false

noncomputable section

open Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMills.TrackF YangMills.TrackME

namespace YangMills.TrackOS

/-- **UNPROVED INPUT.** The weight at the stopping step passes on one fixed box. -/
def Terminal (b : ℕ) (ε : ℝ) (L₀ : ℕ) (N : ℝ → ℕ) : Prop :=
  ∀ᶠ β in atTop, defectW UGroup.su2 (decW UGroup.su2 b β (N β)) L₀ ≤ ε

/-- Plaquette count entering the defect of the box `M`. -/
def V (M : ℕ) : ℝ := 2 * nP ![M, 2 * M, 2 * M, 2 * M] + nP ![2 * M, 2 * M, 2 * M, 2 * M]

theorem V_nonneg (M : ℕ) : 0 ≤ V M := by
  have := nP_nonneg ![M, 2 * M, 2 * M, 2 * M]
  have := nP_nonneg ![2 * M, 2 * M, 2 * M, 2 * M]
  unfold V; positivity

/-- The flow at scale factor `b` is at strong coupling after `⌊A β⌋` steps, for `A > 1 / c0 b`. -/
theorem terminal_of_rate {b L₀ : ℕ} (hb : 2 ≤ b) {A ε : ℝ} (hA : 1 / TrackSF.c0 b < A)
    (hc : 0 < TrackSF.c0 b) (hh : 0 ≤ TrackSF.h0 b) (hε : 0 < ε) :
    Terminal b ε L₀ fun β => ⌊A * β⌋₊ := by
  have hV := V_nonneg L₀
  set e := ε / (V L₀ + 1) with he'
  have he : 0 < e := by positivity
  set c := TrackSF.c0 b
  set h := TrackSF.h0 b
  have hg : 0 < A * c - 1 := by rw [div_lt_iff₀ hc] at hA; linarith
  have hA0 : 0 < A := lt_trans (by positivity) hA
  have hlog := Real.isLittleO_log_id_atTop.bound (show 0 < (A * c - 1) / (2 * (h + 1)) by positivity)
  filter_upwards [hlog, eventually_ge_atTop 1, eventually_ge_atTop (1 / A),
    eventually_ge_atTop (2 * (h * Real.log (Real.pi ^ 2 / e) + c) / (A * c - 1))] with β h1 h2 h4 h3
  have hβ : 0 < β := by linarith
  simp only [id, Real.norm_eq_abs, abs_of_pos hβ, abs_of_nonneg (Real.log_nonneg h2)] at h1
  have hn1 : 1 ≤ ⌊A * β⌋₊ := by
    rw [Nat.one_le_floor_iff]; rw [div_le_iff₀ hA0] at h4; linarith
  have hfl := Nat.lt_floor_add_one (A * β)
  have key : (β + h * Real.log (β * Real.pi ^ 2 / e)) / c ≤ (⌊A * β⌋₊ : ℝ) := by
    rw [div_le_iff₀ hc, mul_div_assoc, Real.log_mul hβ.ne' (by positivity)]
    rw [div_le_iff₀ hg] at h3
    have h5 : h * Real.log β ≤ (A * c - 1) / 2 * β := by
      calc h * Real.log β ≤ (h + 1) * Real.log β := by nlinarith [Real.log_nonneg h2]
        _ ≤ (h + 1) * ((A * c - 1) / (2 * (h + 1)) * β) := by gcongr
        _ = _ := by field_simp
    nlinarith
  have hcp := decW_cont_pos UGroup.su2 b β ⌊A * β⌋₊
  refine (TrackSF.defectW_le hcp.1 hcp.2 he.le (fun u => TrackSF.su2_sharp_steps hβ hb le_rfl he hn1
    key u) L₀).trans ?_
  change V L₀ * e ≤ ε
  rw [he', mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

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

end YangMills.TrackOS
