import YangMills.TrackBH.Ladder
import YangMills.TrackA.Purity
import YangMills.TrackBF.Seed
import YangMills.TrackB.Equicontinuity

/-!
# Track NW: concavity of the defect in the scale

`ScaleConcave G β L₀`: `log D(β, L)` is concave in `log L` along doublings, from `L₀` on:
`D(L) D(4L) ≤ D(2L)²` while `D(L), D(2L) > 0.058`. This is an **unproved** property for SU(2); it appears only as a hypothesis.

What it would do: one doubling at which the defect drops by a fixed factor, at a scale where
perturbation theory applies, is carried to all larger scales (`exists_le_or`).

* `su2ScalingSeed_of_concave`: T3 from `ConcaveDrop`.
* `seed_iff_drop`: given concavity at `β`, a seed is the same as one drop.
* `z2_not_concaveDrop`: for ℤ₂ at `β ≥ 1`, concavity excludes every drop.
* `concave_not_add`: concavity is not kept by sums. The defect of two decoupled theories is the sum of
  their defects, so concavity cannot follow from properties kept by decoupled products.
* `step_add`: a step bound with a superadditive function is kept by sums.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology YangMillsMassGap YangMillsMassGap.G5A

namespace YangMills.TrackNW

/-! ## Sequences -/

/-- `u` is log-concave as long as it stays above `δ`. -/
def LogConcave (δ : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ k, δ < u k → δ < u (k + 1) → u k * u (k + 2) ≤ u (k + 1) ^ 2

/-- One drop by the factor `r` is repeated until `u` is at most `δ`. -/
theorem exists_le_or {δ : ℝ} (hδ : 0 ≤ δ) {u : ℕ → ℝ} (h : LogConcave δ u) {r : ℝ} (hr : 0 ≤ r)
    (h1 : u 1 ≤ r * u 0) (k : ℕ) :
    (∃ j ≤ k, u j ≤ δ) ∨ (u k ≤ r ^ k * u 0 ∧ u (k + 1) ≤ r * u k) := by
  induction k with
  | zero => exact Or.inr ⟨by simp, h1⟩
  | succ k ih =>
    rcases ih with ⟨j, hj, hz⟩ | ⟨hp, hs⟩
    · exact Or.inl ⟨j, by omega, hz⟩
    · by_cases h2 : u (k + 1) ≤ δ
      · exact Or.inl ⟨k + 1, le_rfl, h2⟩
      by_cases h3 : u k ≤ δ
      · exact Or.inl ⟨k, by omega, h3⟩
      rw [not_le] at h2 h3
      refine Or.inr ⟨?_, ?_⟩
      · calc u (k + 1) ≤ r * u k := hs
          _ ≤ r * (r ^ k * u 0) := mul_le_mul_of_nonneg_left hp hr
          _ = _ := by ring
      · have h4 : u k * u (k + 2) ≤ u k * (r * u (k + 1)) := by
          calc u k * u (k + 2) ≤ u (k + 1) * u (k + 1) := by rw [← sq]; exact h k h3 h2
            _ ≤ (r * u k) * u (k + 1) := mul_le_mul_of_nonneg_right hs (hδ.trans h2.le)
            _ = _ := by ring
        exact le_of_mul_le_mul_left h4 (hδ.trans_lt h3)

/-- **Concavity is not kept by sums.** Both summands are log-concave, positive and tend to `0`. -/
theorem concave_not_add : ∃ u v : ℕ → ℝ, LogConcave 0 u ∧ LogConcave 0 v ∧
    (∀ k, 0 < u k ∧ 0 < v k) ∧ Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) ∧
    ¬ LogConcave 0.058 (fun k => u k + v k) := by
  refine ⟨fun k => (1 / 10 : ℝ) ^ k, fun k => (9 / 10 : ℝ) ^ k, ?_, ?_, fun k => ⟨by positivity,
    by positivity⟩, tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), ?_⟩
  · intro k _ _; exact le_of_eq (by ring)
  · intro k _ _; exact le_of_eq (by ring)
  · intro h
    have := h 0 (by norm_num) (by norm_num)
    norm_num at this

/-- A bound of one step by a superadditive function is kept by sums. -/
theorem step_add {Φ : ℝ → ℝ} (hΦ : ∀ a b, 0 ≤ a → 0 ≤ b → Φ a + Φ b ≤ Φ (a + b)) {u v : ℕ → ℝ}
    (hu0 : ∀ k, 0 ≤ u k) (hv0 : ∀ k, 0 ≤ v k) (hu : ∀ k, u (k + 1) ≤ Φ (u k))
    (hv : ∀ k, v (k + 1) ≤ Φ (v k)) (k : ℕ) : u (k + 1) + v (k + 1) ≤ Φ (u k + v k) :=
  (add_le_add (hu k) (hv k)).trans (hΦ _ _ (hu0 k) (hv0 k))

/-! ## The defect -/

variable {d : ℕ}

/-- **Scale concavity** at coupling `β`, from `L₀` on, as long as the defect is above the threshold.
Unproved for SU(2). -/
def ScaleConcave (G : UGroup d) (β : ℝ) (L₀ : ℕ) : Prop :=
  ∀ L, L₀ ≤ L → 0.058 < defect G β L → 0.058 < defect G β (2 * L) →
    defect G β L * defect G β (4 * L) ≤ defect G β (2 * L) ^ 2

/-- **Concavity and one drop.** For `β ≥ β₀` some `L ≤ K · twoLoopLength β` has defect at most `U`,
the defect falls by the factor `r` from `L` to `2L`, and it is scale concave from `L` on.
Unproved for SU(2). -/
def ConcaveDrop (U K r β₀ : ℝ) : Prop :=
  ∀ β, β₀ ≤ β → ∃ L : ℕ, 2 ≤ L ∧ (L : ℝ) ≤ K * twoLoopLength β ∧ defect UGroup.su2 β L ≤ U ∧
    defect UGroup.su2 β (2 * L) ≤ r * defect UGroup.su2 β L ∧ ScaleConcave UGroup.su2 β L

theorem logConcave_of_scaleConcave {G : UGroup d} {β : ℝ} {L₀ L : ℕ} (h : ScaleConcave G β L₀)
    (hL : L₀ ≤ L) : LogConcave 0.058 fun k => defect G β (2 ^ k * L) := by
  intro k g1 g2
  have h1 := h (2 ^ k * L) (hL.trans (Nat.le_mul_of_pos_left L (by positivity)))
  have e1 : 4 * (2 ^ k * L) = 2 ^ (k + 2) * L := by ring
  have e2 : 2 * (2 ^ k * L) = 2 ^ (k + 1) * L := by ring
  rw [e1, e2] at h1
  exact h1 g1 g2

/-- One drop and concavity bring the defect to `0.058` after `k` doublings, if `r^k U ≤ 0.058`. -/
theorem exists_defect_le {G : UGroup d} {β : ℝ} {L : ℕ} (h : ScaleConcave G β L) {r U : ℝ}
    (hr : 0 ≤ r) (hU : defect G β L ≤ U) (h1 : defect G β (2 * L) ≤ r * defect G β L) {k : ℕ}
    (hk : r ^ k * U ≤ 0.058) : ∃ j ≤ k, defect G β (2 ^ j * L) ≤ 0.058 := by
  rcases exists_le_or (by norm_num) (logConcave_of_scaleConcave h le_rfl) hr
    (by simpa using h1) k with h2 | ⟨h2, -⟩
  · exact h2
  · exact ⟨k, le_rfl, h2.trans (le_trans
      (mul_le_mul_of_nonneg_left (by simpa using hU) (pow_nonneg hr k)) hk)⟩

/-- **T3 from scale concavity and one uniform drop.** The hypothesis is open. -/
theorem su2ScalingSeed_of_concave {U K r β₀ : ℝ} (hK : 0 < K) (hr : 0 ≤ r) (hr1 : r < 1)
    (h : ConcaveDrop U K r β₀) : SU2ScalingSeed := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, r ^ k * U ≤ 0.058 := by
    have h1 : Tendsto (fun k : ℕ => r ^ k * U) atTop (𝓝 (0 * U)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).mul_const U
    rw [zero_mul] at h1
    exact (h1.eventually_le_const (by norm_num)).exists
  obtain ⟨c, hc⟩ := eventually_atTop.1 (TrackBH.eventually_large U 256)
  refine ⟨2 ^ k * K, max c (max β₀ 1), by positivity, by positivity, fun β hβ => ?_⟩
  have h1 : c ≤ β := (le_max_left _ _).trans hβ
  have h2 : β₀ ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have h3 : (1 : ℝ) ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  obtain ⟨L, hL2, hLK, hd, hdrop, hcc⟩ := h β h2
  obtain ⟨j, hj, hs⟩ := exists_defect_le hcc hr hd hdrop hk
  have h256 : 256 ≤ L := (hc β h1 L hL2 hd).le
  refine ⟨2 ^ j * L, ⟨h256.trans (Nat.le_mul_of_pos_left L (by positivity)), hs⟩, ?_⟩
  push_cast
  calc (2 : ℝ) ^ j * L ≤ 2 ^ k * L :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    _ ≤ 2 ^ k * (K * twoLoopLength β) := mul_le_mul_of_nonneg_left hLK (by positivity)
    _ = _ := by ring

/-- **What concavity does at one coupling.** If the defect is scale concave from `L₀ ≥ 256` on, a seed
exists if and only if the defect drops (or vanishes) at one doubling from `L₀` on. -/
theorem seed_iff_drop {G : UGroup d} {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (h0 : 256 ≤ L₀)
    (h : ScaleConcave G β L₀) : (∃ L, SeedAt G β L) ↔
      ∃ L, L₀ ≤ L ∧ (defect G β L = 0 ∨ defect G β (2 * L) < defect G β L) := by
  constructor
  · rintro ⟨L, hs⟩
    by_contra hc
    push Not at hc
    have hp : 0 < defect G β L₀ :=
      lt_of_le_of_ne (TrackB.defect_nonneg G hβ (by omega)) (Ne.symm (hc L₀ le_rfl).1)
    have hm : ∀ k : ℕ, defect G β L₀ ≤ defect G β (2 ^ k * L₀) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have := (hc (2 ^ k * L₀) (Nat.le_mul_of_pos_left L₀ (by positivity))).2
        rw [show 2 ^ (k + 1) * L₀ = 2 * (2 ^ k * L₀) by ring]
        exact ih.trans this
    have hL : (0 : ℝ) < L := by exact_mod_cast (by have := hs.1; omega : 0 < L)
    have hlim : Tendsto (fun S : ℕ => 2 * Real.exp (-((S : ℝ) / (100 * L)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun S : ℕ => (S : ℝ) / (100 * L)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 2
    obtain ⟨S, hS⟩ := eventually_atTop.1 (hlim.eventually_lt_const hp)
    have hk : max S L ≤ 2 ^ (max S L) * L₀ :=
      (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_right _ (by omega))
    have h1 := TrackA.defect_decay hβ hs ((le_max_right S L).trans hk)
    exact absurd (hm (max S L)) (not_le.2 (h1.trans_lt (hS _ ((le_max_left S L).trans hk))))
  · rintro ⟨L, hL, hz | hd⟩
    · exact ⟨L, h0.trans hL, by rw [hz]; norm_num⟩
    · have hp : 0 < defect G β L :=
        lt_of_le_of_lt (TrackB.defect_nonneg G hβ (by omega)) hd
      set r := defect G β (2 * L) / defect G β L with hrdef
      have hr : 0 ≤ r := div_nonneg (TrackB.defect_nonneg G hβ (by omega)) hp.le
      have hr1 : r < 1 := (div_lt_one hp).2 hd
      have h1 : Tendsto (fun k : ℕ => r ^ k * defect G β L) atTop (𝓝 (0 * defect G β L)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).mul_const _
      rw [zero_mul] at h1
      obtain ⟨k, hk⟩ := (h1.eventually_le_const (by norm_num : (0 : ℝ) < 0.058)).exists
      obtain ⟨j, -, hj⟩ := exists_defect_le (fun M hM => h M (hL.trans hM)) hr le_rfl
        (by rw [hrdef, div_mul_cancel₀ _ hp.ne']) hk
      exact ⟨2 ^ j * L, (h0.trans hL).trans (Nat.le_mul_of_pos_left L (by positivity)), hj⟩

/-- **Control.** For ℤ₂ at `β ≥ 1`, scale concavity from `L₀` on forbids any drop from `L₀` on. -/
theorem z2_not_concaveDrop {β : ℝ} (hβ : 1 ≤ β) {L₀ : ℕ} (h0 : 256 ≤ L₀)
    (h : ScaleConcave TrackE.z2 β L₀) (L : ℕ) (hL : L₀ ≤ L) :
    defect TrackE.z2 β L ≤ defect TrackE.z2 β (2 * L) := by
  by_contra hc
  obtain ⟨M, hM⟩ := (seed_iff_drop (by linarith) h0 h).2 ⟨L, hL, Or.inr (not_le.1 hc)⟩
  exact TrackBF.z2_no_seed hβ M hM

end YangMills.TrackNW

#print axioms YangMills.TrackNW.su2ScalingSeed_of_concave
#print axioms YangMills.TrackNW.seed_iff_drop
#print axioms YangMills.TrackNW.z2_not_concaveDrop
#print axioms YangMills.TrackNW.concave_not_add
#print axioms YangMills.TrackNW.step_add
