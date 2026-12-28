import YangMills.TrackE.SU2
import YangMills.TrackE.Z2
import YangMills.TrackB.Coupling
import YangMills.TrackJ.Wilson

/-!
# Track BH, part 1: step scaling (after Lüscher), with the defect as the coupling

`NFP G U η L₀` (no approximate fixed point) and `UV U K β₀` (ultraviolet control) are
**unproved inputs**. They appear only as hypotheses.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology YangMillsMassGap YangMillsMassGap.G5A

namespace YangMills.TrackBH

variable {d : ℕ}

/-- The lattice step-scaling set `Σ(u, L)`: values of the defect at `2L` when it is `u` at `L`.
Only couplings `β ≥ b` are used; `b = 0` gives the full set. -/
def stepSet (G : UGroup d) (b u : ℝ) (L : ℕ) : Set ℝ :=
  {u' | ∃ β, b ≤ β ∧ 0 ≤ β ∧ defect G β L = u ∧ defect G β (2 * L) = u'}

/-- **NFP (one step).** For `L ≥ L₀` and `u ∈ [0.058, U]`, every element of `Σ(u, L)`, over
couplings `β ≥ b`, is at most `u - η`. -/
def NFP (G : UGroup d) (U η : ℝ) (L₀ : ℕ) (b : ℝ) : Prop :=
  ∀ L, L₀ ≤ L → ∀ u, 0.058 ≤ u → u ≤ U → ∀ u' ∈ stepSet G b u L, u' ≤ u - η

/-- **Descent (the weak form of NFP).** For `β ≥ b` and `L ≥ L₀`, a defect at most `U` at `L`
becomes at most `0.058` after at most `M` doublings. `M` does not depend on `β` or `L`. -/
def Descent (G : UGroup d) (U : ℝ) (M L₀ : ℕ) (b : ℝ) : Prop :=
  ∀ β, b ≤ β → 0 ≤ β → ∀ L, L₀ ≤ L → defect G β L ≤ U →
    ∃ j ≤ M, defect G β (2 ^ j * L) ≤ 0.058

/-- **UV.** For `β ≥ β₀` the SU(2) defect is at most `U` at some `L ≤ K · twoLoopLength β`. -/
def UV (U K β₀ : ℝ) : Prop :=
  ∀ β, β₀ ≤ β → ∃ L : ℕ, 2 ≤ L ∧ defect UGroup.su2 β L ≤ U ∧ (L : ℝ) ≤ K * twoLoopLength β

theorem nfp_iff_forall (G : UGroup d) (U η : ℝ) (L₀ : ℕ) (b : ℝ) :
    NFP G U η L₀ b ↔ ∀ L, L₀ ≤ L → ∀ β, b ≤ β → 0 ≤ β → 0.058 ≤ defect G β L →
      defect G β L ≤ U → defect G β (2 * L) ≤ defect G β L - η := by
  constructor
  · intro h L hL β hb hβ h1 h2
    exact h L hL _ h1 h2 _ ⟨β, hb, hβ, rfl, rfl⟩
  · rintro h L hL u h1 h2 u' ⟨β, hb, hβ, rfl, rfl⟩
    exact h L hL β hb hβ h1 h2

/-- The defect vanishes at `β = 0`. -/
theorem defect_zero (G : UGroup d) (L : ℕ) : defect G 0 L = 0 := by
  have h := fun a b c e => ((TrackJ.wilson_wilsonLike G).elementary a b c e).1
  rw [← TrackJ.defectOf_wilsonZ, TrackJ.defectOf, h, h]; simp

/-- **Every value is attained.** For `L ≥ 2` and `u ≥ 0` some `β ≥ 0` has SU(2) defect `u` at `L`. -/
theorem exists_defect_eq {L : ℕ} (hL : 2 ≤ L) {u : ℝ} (hu : 0 ≤ u) :
    ∃ β, 0 ≤ β ∧ defect UGroup.su2 β L = u := by
  obtain ⟨b, hb, hb0⟩ := ((TrackE.tendsto_defect_su2 hL).eventually_ge_atTop u |>.and
    (eventually_ge_atTop 0)).exists
  obtain ⟨β, hβ, h⟩ := intermediate_value_Icc hb0 (TrackB.continuous_defect UGroup.su2 L).continuousOn
    (show u ∈ Set.Icc _ _ from ⟨by simpa only [defect_zero] using hu, hb⟩)
  exact ⟨β, hβ.1, h⟩

theorem stepSet_su2_nonempty {L : ℕ} (hL : 2 ≤ L) {u : ℝ} (hu : 0 ≤ u) :
    (stepSet UGroup.su2 0 u L).Nonempty := by
  obtain ⟨β, h0, h⟩ := exists_defect_eq hL hu
  exact ⟨_, β, h0, h0, h, rfl⟩

/-! ## The ladder -/

/-- The seed appears after `k` doublings as soon as `U - k η ≤ 0.058`. -/
theorem ladder {G : UGroup d} {U η b : ℝ} {L₀ : ℕ} (hη : 0 ≤ η) (h : NFP G U η L₀ b) {β : ℝ}
    (hb : b ≤ β) (hβ : 0 ≤ β) : ∀ (k : ℕ) (u : ℝ) (L : ℕ), L₀ ≤ L → u ≤ U → defect G β L ≤ u →
      u - k * η ≤ 0.058 → ∃ j ≤ k, defect G β (2 ^ j * L) ≤ 0.058 := by
  rw [nfp_iff_forall] at h
  intro k
  induction k with
  | zero => intro u L _ _ hd hk; exact ⟨0, le_rfl, by simp at hk ⊢; linarith⟩
  | succ k ih =>
    intro u L hL hu hd hk
    rcases le_total (defect G β L) 0.058 with h1 | h1
    · exact ⟨0, by omega, by simpa using h1⟩
    · have h2 := h L hL β hb hβ h1 (hd.trans hu)
      push_cast at hk
      obtain ⟨j, hj, hs⟩ := ih (u - η) (2 * L) (by omega) (by linarith) (by linarith) (by linarith)
      exact ⟨j + 1, by omega, by rwa [pow_succ, mul_assoc]⟩

/-- The number of doublings: `⌈(U - 0.058)/η⌉`. -/
def steps (U η : ℝ) : ℕ := ⌈(U - 0.058) / η⌉₊

theorem steps_le {U η : ℝ} (hU : 0.058 ≤ U) (hη : 0 < η) :
    (steps U η : ℝ) ≤ (U - 0.058) / η + 1 :=
  (Nat.ceil_lt_add_one (div_nonneg (by linarith) hη.le)).le

theorem steps_spec {U η : ℝ} (hη : 0 < η) : U - steps U η * η ≤ 0.058 := by
  have := (div_le_iff₀ hη).1 (Nat.le_ceil ((U - 0.058) / η))
  unfold steps; linarith

/-- **NFP gives descent**, with `M = steps U η ≤ (U - 0.058)/η + 1`. -/
theorem descent_of_nfp {G : UGroup d} {U η b : ℝ} {L₀ : ℕ} (hη : 0 < η) (h : NFP G U η L₀ b) :
    Descent G U (steps U η) L₀ b := fun _ hb hβ L hL hd =>
  ladder hη.le h hb hβ _ U L hL le_rfl hd (steps_spec hη)

/-- Descent gives the seed at a scale at most `2^M` times larger. -/
theorem seed_of_descent {G : UGroup d} {U b : ℝ} {M L₀ : ℕ} (h : Descent G U M L₀ b) {β : ℝ}
    (hb : b ≤ β) (hβ : 0 ≤ β) {L : ℕ} (hL : L₀ ≤ L) (hL' : 256 ≤ L) (hd : defect G β L ≤ U) :
    ∃ j ≤ M, SeedAt G β (2 ^ j * L) := by
  obtain ⟨j, hj, hs⟩ := h β hb hβ L hL hd
  exact ⟨j, hj, hL'.trans (Nat.le_mul_of_pos_left L (by positivity)), hs⟩

/-- T2 from descent and a defect below `U` somewhere, at every coupling. No rate is needed. -/
theorem su2AllCouplings_of_descent {U : ℝ} {M L₀ : ℕ} (h : Descent UGroup.su2 U M L₀ 0)
    (hU : ∀ β, 0 ≤ β → ∃ L, max L₀ 256 ≤ L ∧ defect UGroup.su2 β L ≤ U) : SU2AllCouplings := by
  intro β hβ
  obtain ⟨L, hL, hd⟩ := hU β hβ
  obtain ⟨j, -, hs⟩ := seed_of_descent h hβ hβ ((le_max_left _ _).trans hL)
    ((le_max_right _ _).trans hL) hd
  exact ⟨_, hs⟩

/-- For large `β`, a defect at most `U` at some `L ≥ 2` forces `L > M` (Track E). -/
theorem eventually_large (U : ℝ) (M : ℕ) :
    ∀ᶠ β in atTop, ∀ L, 2 ≤ L → defect UGroup.su2 β L ≤ U → M < L := by
  have h : ∀ᶠ β in atTop, ∀ L ∈ Finset.range (M + 1), 2 ≤ L → U < defect UGroup.su2 β L := by
    refine (Finset.eventually_all _).2 fun L _ => ?_
    by_cases h2 : 2 ≤ L
    · filter_upwards [(TrackE.tendsto_defect_su2 h2).eventually_gt_atTop U] with β hβ _ using hβ
    · exact Eventually.of_forall fun β h => absurd h h2
  filter_upwards [h] with β hβ L h2 hd
  by_contra hc
  exact absurd hd (not_le.2 (hβ L (Finset.mem_range.2 (by omega)) h2))

/-- **T3 from descent and UV.** Both hypotheses are open. The new constant is `2^M · K`. -/
theorem su2ScalingSeed_of_descent_uv {U K β₀ b : ℝ} {M L₀ : ℕ} (hK : 0 < K)
    (hdesc : Descent UGroup.su2 U M L₀ b) (huv : UV U K β₀) : SU2ScalingSeed := by
  obtain ⟨c, hc⟩ := eventually_atTop.1 (eventually_large U (max L₀ 256))
  refine ⟨2 ^ M * K, max (max c b) (max β₀ 1), by positivity, by positivity, fun β hβ => ?_⟩
  have h1 : c ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have h1' : b ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  have h2 : β₀ ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have h3 : (1 : ℝ) ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  obtain ⟨L, hL2, hd, hLK⟩ := huv β h2
  have hL := hc β h1 L hL2 hd
  obtain ⟨j, hj, hs⟩ := seed_of_descent hdesc h1' (by linarith) ((le_max_left _ _).trans hL.le)
    ((le_max_right _ _).trans hL.le) hd
  refine ⟨_, hs, ?_⟩
  push_cast
  calc (2 : ℝ) ^ j * L ≤ 2 ^ M * L :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    _ ≤ 2 ^ M * (K * twoLoopLength β) := mul_le_mul_of_nonneg_left hLK (by positivity)
    _ = _ := by ring

/-- **T3 from NFP and UV.** Both hypotheses are open. The new constant is `2^(steps U η) · K`. -/
theorem su2ScalingSeed_of_nfp_uv {U η K β₀ b : ℝ} {L₀ : ℕ} (hη : 0 < η) (hK : 0 < K)
    (hnfp : NFP UGroup.su2 U η L₀ b) (huv : UV U K β₀) : SU2ScalingSeed :=
  su2ScalingSeed_of_descent_uv hK (descent_of_nfp hη hnfp) huv

/-- T3 gives UV at every `U ≥ 0.058`. -/
theorem uv_of_scalingSeed (h : SU2ScalingSeed) {U : ℝ} (hU : 0.058 ≤ U) :
    ∃ K β₀, 0 < K ∧ UV U K β₀ := by
  obtain ⟨K, β₀, hK, -, h⟩ := h
  refine ⟨K, β₀, hK, fun β hβ => ?_⟩
  obtain ⟨L, hs, hL⟩ := h β hβ
  exact ⟨L, le_trans (by norm_num) hs.1, hs.2.trans hU, hL⟩

/-- Given descent from `U`, T3 is equivalent to UV at `U`. So UV cannot be weakened. -/
theorem scalingSeed_iff_uv {U b : ℝ} {M L₀ : ℕ} (hU : 0.058 ≤ U)
    (hdesc : Descent UGroup.su2 U M L₀ b) : SU2ScalingSeed ↔ ∃ K β₀, 0 < K ∧ UV U K β₀ :=
  ⟨fun h => uv_of_scalingSeed h hU, fun ⟨_, _, hK, h⟩ => su2ScalingSeed_of_descent_uv hK hdesc h⟩

/-! ## NFP fails for ℤ₂ once `U > 3 log 2` -/

/-- **NFP is false for ℤ₂ at every `U > 3 log 2`**: as `β → ∞` both defects tend to `3 log 2`. -/
theorem not_nfp_z2 {U η : ℝ} (hU : 3 * Real.log 2 < U) (hη : 0 < η) (L₀ : ℕ)
    (b : ℝ) : ¬ NFP TrackE.z2 U η L₀ b := by
  intro h
  rw [nfp_iff_forall] at h
  have h1 := TrackE.tendsto_defect_z2 (le_max_right L₀ 1)
  have h2 := TrackE.tendsto_defect_z2 (L := 2 * max L₀ 1) (by omega)
  have h3 : Tendsto (fun β => defect TrackE.z2 β (max L₀ 1) - η) atTop
      (𝓝 (3 * Real.log 2 - η)) := h1.sub_const η
  have := le_of_tendsto_of_tendsto h2 h3 (by
    filter_upwards [h1.eventually_lt_const hU, h1.eventually_const_lt TrackE.seed_const_lt,
      eventually_ge_atTop 0, eventually_ge_atTop b] with β a1 a2 a3 a4
    exact h _ (le_max_left _ _) β a4 a3 a2.le a1.le)
  linarith

end YangMills.TrackBH

#print axioms YangMills.TrackBH.exists_defect_eq
#print axioms YangMills.TrackBH.descent_of_nfp
#print axioms YangMills.TrackBH.su2AllCouplings_of_descent
#print axioms YangMills.TrackBH.su2ScalingSeed_of_descent_uv
#print axioms YangMills.TrackBH.su2ScalingSeed_of_nfp_uv
#print axioms YangMills.TrackBH.scalingSeed_iff_uv
#print axioms YangMills.TrackBH.not_nfp_z2
