import YangMills.TrackA.Purity
import YangMills.TrackX.Rows

/-!
# Track X, part 3: the new rows for the Wilson theory

For every gauge group `G : G5A.UGroup d` and every `β ≥ 0`.  The spectral structure of the Wilson
partition function is `YangMills.TrackA.symSpec` (Track A; upstream `Purity/SylWilson.lean`).

* `seedAt_of_160`, `seedAt_of_1024`, `seedAt_of_4096`: a relaxed seed gives `SeedAt` at `28L`,
  `19L`, `28L`.
* `T2_iff_160`, `T2_iff_4096`: T2 is equivalent to its relaxed forms.
* `T3_of_160`, `T3_of_1024`: T3 follows from its relaxed forms.
* `wilson_defect_antitone`, `wilson_defect_doubling`: monotonicity and the doubling map below the threshold.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackX

open YangMillsMassGap

variable {d : ℕ} {G : G5A.UGroup d} {β : ℝ}

/-- Row 160 for the Wilson theory. -/
theorem defect_decay_160 (hβ : 0 ≤ β) {L : ℕ} (hL : 160 ≤ L) (h : defect G β L ≤ 0.058)
    {S : ℕ} (hS : L ≤ S) : defect G β S ≤ 2 * Real.exp (-((S : ℝ) / (500 * L))) :=
  purity_160 (TrackA.symSpec G hβ) hL h S hS

/-- Row 1024 for the Wilson theory. -/
theorem defect_decay_1024 (hβ : 0 ≤ β) {L : ℕ} (hL : 1024 ≤ L) (h : defect G β L ≤ 0.059)
    {S : ℕ} (hS : L ≤ S) : defect G β S ≤ 2 * Real.exp (-(3 * (S : ℝ) / (1000 * L))) :=
  purity_1024 (TrackA.symSpec G hβ) hL h S hS

/-- Row 4096 for the Wilson theory. -/
theorem defect_decay_4096 (hβ : 0 ≤ β) {L : ℕ} (hL : 4096 ≤ L) (h : defect G β L ≤ 0.0592)
    {S : ℕ} (hS : L ≤ S) : defect G β S ≤ 2 * Real.exp (-((S : ℝ) / (500 * L))) :=
  purity_4096 (TrackA.symSpec G hβ) hL h S hS

/-- `defect ≤ 0.058` at some `L ≥ 160` gives the seed at `28 L`. -/
theorem seedAt_of_160 (hβ : 0 ≤ β) {L : ℕ} (hL : 160 ≤ L) (h : defect G β L ≤ 0.058) :
    SeedAt G β (28 * L) :=
  ⟨by omega, seed_160 (TrackA.symSpec G hβ) hL h⟩

/-- `defect ≤ 0.059` at some `L ≥ 1024` gives the seed at `19 L`. -/
theorem seedAt_of_1024 (hβ : 0 ≤ β) {L : ℕ} (hL : 1024 ≤ L) (h : defect G β L ≤ 0.059) :
    SeedAt G β (19 * L) :=
  ⟨by omega, seed_1024 (TrackA.symSpec G hβ) hL h⟩

/-- `defect ≤ 0.0592` at some `L ≥ 4096` gives the seed at `28 L`. -/
theorem seedAt_of_4096 (hβ : 0 ≤ β) {L : ℕ} (hL : 4096 ≤ L) (h : defect G β L ≤ 0.0592) :
    SeedAt G β (28 * L) :=
  ⟨by omega, seed_4096 (TrackA.symSpec G hβ) hL h⟩

/-- The seed at `L` gives `defect ≤ 0.058` at `4096 L`. -/
theorem defect_le_of_seedAt (hβ : 0 ≤ β) {L : ℕ} (h : SeedAt G β L) :
    defect G β (4096 * L) ≤ 0.058 := by
  have hL : 256 ≤ L := h.1
  have hd := TrackA.defect_decay hβ h (S := 4096 * L) (Nat.le_mul_of_pos_left L (by norm_num))
  refine hd.trans (two_exp_le ?_)
  have hL0 : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have e : ((4096 * L : ℕ) : ℝ) / (100 * L) = 40.96 := by push_cast; field_simp; norm_num
  rw [e]; norm_num

/-- **T2 is equivalent to `defect ≤ 0.058` at some `L ≥ 160`, for every `β ≥ 0`.** -/
theorem T2_iff_160 :
    SU2AllCouplings ↔ ∀ β, 0 ≤ β → ∃ L, 160 ≤ L ∧ defect G5A.UGroup.su2 β L ≤ 0.058 := by
  constructor
  · intro h β hβ
    obtain ⟨L, hL⟩ := h β hβ
    exact ⟨L, le_trans (by norm_num) hL.1, hL.2⟩
  · intro h β hβ
    obtain ⟨L, hL, hd⟩ := h β hβ
    exact ⟨28 * L, seedAt_of_160 hβ hL hd⟩

/-- **T2 is equivalent to `defect ≤ 0.0592` at some `L ≥ 4096`, for every `β ≥ 0`.** -/
theorem T2_iff_4096 :
    SU2AllCouplings ↔ ∀ β, 0 ≤ β → ∃ L, 4096 ≤ L ∧ defect G5A.UGroup.su2 β L ≤ 0.0592 := by
  constructor
  · intro h β hβ
    obtain ⟨L, hL⟩ := h β hβ
    have h1 : 256 ≤ L := hL.1
    exact ⟨4096 * L, by omega, (defect_le_of_seedAt hβ hL).trans (by norm_num)⟩
  · intro h β hβ
    obtain ⟨L, hL, hd⟩ := h β hβ
    exact ⟨28 * L, seedAt_of_4096 hβ hL hd⟩

/-- **T3 from its relaxed form with `L ≥ 160`.** -/
theorem T3_of_160
    (h : ∃ K β₀ : ℝ, 0 < K ∧ 0 < β₀ ∧ ∀ β, β₀ ≤ β →
      ∃ L : ℕ, 160 ≤ L ∧ defect G5A.UGroup.su2 β L ≤ 0.058 ∧ (L : ℝ) ≤ K * twoLoopLength β) :
    SU2ScalingSeed := by
  obtain ⟨K, β₀, hK, hβ₀, h⟩ := h
  refine ⟨28 * K, β₀, by positivity, hβ₀, fun β hβ => ?_⟩
  obtain ⟨L, hL, hd, hLK⟩ := h β hβ
  refine ⟨28 * L, seedAt_of_160 (hβ₀.le.trans hβ) hL hd, ?_⟩
  push_cast; nlinarith

/-- **T3 from its relaxed form with threshold `0.059`, `L ≥ 1024`.** -/
theorem T3_of_1024
    (h : ∃ K β₀ : ℝ, 0 < K ∧ 0 < β₀ ∧ ∀ β, β₀ ≤ β →
      ∃ L : ℕ, 1024 ≤ L ∧ defect G5A.UGroup.su2 β L ≤ 0.059 ∧ (L : ℝ) ≤ K * twoLoopLength β) :
    SU2ScalingSeed := by
  obtain ⟨K, β₀, hK, hβ₀, h⟩ := h
  refine ⟨19 * K, β₀, by positivity, hβ₀, fun β hβ => ?_⟩
  obtain ⟨L, hL, hd, hLK⟩ := h β hβ
  refine ⟨19 * L, seedAt_of_1024 (hβ₀.le.trans hβ) hL hd, ?_⟩
  push_cast; nlinarith

/-- **Antitone below the threshold.** If `defect G β L ≤ φ(e^{-(q0 + 2 q0/L)})`, `q0 = 3.486`,
then `S ↦ defect G β S` is antitone on `[L, ∞)`. -/
theorem wilson_defect_antitone (hβ : 0 ≤ β) {L : ℕ} (hL : 2 ≤ L)
    (h : defect G β L ≤ Syl.phi (Real.exp (-(q0 + 2 * q0 / L)))) {S S' : ℕ} (hS : L ≤ S)
    (hSS' : S ≤ S') : defect G β S' ≤ defect G β S :=
  YangMills.TrackX.defect_antitone (Z := fun a b c d => R5.ZqG G β ![a, b, c, d])
    barrier_q0 (TrackA.symSpec G hβ) hL h S S' hS hSS'

/-- **Doubling map.** `defect(L) ≤ φ(B)` with `0 < B ≤ e^{-(q0 + q0/L)}` gives
`defect(2L) ≤ φ(B² e^{q0 + 3 q0/(2L)})`. -/
theorem wilson_defect_doubling (hβ : 0 ≤ β) {L : ℕ} (hL : 2 ≤ L) {B : ℝ} (hB0 : 0 < B)
    (hB : B ≤ Real.exp (-(q0 + q0 / L))) (h : defect G β L ≤ Syl.phi B) :
    defect G β (2 * L) ≤ Syl.phi (B ^ 2 * Real.exp (q0 + 3 * q0 / (2 * L))) :=
  YangMills.TrackX.defect_doubling (Z := fun a b c d => R5.ZqG G β ![a, b, c, d])
    barrier_q0 (TrackA.symSpec G hβ) hL hB0 hB h

end YangMills.TrackX

#print axioms YangMills.TrackX.seedAt_of_160
#print axioms YangMills.TrackX.seedAt_of_1024
#print axioms YangMills.TrackX.seedAt_of_4096
#print axioms YangMills.TrackX.T2_iff_160
#print axioms YangMills.TrackX.T2_iff_4096
#print axioms YangMills.TrackX.T3_of_160
#print axioms YangMills.TrackX.T3_of_1024
#print axioms YangMills.TrackX.wilson_defect_antitone
#print axioms YangMills.TrackX.wilson_defect_doubling
