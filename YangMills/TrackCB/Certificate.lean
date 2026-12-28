import YangMills.TrackMM.SeedM
import YangMills.TrackME.SmallBox

/-!
# Track CB: which finite certificate gives the lattice gap in every volume

No certificate is supplied here. These are implications for SU(2) at a fixed coupling.

* `uniform_gap_of_box`: a small defect on one box of side `L ≥ 2`, `4` or `8` gives the gap.
* `defect_le_of_bracket`: a two-sided bracket of the mean plaquette energy, valid on the two tori of
  the defect for all couplings below `β`, bounds the defect by `96 L⁴` times the integrated width.
* `uniform_gap_of_bracket4`: at `L = 4` the integrated width must be at most `0.025 / 24576`.
* `seedUpTo_of_pressure`: a bound `C (2T)³ exp(-g T)` on the defect at even `T ≥ T₀` gives the seed. This is
  the form of a claim in an unrefereed preprint (Rajabu, Zenodo 25503120); the claim is not proved here.
-/

set_option autoImplicit false

open MeasureTheory Function Set Filter Topology
open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

namespace YangMills.TrackCB

open Dob.Wilson Dob.Geom Dob.Slab Dob.Seed

theorem uniform_gap_of_seedAt {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (h : SeedAt UGroup.su2 β L) :
    ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) [NeZero n], TrackBJ.TransferGap β n m := by
  obtain ⟨m, hm, H⟩ := TrackA.uniform_gap_of_seed hβ h
  exact ⟨m, hm, fun n _ => TrackBJ.transferGap_of_hasGap hβ (H n)⟩

/-- One small box with a small defect gives the gap in every volume. -/
theorem uniform_gap_of_box {β : ℝ} (hβ : 0 ≤ β) {L : ℕ}
    (h : (2 ≤ L ∧ defect UGroup.su2 β L ≤ 0.0105) ∨ (4 ≤ L ∧ defect UGroup.su2 β L ≤ 0.025) ∨
      (8 ≤ L ∧ defect UGroup.su2 β L ≤ 0.0385)) :
    ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) [NeZero n], TrackBJ.TransferGap β n m := by
  rcases h with h | h | h
  · exact uniform_gap_of_seedAt hβ (TrackME.seedAt_of_2 hβ h.1 h.2)
  · exact uniform_gap_of_seedAt hβ (TrackME.seedAt_of_4 hβ h.1 h.2)
  · exact uniform_gap_of_seedAt hβ (TrackME.seedAt_of_8 hβ h.1 h.2)

/-- Mean of `1 - ½ Re tr U_p` over the plaquettes of the torus `(2L)⁴`. -/
noncomputable def eBig (L : ℕ) [NeZero L] (b : ℝ) : ℝ :=
  (∑ p : Plaquette (RTorus (2 * L) (Ssp L)),
    ∫ U, plaqTerm U p ∂(ymMeasureG UGroup.su2 (Site := RTorus (2 * L) (Ssp L)) b)) /
    (6 * (2 * L : ℝ) ^ 4)

/-- The same mean on the torus `L × (2L)³`; each of its plaquettes is counted twice, through the double
cover by `(2L)⁴`. -/
noncomputable def eShort (L : ℕ) [NeZero L] (b : ℝ) : ℝ :=
  (∑ p : Plaquette (RTorus (2 * L) (Ssp L)),
    ∫ U, plaqTerm U (homP cov p) ∂(ymMeasureG UGroup.su2 (Site := RTorus L (Ssp L)) b)) /
    (6 * (2 * L : ℝ) ^ 4)

/-- **Bracket to defect.** `W` is an integrated width: `W 0 = 0` and `W' ≥ hi - lo`. -/
theorem defect_le_of_bracket {L : ℕ} [NeZero L] {β : ℝ} (hβ : 0 ≤ β) {lo hi W W' : ℝ → ℝ}
    (hbig : ∀ b ∈ Ico (0 : ℝ) β, eBig L b ≤ hi b) (hshort : ∀ b ∈ Ico (0 : ℝ) β, lo b ≤ eShort L b)
    (hW0 : W 0 = 0) (hW : ∀ b, HasDerivAt W (W' b) b)
    (hw : ∀ b ∈ Ico (0 : ℝ) β, hi b - lo b ≤ W' b) :
    defect UGroup.su2 β L ≤ 96 * (L : ℝ) ^ 4 * W β := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hN : (0 : ℝ) < 6 * (2 * L : ℝ) ^ 4 := by positivity
  have hd : ∀ b ∈ Ico (0 : ℝ) β, HasDerivAt (Fseed UGroup.su2 L (Ssp L))
      (6 * (2 * L : ℝ) ^ 4 * (eBig L b - eShort L b)) b := by
    intro b hb
    refine (hasDerivAt_Fseed (G := UGroup.su2) (L := L) (S := Ssp L) hb.1).congr_deriv ?_
    rw [Finset.sum_sub_distrib]
    unfold eBig eShort
    field_simp
  have hc : ContinuousOn (Fseed UGroup.su2 L (Ssp L)) (Icc 0 β) := fun b hb =>
    (hasDerivAt_Fseed (G := UGroup.su2) (L := L) (S := Ssp L) hb.1).continuousAt.continuousWithinAt
  have key := image_le_of_deriv_right_le_deriv_boundary
    (f := Fseed UGroup.su2 L (Ssp L)) (B := fun b => 6 * (2 * L : ℝ) ^ 4 * W b)
    (B' := fun b => 6 * (2 * L : ℝ) ^ 4 * W' b) hc
    (fun b hb => (hd b hb).hasDerivWithinAt) (by simp [Fseed_zero, hW0])
    (fun b _ => ((hW b).const_mul _).continuousAt.continuousWithinAt)
    (fun b _ => ((hW b).const_mul _).hasDerivWithinAt)
    (fun b hb => mul_le_mul_of_nonneg_left
      (by linarith [hbig b hb, hshort b hb, hw b hb]) hN.le) (right_mem_Icc.2 hβ)
  have e : defect UGroup.su2 β L = Fseed UGroup.su2 L (Ssp L) β := seed0_eq_Fseed β
  rw [e]
  refine key.trans (le_of_eq ?_)
  ring

/-- At `L = 4` (tori `4 × 8³` and `8⁴`) an integrated width of at most `0.025 / 24576` gives the gap. -/
theorem uniform_gap_of_bracket4 {β : ℝ} (hβ : 0 ≤ β) {lo hi W W' : ℝ → ℝ}
    (hbig : ∀ b ∈ Ico (0 : ℝ) β, eBig 4 b ≤ hi b) (hshort : ∀ b ∈ Ico (0 : ℝ) β, lo b ≤ eShort 4 b)
    (hW0 : W 0 = 0) (hW : ∀ b, HasDerivAt W (W' b) b)
    (hw : ∀ b ∈ Ico (0 : ℝ) β, hi b - lo b ≤ W' b) (hβW : W β ≤ 0.025 / 24576) :
    ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) [NeZero n], TrackBJ.TransferGap β n m := by
  have h := defect_le_of_bracket (L := 4) hβ hbig hshort hW0 hW hw
  refine uniform_gap_of_box hβ (L := 4) (Or.inr (Or.inl ⟨le_rfl, h.trans ?_⟩))
  push_cast
  linarith

/-- A pressure bound on large even boxes gives the seed, together with Track MM below `16/25`. -/
theorem seedUpTo_of_pressure {β₁ C g : ℝ} {T₀ : ℕ} (hg : 0 < g)
    (h : ∀ β, 16 / 25 < β → β ≤ β₁ → ∀ T : ℕ, T₀ ≤ T → Even T →
      defect UGroup.su2 β T ≤ C * (2 * T : ℝ) ^ 3 * Real.exp (-(g * T))) :
    SeedUpTo UGroup.su2 β₁ := by
  intro β hβ hβ1
  rcases le_or_gt β (16 / 25) with hs | hs
  · exact TrackMM.seedUpTo_su2_sixteen_twentyfifths β hβ hs
  have t1 : Tendsto (fun x : ℝ => x ^ 3 * Real.exp (-g * x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 g hg
  have t2 : Tendsto (fun T : ℕ => C * (2 * T : ℝ) ^ 3 * Real.exp (-(g * T))) atTop (𝓝 0) := by
    have := (t1.comp tendsto_natCast_atTop_atTop).const_mul (8 * C)
    rw [mul_zero] at this
    refine this.congr fun T => ?_
    simp only [Function.comp, neg_mul]
    ring
  obtain ⟨N, hN⟩ := eventually_atTop.1 (t2.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 0.058)))
  refine ⟨2 * (N + T₀ + 256), by omega, ?_⟩
  exact (h β hs hβ1 _ (by omega) (even_two_mul _)).trans (hN _ (by omega))

/-- The same, stated as a gap in every volume. -/
theorem uniform_gap_of_pressure {β₁ C g : ℝ} {T₀ : ℕ} (hg : 0 < g)
    (h : ∀ β, 16 / 25 < β → β ≤ β₁ → ∀ T : ℕ, T₀ ≤ T → Even T →
      defect UGroup.su2 β T ≤ C * (2 * T : ℝ) ^ 3 * Real.exp (-(g * T)))
    {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ β₁) :
    ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) [NeZero n], TrackBJ.TransferGap β n m := by
  obtain ⟨L, hL⟩ := seedUpTo_of_pressure hg h β hβ hβ1
  exact uniform_gap_of_seedAt hβ hL

end YangMills.TrackCB

#print axioms YangMills.TrackCB.uniform_gap_of_box
#print axioms YangMills.TrackCB.defect_le_of_bracket
#print axioms YangMills.TrackCB.uniform_gap_of_bracket4
#print axioms YangMills.TrackCB.uniform_gap_of_pressure
