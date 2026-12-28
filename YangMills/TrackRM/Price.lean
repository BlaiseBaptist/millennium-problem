import YangMills.TrackBF.VortexDouble
import Mathlib.Analysis.Convex.Deriv

/-!
# Track RM, part 3: from a curvature bound along a twist path to the price of the flux twist

The rotation inequality would bound `-Z''/Z` along a closed path of twists. `price_of_curvature` is the
last step of the O(n) argument for any positive periodic function. `RotationPath` states what is open
for SU(2); it gives `TwistOnset`, the price of the flux twist only. The step to the neutral sector is
`NeutralGap`, a separate open input, and is displayed in `su2AllCouplings_of_rotation`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackRM

open YangMillsMassGap.G5A YangMillsMassGap.R5 YangMills.TrackBF.Vortex

/-- If `z > 0` has period `T` and `z'' ≥ -δ z`, then `z` varies by a factor at most `1 - δ T²/8`. -/
theorem price_of_curvature {z z' z'' : ℝ → ℝ} {T δ : ℝ} (hT : 0 < T) (hδ : 0 ≤ δ)
    (h1 : ∀ t, HasDerivAt z (z' t) t) (h2 : ∀ t, HasDerivAt z' (z'' t) t)
    (hp : ∀ t, z (t + T) = z t) (hpos : ∀ t, 0 < z t) (hc : ∀ t, -δ * z t ≤ z'' t) (s t : ℝ) :
    (1 - δ * T ^ 2 / 8) * z s ≤ z t := by
  have cz : Continuous z := continuous_iff_continuousAt.2 fun t => (h1 t).continuousAt
  have hper : Function.Periodic z T := hp
  obtain ⟨m, -, hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hT.le) cz.continuousOn
  have hmax : ∀ x, z x ≤ z m := fun x => by
    obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ hT x
    rw [e]; exact hm (Set.Ico_subset_Icc_self hy)
  have hz' : z' m = 0 := by
    have hl : IsLocalMax z m := Filter.Eventually.of_forall hmax
    exact hl.hasDerivAt_eq_zero (h1 m)
  set M := z m with hM
  -- `g` is convex with a critical point at `m`
  set g : ℝ → ℝ := fun x => z x + δ * M * (x - m) ^ 2 / 2 with hg
  have g1 : ∀ x, HasDerivAt g (z' x + δ * M * (x - m)) x := fun x => by
    refine ((h1 x).fun_add ((((hasDerivAt_id x).sub_const m).fun_pow 2).const_mul
      (δ * M) |>.div_const 2)).congr_deriv ?_
    simp; ring
  have g2 : ∀ x, HasDerivAt (fun x => z' x + δ * M * (x - m)) (z'' x + δ * M) x := fun x => by
    refine ((h2 x).fun_add (((hasDerivAt_id x).sub_const m).const_mul (δ * M))).congr_deriv ?_
    simp
  have hconv : ConvexOn ℝ Set.univ g := by
    refine convexOn_univ_of_deriv2_nonneg (fun x => (g1 x).differentiableAt) ?_ fun x => ?_
    · rw [funext fun x => (g1 x).deriv]; exact fun x => (g2 x).differentiableAt
    · rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
        funext fun x => (g1 x).deriv, (g2 x).deriv]
      nlinarith [hc x, mul_le_mul_of_nonneg_left (hmax x) hδ]
  have hmin : ∀ x, g m ≤ g x := fun x => by
    have hd : HasDerivAt g 0 m := (g1 m).congr_deriv (by rw [hz']; ring)
    exact hconv.isMinOn_of_rightDeriv_eq_zero (by simp)
      (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi m)) (Set.mem_univ x)
  -- a translate of `t` within `T/2` of `m`
  obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico hT t (m - T / 2)
  have hd : (y - m) ^ 2 ≤ T ^ 2 / 4 := by
    have h3 : m - T / 2 ≤ y := hy.1
    have h4 : y < m - T / 2 + T := hy.2
    nlinarith
  have h5 := hmin y
  have hM0 : 0 < M := hpos m
  have h6 : M * (1 - δ * T ^ 2 / 8) ≤ z t := by
    rw [e]
    simp only [hg, sub_self] at h5
    nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hδ hM0.le)]
  rcases le_total 0 (1 - δ * T ^ 2 / 8) with h | h
  · nlinarith [hmax s, mul_le_mul_of_nonneg_left (hmax s) h]
  · exact (mul_nonpos_of_nonpos_of_nonneg h (hpos s).le).trans (hpos t).le

/-- **Open for SU(2).** At every coupling some box has a closed path of twists from the untwisted
partition function to the one with a unit of centre flux along which `-Z''/Z ≤ δ` with
`δ T²/8 ≤ ε`. The rotation inequality with total cost `C log N` and gain `log N` would give
`δ = C(β)/log N`. -/
def RotationPath {d : ℕ} (G : UGroup d) (ε : ℝ) (L₀ : ℕ) : Prop :=
  ∀ β, 0 ≤ β → ∃ L, L₀ ≤ L ∧ ∃ (z z' z'' : ℝ → ℝ) (T δ : ℝ), 0 < T ∧ 0 ≤ δ ∧
    (∀ t, HasDerivAt z (z' t) t) ∧ (∀ t, HasDerivAt z' (z'' t) t) ∧ (∀ t, z (t + T) = z t) ∧
    (∀ t, 0 < z t) ∧ (∀ t, -δ * z t ≤ z'' t) ∧ δ * T ^ 2 / 8 ≤ ε ∧
    z (T / 2) / z 0 = YangMills.TrackH.twistRatio G β L (e1 0)

theorem twistOnset_of_rotation {d : ℕ} {G : UGroup d} {ε : ℝ} {L₀ : ℕ}
    (h : RotationPath G ε L₀) : TwistOnset G ε L₀ := fun β hβ => by
  obtain ⟨L, hL, z, z', z'', T, δ, hT, hδ, h1, h2, hp, hpos, hc, hε, hr⟩ := h β hβ
  refine ⟨L, hL, ?_⟩
  have h3 := price_of_curvature hT hδ h1 h2 hp hpos hc 0 (T / 2)
  have h4 : 1 - δ * T ^ 2 / 8 ≤ z (T / 2) / z 0 := (le_div_iff₀ (hpos 0)).2 h3
  unfold vor
  rw [← hr]
  linarith

/-- **The clause has no content beyond the price itself**: `TwistOnset` at `ε < 1` gives a path with
`ε' = π² ε / (4 (1 - ε))`. So `RotationPath` names the target; only the construction of the path from
commutators would be progress. -/
theorem rotation_of_twistOnset {d : ℕ} {G : UGroup d} {ε : ℝ} {L₀ : ℕ}
    (h1 : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) (hL₀ : 2 ≤ L₀) (hε : ε < 1) (h : TwistOnset G ε L₀) :
    RotationPath G (Real.pi ^ 2 * ε / (4 * (1 - ε))) L₀ := fun β hβ => by
  obtain ⟨L, hL, hv⟩ := h β hβ
  have hv0 : 0 ≤ vor G β L := vor_nonneg h1 hβ (hL₀.trans hL)
  set v := vor G β L with hvd
  have hr : YangMills.TrackH.twistRatio G β L (e1 0) = 1 - v := by rw [hvd]; unfold vor; ring
  have hv1 : 0 < 1 - v := by linarith
  refine ⟨L, hL, fun t => (1 - v / 2) + v / 2 * Real.cos t, fun t => v / 2 * -Real.sin t,
    fun t => v / 2 * -Real.cos t, 2 * Real.pi, v / (2 * (1 - v)), by positivity, by positivity,
    fun t => ((Real.hasDerivAt_cos t).const_mul _).const_add _,
    fun t => (Real.hasDerivAt_sin t).fun_neg.const_mul _, fun t => by simp, fun t => ?_,
    fun t => ?_, ?_, ?_⟩
  · nlinarith [Real.neg_one_le_cos t]
  · have hz : 1 - v ≤ (1 - v / 2) + v / 2 * Real.cos t := by nlinarith [Real.neg_one_le_cos t]
    have h1 : v / 2 ≤ v / (2 * (1 - v)) * ((1 - v / 2) + v / 2 * Real.cos t) := by
      calc v / 2 = v / (2 * (1 - v)) * (1 - v) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)
    nlinarith [Real.cos_le_one t]
  · have h2 : v / (2 * (1 - v)) * (2 * Real.pi) ^ 2 / 8 = Real.pi ^ 2 * v / (4 * (1 - v)) := by
      field_simp; ring
    rw [h2, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg Real.pi)]
  · rw [show 2 * Real.pi / 2 = Real.pi by ring, hr]
    simp only [Real.cos_pi, Real.cos_zero]
    ring

/-- What the mechanism would give for the full gap: only together with `NeutralGap`. -/
theorem su2AllCouplings_of_rotation {ε δ : ℝ} {L₀ : ℕ} (hL₀ : 256 ≤ L₀)
    (hεδ : 3 / 2 * ε + δ ≤ 0.0285) (h : RotationPath UGroup.su2 ε L₀)
    (hn : NeutralGap UGroup.su2 ε δ L₀) : SU2AllCouplings :=
  su2AllCouplings_of_vortex hL₀ hεδ (twistOnset_of_rotation h) hn

end YangMills.TrackRM

#print axioms YangMills.TrackRM.su2AllCouplings_of_rotation
