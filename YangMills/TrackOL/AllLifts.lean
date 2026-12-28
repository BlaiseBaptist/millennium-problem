import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Track OL: a lower bound on variances gives cheap lifts for all slow fields at once

`E` is the finite dimensional space of coefficients `u` of slow observables `O u = ∑_p u_p O_p`
(all scales and colour frames together). If `c ‖u‖² ≤ ‖O u‖²` for all `u`, then for every prescribed
curl `w` there are vector fields with mean response `⟪w, u⟫` on **every** `O u` and cost at most
`‖w‖² / c`, up to any `δ > 0`. This is part (i) of the lemma of Track RM, read with mean responses.
-/

set_option autoImplicit false

open scoped InnerProductSpace
open Filter Topology

namespace YangMills.TrackOL

variable {V H E : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem lifts_of_variance (S : V →ₗ[ℝ] H) (O : E →L[ℝ] H) {c : ℝ} (hc : 0 < c)
    (hO : ∀ u, c * ‖u‖ ^ 2 ≤ ‖O u‖ ^ 2) (hd : ∀ u, O u ∈ closure (Set.range S)) (w : E)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ v, (∀ u, ⟪S v, O u⟫_ℝ = ⟪w, u⟫_ℝ) ∧ ‖S v‖ ^ 2 < ‖w‖ ^ 2 / c + δ := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  set A : H →L[ℝ] E := ContinuousLinearMap.adjoint O with hA
  have hadj : ∀ h u, ⟪A h, u⟫_ℝ = ⟪h, O u⟫_ℝ := fun h u =>
    ContinuousLinearMap.adjoint_inner_left O u h
  -- the covariance `A ∘ O` is invertible
  have hinj : Function.Injective (A.toLinearMap ∘ₗ O.toLinearMap) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have h0 : ⟪A (O u), u⟫_ℝ = 0 := by
      have : A (O u) = 0 := hu
      rw [this, inner_zero_left]
    rw [hadj, real_inner_self_eq_norm_sq] at h0
    have := hO u
    rw [h0] at this
    have h2 : ‖u‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖u‖]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _)))
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.1 hinj) w
  have hz' : A (O z) = w := hz
  -- the optimal score is `O z`
  have hcost : ‖O z‖ ^ 2 ≤ ‖w‖ ^ 2 / c := by
    have h1 : ‖O z‖ ^ 2 = ⟪w, z⟫_ℝ := by rw [← hz', hadj, real_inner_self_eq_norm_sq]
    have h2 : ⟪w, z⟫_ℝ ≤ ‖w‖ * ‖z‖ := real_inner_le_norm _ _
    have h3 := hO z
    rw [le_div_iff₀ hc]
    have h4 : (‖O z‖ ^ 2) ^ 2 ≤ ‖w‖ ^ 2 * ‖z‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (sq_nonneg _) (h1 ▸ h2) 2
    by_cases h5 : ‖O z‖ ^ 2 = 0
    · rw [h5, zero_mul]; positivity
    · have h6 : 0 < ‖O z‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h5)
      refine le_of_mul_le_mul_right ?_ h6
      nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖w‖)]
  -- `A ∘ S` is onto, so finitely many responses can be corrected exactly
  have hsurj : LinearMap.range (A.toLinearMap ∘ₗ S) = ⊤ := by
    have hcl : IsClosed ((LinearMap.range (A.toLinearMap ∘ₗ S) : Submodule ℝ E) : Set E) :=
      Submodule.closed_of_finiteDimensional _
    rw [eq_top_iff]
    intro y _
    obtain ⟨t, ht⟩ := (LinearMap.injective_iff_surjective.1 hinj) y
    have ht' : A (O t) = y := ht
    have := map_mem_closure A.continuous (hd t)
      (t := ((LinearMap.range (A.toLinearMap ∘ₗ S) : Submodule ℝ E) : Set E))
      (by rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩)
    rw [hcl.closure_eq, ht'] at this
    exact this
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective _ hsurj
  have hR' : ∀ y, A (S (R y)) = y := fun y => LinearMap.congr_fun hR y
  have hRc : Continuous fun y => S (R y) := (S ∘ₗ R).continuous_of_finiteDimensional
  obtain ⟨x, hx, hl⟩ := mem_closure_iff_seq_limit.1 (hd z)
  choose v hv using hx
  have hlim : Tendsto (fun n => S (v n + R (w - A (x n)))) atTop (𝓝 (O z)) := by
    have h1 : Tendsto (fun n => w - A (x n)) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := w)).sub ((A.continuous.tendsto _).comp hl)
      simpa [hz'] using this
    have h2 := hl.add ((hRc.tendsto 0).comp h1)
    simpa [hv] using h2
  have hev := (hlim.norm.pow 2).eventually_lt_const (show ‖O z‖ ^ 2 < ‖w‖ ^ 2 / c + δ by linarith)
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨v n + R (w - A (x n)), fun u => ?_, hn⟩
  rw [← hadj, map_add, map_add, hR', hv]
  congr 1
  abel

end YangMills.TrackOL

#print axioms YangMills.TrackOL.lifts_of_variance
