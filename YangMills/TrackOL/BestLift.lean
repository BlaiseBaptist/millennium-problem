import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Track OL: the cost of the best lift is a variance

`V` is a space of vector fields, `H` a real Hilbert space (square integrable functions), `S v` the score
of `v`. Integration by parts says that the mean response of an observable `g` to `v` is `⟪S v, g⟫`.
Among all `v` with mean response `r` on `g` the infimum of the cost `‖S v‖²` is exactly `r² / ‖g‖²`,
as soon as no observable except the multiples of the constant has zero response to every `v`
(`best_lift`). So a bounded cost is the same statement as a lower bound on the variance of `g`
(`bounded_cost_iff`). Nothing here is about a particular gauge theory.
-/

set_option autoImplicit false

open scoped InnerProductSpace
open Filter Topology

namespace YangMills.TrackOL

variable {V H : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Dual bound with several observables `∑ c_i g_i` at once: every test vector `h` bounds the cost. -/
theorem cost_ge_dual (S : V →ₗ[ℝ] H) (v : V) (h : H) :
    2 * ⟪S v, h⟫_ℝ - ‖h‖ ^ 2 ≤ ‖S v‖ ^ 2 := by
  have := norm_sub_sq_real (S v) h
  nlinarith [sq_nonneg ‖S v - h‖]

/-- Every lift with response `r` on `g` costs at least `r² / ‖g‖²`. -/
theorem cost_ge (S : V →ₗ[ℝ] H) (v : V) (g : H) :
    ⟪S v, g⟫_ℝ ^ 2 / ‖g‖ ^ 2 ≤ ‖S v‖ ^ 2 := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · have hp : 0 < ‖g‖ ^ 2 := by positivity
    rw [div_le_iff₀ hp, ← mul_pow]
    exact sq_le_sq' (by linarith [neg_le_of_abs_le (abs_real_inner_le_norm (S v) g)])
      (real_inner_le_norm _ _)

/-- The bound is sharp if `g` is a limit of scores. -/
theorem best_lift_of_mem_closure (S : V →ₗ[ℝ] H) (g : H) (hg : g ≠ 0) (r : ℝ)
    (hc : g ∈ closure (Set.range S)) :
    IsGLB {k | ∃ v, ⟪S v, g⟫_ℝ = r ∧ ‖S v‖ ^ 2 = k} (r ^ 2 / ‖g‖ ^ 2) := by
  have hn : ‖g‖ ≠ 0 := norm_ne_zero_iff.2 hg
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨v, rfl, rfl⟩
    exact cost_ge S v g
  · obtain ⟨x, hx, hl⟩ := mem_closure_iff_seq_limit.1 hc
    choose v hv using hx
    have hi : Tendsto (fun n => ⟪x n, g⟫_ℝ) atTop (𝓝 (‖g‖ ^ 2)) := by
      rw [← real_inner_self_eq_norm_sq]
      exact hl.inner tendsto_const_nhds
    have hne : ∀ᶠ n in atTop, ⟪x n, g⟫_ℝ ≠ 0 := hi.eventually_ne (by positivity)
    have hlim : Tendsto (fun n => (r / ⟪x n, g⟫_ℝ) ^ 2 * ‖x n‖ ^ 2) atTop
        (𝓝 ((r / ‖g‖ ^ 2) ^ 2 * ‖g‖ ^ 2)) :=
      ((tendsto_const_nhds.div hi (by positivity)).pow 2).mul (hl.norm.pow 2)
    have he : (r / ‖g‖ ^ 2) ^ 2 * ‖g‖ ^ 2 = r ^ 2 / ‖g‖ ^ 2 := by field_simp
    rw [he] at hlim
    refine ge_of_tendsto hlim (hne.mono fun n hn' => hb ⟨(r / ⟪x n, g⟫_ℝ) • v n, ?_, ?_⟩)
    · rw [map_smul, hv, real_inner_smul_left, div_mul_cancel₀ _ hn']
    · rw [map_smul, hv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

variable [CompleteSpace H]

/-- **Cost of the best lift.** Let `e` be the constant function. If the only observables without
response to any vector field are the multiples of `e`, and `g` has mean zero, then the infimum of the
cost over all lifts with mean response `r` on `g` is `r² / ‖g‖²`. -/
theorem best_lift (S : V →ₗ[ℝ] H) (e g : H) (hg : g ≠ 0) (r : ℝ) (hm : ⟪e, g⟫_ℝ = 0)
    (hk : ∀ h : H, (∀ v, ⟪S v, h⟫_ℝ = 0) → ∃ c : ℝ, h = c • e) :
    IsGLB {k | ∃ v, ⟪S v, g⟫_ℝ = r ∧ ‖S v‖ ^ 2 = k} (r ^ 2 / ‖g‖ ^ 2) := by
  refine best_lift_of_mem_closure S g hg r ?_
  have : g ∈ (LinearMap.range S)ᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro h hh
    obtain ⟨c, rfl⟩ := hk h fun v => (Submodule.mem_orthogonal _ _).1 hh _ ⟨v, rfl⟩
    rw [real_inner_smul_left, hm, mul_zero]
  rw [Submodule.orthogonal_orthogonal_eq_closure] at this
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, LinearMap.coe_range] at this
  exact this

/-- Lifts with response `r` and cost at most `C F` (up to any `δ > 0`) exist exactly if the variance
of `g` is at least `r² / (C F)`. With `F` the flat cost this is part (i) of the lemma of Track RM. -/
theorem bounded_cost_iff (S : V →ₗ[ℝ] H) (e g : H) (hg : g ≠ 0) (r C F : ℝ) (hm : ⟪e, g⟫_ℝ = 0)
    (hk : ∀ h : H, (∀ v, ⟪S v, h⟫_ℝ = 0) → ∃ c : ℝ, h = c • e) :
    (∀ δ > 0, ∃ v, ⟪S v, g⟫_ℝ = r ∧ ‖S v‖ ^ 2 < C * F + δ) ↔ r ^ 2 ≤ C * F * ‖g‖ ^ 2 := by
  have hp : 0 < ‖g‖ ^ 2 := by have := norm_ne_zero_iff.2 hg; positivity
  have hG := best_lift S e g hg r hm hk
  rw [← div_le_iff₀ hp]
  constructor
  · intro h
    refine le_of_forall_pos_lt_add fun δ hδ => ?_
    obtain ⟨v, h1, h2⟩ := h δ hδ
    exact (hG.1 ⟨v, h1, rfl⟩).trans_lt h2
  · intro h δ hδ
    obtain ⟨_, ⟨v, h1, rfl⟩, -, h2⟩ := hG.exists_between (show _ < C * F + δ by linarith)
    exact ⟨v, h1, h2⟩

end YangMills.TrackOL

#print axioms YangMills.TrackOL.best_lift
#print axioms YangMills.TrackOL.bounded_cost_iff
#print axioms YangMills.TrackOL.cost_ge_dual
