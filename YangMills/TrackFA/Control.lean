import YangMills.TrackFA.Separation

/-!
# Track FA, part 4: a control for every abelian gauge group, U(1) included

`abelian_no_bounded_seed`: for an abelian gauge group containing `-1`, and every bound `M` on the box,
no box of side `L ≤ M` passes the test once `β` is large. `u1_no_bounded_seed` is the case of U(1).

Mechanism: the classical energy `4β` of a centre vortex (`twist_cost_abelian`) pushes `Z_twist/Z` below
`1 - 0.0582`, which the seed forbids (Track H, `neutral_and_twist_of_seedAt`).

**Limit.** `β₀` depends on `M`. SU(2) has the same property (`TrackE.su2_no_bounded_seed`), for a
different reason: the logarithm of `β`, not `β`. So this does not separate the groups at the scales
that matter; the separation proved here is `su2_vs_abelian`, at a fixed box.
-/

set_option autoImplicit false

open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.R5 YangMills.TrackH

noncomputable section

namespace YangMills.TrackFA

variable {d : ℕ} {G : UGroup d}

/-- **No seed at a bounded scale, for every abelian gauge group with `-1`.** -/
theorem abelian_no_bounded_seed [NeZero d] (hcomm : ∀ a b : G.carrier, a * b = b * a)
    (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) (M : ℕ) :
    ∃ β₀ : ℝ, 0 ≤ β₀ ∧ ∀ β, β₀ ≤ β → ∀ L ≤ M, ¬ SeedAt G β L := by
  obtain ⟨C, hC, hb⟩ := twist_cost_abelian hcomm h
  set c : ℝ := C * (M : ℝ) ^ 4 + 1 with hc
  have hc1 : 1 ≤ c := by rw [hc]; nlinarith [mul_nonneg hC (pow_nonneg (Nat.cast_nonneg M) 4)]
  have hc0 : 0 < c := by linarith
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc1
  refine ⟨c * Real.log c + 1, by positivity, fun β hβ L hLM hs => ?_⟩
  have hβ1 : 1 ≤ β := by nlinarith
  have hβ0 : 0 ≤ β := by linarith
  have hL : 2 ≤ L := le_trans (by norm_num) hs.1
  let m : K3 := fun _ => 1
  have h1 := hb β hβ1 L hL m rfl
  have h2 := (neutral_and_twist_of_seedAt h hβ0 hs).2 m
  have hlb : 0 ≤ Real.log β := Real.log_nonneg hβ1
  -- `c log β ≤ β - c + c log c`
  have hlog : c * Real.log β ≤ β - c + c * Real.log c := by
    have hpos : 0 < β / c := div_pos (by linarith) hc0
    have := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (by linarith) hc0.ne'] at this
    have h3 := mul_le_mul_of_nonneg_left this hc0.le
    have e : c * (β / c - 1) = β - c := by field_simp
    rw [e] at h3
    linarith
  have hLM' : (L : ℝ) ^ 4 ≤ (M : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg L) (by exact_mod_cast hLM) 4
  have h3 : C * (L : ℝ) ^ 4 * (1 + Real.log β) ≤ c * (1 + Real.log β) := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    rw [hc]; nlinarith
  have h4 : Real.log (twistRatio G β L m) ≤ -1 := by nlinarith
  have hpos : 0 < twistRatio G β L m := div_pos (Ztw_pos hβ0 _ _) (Zq_pos hβ0 _)
  have h5 : twistRatio G β L m ≤ Real.exp (-1) := (Real.log_le_iff_le_exp hpos).1 h4
  have h6 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  norm_num at h2
  linarith

/-- **U(1): no seed at a bounded scale.** -/
theorem u1_no_bounded_seed (M : ℕ) :
    ∃ β₀ : ℝ, 0 ≤ β₀ ∧ ∀ β, β₀ ≤ β → ∀ L ≤ M, ¬ SeedAt TrackF.u1 β L :=
  abelian_no_bounded_seed (comm_of_one _) neg_one_mem_u1 M

end YangMills.TrackFA

#print axioms YangMills.TrackFA.abelian_no_bounded_seed
#print axioms YangMills.TrackFA.u1_no_bounded_seed
