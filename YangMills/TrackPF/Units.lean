import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Track PF: from a Langevin gap to a mass, and the loss in physical units

`O` is an eigenfunction of the normalized transfer operator (a reversible Markov operator on one time
slice), eigenvalue `ρ ∈ (0,1)`, mean `0`, variance `1`; `G = E |∇O|²`. Then `Cov(O_s, O_t) = ρ^|s-t|`.

* `langevin`: the Poincaré inequality for `Σ_{t<R} O_t`, for every `R`: `Var ≤ R G / γ`.
* `smoothing`: one transfer step controls the gradient: `ρ² G ≤ K (1 - ρ)`. In the Hamiltonian limit
  `H = -Δ/(2β) + V` this is an identity with `K = 2β`; for the Wilson action `K ~ β` is expected.

`mass_ge`: `ρ √(γ/K) ≤ 1 - ρ`. The mass in lattice units is of order `√(γ/β)`, not `γ/β`.
`mass_phys`: if `γ ≥ g K a²`, the mass in physical units is at least of order `√g`, with no loss. If the
proved `γ` is smaller by a factor `θ`, the mass is smaller by `√θ`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackPF

/-- `Σ_{s,t<R} ρ^|s-t|`, the variance of `Σ_{t<R} O_t`. -/
def vs (ρ : ℝ) (R : ℕ) : ℝ :=
  ∑ s ∈ Finset.range R, ∑ t ∈ Finset.range R, ρ ^ (s - t + (t - s))

theorem vs_succ (ρ : ℝ) (R : ℕ) :
    vs ρ (R + 1) = vs ρ R + 2 * (∑ s ∈ Finset.range R, ρ ^ (R - s)) + 1 := by
  unfold vs
  rw [Finset.sum_range_succ]
  simp_rw [Finset.sum_range_succ (fun t => ρ ^ (_ - t + (t - _)))]
  rw [Finset.sum_add_distrib]
  have h1 : ∀ s ∈ Finset.range R, ρ ^ (s - R + (R - s)) = ρ ^ (R - s) := fun s hs => by
    rw [Nat.sub_eq_zero_of_le (Finset.mem_range.1 hs).le, zero_add]
  have h2 : ∀ s ∈ Finset.range R, ρ ^ (R - s + (s - R)) = ρ ^ (R - s) := fun s hs => by
    rw [Nat.sub_eq_zero_of_le (Finset.mem_range.1 hs).le, add_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  simp; ring

theorem geom (ρ : ℝ) (R : ℕ) :
    (1 - ρ) * ∑ s ∈ Finset.range R, ρ ^ (R - s) = ρ - ρ ^ (R + 1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    have : ∑ s ∈ Finset.range (R + 1), ρ ^ (R + 1 - s) =
        ρ * ∑ s ∈ Finset.range R, ρ ^ (R - s) + ρ := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun s hs => ?_
        rw [Nat.succ_sub (Finset.mem_range.1 hs).le, pow_succ]; ring
      · simp
    rw [this, mul_add, mul_left_comm, ih]; ring

/-- The variance grows like `R (1+ρ)/(1-ρ)`. -/
theorem vs_ge {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (R : ℕ) :
    R * ((1 + ρ) / (1 - ρ)) - 2 * ρ / (1 - ρ) ^ 2 ≤ vs ρ R := by
  have hp : 0 < 1 - ρ := by linarith
  have key : ∀ R : ℕ, vs ρ R = R * ((1 + ρ) / (1 - ρ)) - 2 * (ρ - ρ ^ (R + 1)) / (1 - ρ) ^ 2 := by
    intro R
    induction R with
    | zero => simp [vs]
    | succ R ih =>
      have g := geom ρ R
      have g' : ∑ s ∈ Finset.range R, ρ ^ (R - s) = (ρ - ρ ^ (R + 1)) / (1 - ρ) := by
        rw [eq_div_iff hp.ne', mul_comm]; exact g
      rw [vs_succ, ih, g']
      push_cast
      field_simp
      ring
  rw [key]
  have : 0 ≤ ρ ^ (R + 1) := by positivity
  gcongr
  linarith

/-- **The mass is at least of order the square root of the Langevin gap.** -/
theorem mass_ge {ρ γ K G : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hγ : 0 < γ) (hK : 0 < K)
    (langevin : ∀ R : ℕ, vs ρ R ≤ R * G / γ) (smoothing : ρ ^ 2 * G ≤ K * (1 - ρ)) :
    ρ * √(γ / K) ≤ 1 - ρ := by
  have hp : 0 < 1 - ρ := by linarith
  have h2 : (1 + ρ) / (1 - ρ) ≤ G / γ := by
    by_contra hc
    push Not at hc
    obtain ⟨R, hR⟩ := exists_nat_gt (2 * ρ / (1 - ρ) ^ 2 / ((1 + ρ) / (1 - ρ) - G / γ))
    rw [div_lt_iff₀ (by linarith)] at hR
    have a := vs_ge h0 h1 R
    have b := langevin R
    rw [mul_div_assoc] at b
    nlinarith
  have h3 : γ * (1 + ρ) ≤ G * (1 - ρ) := by
    rwa [div_le_div_iff₀ hp hγ, mul_comm (1 + ρ)] at h2
  have h4 : ρ ^ 2 * (γ / K) ≤ (1 - ρ) ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hK]
    have : ρ ^ 2 * (γ * (1 + ρ)) ≤ K * (1 - ρ) * (1 - ρ) := by nlinarith [sq_nonneg ρ]
    nlinarith [mul_pos (mul_pos (sq_pos_of_pos h0) hγ) h0]
  have h5 : (ρ * √(γ / K)) ^ 2 ≤ (1 - ρ) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  exact (sq_le_sq₀ (by positivity) hp.le).1 h5

/-- In physical units, lattice spacing `a`: a Langevin gap `g K a²` gives a decay rate per unit of
physical time bounded below by `min √g 1 / 2`, uniformly in `a ≤ 1`. -/
theorem mass_phys {ρ γ K G a g : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hK : 0 < K) (ha : 0 < a)
    (ha1 : a ≤ 1) (hg : 0 < g) (hγ : g * K * a ^ 2 ≤ γ)
    (langevin : ∀ R : ℕ, vs ρ R ≤ R * G / γ) (smoothing : ρ ^ 2 * G ≤ K * (1 - ρ)) :
    min (√g) 1 / 2 ≤ (1 - ρ) / a := by
  have hγ0 : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  have h := mass_ge h0 h1 hγ0 hK langevin smoothing
  have h2 : √g * a ≤ √(γ / K) := by
    rw [← Real.sqrt_sq ha.le, ← Real.sqrt_mul hg.le]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hK]; linarith
  rw [le_div_iff₀ ha]
  have hm0 : 0 ≤ min (√g) 1 := le_min (Real.sqrt_nonneg _) zero_le_one
  have hm1 : min (√g) 1 ≤ √g := min_le_left _ _
  have hm2 : min (√g) 1 ≤ 1 := min_le_right _ _
  rcases le_total ρ (1 / 2) with hr | hr
  · nlinarith
  · have : ρ * (√g * a) ≤ 1 - ρ := (mul_le_mul_of_nonneg_left h2 h0.le).trans h
    nlinarith [mul_nonneg (sub_nonneg.2 hm1) ha.le, mul_nonneg (Real.sqrt_nonneg g) ha.le]

end YangMills.TrackPF

#print axioms YangMills.TrackPF.mass_ge
#print axioms YangMills.TrackPF.mass_phys
