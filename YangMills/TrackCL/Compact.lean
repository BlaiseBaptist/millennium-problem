import Mathlib

/-!
# Track CL, part 1: the limit at infinitely large scale

`F s` stands for a normalized partition function `Z(ℓ s) e^{-f V}` on the box with the sides `ℓ s₀, ..., ℓ s₃`.

* `bounded_iff`: the normalized partition functions along doublings are bounded exactly when the total defects are;
* `Good M H`: symmetric in the axes, between 1 and `M`, and in each direction a sum of powers of nonnegative numbers, each counted with an integer multiplicity;
* `exists_limit`: every sequence in `Good M H` has a subsequence that converges on all boxes, and the limit is in `Good M H`. So integer multiplicities in all four directions survive;
* `defect_limit`: lower bounds on the defect survive;
* `exists_invariant_average`: averages over the scales have a limit that is exactly invariant under doubling.

The mass gap is not proved. All of this holds for every gauge group.
-/

set_option autoImplicit false

open Filter Topology Finset

noncomputable section

namespace YangMills.TrackCL

/-! ## Bounded defects and bounded partition functions -/

/-- `z k` is `log Z` on the `k`-th doubling of a box, `D k = 16 z k - z (k+1)` the total defect of that doubling, `f` the limit of `z k / 16^k`. -/
theorem bounded_iff (z : ℕ → ℝ) (f : ℝ) (hf : Tendsto (fun k => z k / 16 ^ k) atTop (𝓝 f)) (h0 : ∀ k, 0 ≤ 16 * z k - z (k + 1)) :
    (∃ M, ∀ k, 16 * z k - z (k + 1) ≤ M) ↔ ∃ M, ∀ k, z k - 16 ^ k * f ≤ M := by
  have p : ∀ k : ℕ, (0 : ℝ) < 16 ^ k := fun k => by positivity
  have anti : Antitone fun k => z k / 16 ^ k := antitone_nat_of_succ_le fun k => by
    rw [div_le_div_iff₀ (p _) (p _), pow_succ]; nlinarith [h0 k, p k]
  have low : ∀ k, 0 ≤ z k - 16 ^ k * f := fun k => by
    have := anti.le_of_tendsto hf k
    rw [le_div_iff₀ (p k)] at this; linarith
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M / 15, fun k => ?_⟩
    have mono : Monotone fun k => z k / 16 ^ k - M / 15 / 16 ^ k := monotone_nat_of_le_succ fun k => by
      rw [← sub_div, ← sub_div, div_le_div_iff₀ (p _) (p _), pow_succ]; nlinarith [hM k, p k]
    have lim : Tendsto (fun k => z k / 16 ^ k - M / 15 / 16 ^ k) atTop (𝓝 (f - 0)) :=
      hf.sub (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
    have := mono.ge_of_tendsto lim k
    rw [sub_zero, ← sub_div, div_le_iff₀ (p k)] at this; linarith
  · rintro ⟨M, hM⟩
    refine ⟨16 * M, fun k => ?_⟩
    have a := hM k
    have b := low (k + 1)
    rw [pow_succ] at b; linarith

/-! ## Integer multiplicities survive -/

/-- `u t = ∑ μ_k ^ t` for all `t ≥ 1`, with `μ ≥ 0` in decreasing order; repetitions are the multiplicities. `H` bounds `∑ √μ_k`, the trace at half the unit of time. -/
def Tr (H : ℝ) (u : ℕ → ℝ) : Prop :=
  ∃ μ : ℕ → ℝ, Antitone μ ∧ (∀ k, 0 ≤ μ k) ∧ (∀ n, ∑ k ∈ range n, √(μ k) ≤ H) ∧ ∀ t, 1 ≤ t → HasSum (fun k => μ k ^ t) (u t)

theorem eig_le {H : ℝ} {μ : ℕ → ℝ} (a : Antitone μ) (h : ∀ n, ∑ k ∈ range n, √(μ k) ≤ H) (k : ℕ) : √(μ k) ≤ H / (k + 1) := by
  rw [le_div_iff₀ (by positivity)]
  have : ∑ _i ∈ range (k + 1), √(μ k) ≤ ∑ i ∈ range (k + 1), √(μ i) :=
    sum_le_sum fun i hi => Real.sqrt_le_sqrt (a (Nat.lt_succ_iff.1 (mem_range.1 hi)))
  rw [sum_const, card_range, nsmul_eq_mul] at this
  push_cast at this
  linarith [h (k + 1)]

/-- **A pointwise limit of traces with integer multiplicities is one.** -/
theorem tr_limit {H : ℝ} {u : ℕ → ℕ → ℝ} {v : ℕ → ℝ} (hu : ∀ n, Tr H (u n)) (hv : ∀ t, 1 ≤ t → Tendsto (fun n => u n t) atTop (𝓝 (v t))) : Tr H v := by
  choose μ anti nn half sum using hu
  have H0 : 0 ≤ H := by simpa using half 0 0
  have sq : ∀ n k, μ n k ≤ (H / (k + 1)) ^ 2 := fun n k => by
    rw [← Real.sqrt_le_left (by positivity)]; exact eig_le (anti n) (half n) k
  obtain ⟨m, -, φ, hφ, hm⟩ := (isCompact_univ_pi fun k : ℕ => isCompact_Icc (a := (0 : ℝ)) (b := (H / (k + 1)) ^ 2)).isSeqCompact
    (x := μ) fun n k _ => ⟨nn n k, sq n k⟩
  rw [tendsto_pi_nhds] at hm
  refine ⟨m, fun i j h => le_of_tendsto_of_tendsto' (hm j) (hm i) fun n => anti _ h, fun k => ge_of_tendsto' (hm k) fun n => nn _ k,
    fun n => le_of_tendsto' (tendsto_finsetSum _ fun k _ => (Real.continuous_sqrt.tendsto _).comp (hm k)) fun j => half _ n, fun t ht => ?_⟩
  have bd : ∀ n k, μ n k ^ t ≤ ((H / (k + 1)) ^ 2) ^ t := fun n k => pow_le_pow_left₀ (nn n k) (sq n k) t
  have sm : Summable fun k : ℕ => ((H / ((k : ℝ) + 1)) ^ 2) ^ t := by
    have s : Summable fun k : ℕ => ((H / ((k + 1 : ℕ) : ℝ)) ^ (2 * t)) := by
      have := ((Real.summable_nat_pow_inv (p := 2 * t)).2 (by omega)).mul_left (H ^ (2 * t))
      refine ((summable_nat_add_iff 1).2 this).congr fun k => ?_
      rw [div_pow, div_eq_mul_inv]
    refine s.congr fun k => ?_
    rw [pow_mul]; push_cast; rfl
  have dom := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun n k => μ (φ n) k ^ t) (g := fun k => m k ^ t) sm (fun k => (hm k).pow t)
    (Eventually.of_forall fun n k => by rw [Real.norm_of_nonneg (pow_nonneg (nn _ k) t)]; exact bd _ k)
  have e : ∀ n, ∑' k, μ (φ n) k ^ t = u (φ n) t := fun n => (sum (φ n) t ht).tsum_eq
  simp only [e] at dom
  have := tendsto_nhds_unique dom ((hv t ht).comp hφ.tendsto_atTop)
  rw [← this]
  exact (Summable.of_nonneg_of_le (fun k => pow_nonneg (ge_of_tendsto' (hm k) fun n => nn _ k) t)
    (fun k => le_of_tendsto' ((hm k).pow t) fun n => bd _ k) sm).hasSum

/-! ## The limit on all boxes -/

/-- The sides of a box, in units of the scale. -/
abbrev Sides := Fin 4 → ℕ

/-- Everything that is used of a normalized partition function. A box with a side 0 has no meaning; give it the value 1. -/
structure Good (M : Sides → ℝ) (H : Fin 4 → Sides → ℝ) (F : Sides → ℝ) : Prop where
  symm : ∀ (τ : Equiv.Perm (Fin 4)) s, F (s ∘ τ) = F s
  low : ∀ s, 1 ≤ F s
  up : ∀ s, F s ≤ M s
  trace : ∀ i s, Tr (H i s) fun t => F (Function.update s i t)

/-- **The limit exists for free, once the partition functions are bounded.** -/
theorem exists_limit {M : Sides → ℝ} {H : Fin 4 → Sides → ℝ} (F : ℕ → Sides → ℝ) (h : ∀ n, Good M H (F n)) :
    ∃ (φ : ℕ → ℕ) (F' : Sides → ℝ), StrictMono φ ∧ (∀ s, Tendsto (fun n => F (φ n) s) atTop (𝓝 (F' s))) ∧ Good M H F' := by
  obtain ⟨F', -, φ, hφ, hl⟩ := (isCompact_univ_pi fun s : Sides => isCompact_Icc (a := (1 : ℝ)) (b := M s)).isSeqCompact
    (x := F) fun n s _ => ⟨(h n).low s, (h n).up s⟩
  rw [tendsto_pi_nhds] at hl
  exact ⟨φ, F', hφ, hl, fun τ s => tendsto_nhds_unique (hl _) ((hl s).congr fun n => ((h _).symm τ s).symm), fun s => ge_of_tendsto' (hl s) fun n => (h _).low s,
    fun s => le_of_tendsto' (hl s) fun n => (h _).up s, fun i s => tr_limit (fun n => (h (φ n)).trace i s) fun t _ => hl _⟩

/-- **A defect that stays above `θ` does so in the limit.** `a` is the box, `b` the box of twice the length. -/
theorem defect_limit {F : ℕ → Sides → ℝ} {F' : Sides → ℝ} (hl : ∀ s, Tendsto (fun n => F n s) atTop (𝓝 (F' s))) (h1 : ∀ s, 1 ≤ F' s) {θ : ℝ} {a b : Sides}
    (h : ∀ n, θ ≤ 2 * Real.log (F n a) - Real.log (F n b)) : θ ≤ 2 * Real.log (F' a) - Real.log (F' b) :=
  ge_of_tendsto' ((((hl a).log (by linarith [h1 a])).const_mul 2).sub ((hl b).log (by linarith [h1 b]))) h

/-- **An exactly scale invariant limit of averages.** `F k` is the partition function at the scale `2^k`, so `F k (2 s) = F (k+1) s`. The average is a mixture: it keeps the bounds and the symmetry,
and it is a trace with weights that need not be integers. -/
theorem exists_invariant_average {M : Sides → ℝ} (F : ℕ → Sides → ℝ) (low : ∀ k s, 1 ≤ F k s) (up : ∀ k s, F k s ≤ M s) (two : ∀ k s, F k (2 • s) = F (k + 1) s) :
    ∃ (φ : ℕ → ℕ) (A : Sides → ℝ), StrictMono φ ∧ (∀ s, Tendsto (fun n => (∑ k ∈ range (φ n + 1), F k s) / (φ n + 1 : ℕ)) atTop (𝓝 (A s))) ∧
      (∀ s, 1 ≤ A s ∧ A s ≤ M s) ∧ ∀ s, A (2 • s) = A s := by
  have av : ∀ n s, 1 ≤ (∑ k ∈ range (n + 1), F k s) / (n + 1 : ℕ) ∧ (∑ k ∈ range (n + 1), F k s) / (n + 1 : ℕ) ≤ M s := fun n s => by
    have p : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    rw [le_div_iff₀ p, div_le_iff₀ p]
    constructor
    · simpa using card_nsmul_le_sum (range (n + 1)) (fun k => F k s) 1 fun k _ => low k s
    · have := sum_le_card_nsmul (range (n + 1)) (fun k => F k s) (M s) fun k _ => up k s
      rw [card_range, nsmul_eq_mul] at this; linarith
  obtain ⟨A, -, φ, hφ, hl⟩ := (isCompact_univ_pi fun s : Sides => isCompact_Icc (a := (1 : ℝ)) (b := M s)).isSeqCompact
    (x := fun n s => (∑ k ∈ range (n + 1), F k s) / (n + 1 : ℕ)) fun n s _ => av n s
  rw [tendsto_pi_nhds] at hl
  refine ⟨φ, A, hφ, hl, fun s => ⟨ge_of_tendsto' (hl s) fun n => (av _ s).1, le_of_tendsto' (hl s) fun n => (av _ s).2⟩, fun s => ?_⟩
  have d : ∀ n, (∑ k ∈ range (φ n + 1), F k (2 • s)) / (φ n + 1 : ℕ) - (∑ k ∈ range (φ n + 1), F k s) / (φ n + 1 : ℕ) = (F (φ n + 1) s - F 0 s) / (φ n + 1 : ℕ) := fun n => by
    rw [← sub_div, ← sum_range_sub (fun k => F k s), sum_sub_distrib]; simp only [two]
  have z : Tendsto (fun n => (F (φ n + 1) s - F 0 s) / ((φ n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have top : Tendsto (fun n => ((φ n + 1 : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
    refine squeeze_zero_norm (fun n => ?_) ((tendsto_const_nhds (x := M s)).div_atTop top)
    rw [norm_div, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs]
    gcongr
    rw [abs_le]; constructor <;> linarith [low (φ n + 1) s, up (φ n + 1) s, low 0 s, up 0 s]
  exact sub_eq_zero.1 (tendsto_nhds_unique ((hl (2 • s)).sub (hl s)) (z.congr fun n => (d n).symm))

end YangMills.TrackCL

#print axioms YangMills.TrackCL.bounded_iff
#print axioms YangMills.TrackCL.exists_limit
#print axioms YangMills.TrackCL.defect_limit
#print axioms YangMills.TrackCL.exists_invariant_average
