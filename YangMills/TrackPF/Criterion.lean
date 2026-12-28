import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.Order.Compact
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Track PF: the multiscale criterion, and what curvature can pay for

* `multiscale_poincare`: the discrete multiscale Bakry-Émery criterion. A measure is resolved in
  scales by Markov kernels `κ k` (fine given coarse). If each conditional law has a Poincaré constant
  `s k`, and the gradient contracts by `exp(-2 r k)` per scale, then the variance is at most
  `Σ_k s_k exp(-2 Σ_{j<k} r_j)` times the energy, plus the variance left at the last scale.
* `semiconvex_nonpos`: on a compact space no potential has a positive lower Hessian bound. So in
  `r = ½ Ric + inf Hess V` the second term never helps: only curvature does.
* `constant_ge`, `constant_ge_flat`: hence the criterion never certifies a constant below
  `(1 - exp(-κ S))/κ`, and for `κ = 0` (U(1)) never below `S = Σ s_k`.
* `no_certificate_weak`: scale accounting (explicit hypotheses).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory

namespace YangMills.TrackPF

/-! ## The criterion -/

section criterion
variable {X : ℕ → Type*} [∀ k, MeasurableSpace (X k)]

/-- Averaging over the fine variables given the coarse ones. -/
def av (κ : ∀ k, Kernel (X (k + 1)) (X k)) (k : ℕ) (f : X k → ℝ) (y : X (k + 1)) : ℝ :=
  ∫ x, f x ∂(κ k y)

/-- `f` averaged down to scale `k`. -/
def dn (κ : ∀ k, Kernel (X (k + 1)) (X k)) (f : X 0 → ℝ) : ∀ k, X k → ℝ
  | 0 => f
  | k + 1 => av κ k (dn κ f k)

/-- Total loss (or gain) down to scale `k`. -/
def lam (r : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, r j

/-- The constant certified by the criterion after `n` scales. -/
def cert (s r : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, s k * Real.exp (-2 * lam r k)

variable {κ : ∀ k, Kernel (X (k + 1)) (X k)} [∀ k, IsMarkovKernel (κ k)]
  {ν : ∀ k, Measure (X k)} [∀ k, IsProbabilityMeasure (ν k)]

theorem integral_step (hν : ∀ k, κ k ∘ₘ ν (k + 1) = ν k) (k : ℕ) {f : X k → ℝ} {c : ℝ}
    (hf : Measurable f) (hc : ∀ x, |f x| ≤ c) :
    ∫ y, av κ k f y ∂(ν (k + 1)) = ∫ x, f x ∂(ν k) := by
  have hi : Integrable f (κ k ∘ₘ ν (k + 1)) :=
    Integrable.of_bound hf.aestronglyMeasurable c (Filter.Eventually.of_forall fun x => hc x)
  have h1 := hi
  rw [Measure.comp_eq_comp_const_apply] at h1
  have h2 := Kernel.integral_comp h1
  rw [← Measure.comp_eq_comp_const_apply, hν, Kernel.const_apply] at h2
  exact h2.symm

/-- **The multiscale criterion.** `Γ k f` stands for `|∇f|²` at scale `k`; `𝓕 k` is a class of
bounded measurable functions stable under averaging. -/
theorem multiscale_poincare (hν : ∀ k, κ k ∘ₘ ν (k + 1) = ν k)
    (Γ : ∀ k, (X k → ℝ) → X k → ℝ) (𝓕 : ∀ k, (X k → ℝ) → Prop)
    (hb : ∀ k f, 𝓕 k f → Measurable f ∧ ∃ c, ∀ x, |f x| ≤ c)
    (hΓ : ∀ k f, 𝓕 k f → Measurable (Γ k f) ∧ ∃ c, ∀ x, |Γ k f x| ≤ c)
    (hav : ∀ k f, 𝓕 k f → 𝓕 (k + 1) (av κ k f))
    {s r : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k)
    -- each conditional law has a Poincaré constant, for every coarse configuration
    (local_poincare : ∀ k f, 𝓕 k f → ∀ y, av κ k (fun x => f x ^ 2) y - av κ k f y ^ 2 ≤
      s k * av κ k (Γ k f) y)
    -- the gradient estimate, for every coarse configuration
    (gradient : ∀ k f, 𝓕 k f → ∀ y,
      Γ (k + 1) (av κ k f) y ≤ Real.exp (-2 * r k) * av κ k (Γ k f) y)
    {f : X 0 → ℝ} (hf : 𝓕 0 f) (n : ℕ) :
    ∫ x, f x ^ 2 ∂(ν 0) - (∫ x, f x ∂(ν 0)) ^ 2 ≤ cert s r n * ∫ x, Γ 0 f x ∂(ν 0) +
      (∫ x, dn κ f n x ^ 2 ∂(ν n) - (∫ x, dn κ f n x ∂(ν n)) ^ 2) := by
  have hF : ∀ k, 𝓕 k (dn κ f k) := fun k => by
    induction k with
    | zero => exact hf
    | succ k ih => exact hav k _ ih
  have mean : ∀ k, ∫ x, dn κ f k x ∂(ν k) = ∫ x, f x ∂(ν 0) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨m, c, hc⟩ := hb k _ (hF k)
      exact (integral_step hν k m hc).trans ih
  have int : ∀ k (g : X k → ℝ), Measurable g → (∃ c, ∀ x, |g x| ≤ c) → Integrable g (ν k) :=
    fun k g hg ⟨c, hc⟩ => Integrable.of_bound hg.aestronglyMeasurable c
      (Filter.Eventually.of_forall fun x => hc x)
  have iav : ∀ k (g : X k → ℝ), Measurable g → (∃ c, ∀ x, |g x| ≤ c) →
      Integrable (av κ k g) (ν (k + 1)) := by
    rintro k g hg ⟨c, hc⟩
    refine int _ _ ((StronglyMeasurable.integral_kernel (κ := κ k) hg.stronglyMeasurable).measurable) ⟨c, fun y => ?_⟩
    have := norm_integral_le_of_norm_le_const (μ := κ k y)
      (Filter.Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hc x))
    simpa [av] using this
  have energy : ∀ k, ∫ x, Γ k (dn κ f k) x ∂(ν k) ≤
      Real.exp (-2 * lam r k) * ∫ x, Γ 0 f x ∂(ν 0) := fun k => by
    induction k with
    | zero => simp [lam, dn]
    | succ k ih =>
      obtain ⟨m, c, hc⟩ := hΓ k _ (hF k)
      have h1 : ∫ x, Γ (k + 1) (dn κ f (k + 1)) x ∂(ν (k + 1)) ≤
          ∫ y, Real.exp (-2 * r k) * av κ k (Γ k (dn κ f k)) y ∂(ν (k + 1)) :=
        integral_mono (int _ _ (hΓ _ _ (hF (k + 1))).1 (hΓ _ _ (hF (k + 1))).2)
          ((iav k _ m ⟨c, hc⟩).const_mul _) fun y => gradient k _ (hF k) y
      rw [integral_const_mul, integral_step hν k m hc] at h1
      refine h1.trans ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans (le_of_eq ?_))
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      simp only [lam, Finset.sum_range_succ]; ring
  induction n with
  | zero => simp [cert, dn]
  | succ n ih =>
    refine ih.trans ?_
    obtain ⟨m, c, hc⟩ := hb n _ (hF n)
    obtain ⟨m', c', hc'⟩ := hΓ n _ (hF n)
    have m2 : Measurable fun x => dn κ f n x ^ 2 := m.pow_const 2
    have hc2 : ∀ x, |dn κ f n x ^ 2| ≤ c ^ 2 := fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hc x) 2
    have h1 : ∫ y, (av κ n (fun x => dn κ f n x ^ 2) y - dn κ f (n + 1) y ^ 2) ∂(ν (n + 1)) ≤
        ∫ y, s n * av κ n (Γ n (dn κ f n)) y ∂(ν (n + 1)) := by
      refine integral_mono ((iav n _ m2 ⟨_, hc2⟩).sub ?_) ((iav n _ m' ⟨c', hc'⟩).const_mul _)
        fun y => local_poincare n _ (hF n) y
      obtain ⟨m3, c3, hc3⟩ := hb (n + 1) _ (hF (n + 1))
      exact int _ _ (m3.pow_const 2) ⟨c3 ^ 2, fun x => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hc3 x) 2⟩
    obtain ⟨m3, c3, hc3⟩ := hb (n + 1) _ (hF (n + 1))
    have i3 : Integrable (fun x => dn κ f (n + 1) x ^ 2) (ν (n + 1)) :=
      int _ _ (m3.pow_const 2) ⟨c3 ^ 2, fun x => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hc3 x) 2⟩
    rw [integral_sub (iav n _ m2 ⟨_, hc2⟩) i3, integral_const_mul, integral_step hν n m2 hc2,
      integral_step hν n m' hc'] at h1
    have h2 := mul_le_mul_of_nonneg_left (energy n) (hs n)
    have h3 : cert s r (n + 1) = cert s r n + s n * Real.exp (-2 * lam r n) := by
      simp [cert, Finset.sum_range_succ]
    rw [h3, add_mul, mean n, mean (n + 1)]
    nlinarith

end criterion

/-! ## Only curvature helps -/

/-- On a compact space a continuous `V` has a maximum, and there every second difference is
nonpositive. So a lower bound `K` for the Hessian along any family of curves has `K ≤ 0`. -/
theorem semiconvex_nonpos {M I : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M]
    [Nonempty I] {V : M → ℝ} (hV : Continuous V) (c : I → M → ℝ → M) {K : ℝ}
    (h : ∀ i x, ∃ s : ℝ, s ≠ 0 ∧ K * s ^ 2 ≤ V (c i x s) + V (c i x (-s)) - 2 * V x) : K ≤ 0 := by
  obtain ⟨x, -, hx'⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hV.continuousOn
  have hx : ∀ y, V y ≤ V x := fun y => hx' (Set.mem_univ y)
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨s, hs, h⟩ := h i x
  have h1 := hx (c i x s)
  have h2 := hx (c i x (-s))
  have : 0 < s ^ 2 := by positivity
  by_contra hK
  push Not at hK
  nlinarith [mul_pos hK this]

/-- If each scale gains at most what curvature gives in its heat time `s_k`, the certified constant
is at least `(1 - exp(-κ S))/κ`. -/
theorem constant_ge {s r : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hs : ∀ k, 0 ≤ s k)
    (hr : ∀ k, r k ≤ κ / 2 * s k) (n : ℕ) :
    (1 - Real.exp (-κ * ∑ k ∈ Finset.range n, s k)) / κ ≤ cert s r n := by
  induction n with
  | zero => simp [cert]
  | succ n ih =>
    set S := ∑ k ∈ Finset.range n, s k with hS
    have hl : lam r n ≤ κ / 2 * S := by
      rw [hS, Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hr k
    have h1 : Real.exp (-κ * S) ≤ Real.exp (-2 * lam r n) := Real.exp_le_exp.2 (by linarith)
    have h2 : (1 - Real.exp (-κ * s n)) / κ ≤ s n := by
      rw [div_le_iff₀ hκ]
      have := Real.add_one_le_exp (-κ * s n); linarith
    have h3 : cert s r (n + 1) = cert s r n + s n * Real.exp (-2 * lam r n) := by
      simp [cert, Finset.sum_range_succ]
    rw [h3, Finset.sum_range_succ, ← hS, mul_add, Real.exp_add]
    have h4 : (1 - Real.exp (-κ * S) * Real.exp (-κ * s n)) / κ =
        (1 - Real.exp (-κ * S)) / κ + (1 - Real.exp (-κ * s n)) / κ * Real.exp (-κ * S) := by
      field_simp; ring
    rw [h4]
    exact add_le_add ih (mul_le_mul h2 h1 (Real.exp_pos _).le (hs n))

/-- Zero curvature, U(1): the certified constant is at least the total heat time. -/
theorem constant_ge_flat {s r : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k) (hr : ∀ k, r k ≤ 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, s k ≤ cert s r n := by
  refine Finset.sum_le_sum fun k _ => ?_
  have : lam r k ≤ 0 := Finset.sum_nonpos fun j _ => hr j
  exact le_mul_of_one_le_right (hs k) (Real.one_le_exp (by linarith))

/-! ## Scale accounting -/

/-- **While the coupling stays weak, curvature does not stop the growth.** At scale `b^k` the modes
carry heat time `s k = b^(2k)/β_k`, and curvature gains at most `c/β_k`. If `2c/β_j ≤ log b` for
all `j < n`, the certified constant is at least `b^(n-1)/β_{n-1}`. So a finite constant needs a scale
with `β_j < 2c/log b`: strong coupling, where a single-scale bound is enough. -/
theorem no_certificate_weak {b c : ℝ} (hb : 1 < b) {β' s r : ℕ → ℝ} (hβ : ∀ k, 0 < β' k)
    (hs : ∀ k, s k = b ^ (2 * k) / β' k) (hr : ∀ k, r k ≤ c / β' k) (n : ℕ)
    (weak : ∀ j < n, 2 * c / β' j ≤ Real.log b) : b ^ n / β' n ≤ cert s r (n + 1) := by
  have h0 : 0 < b := by linarith
  have hl : 2 * lam r n ≤ n * Real.log b := by
    unfold lam
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _j ∈ Finset.range n, Real.log b := Finset.sum_le_sum fun j hj => by
          have := weak j (Finset.mem_range.1 hj)
          have h2 := hr j
          rw [mul_div_assoc] at this
          linarith
      _ = _ := by simp
  have h1 : (b ^ n)⁻¹ ≤ Real.exp (-2 * lam r n) := by
    rw [← Real.exp_log (inv_pos.2 (pow_pos h0 n)), Real.log_inv, Real.log_pow]
    exact Real.exp_le_exp.2 (by linarith)
  have h2 : s n * Real.exp (-2 * lam r n) ≤ cert s r (n + 1) := by
    unfold cert
    refine Finset.single_le_sum (f := fun k => s k * Real.exp (-2 * lam r k)) (fun k _ => ?_)
      (Finset.mem_range.2 n.lt_succ_self)
    rw [hs]; exact mul_nonneg (div_nonneg (pow_nonneg h0.le _) (hβ k).le) (Real.exp_pos _).le
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h1 ?_).trans h2)
  · rw [hs]
    have := (pow_pos h0 n).ne'
    field_simp
    ring
  · rw [hs]; exact div_nonneg (pow_nonneg h0.le _) (hβ n).le

/-- **What would be enough.** Up to scale `n₀` (the physical scale) the accumulated loss is bounded
in units of the bare coupling `β`: `s_k exp(-2 λ_k) ≤ A b^(2k)/β`. From `n₀` on every step wins:
`s_{k+1} exp(-2 r_k) ≤ θ s_k`, `θ < 1`. Then the certified constant is `O(b^(2 n₀)/β)`, uniformly in
the number of scales. With `b^(n₀) ~ 1/a` this is the gap `γ ≥ g β a²` needed in `Units.lean`.
Both hypotheses are open for 4D SU(2). -/
theorem cert_le {b β A θ : ℝ} (hb : 1 < b) (hβ : 0 < β) (hA : 0 ≤ A) (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    {s r : ℕ → ℝ} {n₀ : ℕ} (hs : ∀ k, 0 ≤ s k)
    (early : ∀ k ≤ n₀, s k * Real.exp (-2 * lam r k) ≤ A * b ^ (2 * k) / β)
    (late : ∀ k, n₀ ≤ k → s (k + 1) * Real.exp (-2 * r k) ≤ θ * s k) (n : ℕ) :
    cert s r n ≤ A * b ^ (2 * n₀) / β * (b ^ 2 / (b ^ 2 - 1) + 1 / (1 - θ)) := by
  have h0 : 0 < b := by linarith
  have hb2 : 1 < b ^ 2 := by nlinarith
  have hθ' : 0 < 1 - θ := by linarith
  let t : ℕ → ℝ := fun k => s k * Real.exp (-2 * lam r k)
  have ht : ∀ k, 0 ≤ t k := fun k => mul_nonneg (hs k) (Real.exp_pos _).le
  have tail : ∀ j, t (n₀ + j) ≤ A * b ^ (2 * n₀) / β * θ ^ j := by
    intro j
    induction j with
    | zero => simpa [t] using early n₀ le_rfl
    | succ j ih =>
      have e : t (n₀ + (j + 1)) =
          s (n₀ + j + 1) * Real.exp (-2 * r (n₀ + j)) * Real.exp (-2 * lam r (n₀ + j)) := by
        simp only [t, lam, ← add_assoc, Finset.sum_range_succ]
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [e]
      calc _ ≤ θ * s (n₀ + j) * Real.exp (-2 * lam r (n₀ + j)) :=
            mul_le_mul_of_nonneg_right (late _ (by omega)) (Real.exp_pos _).le
        _ = θ * t (n₀ + j) := by simp only [t]; ring
        _ ≤ θ * (A * b ^ (2 * n₀) / β * θ ^ j) := mul_le_mul_of_nonneg_left ih hθ0
        _ = _ := by rw [pow_succ]; ring
  have head : ∑ k ∈ Finset.range n₀, t k ≤ A * b ^ (2 * n₀) / β * (b ^ 2 / (b ^ 2 - 1)) := by
    have g : ∀ m : ℕ, ∑ k ∈ Finset.range m, b ^ (2 * k) ≤ b ^ (2 * m) / (b ^ 2 - 1) := by
      intro m
      have := geom_sum_eq (x := b ^ 2) hb2.ne' m
      simp_rw [← pow_mul] at this
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    calc _ ≤ ∑ k ∈ Finset.range n₀, A * b ^ (2 * k) / β :=
          Finset.sum_le_sum fun k hk => early k (Finset.mem_range.1 hk).le
      _ = A / β * ∑ k ∈ Finset.range n₀, b ^ (2 * k) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ A / β * (b ^ (2 * n₀) / (b ^ 2 - 1)) :=
          mul_le_mul_of_nonneg_left (g n₀) (by positivity)
      _ ≤ A / β * (b ^ (2 * n₀) * b ^ 2 / (b ^ 2 - 1)) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by linarith))
            (by positivity)
          exact le_mul_of_one_le_right (by positivity) hb2.le
      _ = _ := by ring
  have tails : ∀ m, ∑ j ∈ Finset.range m, t (n₀ + j) ≤ A * b ^ (2 * n₀) / β * (1 / (1 - θ)) := by
    intro m
    calc _ ≤ ∑ j ∈ Finset.range m, A * b ^ (2 * n₀) / β * θ ^ j :=
          Finset.sum_le_sum fun j _ => tail j
      _ = A * b ^ (2 * n₀) / β * ∑ j ∈ Finset.range m, θ ^ j := by rw [Finset.mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq hθ.ne m, ← neg_div_neg_eq, neg_sub, neg_sub]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hθ0 m]) hθ'.le
  have all : cert s r n ≤ ∑ k ∈ Finset.range (n₀ + n), t k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ => ht k
  rw [Finset.sum_range_add] at all
  rw [mul_add]
  exact all.trans (add_le_add head (tails n))

end YangMills.TrackPF

#print axioms YangMills.TrackPF.cert_le
#print axioms YangMills.TrackPF.multiscale_poincare
#print axioms YangMills.TrackPF.no_certificate_weak
