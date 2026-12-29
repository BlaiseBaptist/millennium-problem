import MassGap.Gap
import ChallengeSpec

/-! # From a transfer-operator gap to clustering

`T` is diagonal in a Hilbert basis, its top eigenvalue `Λ` is simple and all others lie in
`[0, ρ Λ]` (`Gapped`; `exists_eigenbasis` produces this for a compact positive operator).
Traces are diagonal sums in that basis.

* `clustering_sup_norm`: the connected periodic correlation is at most
  `‖A‖ ‖B‖ (ρᵗ + ρⁿ⁻ᵗ + 6 θₙ)`, where `θₙ = Tr Tⁿ/Λⁿ - 1` is the thermal correction.
* `clustering_by_correlations`: no operator norm. For the reflected correlation
  `G(t) = ⟨A† A(t)⟩_conn`,
  `G(t) ≤ ρᵗ⁻ᵗ⁰ G(t₀) + ρⁿ⁻ᵗ⁻ᵗ⁰ G(n - t₀) + (√θₙ + ρˢ)² Tr(Tⁿ⁻ᵗ⁻ˢ A† Tᵗ⁻ˢ A)/Λⁿ⁻²ˢ`.
  The thermal prefactor is an unsubtracted two-point function on the period `n - 2s`, at
  separation `t - s`. `reflected_cauchy_schwarz` extends this to two observables.
* `ReflectionConvex.prefactor`: log-convexity upgrades `G(t) ≤ C ρᵗ`, any `C`, to
  `G(t₀ + t) ≤ ρᵗ G(t₀)`. So at infinite period a norm bound that diverges with the mesh is
  harmless. At a finite period this argument is unavailable, hence the thermal term.

## Where reflection positivity comes from

The refinement needs one property of the insertions: with `Θ` the time reflection of
configurations, the insertion paired with `v` at the reflected site is `conj ∘ (insertion v) ∘ Θ`,
so that its operator is `A†`, and the operator `A` does not depend on the time slice. Then the
weights are `|⟪b j, A (b i)⟫|² ≥ 0`. Without the sign the refinement is false
(`refinement_fails_without_positivity`).

*`WilsonRegularity` does not give it.* It constrains each insertion separately and relates no
two sites or tokens. It is stable under multiplying insertions by arbitrary scalars depending on
mesh, volume, token and site (`wilsonRegularity_twist`), so it implies no reflection property, no
translation covariance and no size bound, and a nonzero two-point moment at distinct sites can be
given any complex value (`regularity_allows_any_two_point`).

*`Hierarchy.Properties` does not state it either.* `wilson` identifies the smeared limits with
`correlation none`, the average over phases, and says nothing at finite mesh. `Reconstructed`
gives Wightman positivity for the `selected` phase only; for other phases it gives symmetry,
smoothness and continuity in the phase. This is a reading of the definitions: no
counterexample to an implication from all of `Properties` is proved here.

*What to use instead.*
1. For the selected phase, positivity is that of the Hilbert space. `heat_refinement` has the
   prefactor `⟨ψ, e^{-s₀H} ψ⟩`, and `energyGap_of_decay` needs decay only with some finite
   constant per vector, along some sequence of times.
2. The lattice limit controls the average over phases. `phase_refinement` passes to every phase,
   using full support and continuity, but takes reflection convexity of (almost) every phase as a
   hypothesis. That input is not in `Properties`.
3. The bound entering the limit must still have a finite constant. `clustering_sup_norm` does
   not supply one. Either the insertions reflect, and `clustering_by_correlations` applies at
   finite mesh, or a uniform bound must be assumed. The short-period two-point function in the
   thermal term also needs a uniform bound, which `Converges` (cubic volumes) does not give.

Not proved here: that a Wilson moment equals such a trace, and that `heat` equals the
`selected` correlation at imaginary time.

Sources. yang-mills-mass-gap-lean, https://github.com/JoseClaudioSJr/yang-mills-mass-gap-lean,
commit `2c29c74`, MIT License, Copyright (c) 2026 José Cláudio da Silva Junior.
`MixedRate.lean` (`integrable_exp_heat`, `measure_low_eq_zero`) is adapted in
`integrable_heat` and `ae_le_time_of_decay`; `ReplicaThermal.lean` proves a related bound
with a four-insertion thermal term. The other proofs, including the `ℓ²(ι × ι)` argument, were
written for this file. -/

set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.Clustering
open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

/-! ## 1. Spectral representations with nonnegative weights -/

section Scalar
variable {ι : Type*}

theorem spectral_refinement {c r : ι → ℝ} {ρ : ℝ} (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 0 ≤ r i)
    (hρ : ∀ i, r i ≤ ρ) {G : ℕ → ℝ} (hG : ∀ t, HasSum (fun i => c i * r i ^ t) (G t))
    (t₀ t : ℕ) : G (t₀ + t) ≤ ρ ^ t * G t₀ := by
  refine hasSum_le (fun i => ?_) (hG (t₀ + t)) ((hG t₀).mul_left (ρ ^ t))
  have h := pow_le_pow_left₀ (hr i) (hρ i) t
  have h' : 0 ≤ c i * r i ^ t₀ := mul_nonneg (hc i) (pow_nonneg (hr i) _)
  calc c i * r i ^ (t₀ + t) = r i ^ t * (c i * r i ^ t₀) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h h'

/-- `(x + y) / (1 + x y)` is monotone on `[0, 1]²` (addition law of `tanh`). -/
theorem tanh_add_mono {x y X Y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxX : x ≤ X) (hyY : y ≤ Y)
    (hX : X ≤ 1) (hY : Y ≤ 1) : (x + y) * (1 + X * Y) ≤ (X + Y) * (1 + x * y) := by
  have h1 : y * Y ≤ 1 := mul_le_one₀ (hyY.trans hY) (hy.trans hyY) hY
  have h2 : x * X ≤ 1 := mul_le_one₀ (hxX.trans hX) (hx.trans hxX) hX
  linarith [mul_nonneg (sub_nonneg.2 hxX) (sub_nonneg.2 h1),
    mul_nonneg (sub_nonneg.2 hyY) (sub_nonneg.2 h2)]

theorem periodic_refinement {c r : ι → ℝ} {ρ : ℝ} (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 0 ≤ r i)
    (hρ : ∀ i, r i ≤ ρ) (hρ1 : ρ ≤ 1) {n : ℕ} {G : ℕ → ℝ}
    (hG : ∀ t, t ≤ n → HasSum (fun i => c i * (r i ^ t + r i ^ (n - t))) (G t))
    {t₀ t : ℕ} (h0 : t₀ ≤ t) (h1 : t + t₀ ≤ n) :
    (ρ ^ t₀ + ρ ^ (n - t₀)) * G t ≤ (ρ ^ t + ρ ^ (n - t)) * G t₀ := by
  refine hasSum_le (fun i => ?_) ((hG t (by omega)).mul_left _) ((hG t₀ (by omega)).mul_left _)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h0
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hρ0 : 0 ≤ ρ := (hr i).trans (hρ i)
  have e1 : t₀ + s + t₀ + u - t₀ = t₀ + (s + u) := by omega
  have e2 : t₀ + s + t₀ + u - (t₀ + s) = t₀ + u := by omega
  rw [e1, e2]
  have key := tanh_add_mono (pow_nonneg (hr i) s) (pow_nonneg (hr i) u)
    (pow_le_pow_left₀ (hr i) (hρ i) s) (pow_le_pow_left₀ (hr i) (hρ i) u)
    (pow_le_one₀ hρ0 hρ1) (pow_le_one₀ hρ0 hρ1)
  have h' : 0 ≤ c i * (r i ^ t₀ * ρ ^ t₀) :=
    mul_nonneg (hc i) (mul_nonneg (pow_nonneg (hr i) _) (pow_nonneg hρ0 _))
  have := mul_le_mul_of_nonneg_left key h'
  simp only [pow_add] at this ⊢
  linarith

theorem periodic_refinement_simple {c r : ι → ℝ} {ρ : ℝ} (hc : ∀ i, 0 ≤ c i)
    (hr : ∀ i, 0 ≤ r i) (hρ : ∀ i, r i ≤ ρ) {n : ℕ} {G : ℕ → ℝ}
    (hG : ∀ t, t ≤ n → HasSum (fun i => c i * (r i ^ t + r i ^ (n - t))) (G t))
    {t₀ t : ℕ} (h1 : t₀ + t + t₀ ≤ n) :
    G (t₀ + t) ≤ (ρ ^ t + ρ ^ (n - 2 * t₀ - t)) * G t₀ := by
  refine hasSum_le (fun i => ?_) (hG (t₀ + t) (by omega)) ((hG t₀ (by omega)).mul_left _)
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hρ0 : 0 ≤ ρ := (hr i).trans (hρ i)
  have e1 : t₀ + t + t₀ + u - (t₀ + t) = t₀ + u := by omega
  have e2 : t₀ + t + t₀ + u - 2 * t₀ - t = u := by omega
  rw [e1, e2]
  have h2 := pow_le_pow_left₀ (hr i) (hρ i) t
  have h3 := pow_le_pow_left₀ (hr i) (hρ i) u
  have h4 := pow_nonneg (hr i) t₀
  have h5 := pow_nonneg (hr i) (t₀ + t + t₀ + u - t₀)
  have h6 : r i ^ t * r i ^ t₀ + r i ^ u * r i ^ t₀ ≤
      (ρ ^ t + ρ ^ u) * (r i ^ t₀ + r i ^ (t₀ + t + t₀ + u - t₀)) := by
    have := mul_le_mul_of_nonneg_right (add_le_add h2 h3) h4
    have := mul_nonneg (add_nonneg (pow_nonneg hρ0 t) (pow_nonneg hρ0 u)) h5
    linarith
  have := mul_le_mul_of_nonneg_left h6 (hc i)
  rw [pow_add, pow_add]
  linarith

/-- Positivity of the weights cannot be dropped: `G t = (1/2)^t - (1/4)^t`. -/
theorem refinement_fails_without_positivity :
    ∃ (c r : Bool → ℝ) (ρ : ℝ), (∀ i, 0 ≤ r i) ∧ (∀ i, r i ≤ ρ) ∧ ρ < 1 ∧
      ¬ (∑ i, c i * r i ^ (0 + 1) ≤ ρ ^ 1 * ∑ i, c i * r i ^ 0) := by
  refine ⟨fun i => if i then 1 else -1, fun i => if i then 1 / 2 else 1 / 4, 1 / 2, ?_, ?_, ?_, ?_⟩
  · intro i; cases i <;> norm_num
  · intro i; cases i <;> norm_num
  · norm_num
  · norm_num

end Scalar

/-! ## 2. Log-convexity removes the prefactor -/

/-- What reflection positivity gives a two-point function in the time variable. -/
structure ReflectionConvex (G : ℕ → ℝ) : Prop where
  nonneg (t : ℕ) : 0 ≤ G t
  convex (t : ℕ) : G (t + 1) ^ 2 ≤ G t * G (t + 2)

/-- A nonnegative spectral representation gives reflection convexity. -/
theorem ReflectionConvex.of_spectral {ι : Type*} {c r : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hr : ∀ i, 0 ≤ r i) {G : ℕ → ℝ} (hG : ∀ t, HasSum (fun i => c i * r i ^ t) (G t)) :
    ReflectionConvex G where
  nonneg t := (hG t).nonneg fun i => mul_nonneg (hc i) (pow_nonneg (hr i) t)
  convex t := by
    have h : ∀ x : ℝ, 0 ≤ G t * (x * x) + (-2 * G (t + 1)) * x + G (t + 2) := fun x => by
      have h1 := (((hG t).mul_left (x * x)).add ((hG (t + 1)).mul_left (-2 * x))).add (hG (t + 2))
      have h2 := h1.nonneg fun i => by
        have : 0 ≤ c i * r i ^ t * (r i - x) ^ 2 :=
          mul_nonneg (mul_nonneg (hc i) (pow_nonneg (hr i) t)) (sq_nonneg _)
        calc (0 : ℝ) ≤ _ := this
          _ = _ := by ring
      linarith
    have := discrim_le_zero h
    unfold discrim at this
    linarith

/-- A ratio once reached never decreases. -/
theorem ReflectionConvex.growth {G : ℕ → ℝ} (h : ReflectionConvex G) {q : ℝ} (hq : 0 ≤ q)
    {t₀ : ℕ} (h0 : q * G t₀ < G (t₀ + 1)) (k : ℕ) :
    0 < G (t₀ + k) ∧ q * G (t₀ + k) < G (t₀ + k + 1) := by
  have pos : ∀ t, q * G t < G (t + 1) → 0 < G t := fun t ht => by
    refine (h.nonneg t).lt_of_ne fun h' => ?_
    have := h.convex t
    rw [← h'] at this ht
    nlinarith
  induction k with
  | zero => exact ⟨pos _ h0, h0⟩
  | succ k ih =>
    obtain ⟨hp, hk⟩ := ih
    have h1 : 0 < G (t₀ + k + 1) := (mul_nonneg hq hp.le).trans_lt hk
    refine ⟨h1, ?_⟩
    have h2 := h.convex (t₀ + k)
    have h3 : G (t₀ + k) * (q * G (t₀ + k + 1)) < G (t₀ + k) * G (t₀ + k + 2) := by
      nlinarith [mul_lt_mul_of_pos_right hk h1]
    exact lt_of_mul_lt_mul_left h3 hp.le

theorem ReflectionConvex.growth_pow {G : ℕ → ℝ} (h : ReflectionConvex G) {q : ℝ} (hq : 0 ≤ q)
    {t₀ : ℕ} (h0 : q * G t₀ < G (t₀ + 1)) (k : ℕ) : q ^ k * G t₀ ≤ G (t₀ + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := (h.growth hq h0 k).2
    calc q ^ (k + 1) * G t₀ = q * (q ^ k * G t₀) := by ring
      _ ≤ q * G (t₀ + k) := mul_le_mul_of_nonneg_left ih hq
      _ ≤ _ := this.le

theorem ReflectionConvex.of_step {G : ℕ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ t, G (t + 1) ≤ ρ * G t) (t₀ t : ℕ) : G (t₀ + t) ≤ ρ ^ t * G t₀ := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc G (t₀ + (t + 1)) ≤ ρ * G (t₀ + t) := h _
      _ ≤ ρ * (ρ ^ t * G t₀) := mul_le_mul_of_nonneg_left ih hρ
      _ = _ := by ring

/-- Two exponentials with `ρ < q` separate. -/
theorem exists_pow_gt {ρ q C δ : ℝ} (hρ : 0 ≤ ρ) (hq : ρ < q) (hδ : 0 < δ) :
    ∃ k : ℕ, C * ρ ^ k < q ^ k * δ := by
  have hq0 : 0 < q := hρ.trans_lt hq
  have h1 : Tendsto (fun k : ℕ => C * (ρ / q) ^ k) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hq0).2 hq)).const_mul C
  rw [mul_zero] at h1
  obtain ⟨k, hk⟩ := (h1.eventually_lt_const hδ).exists
  refine ⟨k, ?_⟩
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at hk
  linarith

theorem ReflectionConvex.prefactor {G : ℕ → ℝ} (h : ReflectionConvex G) {ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hC : ∀ t, G t ≤ C * ρ ^ t) (t₀ t : ℕ) : G (t₀ + t) ≤ ρ ^ t * G t₀ := by
  refine ReflectionConvex.of_step hρ (fun t₀ => ?_) t₀ t
  by_contra hcon
  rw [not_le] at hcon
  have hp := (h.growth hρ hcon 0).1
  simp only [add_zero] at hp
  obtain ⟨q, hq1, hq2⟩ := exists_between ((lt_div_iff₀ hp).2 hcon)
  rw [lt_div_iff₀ hp] at hq2
  obtain ⟨k, hk⟩ := exists_pow_gt (C := C * ρ ^ t₀) hρ hq1 hp
  have h1 := h.growth_pow (hρ.trans hq1.le) hq2 k
  have h2 := hC (t₀ + k)
  rw [pow_add] at h2
  linarith

/-! ## 3. From a mixture of phases to every phase -/

theorem phase_refinement {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {G : X → ℕ → ℝ}
    (hcont : ∀ t, Continuous fun s => G s t) (hint : ∀ t, Integrable (fun s => G s t) μ)
    (hrp : ∀ s, ReflectionConvex (G s)) {ρ C : ℝ} (hρ : 0 ≤ ρ)
    (hmix : ∀ t, ∫ s, G s t ∂μ ≤ C * ρ ^ t) (s : X) (t₀ t : ℕ) :
    G s (t₀ + t) ≤ ρ ^ t * G s t₀ := by
  refine ReflectionConvex.of_step hρ (fun t₀ => ?_) t₀ t
  by_contra hcon
  rw [not_le] at hcon
  have hp := ((hrp s).growth hρ hcon 0).1
  simp only [add_zero] at hp
  obtain ⟨q, hq1, hq2⟩ := exists_between ((lt_div_iff₀ hp).2 hcon)
  rw [lt_div_iff₀ hp] at hq2
  set O : Set X := {x | q * G x t₀ < G x (t₀ + 1)} ∩ {x | G s t₀ / 2 < G x t₀} with hO
  have hOo : IsOpen O := (isOpen_lt (continuous_const.mul (hcont _)) (hcont _)).inter
    (isOpen_lt continuous_const (hcont _))
  have hOs : s ∈ O := ⟨hq2, half_lt_self hp⟩
  have hOp : 0 < μ.real O :=
    ENNReal.toReal_pos (hOo.measure_pos μ ⟨s, hOs⟩).ne' (measure_ne_top _ _)
  have hq0 : 0 ≤ q := hρ.trans hq1.le
  obtain ⟨k, hk⟩ := exists_pow_gt (C := C * ρ ^ t₀) hρ hq1 (mul_pos (half_pos hp) hOp)
  have h1 : (q ^ k * (G s t₀ / 2)) * μ.real O ≤ ∫ x in O, G x (t₀ + k) ∂μ := by
    have := setIntegral_ge_of_const_le (μ := μ) (s := O) (f := fun x => G x (t₀ + k))
      (c := q ^ k * (G s t₀ / 2)) hOo.measurableSet (measure_ne_top _ _)
      (fun x hx => (mul_le_mul_of_nonneg_left hx.2.le (pow_nonneg hq0 k)).trans
        ((hrp x).growth_pow hq0 hx.1 k)) (hint _).integrableOn
    simpa [mul_comm, measureReal_def, smul_eq_mul] using this
  have h2 : ∫ x in O, G x (t₀ + k) ∂μ ≤ ∫ x, G x (t₀ + k) ∂μ :=
    setIntegral_le_integral (hint _) (Filter.Eventually.of_forall fun x => (hrp x).nonneg _)
  have h3 := hmix (t₀ + k)
  rw [pow_add] at h3
  linarith

/-! ## 4. Periodic traces -/

section Trace
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Diagonal sum of an operator in a Hilbert basis. -/
def dtr (b : HilbertBasis ι ℂ E) (X : E →L[ℂ] E) : ℂ := ∑' i, ⟪b i, X (b i)⟫_ℂ

/-- Connected periodic correlation `Tr(Tⁿ⁻ᵗ A Tᵗ B)/Tr Tⁿ - (Tr TⁿA/Tr Tⁿ)(Tr TⁿB/Tr Tⁿ)`. -/
def conn (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] E) (n t : ℕ) (A B : E →L[ℂ] E) : ℂ :=
  dtr b (T ^ (n - t) * A * T ^ t * B) / dtr b (T ^ n) -
    dtr b (T ^ n * A) / dtr b (T ^ n) * (dtr b (T ^ n * B) / dtr b (T ^ n))

/-- `T` is diagonal in `b`, with simple top eigenvalue `Λ` at `i₀` and all others in
`[0, ρ Λ]`. -/
structure Gapped (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] E) (lam : ι → ℝ) (i₀ : ι)
    (Λ ρ : ℝ) : Prop where
  eigen (i : ι) : T (b i) = (lam i : ℂ) • b i
  nonneg (i : ι) : 0 ≤ lam i
  top : lam i₀ = Λ
  top_pos : 0 < Λ
  gap (i : ι) : i ≠ i₀ → lam i ≤ ρ * Λ
  rate_nonneg : 0 ≤ ρ
  rate_le_one : ρ ≤ 1

section Norm
variable {b : HilbertBasis ι ℂ E} {K : E →L[ℂ] E} {w : ι → ℝ} {i₀ : ι} {ρ : ℝ}

theorem Gapped.le_one (h : Gapped b K w i₀ 1 ρ) (i : ι) : w i ≤ 1 := by
  by_cases hi : i = i₀
  · rw [hi, h.top]
  · have := h.gap i hi
    linarith [h.rate_le_one]

theorem Gapped.pow_apply (h : Gapped b K w i₀ 1 ρ) (k : ℕ) (i : ι) :
    (K ^ k) (b i) = ((w i ^ k : ℝ) : ℂ) • b i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h.eigen, smul_smul, pow_succ]
    push_cast; rfl

theorem Gapped.inner_pow (h : Gapped b K w i₀ 1 ρ) (k : ℕ) (i : ι) (x : E) :
    ⟪b i, (K ^ k) x⟫_ℂ = ((w i ^ k : ℝ) : ℂ) * ⟪b i, x⟫_ℂ := by
  have e : (innerSL ℂ (b i)).comp (K ^ k) = ((w i ^ k : ℝ) : ℂ) • innerSL ℂ (b i) := by
    refine ContinuousLinearMap.ext_on (s := Set.range b) ?_ ?_
    · exact Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span
    · rintro _ ⟨j, rfl⟩
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, h.pow_apply,
        inner_smul_right, smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · rw [hij]
      · rw [b.orthonormal.2 hij, mul_zero, mul_zero]
  exact congrArg (fun f : E →L[ℂ] ℂ => f x) e

theorem HasSum.cast' {α β : Type*} [AddCommMonoid β] [TopologicalSpace β] {f g : α → β} {x y : β}
    (h : HasSum f x) (hf : ∀ a, g a = f a) (hb : y = x) : HasSum g y := by
  rw [hb, funext hf]; exact h

/-- Weight of the matrix element `(i, j)`, i.e. of `⟪b j, A (b i)⟫`. -/
def wt (w : ι → ℝ) (n t : ℕ) (p : ι × ι) : ℝ := w p.1 ^ (n - t) * w p.2 ^ t

/-- Weighted squared matrix element. -/
def sq (b : HilbertBasis ι ℂ E) (w : ι → ℝ) (n t : ℕ) (A : E →L[ℂ] E) (p : ι × ι) : ℝ :=
  wt w n t p * ‖⟪b p.2, A (b p.1)⟫_ℂ‖ ^ 2

theorem hasSum_sq_inner (b : HilbertBasis ι ℂ E) (x : E) :
    HasSum (fun j => ‖⟪b j, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner x x
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 := Complex.hasSum_re h
  refine HasSum.cast' h2 (fun j => ?_) ?_
  · rw [← inner_conj_symm x (b j), Complex.conj_mul']
    norm_cast
  · norm_cast

theorem wt_nonneg (hw : ∀ i, 0 ≤ w i) (n t : ℕ) (p : ι × ι) : 0 ≤ wt w n t p :=
  mul_nonneg (pow_nonneg (hw _) _) (pow_nonneg (hw _) _)

theorem sq_nonneg' (hw : ∀ i, 0 ≤ w i) (n t : ℕ) (A : E →L[ℂ] E) (p : ι × ι) :
    0 ≤ sq b w n t A p := mul_nonneg (wt_nonneg hw n t p) (by positivity)

theorem wt_le (hw : ∀ i, 0 ≤ w i) {n t : ℕ} (ht : t ≤ n) (p : ι × ι) :
    wt w n t p ≤ w p.1 ^ n + w p.2 ^ n := by
  have e : n - t + t = n := Nat.sub_add_cancel ht
  unfold wt
  rcases le_total (w p.1) (w p.2) with h | h
  · calc w p.1 ^ (n - t) * w p.2 ^ t ≤ w p.2 ^ (n - t) * w p.2 ^ t :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw _) h _) (pow_nonneg (hw _) _)
      _ = w p.2 ^ n := by rw [← pow_add, e]
      _ ≤ _ := le_add_of_nonneg_left (pow_nonneg (hw _) _)
  · calc w p.1 ^ (n - t) * w p.2 ^ t ≤ w p.1 ^ (n - t) * w p.1 ^ t :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hw _) h _) (pow_nonneg (hw _) _)
      _ = w p.1 ^ n := by rw [← pow_add, e]
      _ ≤ _ := le_add_of_nonneg_right (pow_nonneg (hw _) _)

/-- Sums over one index of a summable weight times squared matrix elements. -/
theorem hs_left (b : HilbertBasis ι ℂ E) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hs : Summable u)
    (A : E →L[ℂ] E) :
    Summable (fun p : ι × ι => u p.1 * ‖⟪b p.2, A (b p.1)⟫_ℂ‖ ^ 2) ∧
      ∑' p : ι × ι, u p.1 * ‖⟪b p.2, A (b p.1)⟫_ℂ‖ ^ 2 ≤ (∑' i, u i) * ‖A‖ ^ 2 := by
  have hf : ∀ i, HasSum (fun j => u i * ‖⟪b j, A (b i)⟫_ℂ‖ ^ 2) (u i * ‖A (b i)‖ ^ 2) :=
    fun i => (hasSum_sq_inner b (A (b i))).mul_left _
  have hb : ∀ i, u i * ‖A (b i)‖ ^ 2 ≤ u i * ‖A‖ ^ 2 := fun i => by
    have h1 : ‖A (b i)‖ ≤ ‖A‖ := by simpa [b.orthonormal.1 i] using A.le_opNorm (b i)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (hu i)
  have hs' : Summable (fun i => u i * ‖A (b i)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hu i) (by positivity)) hb (hs.mul_right _)
  have hS : Summable (fun p : ι × ι => u p.1 * ‖⟪b p.2, A (b p.1)⟫_ℂ‖ ^ 2) := by
    refine (summable_prod_of_nonneg fun p => mul_nonneg (hu _) (by positivity)).2
      ⟨fun i => (hf i).summable, ?_⟩
    simpa only [(hf _).tsum_eq] using hs'
  refine ⟨hS, ?_⟩
  rw [hS.tsum_prod' fun i => (hf i).summable, ← tsum_mul_right]
  simp only [(hf _).tsum_eq]
  exact hs'.tsum_le_tsum hb (hs.mul_right _)

theorem hs_right (b : HilbertBasis ι ℂ E) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hs : Summable u)
    (A : E →L[ℂ] E) :
    Summable (fun p : ι × ι => u p.2 * ‖⟪b p.2, A (b p.1)⟫_ℂ‖ ^ 2) ∧
      ∑' p : ι × ι, u p.2 * ‖⟪b p.2, A (b p.1)⟫_ℂ‖ ^ 2 ≤ (∑' i, u i) * ‖A‖ ^ 2 := by
  have h := hs_left b hu hs A.adjoint
  have e : (fun p : ι × ι => u p.2 * ‖⟪b p.2, A (b p.1)⟫_ℂ‖ ^ 2) =
      (fun p : ι × ι => u p.1 * ‖⟪b p.2, A.adjoint (b p.1)⟫_ℂ‖ ^ 2) ∘ Equiv.prodComm ι ι := by
    ext p
    simp only [Function.comp, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, RCLike.norm_conj]
  rw [e, (Equiv.prodComm ι ι).summable_iff]
  refine ⟨h.1, ?_⟩
  have h2 := (Equiv.prodComm ι ι).tsum_eq
    (fun p : ι × ι => u p.1 * ‖⟪b p.2, A.adjoint (b p.1)⟫_ℂ‖ ^ 2)
  refine (le_of_eq h2).trans (h.2.trans (le_of_eq ?_))
  rw [LinearIsometryEquiv.norm_map]

theorem summable_sq (hw : ∀ i, 0 ≤ w i) {n t : ℕ} (ht : t ≤ n)
    (hs : Summable fun i => w i ^ n) (A : E →L[ℂ] E) : Summable (sq b w n t A) := by
  have hu : ∀ i, 0 ≤ w i ^ n := fun i => pow_nonneg (hw i) n
  refine Summable.of_nonneg_of_le (sq_nonneg' hw n t A) (fun p => ?_)
    ((hs_left b hu hs A).1.add (hs_right b hu hs A).1)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (wt_le hw ht p) (by positivity)

/-- The matrix elements of `A` on a region `R`, weighted into `ℓ²(ι × ι)`. -/
def vec (b : HilbertBasis ι ℂ E) (hw : ∀ i, 0 ≤ w i) {n t : ℕ} (ht : t ≤ n)
    (hs : Summable fun i => w i ^ n) (R : Set (ι × ι)) (A : E →L[ℂ] E) :
    lp (fun _ : ι × ι => ℂ) 2 :=
  ⟨R.indicator fun p => ((Real.sqrt (wt w n t p) : ℝ) : ℂ) * ⟪b p.2, A (b p.1)⟫_ℂ, by
    refine memℓp_gen ?_
    refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
      (summable_sq (b := b) hw ht hs A)
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    by_cases hp : p ∈ R
    · rw [Set.indicator_of_mem hp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, Real.sq_sqrt (wt_nonneg hw n t p)]
      exact le_rfl
    · rw [Set.indicator_of_notMem hp]
      simpa using sq_nonneg' hw n t A p⟩

variable (hw : ∀ i, 0 ≤ w i) {n t : ℕ} (ht : t ≤ n) (hs : Summable fun i => w i ^ n)

theorem hasSum_vec (R R' : Set (ι × ι)) (A B : E →L[ℂ] E) :
    HasSum ((R ∩ R').indicator fun p => ((wt w n t p : ℝ) : ℂ) *
      (conj ⟪b p.2, A (b p.1)⟫_ℂ * ⟪b p.2, B (b p.1)⟫_ℂ))
      ⟪vec b hw ht hs R A, vec b hw ht hs R' B⟫_ℂ := by
  refine HasSum.cast' (lp.hasSum_inner (𝕜 := ℂ) (vec b hw ht hs R A) (vec b hw ht hs R' B))
    (fun p => ?_) rfl
  simp only [vec]
  by_cases h1 : p ∈ R <;> by_cases h2 : p ∈ R' <;>
    simp only [Set.indicator, Set.mem_inter_iff, h1, h2, and_self, and_true, and_false,
      if_true, if_false, inner_zero_left, inner_zero_right]
  rw [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have : ((wt w n t p : ℝ) : ℂ) = (Real.sqrt (wt w n t p) : ℂ) * (Real.sqrt (wt w n t p) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (wt_nonneg hw n t p)]
  rw [this]; ring

theorem hasSum_norm_vec (R : Set (ι × ι)) (A : E →L[ℂ] E) :
    HasSum (R.indicator (sq b w n t A)) (‖vec b hw ht hs R A‖ ^ 2) := by
  have h := Complex.hasSum_re (hasSum_vec (b := b) hw ht hs R R A A)
  rw [inner_self_eq_norm_sq_to_K, Set.inter_self] at h
  refine HasSum.cast' h (fun p => ?_) ?_
  · by_cases hp : p ∈ R
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Complex.conj_mul', sq]
      norm_cast
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, Complex.zero_re]
  · norm_cast

/-- The periodic trace with a reflected insertion is an inner product. -/
theorem hasSum_trace (h : Gapped b K w i₀ 1 ρ) (A B : E →L[ℂ] E) :
    HasSum (fun i => ⟪b i, (K ^ (n - t) * A.adjoint * K ^ t * B) (b i)⟫_ℂ)
      ⟪vec b h.nonneg ht hs Set.univ A, vec b h.nonneg ht hs Set.univ B⟫_ℂ := by
  have h1 := hasSum_vec (b := b) h.nonneg ht hs Set.univ Set.univ A B
  rw [Set.inter_self, Set.indicator_univ] at h1
  refine h1.prod_fiberwise fun i => ?_
  have h2 := (b.hasSum_inner_mul_inner (A (b i)) ((K ^ t) (B (b i)))).mul_left
    ((w i ^ (n - t) : ℝ) : ℂ)
  refine HasSum.cast' h2 (fun j => ?_) ?_
  · rw [h.inner_pow, ← inner_conj_symm (A (b i)) (b j)]
    simp only [wt]
    push_cast; ring
  · simp only [mul_apply_eq_comp]
    rw [h.inner_pow, ContinuousLinearMap.adjoint_inner_right]

theorem dtr_eq (h : Gapped b K w i₀ 1 ρ) (A B : E →L[ℂ] E) :
    dtr b (K ^ (n - t) * A.adjoint * K ^ t * B) =
      ⟪vec b h.nonneg ht hs Set.univ A, vec b h.nonneg ht hs Set.univ B⟫_ℂ :=
  (hasSum_trace ht hs h A B).tsum_eq

theorem adjoint_one' : (1 : E →L[ℂ] E).adjoint = 1 := star_one _

theorem dtr_right (h : Gapped b K w i₀ 1 ρ) (B : E →L[ℂ] E) :
    dtr b (K ^ n * B) =
      ⟪vec b h.nonneg ht hs Set.univ 1, vec b h.nonneg ht hs Set.univ B⟫_ℂ := by
  rw [← dtr_eq ht hs h, adjoint_one', mul_one, ← pow_add, Nat.sub_add_cancel ht]

theorem dtr_left (h : Gapped b K w i₀ 1 ρ) (A : E →L[ℂ] E) :
    dtr b (K ^ n * A.adjoint) =
      ⟪vec b h.nonneg ht hs Set.univ A, vec b h.nonneg ht hs Set.univ 1⟫_ℂ := by
  rw [← inner_conj_symm, ← dtr_right ht hs h, dtr, dtr, Complex.conj_tsum]
  refine tsum_congr fun i => ?_
  simp only [mul_apply_eq_comp]
  rw [h.inner_pow, h.inner_pow, ContinuousLinearMap.adjoint_inner_right, map_mul,
    Complex.conj_ofReal, inner_conj_symm]

theorem dtr_one (h : Gapped b K w i₀ 1 ρ) : dtr b (K ^ n) = ((∑' i, w i ^ n : ℝ) : ℂ) := by
  rw [dtr, Complex.ofReal_tsum]
  refine tsum_congr fun i => ?_
  rw [h.pow_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
  simp

theorem norm_vec_one (h : Gapped b K w i₀ 1 ρ) :
    ‖vec b h.nonneg ht hs Set.univ (1 : E →L[ℂ] E)‖ ^ 2 = ∑' i, w i ^ n := by
  have h1 := dtr_right ht hs h 1
  rw [mul_one, dtr_one h, inner_self_eq_norm_sq_to_K] at h1
  exact Complex.ofReal_injective (by rw [h1]; norm_cast)

theorem inner_self_c {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (x : V) :
    ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

/-! #### Vacuum and thermal regions of index pairs -/

def regO (i₀ : ι) : Set (ι × ι) := {p | p.1 = i₀ ∧ p.2 = i₀}
def regV₁ (i₀ : ι) : Set (ι × ι) := {p | p.1 = i₀ ∧ p.2 ≠ i₀}
def regV₂ (i₀ : ι) : Set (ι × ι) := {p | p.1 ≠ i₀ ∧ p.2 = i₀}
def regW (i₀ : ι) : Set (ι × ι) := {p | p.1 ≠ i₀ ∧ p.2 ≠ i₀}

theorem indicator_split {M : Type*} [AddCommMonoid M] (i₀ : ι) (f : ι × ι → M) (p : ι × ι) :
    f p = (regO i₀).indicator f p + (regV₁ i₀).indicator f p + (regV₂ i₀).indicator f p +
      (regW i₀).indicator f p := by
  classical
  by_cases h1 : p.1 = i₀ <;> by_cases h2 : p.2 = i₀ <;>
    simp [Set.indicator, regO, regV₁, regV₂, regW, h1, h2]

/-- Squared `ℓ²` mass of a region. -/
def mass (b : HilbertBasis ι ℂ E) (w : ι → ℝ) (n t : ℕ) (R : Set (ι × ι)) (A : E →L[ℂ] E) : ℝ :=
  ∑' p, R.indicator (sq b w n t A) p

theorem mass_eq (R : Set (ι × ι)) (A : E →L[ℂ] E) :
    ‖vec b hw ht hs R A‖ ^ 2 = mass b w n t R A := (hasSum_norm_vec hw ht hs R A).tsum_eq.symm

include hw ht hs in
theorem hasSum_mass (R : Set (ι × ι)) (A : E →L[ℂ] E) :
    HasSum (R.indicator (sq b w n t A)) (mass b w n t R A) :=
  mass_eq hw ht hs R A ▸ hasSum_norm_vec hw ht hs R A

theorem mass_nonneg (hw : ∀ i, 0 ≤ w i) (n t : ℕ) (R : Set (ι × ι)) (A : E →L[ℂ] E) :
    0 ≤ mass b w n t R A :=
  tsum_nonneg fun p => Set.indicator_nonneg (fun p _ => sq_nonneg' hw n t A p) p

include hw ht hs in
theorem mass_split (i₀ : ι) (A : E →L[ℂ] E) :
    mass b w n t Set.univ A = mass b w n t (regO i₀) A + mass b w n t (regV₁ i₀) A +
      mass b w n t (regV₂ i₀) A + mass b w n t (regW i₀) A := by
  have h := (((hasSum_mass (b := b) hw ht hs (regO i₀) A).add
    (hasSum_mass (b := b) hw ht hs (regV₁ i₀) A)).add
    (hasSum_mass (b := b) hw ht hs (regV₂ i₀) A)).add (hasSum_mass (b := b) hw ht hs (regW i₀) A)
  refine (hasSum_mass (b := b) hw ht hs Set.univ A).unique (HasSum.cast' h (fun p => ?_) rfl)
  rw [Set.indicator_univ]
  exact indicator_split i₀ _ p

include hw ht hs in
/-- Comparison of masses at different times. -/
theorem mass_le {n' t' : ℕ} (ht' : t' ≤ n') (hs' : Summable fun i => w i ^ n')
    {R R' : Set (ι × ι)} {c : ℝ} (hRR : R ⊆ R')
    (hc : ∀ p ∈ R, wt w n t p ≤ c * wt w n' t' p) (hc0 : 0 ≤ c) (A : E →L[ℂ] E) :
    mass b w n t R A ≤ c * mass b w n' t' R' A := by
  refine hasSum_le (fun p => ?_) (hasSum_mass (b := b) hw ht hs R A)
    ((hasSum_mass (b := b) hw ht' hs' R' A).mul_left c)
  by_cases hp : p ∈ R
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hRR hp), sq, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc p hp) (by positivity)
  · rw [Set.indicator_of_notMem hp]
    exact mul_nonneg hc0 (Set.indicator_nonneg (fun p _ => sq_nonneg' hw n' t' A p) p)

theorem wt_O (h : Gapped b K w i₀ 1 ρ) (n t : ℕ) {p : ι × ι} (hp : p ∈ regO i₀) :
    wt w n t p = 1 := by
  rw [wt, hp.1, hp.2, h.top, one_pow, one_pow, one_mul]

theorem inner_O (h : Gapped b K w i₀ 1 ρ) (A : E →L[ℂ] E) :
    ⟪vec b h.nonneg ht hs (regO i₀) 1, vec b h.nonneg ht hs (regO i₀) A⟫_ℂ =
      ⟪b i₀, A (b i₀)⟫_ℂ := by
  classical
  have h1 := hasSum_vec (b := b) h.nonneg ht hs (regO i₀) (regO i₀) 1 A
  refine h1.unique (HasSum.cast' (hasSum_ite_eq (i₀, i₀) ⟪b i₀, A (b i₀)⟫_ℂ) (fun p => ?_) rfl)
  rw [Set.inter_self]
  by_cases hp : p ∈ regO i₀
  · rw [Set.indicator_of_mem hp, wt_O h n t hp, if_pos (Prod.ext hp.1 hp.2), hp.1, hp.2]
    simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i₀]
  · rw [Set.indicator_of_notMem hp, if_neg]
    rintro rfl; exact hp ⟨rfl, rfl⟩

include ht hs in
theorem mass_O (h : Gapped b K w i₀ 1 ρ) (A : E →L[ℂ] E) :
    mass b w n t (regO i₀) A = ‖⟪b i₀, A (b i₀)⟫_ℂ‖ ^ 2 := by
  classical
  refine (hasSum_mass (b := b) h.nonneg ht hs (regO i₀) A).unique
    (HasSum.cast' (hasSum_ite_eq (i₀, i₀) (‖⟪b i₀, A (b i₀)⟫_ℂ‖ ^ 2)) (fun p => ?_) rfl)
  by_cases hp : p ∈ regO i₀
  · rw [Set.indicator_of_mem hp, sq, wt_O h n t hp, if_pos (Prod.ext hp.1 hp.2), hp.1, hp.2, one_mul]
  · rw [Set.indicator_of_notMem hp, if_neg]
    rintro rfl; exact hp ⟨rfl, rfl⟩

/-- Off the diagonal the identity has no matrix elements. -/
theorem entry_one_ne {p : ι × ι} (hp : p.1 ≠ p.2) : ⟪b p.2, (1 : E →L[ℂ] E) (b p.1)⟫_ℂ = 0 := by
  simpa using b.orthonormal.2 (Ne.symm hp)

theorem trace_split (h : Gapped b K w i₀ 1 ρ) (A : E →L[ℂ] E) :
    ⟪vec b h.nonneg ht hs Set.univ 1, vec b h.nonneg ht hs Set.univ A⟫_ℂ =
      ⟪b i₀, A (b i₀)⟫_ℂ +
        ⟪vec b h.nonneg ht hs (regW i₀) 1, vec b h.nonneg ht hs (regW i₀) A⟫_ℂ := by
  rw [← inner_O ht hs h]
  refine (hasSum_vec (b := b) h.nonneg ht hs Set.univ Set.univ 1 A).unique
    (HasSum.cast' ((hasSum_vec (b := b) h.nonneg ht hs (regO i₀) (regO i₀) 1 A).add
      (hasSum_vec (b := b) h.nonneg ht hs (regW i₀) (regW i₀) 1 A)) (fun p => ?_) rfl)
  simp only [Set.inter_self, Set.indicator_univ]
  rw [indicator_split i₀ (fun p => ((wt w n t p : ℝ) : ℂ) *
    (conj ⟪b p.2, (1 : E →L[ℂ] E) (b p.1)⟫_ℂ * ⟪b p.2, A (b p.1)⟫_ℂ)) p]
  have z : ∀ R : Set (ι × ι), (∀ p ∈ R, p.1 ≠ p.2) →
      R.indicator (fun p => ((wt w n t p : ℝ) : ℂ) *
        (conj ⟪b p.2, (1 : E →L[ℂ] E) (b p.1)⟫_ℂ * ⟪b p.2, A (b p.1)⟫_ℂ)) p = 0 := fun R hR => by
    by_cases hp : p ∈ R
    · rw [Set.indicator_of_mem hp, entry_one_ne (hR p hp), map_zero, zero_mul, mul_zero]
    · exact Set.indicator_of_notMem hp _
  rw [z (regV₁ i₀) (fun p hp e => hp.2 (e ▸ hp.1)), z (regV₂ i₀) (fun p hp e => hp.1 (e ▸ hp.2)),
    add_zero, add_zero]

include ht hs in
theorem mass_W_one (h : Gapped b K w i₀ 1 ρ) :
    mass b w n t (regW i₀) (1 : E →L[ℂ] E) = ∑' i, w i ^ n - 1 := by
  have h1 := mass_split (b := b) h.nonneg ht hs i₀ 1
  have z : ∀ R : Set (ι × ι), (∀ p ∈ R, p.1 ≠ p.2) → mass b w n t R (1 : E →L[ℂ] E) = 0 :=
    fun R hR => by
      have : R.indicator (sq b w n t (1 : E →L[ℂ] E)) = 0 := by
        ext p
        by_cases hp : p ∈ R
        · rw [Set.indicator_of_mem hp, sq, entry_one_ne (hR p hp)]; simp
        · exact Set.indicator_of_notMem hp _
      rw [mass, this]; simp
  rw [z (regV₁ i₀) (fun p hp e => hp.2 (e ▸ hp.1)), z (regV₂ i₀) (fun p hp e => hp.1 (e ▸ hp.2)),
    mass_O ht hs h, ← mass_eq h.nonneg ht hs, norm_vec_one ht hs h] at h1
  have h2 : ‖⟪b i₀, (1 : E →L[ℂ] E) (b i₀)⟫_ℂ‖ ^ 2 = 1 := by
    simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i₀]
  rw [h2] at h1
  linarith

include ht hs in
theorem one_le_Z (h : Gapped b K w i₀ 1 ρ) : 1 ≤ ∑' i, w i ^ n := by
  have := mass_W_one (b := b) ht hs h
  have := mass_nonneg (b := b) h.nonneg n t (regW i₀) (1 : E →L[ℂ] E)
  linarith

theorem conn_eq (h : Gapped b K w i₀ 1 ρ) (A B : E →L[ℂ] E) :
    conn b K n t A.adjoint B =
      (⟪vec b h.nonneg ht hs Set.univ A, vec b h.nonneg ht hs Set.univ B⟫_ℂ -
        ⟪vec b h.nonneg ht hs Set.univ A, vec b h.nonneg ht hs Set.univ 1⟫_ℂ *
        ⟪vec b h.nonneg ht hs Set.univ 1, vec b h.nonneg ht hs Set.univ B⟫_ℂ /
          ((∑' i, w i ^ n : ℝ) : ℂ)) / ((∑' i, w i ^ n : ℝ) : ℂ) := by
  have hZ : ((∑' i, w i ^ n : ℝ) : ℂ) ≠ 0 := by
    have := one_le_Z (b := b) ht hs h
    exact_mod_cast (by linarith : (∑' i, w i ^ n) ≠ 0)
  rw [conn, dtr_eq ht hs h, dtr_left ht hs h, dtr_right ht hs h, dtr_one h]
  field_simp

/-- Covariance after removing the direction `d` is an inner product. -/
theorem inner_deflate {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d : V} {Z : ℝ}
    (hd : ‖d‖ ^ 2 = Z) (hZ : Z ≠ 0) (x y : V) :
    ⟪x - (⟪d, x⟫_ℂ / Z) • d, y - (⟪d, y⟫_ℂ / Z) • d⟫_ℂ = ⟪x, y⟫_ℂ - ⟪x, d⟫_ℂ * ⟪d, y⟫_ℂ / Z := by
  have hd' : ⟪d, d⟫_ℂ = Z := by rw [inner_self_eq_norm_sq_to_K, ← hd]; norm_cast
  have hZ' : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hd', map_div₀,
    Complex.conj_ofReal, inner_conj_symm]
  field_simp
  ring

/-- Reflected connected correlation of one observable. -/
def corr (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] E) (n t : ℕ) (A : E →L[ℂ] E) : ℝ :=
  (conn b T n t A.adjoint A).re

include ht hs in
theorem conn_facts (h : Gapped b K w i₀ 1 ρ) (A B : E →L[ℂ] E) :
    0 ≤ corr b K n t A ∧ conn b K n t A.adjoint A = corr b K n t A ∧
      ‖conn b K n t A.adjoint B‖ ^ 2 ≤ corr b K n t A * corr b K n t B := by
  set Z := ∑' i, w i ^ n with hZd
  have hZ1 : 1 ≤ Z := one_le_Z (b := b) ht hs h
  have hZ : 0 < Z := by linarith
  set d := vec b h.nonneg ht hs Set.univ (1 : E →L[ℂ] E)
  have hd : ‖d‖ ^ 2 = Z := norm_vec_one ht hs h
  let u : (E →L[ℂ] E) → lp (fun _ : ι × ι => ℂ) 2 := fun X =>
    vec b h.nonneg ht hs Set.univ X - (⟪d, vec b h.nonneg ht hs Set.univ X⟫_ℂ / Z) • d
  have e : ∀ X Y, conn b K n t X.adjoint Y = ⟪u X, u Y⟫_ℂ / Z := fun X Y => by
    rw [conn_eq ht hs h, ← inner_deflate hd hZ.ne']
  have e2 : ∀ X, conn b K n t X.adjoint X = ((‖u X‖ ^ 2 / Z : ℝ) : ℂ) := fun X => by
    rw [e, inner_self_c]; push_cast; rfl
  have e3 : ∀ X, corr b K n t X = ‖u X‖ ^ 2 / Z := fun X => by
    rw [corr, e2, Complex.ofReal_re]
  refine ⟨by rw [e3]; positivity, by rw [e2, e3], ?_⟩
  rw [e, e3, e3, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (u A) (u B)) 2
  rw [div_mul_div_comm, ← pow_two Z]
  rw [mul_pow] at this
  gcongr

theorem scalar_bounds {a α x : ℂ} {Z W : ℝ} (hZ : 1 ≤ Z) (hW : 0 ≤ W) (hx : x = a + α)
    (hα : ‖α‖ ≤ √(Z - 1) * √W) :
    ‖x‖ ^ 2 / Z ≤ ‖a‖ ^ 2 + W ∧
      ‖a‖ ^ 2 + W - ‖x‖ ^ 2 / Z ≤ (√(Z - 1) * ‖a‖ + √W) ^ 2 := by
  have hZ0 : 0 < Z := by linarith
  have q1 : √(Z - 1) ^ 2 = Z - 1 := Real.sq_sqrt (by linarith)
  have q2 : √W ^ 2 = W := Real.sq_sqrt hW
  set p := √(Z - 1)
  set r := √W
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have ha := norm_nonneg a
  have up : ‖x‖ ≤ ‖a‖ + p * r := by rw [hx]; exact (norm_add_le _ _).trans (by linarith)
  have lo : ‖a‖ - p * r ≤ ‖x‖ := by
    have := norm_sub_le x α
    rw [hx, add_sub_cancel_right, ← hx] at this
    linarith
  have hZe : Z = 1 + p ^ 2 := by linarith
  constructor
  · rw [div_le_iff₀ hZ0]
    have := pow_le_pow_left₀ (norm_nonneg x) up 2
    rw [hZe, ← q2]
    nlinarith [sq_nonneg (p * ‖a‖ - r)]
  · have h1 : ‖a‖ ^ 2 - 2 * ‖a‖ * (p * r) ≤ ‖x‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x‖ - ‖a‖), mul_le_mul_of_nonneg_left lo ha]
    have h2 : ‖a‖ ^ 2 - p ^ 2 * ‖a‖ ^ 2 - 2 * ‖a‖ * (p * r) ≤ ‖x‖ ^ 2 / Z := by
      rw [le_div_iff₀ hZ0, hZe]
      have : 0 ≤ p ^ 2 * (p ^ 2 * ‖a‖ ^ 2) := by positivity
      have : 0 ≤ p ^ 2 * (2 * ‖a‖ * (p * r)) := by positivity
      nlinarith
    rw [← q2]
    nlinarith

include ht hs in
/-- Vacuum part below, vacuum part plus thermal error above. -/
theorem corr_sandwich (h : Gapped b K w i₀ 1 ρ) (A : E →L[ℂ] E) :
    mass b w n t (regV₁ i₀) A + mass b w n t (regV₂ i₀) A ≤ (∑' i, w i ^ n) * corr b K n t A ∧
    (∑' i, w i ^ n) * corr b K n t A ≤
      mass b w n t (regV₁ i₀) A + mass b w n t (regV₂ i₀) A +
        (√(∑' i, w i ^ n - 1) * ‖⟪b i₀, A (b i₀)⟫_ℂ‖ + √(mass b w n t (regW i₀) A)) ^ 2 := by
  have hZ1 : 1 ≤ ∑' i, w i ^ n := one_le_Z (b := b) ht hs h
  have hW := mass_nonneg (b := b) h.nonneg n t (regW i₀) A
  have hα : ‖⟪vec b h.nonneg ht hs (regW i₀) 1, vec b h.nonneg ht hs (regW i₀) A⟫_ℂ‖ ≤
      √(∑' i, w i ^ n - 1) * √(mass b w n t (regW i₀) A) := by
    rw [← mass_W_one (b := b) ht hs h, ← mass_eq h.nonneg ht hs, ← mass_eq h.nonneg ht hs,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    exact norm_inner_le_norm _ _
  obtain ⟨h1, h2⟩ := scalar_bounds hZ1 hW (trace_split ht hs h A) hα
  have h3 : (∑' i, w i ^ n) * corr b K n t A = mass b w n t Set.univ A -
      ‖⟪vec b h.nonneg ht hs Set.univ 1, vec b h.nonneg ht hs Set.univ A⟫_ℂ‖ ^ 2 /
        ∑' i, w i ^ n := by
    have hr : conn b K n t A.adjoint A = (((mass b w n t Set.univ A -
      ‖⟪vec b h.nonneg ht hs Set.univ 1, vec b h.nonneg ht hs Set.univ A⟫_ℂ‖ ^ 2 /
        ∑' i, w i ^ n) / ∑' i, w i ^ n : ℝ) : ℂ) := by
      rw [conn_eq ht hs h, ← inner_conj_symm (vec b h.nonneg ht hs Set.univ A)
        (vec b h.nonneg ht hs Set.univ 1), Complex.conj_mul', inner_self_c,
        ← mass_eq h.nonneg ht hs]
      push_cast; rfl
    rw [corr, hr, Complex.ofReal_re, mul_div_cancel₀ _ (by linarith)]
  rw [h3, mass_split (b := b) h.nonneg ht hs i₀ A, mass_O ht hs h]
  constructor <;> linarith

theorem pow_gap (h : Gapped b K w i₀ 1 ρ) {i : ι} (hi : i ≠ i₀) (k : ℕ) : w i ^ k ≤ ρ ^ k :=
  pow_le_pow_left₀ (h.nonneg i) (by simpa using h.gap i hi) k

/-- **Sup-norm bound**, normalized, one observable. -/
theorem corr_le_norm (h : Gapped b K w i₀ 1 ρ) (ht : t ≤ n) (hs : Summable fun i => w i ^ n)
    (A : E →L[ℂ] E) :
    corr b K n t A ≤ ‖A‖ ^ 2 * (ρ ^ t + ρ ^ (n - t) + 6 * (∑' i, w i ^ n - 1)) := by
  classical
  have hZ1 : 1 ≤ ∑' i, w i ^ n := one_le_Z (b := b) ht hs h
  have hρ := h.rate_nonneg
  let δ : ι → ℝ := fun i => if i = i₀ then 1 else 0
  have hδ0 : ∀ i, 0 ≤ δ i := fun i => by dsimp only [δ]; split_ifs <;> norm_num
  have hδ : HasSum δ 1 := hasSum_ite_eq i₀ (1 : ℝ)
  let ε : ι → ℝ := fun i => w i ^ n - δ i
  have hε0 : ∀ i, 0 ≤ ε i := fun i => by
    dsimp only [ε, δ]; split_ifs with hi
    · rw [hi, h.top, one_pow, sub_self]
    · rw [sub_zero]; exact pow_nonneg (h.nonneg i) n
  have hε : HasSum ε (∑' i, w i ^ n - 1) := hs.hasSum.sub hδ
  have hV1 : mass b w n t (regV₁ i₀) A ≤ ρ ^ t * ‖A‖ ^ 2 := by
    have hl := hs_left b hδ0 hδ.summable A
    rw [hδ.tsum_eq, one_mul] at hl
    refine (hasSum_le (fun p => ?_) (hasSum_mass (b := b) h.nonneg ht hs _ A)
      (hl.1.hasSum.mul_left (ρ ^ t))).trans (mul_le_mul_of_nonneg_left hl.2 (pow_nonneg hρ t))
    by_cases hp : p ∈ regV₁ i₀
    · rw [Set.indicator_of_mem hp, sq, wt, hp.1, h.top, one_pow, one_mul]
      simp only [δ, if_true, one_mul]
      exact mul_le_mul_of_nonneg_right (pow_gap h hp.2 t) (by positivity)
    · rw [Set.indicator_of_notMem hp]
      exact mul_nonneg (pow_nonneg hρ t) (mul_nonneg (hδ0 _) (by positivity))
  have hV2 : mass b w n t (regV₂ i₀) A ≤ ρ ^ (n - t) * ‖A‖ ^ 2 := by
    have hl := hs_right b hδ0 hδ.summable A
    rw [hδ.tsum_eq, one_mul] at hl
    refine (hasSum_le (fun p => ?_) (hasSum_mass (b := b) h.nonneg ht hs _ A)
      (hl.1.hasSum.mul_left (ρ ^ (n - t)))).trans
      (mul_le_mul_of_nonneg_left hl.2 (pow_nonneg hρ _))
    by_cases hp : p ∈ regV₂ i₀
    · rw [Set.indicator_of_mem hp, sq, wt, hp.2, h.top, one_pow, mul_one]
      simp only [δ, if_true, one_mul]
      exact mul_le_mul_of_nonneg_right (pow_gap h hp.1 _) (by positivity)
    · rw [Set.indicator_of_notMem hp]
      exact mul_nonneg (pow_nonneg hρ _) (mul_nonneg (hδ0 _) (by positivity))
  have hW : mass b w n t (regW i₀) A ≤ 2 * (∑' i, w i ^ n - 1) * ‖A‖ ^ 2 := by
    have hl := hs_left b hε0 hε.summable A
    have hr := hs_right b hε0 hε.summable A
    rw [hε.tsum_eq] at hl hr
    refine (hasSum_le (fun p => ?_) (hasSum_mass (b := b) h.nonneg ht hs _ A)
      (hl.1.hasSum.add hr.1.hasSum)).trans (by linarith [hl.2, hr.2])
    rw [← add_mul]
    by_cases hp : p ∈ regW i₀
    · rw [Set.indicator_of_mem hp, sq]
      simp only [ε, δ, if_neg hp.1, if_neg hp.2, sub_zero]
      exact mul_le_mul_of_nonneg_right (wt_le h.nonneg ht p) (by positivity)
    · rw [Set.indicator_of_notMem hp]
      exact mul_nonneg (add_nonneg (hε0 _) (hε0 _)) (by positivity)
  have ha : ‖⟪b i₀, A (b i₀)⟫_ℂ‖ ≤ ‖A‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    simpa [b.orthonormal.1 i₀] using A.le_opNorm (b i₀)
  have hup := (corr_sandwich (b := b) ht hs h A).2
  set Z := ∑' i, w i ^ n
  have q1 : √(Z - 1) ^ 2 = Z - 1 := Real.sq_sqrt (by linarith)
  have q2 : √(mass b w n t (regW i₀) A) ^ 2 = mass b w n t (regW i₀) A :=
    Real.sq_sqrt (mass_nonneg h.nonneg _ _ _ _)
  have hE : (√(Z - 1) * ‖⟪b i₀, A (b i₀)⟫_ℂ‖ + √(mass b w n t (regW i₀) A)) ^ 2 ≤
      6 * (Z - 1) * ‖A‖ ^ 2 := by
    have h1 : (√(Z - 1) * ‖⟪b i₀, A (b i₀)⟫_ℂ‖) ^ 2 ≤ (Z - 1) * ‖A‖ ^ 2 := by
      rw [mul_pow, q1]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha 2) (by linarith)
    nlinarith [sq_nonneg (√(Z - 1) * ‖⟪b i₀, A (b i₀)⟫_ℂ‖ - √(mass b w n t (regW i₀) A))]
  have hc : corr b K n t A ≤ Z * corr b K n t A :=
    le_mul_of_one_le_left (conn_facts ht hs h A A).1 hZ1
  linarith

/-- **Correlation-controlled bound**, normalized. -/
theorem corr_le_corr (h : Gapped b K w i₀ 1 ρ) {t₀ s : ℕ} (h0 : t₀ ≤ t) (h1 : t + t₀ ≤ n)
    (h2 : s ≤ t) (h3 : t + s ≤ n) (hs : Summable fun i => w i ^ (n - 2 * s)) (A : E →L[ℂ] E) :
    corr b K n t A ≤ ρ ^ (t - t₀) * corr b K n t₀ A + ρ ^ (n - t - t₀) * corr b K n (n - t₀) A +
      (√(∑' i, w i ^ n - 1) + ρ ^ s) ^ 2 *
        (dtr b (K ^ (n - t - s) * A.adjoint * K ^ (t - s) * A)).re := by
  have hρ := h.rate_nonneg
  have hsn : Summable fun i => w i ^ n := Summable.of_nonneg_of_le
    (fun i => pow_nonneg (h.nonneg i) n)
    (fun i => pow_le_pow_of_le_one (h.nonneg i) (h.le_one i) (by omega)) hs
  have ht : t ≤ n := by omega
  have ht' : t - s ≤ n - 2 * s := by omega
  have ht0 : t₀ ≤ n := by omega
  have hZ1 : 1 ≤ ∑' i, w i ^ n := one_le_Z (b := b) ht hsn h
  have hM : (dtr b (K ^ (n - t - s) * A.adjoint * K ^ (t - s) * A)).re =
      mass b w (n - 2 * s) (t - s) Set.univ A := by
    have e : n - t - s = n - 2 * s - (t - s) := by omega
    rw [e, dtr_eq ht' hs h, inner_self_eq_norm_sq_to_K, ← mass_eq h.nonneg ht' hs]
    norm_cast
  set M := mass b w (n - 2 * s) (t - s) Set.univ A
  have hM0 : 0 ≤ M := mass_nonneg h.nonneg _ _ _ _
  have hV1 : mass b w n t (regV₁ i₀) A ≤ ρ ^ (t - t₀) * mass b w n t₀ (regV₁ i₀) A := by
    refine mass_le h.nonneg ht hsn ht0 hsn subset_rfl (fun p hp => ?_) (pow_nonneg hρ _) A
    rw [wt, wt, hp.1, h.top, one_pow, one_pow, one_mul, one_mul]
    calc w p.2 ^ t = w p.2 ^ (t - t₀) * w p.2 ^ t₀ := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_gap h hp.2 _) (pow_nonneg (h.nonneg _) _)
  have hV2 : mass b w n t (regV₂ i₀) A ≤
      ρ ^ (n - t - t₀) * mass b w n (n - t₀) (regV₂ i₀) A := by
    refine mass_le h.nonneg ht hsn (Nat.sub_le _ _) hsn subset_rfl (fun p hp => ?_)
      (pow_nonneg hρ _) A
    rw [wt, wt, hp.2, h.top, one_pow, one_pow, mul_one, mul_one, Nat.sub_sub_self ht0]
    calc w p.1 ^ (n - t) = w p.1 ^ (n - t - t₀) * w p.1 ^ t₀ := by
          rw [← pow_add]; congr 1; omega
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_gap h hp.1 _) (pow_nonneg (h.nonneg _) _)
  have hW : mass b w n t (regW i₀) A ≤ (ρ ^ s) ^ 2 * M := by
    refine mass_le h.nonneg ht hsn ht' hs (Set.subset_univ _) (fun p hp => ?_)
      (by positivity) A
    have e1 : w p.1 ^ (n - t) = w p.1 ^ s * w p.1 ^ (n - 2 * s - (t - s)) := by
      rw [← pow_add]; congr 1; omega
    have e2 : w p.2 ^ t = w p.2 ^ s * w p.2 ^ (t - s) := by rw [← pow_add]; congr 1; omega
    rw [wt, wt, e1, e2]
    have g1 := pow_gap h hp.1 s
    have g2 := pow_gap h hp.2 s
    have g3 := mul_le_mul g1 g2 (pow_nonneg (h.nonneg _) _) (pow_nonneg hρ s)
    have g4 := mul_le_mul_of_nonneg_right g3
      (mul_nonneg (pow_nonneg (h.nonneg p.1) (n - 2 * s - (t - s)))
        (pow_nonneg (h.nonneg p.2) (t - s)))
    linarith
  have ha : ‖⟪b i₀, A (b i₀)⟫_ℂ‖ ^ 2 ≤ M := by
    rw [← mass_O ht' hs h]
    simpa using mass_le (b := b) h.nonneg ht' hs ht' hs (Set.subset_univ (regO i₀))
      (c := 1) (fun p _ => (one_mul _).ge) zero_le_one A
  have low₀ := (corr_sandwich (b := b) ht0 hsn h A).1
  have low₁ := (corr_sandwich (b := b) (Nat.sub_le n t₀) hsn h A).1
  have hup := (corr_sandwich (b := b) ht hsn h A).2
  have n1 := mass_nonneg (b := b) h.nonneg n t₀ (regV₂ i₀) A
  have n2 := mass_nonneg (b := b) h.nonneg n (n - t₀) (regV₁ i₀) A
  have hE : (√(∑' i, w i ^ n - 1) * ‖⟪b i₀, A (b i₀)⟫_ℂ‖ + √(mass b w n t (regW i₀) A)) ^ 2 ≤
      (√(∑' i, w i ^ n - 1) + ρ ^ s) ^ 2 * M := by
    have f1 : ‖⟪b i₀, A (b i₀)⟫_ℂ‖ ≤ √M := Real.le_sqrt_of_sq_le ha
    have f2 : √(mass b w n t (regW i₀) A) ≤ ρ ^ s * √M := by
      rw [← Real.sqrt_sq (pow_nonneg hρ s), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hW
    have f3 : √(∑' i, w i ^ n - 1) * ‖⟪b i₀, A (b i₀)⟫_ℂ‖ + √(mass b w n t (regW i₀) A) ≤
        (√(∑' i, w i ^ n - 1) + ρ ^ s) * √M := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left f1 (Real.sqrt_nonneg _)) f2
    refine (pow_le_pow_left₀ (by positivity) f3 2).trans (le_of_eq ?_)
    rw [mul_pow, Real.sq_sqrt hM0]
  rw [hM]
  set Z := ∑' i, w i ^ n
  set Er := (√(Z - 1) + ρ ^ s) ^ 2 * M
  have hEr : 0 ≤ Er := by positivity
  have k1 := mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right n1) low₀)
    (pow_nonneg hρ (t - t₀))
  have k2 := mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_left n2) low₁)
    (pow_nonneg hρ (n - t - t₀))
  have k3 : Er ≤ Z * Er := le_mul_of_one_le_left hEr hZ1
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < Z)
  linarith

open scoped Classical in
/-- Zero temperature: the vacuum two-point function has nonnegative spectral weights. -/
theorem vacuum_spectral (h : Gapped b K w i₀ 1 ρ) (x : E) (t : ℕ) :
    HasSum (fun i => (if i = i₀ then 0 else ‖⟪b i, x⟫_ℂ‖ ^ 2) * (if i = i₀ then 0 else w i) ^ t)
      ((⟪x, (K ^ t) x⟫_ℂ).re - ‖⟪b i₀, x⟫_ℂ‖ ^ 2) := by
  classical
  have h1 := Complex.hasSum_re (b.hasSum_inner_mul_inner x ((K ^ t) x))
  refine HasSum.cast' (h1.sub (hasSum_ite_eq i₀ (‖⟪b i₀, x⟫_ℂ‖ ^ 2))) (fun i => ?_) rfl
  have e : (⟪x, b i⟫_ℂ * ⟪b i, (K ^ t) x⟫_ℂ).re = w i ^ t * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
    rw [h.inner_pow, ← inner_conj_symm x (b i), mul_left_comm, Complex.conj_mul']
    norm_cast
  rw [e]
  by_cases hi : i = i₀
  · simp [hi, h.top]
  · simp [hi, mul_comm]

theorem vacuum_refinement (h : Gapped b K w i₀ 1 ρ) (x : E) (t₀ t : ℕ) :
    (⟪x, (K ^ (t₀ + t)) x⟫_ℂ).re - ‖⟪b i₀, x⟫_ℂ‖ ^ 2 ≤
      ρ ^ t * ((⟪x, (K ^ t₀) x⟫_ℂ).re - ‖⟪b i₀, x⟫_ℂ‖ ^ 2) := by
  classical
  refine spectral_refinement (fun i => ?_) (fun i => ?_) (fun i => ?_)
    (fun t => vacuum_spectral h x t) t₀ t
  · split_ifs <;> positivity
  · split_ifs
    · exact le_rfl
    · exact h.nonneg i
  · split_ifs with hi
    · exact h.rate_nonneg
    · simpa using h.gap i hi

end Norm

/-! ### Statements for the unnormalized operator -/

section Scaled
variable {b : HilbertBasis ι ℂ E} {T : E →L[ℂ] E} {lam : ι → ℝ} {i₀ : ι} {Λ ρ : ℝ}

/-- Relative weight of the excited states in the trace: `Tr Tⁿ / Λⁿ - 1`. -/
def thermal (lam : ι → ℝ) (Λ : ℝ) (n : ℕ) : ℝ := ∑' i, (lam i / Λ) ^ n - 1

theorem Gapped.normalize (h : Gapped b T lam i₀ Λ ρ) :
    Gapped b (((Λ⁻¹ : ℝ) : ℂ) • T) (fun i => lam i / Λ) i₀ 1 ρ where
  eigen i := by
    rw [smul_apply, h.eigen, smul_smul, ← Complex.ofReal_mul, div_eq_inv_mul]
  nonneg i := div_nonneg (h.nonneg i) h.top_pos.le
  top := by rw [h.top, div_self h.top_pos.ne']
  top_pos := one_pos
  gap i hi := by rw [mul_one, div_le_iff₀ h.top_pos]; exact h.gap i hi
  rate_nonneg := h.rate_nonneg
  rate_le_one := h.rate_le_one

theorem dtr_smul (c : ℂ) (X : E →L[ℂ] E) : dtr b (c • X) = c * dtr b X := by
  simp only [dtr, smul_apply, inner_smul_right, tsum_mul_left]

theorem conn_smul {c : ℂ} (hc : c ≠ 0) {n t : ℕ} (ht : t ≤ n) (A B : E →L[ℂ] E) :
    conn b (c • T) n t A B = conn b T n t A B := by
  have e1 : (c • T) ^ (n - t) * A * (c • T) ^ t * B = c ^ n • (T ^ (n - t) * A * T ^ t * B) := by
    simp only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [← pow_add, add_comm t, Nat.sub_add_cancel ht]
  have hcn := pow_ne_zero n hc
  rw [conn, conn, e1, smul_pow, smul_mul_assoc, smul_mul_assoc]
  simp only [dtr_smul]
  rw [mul_div_mul_left _ _ hcn, mul_div_mul_left _ _ hcn, mul_div_mul_left _ _ hcn]

theorem clustering_sup_norm (h : Gapped b T lam i₀ Λ ρ) {n t : ℕ} (ht : t ≤ n)
    (hs : Summable fun i => lam i ^ n) (A B : E →L[ℂ] E) :
    ‖conn b T n t A B‖ ≤ ‖A‖ * ‖B‖ * (ρ ^ t + ρ ^ (n - t) + 6 * thermal lam Λ n) := by
  have hc : ((Λ⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 h.top_pos).ne'
  have hs' : Summable fun i => (lam i / Λ) ^ n := by
    simpa only [div_pow] using hs.div_const (Λ ^ n)
  have hN := h.normalize
  have hA := corr_le_norm hN ht hs' A.adjoint
  have hB := corr_le_norm hN ht hs' B
  have hAB := (conn_facts ht hs' hN A.adjoint B).2.2
  have hB0 := (conn_facts ht hs' hN B B).1
  rw [ContinuousLinearMap.adjoint_adjoint, conn_smul hc ht] at hAB
  rw [LinearIsometryEquiv.norm_map] at hA
  have hX : 0 ≤ ρ ^ t + ρ ^ (n - t) + 6 * thermal lam Λ n := by
    have h1 := one_le_Z (b := b) ht hs' hN
    have h2 := pow_nonneg h.rate_nonneg t
    have h3 := pow_nonneg h.rate_nonneg (n - t)
    unfold thermal; linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  refine hAB.trans ((mul_le_mul hA hB hB0 (by unfold thermal at hX; positivity)).trans
    (le_of_eq ?_))
  unfold thermal; ring

theorem reflected_cauchy_schwarz (h : Gapped b T lam i₀ Λ ρ) {n t : ℕ} (ht : t ≤ n)
    (hs : Summable fun i => lam i ^ n) (A B : E →L[ℂ] E) :
    0 ≤ corr b T n t A ∧ conn b T n t A.adjoint A = corr b T n t A ∧
      ‖conn b T n t A.adjoint B‖ ^ 2 ≤ corr b T n t A * corr b T n t B := by
  have hc : ((Λ⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 h.top_pos).ne'
  have hs' : Summable fun i => (lam i / Λ) ^ n := by
    simpa only [div_pow] using hs.div_const (Λ ^ n)
  simpa only [corr, conn_smul hc ht] using conn_facts ht hs' h.normalize A B

theorem clustering_by_correlations (h : Gapped b T lam i₀ Λ ρ) {n t t₀ s : ℕ} (h0 : t₀ ≤ t)
    (h1 : t + t₀ ≤ n) (h2 : s ≤ t) (h3 : t + s ≤ n)
    (hs : Summable fun i => lam i ^ (n - 2 * s)) (A : E →L[ℂ] E) :
    corr b T n t A ≤ ρ ^ (t - t₀) * corr b T n t₀ A + ρ ^ (n - t - t₀) * corr b T n (n - t₀) A +
      (√(thermal lam Λ n) + ρ ^ s) ^ 2 *
        ((dtr b (T ^ (n - t - s) * A.adjoint * T ^ (t - s) * A)).re / Λ ^ (n - 2 * s)) := by
  have hc : ((Λ⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 h.top_pos).ne'
  have hs' : Summable fun i => (lam i / Λ) ^ (n - 2 * s) := by
    simpa only [div_pow] using hs.div_const (Λ ^ (n - 2 * s))
  have key := corr_le_corr h.normalize h0 h1 h2 h3 hs' A
  have e : (((Λ⁻¹ : ℝ) : ℂ) • T) ^ (n - t - s) * A.adjoint * (((Λ⁻¹ : ℝ) : ℂ) • T) ^ (t - s) * A =
      (((Λ ^ (n - 2 * s))⁻¹ : ℝ) : ℂ) • (T ^ (n - t - s) * A.adjoint * T ^ (t - s) * A) := by
    simp only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [← pow_add, show t - s + (n - t - s) = n - 2 * s by omega]
    push_cast; rw [inv_pow]
  rw [e, dtr_smul, Complex.re_ofReal_mul, ← div_eq_inv_mul] at key
  unfold thermal
  simpa only [corr, conn_smul hc (show t ≤ n by omega), conn_smul hc (show t₀ ≤ n by omega),
    conn_smul hc (Nat.sub_le n t₀)] using key

end Scaled

end Trace

/-- A compact positive operator whose eigenvalue `Λ` is simple, all others being at most
`ρ Λ`, has an orthonormal eigenbasis of the kind used above. -/
theorem exists_eigenbasis.{u} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {T : E →L[ℂ] E} (hc : IsCompactOperator T) (hp : T.IsPositive)
    {Λ ρ : ℝ} (hΛ : 0 < Λ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hsimple : Module.finrank ℂ (Module.End.eigenspace (T : E →ₗ[ℂ] E) (Λ : ℂ)) = 1)
    (hgap : ∀ μ : ℝ, Module.End.HasEigenvalue (T : E →ₗ[ℂ] E) (μ : ℂ) → μ ≠ Λ → μ ≤ ρ * Λ) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) (i₀ : ι),
      Gapped b T lam i₀ Λ ρ := by
  classical
  have hsym : (T : E →ₗ[ℂ] E).IsSymmetric := hp.isSymmetric
  let V : ℂ → Submodule ℂ E := fun μ => Module.End.eigenspace (T : E →ₗ[ℂ] E) μ
  have hcl : ∀ μ, IsClosed (V μ : Set E) := fun μ => by
    have : (V μ : Set E) = {x | T x = μ • x} := by
      ext x; exact Module.End.mem_eigenspace_iff
    rw [this]
    exact isClosed_eq T.continuous (continuous_const_smul μ)
  haveI : ∀ μ, CompleteSpace (V μ) := fun μ => (hcl μ).completeSpace_coe
  choose s v hv using fun μ => exists_hilbertBasis ℂ (V μ)
  have hon : Orthonormal ℂ fun a : Σ μ, s μ => ((v a.1 a.2 : V a.1) : E) :=
    hsym.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal fun μ => (v μ).orthonormal
  have hbot : (Submodule.span ℂ (Set.range fun a : Σ μ, s μ => ((v a.1 a.2 : V a.1) : E)))ᗮ = ⊥ := by
    rw [eq_bot_iff, ← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hsym]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    rw [Submodule.mem_orthogonal]
    have key : ∀ μ, V μ ≤ (ℂ ∙ x)ᗮ := fun μ y hy => by
      have hz : (Submodule.orthogonalProjectionOnto (V μ)) x = 0 := by
        refine (v μ).repr.injective ?_
        ext i
        rw [(v μ).repr_apply_apply, map_zero]
        have := hx (v μ i : E) (Submodule.subset_span ⟨⟨μ, i⟩, rfl⟩)
        simpa using this
      have h2 := Submodule.orthogonalProjectionOnto_eq_zero_iff.1 hz
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← inner_conj_symm,
        (Submodule.mem_orthogonal _ _).1 h2 y hy, map_zero]
    intro u hu
    have := (iSup_le key : (⨆ μ, V μ) ≤ _) hu
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at this
    exact this
  let b := HilbertBasis.mkOfOrthogonalEqBot hon hbot
  have hb : ∀ a, b a = ((v a.1 a.2 : V a.1) : E) := fun a =>
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hon hbot) a
  have he : ∀ a, T (b a) = a.1 • b a := fun a => by
    rw [hb]; exact Module.End.mem_eigenspace_iff.1 (v a.1 a.2).2
  have hre : ∀ a : Σ μ, s μ, ((a.1.re : ℝ) : ℂ) = a.1 ∧ 0 ≤ a.1.re := fun a => by
    have h1 := hp.inner_nonneg_right (b a)
    rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 a] at h1
    simp only [RCLike.ofReal_one, one_pow, mul_one] at h1
    exact ⟨(Complex.eq_re_of_ofReal_le (r := 0) (by simpa using h1)).symm,
      (Complex.le_def.1 h1).1⟩
  have hcard : ∃ i : s (Λ : ℂ), ∀ j, j = i := by
    haveI : FiniteDimensional ℂ (V Λ) := Module.finite_of_finrank_eq_succ hsimple
    haveI : Fintype (s (Λ : ℂ)) := @Fintype.ofFinite _
      (v (Λ : ℂ)).orthonormal.linearIndependent.finite
    have h1 := Module.finrank_eq_card_basis (v (Λ : ℂ)).toOrthonormalBasis.toBasis
    rw [hsimple] at h1
    exact Fintype.card_eq_one_iff.1 h1.symm
  obtain ⟨i, hi⟩ := hcard
  refine ⟨Σ μ, s μ, b, fun a => a.1.re, (⟨(Λ : ℂ), i⟩ : Σ μ, s μ),
    fun a => by rw [(hre a).1, he], fun a => (hre a).2,
    Complex.ofReal_re Λ, hΛ, fun a ha => ?_, hρ, hρ1⟩
  refine hgap _ ?_ fun h => ha ?_
  · refine Module.End.hasEigenvalue_of_hasEigenvector (x := b a) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, (hre a).1]; exact he a
    · exact b.orthonormal.ne_zero a
  · obtain ⟨μ, j⟩ := a
    have h' : μ = (Λ : ℂ) := (hre ⟨μ, j⟩).1.symm.trans (congrArg _ h)
    subst h'
    rw [hi j]

/-! ## 5. `WilsonRegularity` says nothing about reflection, translation or size -/

/-- Multiply every insertion by a scalar depending on mesh, volume, token and site. -/
def twist {g : GaugeGroup} (C : WilsonFamily g)
    (c : ∀ N p : ℕ, C.Token → Site (C.period p * C.denominator N) → ℂ) : WilsonFamily g :=
  { C with insertion := fun N p v x U => c N p v x * C.insertion N p v x U }

theorem wilsonRegularity_twist {g : GaugeGroup} {C : WilsonFamily g} (h : WilsonRegularity C)
    (c : ∀ N p : ℕ, C.Token → Site (C.period p * C.denominator N) → ℂ) :
    WilsonRegularity (twist C c) where
  running := h.running
  continuous N p v x := continuous_const.mul (h.continuous N p v x)
  invariant N p v x t U := congrArg (c N p v x * ·) (h.invariant N p v x t U)
  localSupport v := by
    obtain ⟨st, hst⟩ := h.localSupport v
    exact ⟨st, fun N p x U V hUV => congrArg (c N p v x * ·) (hst N p x U V hUV)⟩

theorem finiteMoment_twist {g : GaugeGroup} (C : WilsonFamily g)
    (c : ∀ N p : ℕ, C.Token → Site (C.period p * C.denominator N) → ℂ) (N p : ℕ) {n : ℕ}
    (v : Fin n → C.Token) (x : Fin n → Site (C.period p * C.denominator N)) :
    (twist C c).finiteMoment N p v x =
      (∏ i, c N p (v i) (x i)) * C.finiteMoment N p v x := by
  unfold WilsonFamily.finiteMoment
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  exact Finset.prod_mul_distrib

theorem regularity_allows_any_two_point {g : GaugeGroup} {C : WilsonFamily g}
    (h : WilsonRegularity C) (N p : ℕ) (v : Fin 2 → C.Token)
    (x : Fin 2 → Site (C.period p * C.denominator N)) (hx : x 0 ≠ x 1)
    (hm : C.finiteMoment N p v x ≠ 0) (z : ℂ) :
    ∃ c : ∀ N p : ℕ, C.Token → Site (C.period p * C.denominator N) → ℂ,
      WilsonRegularity (twist C c) ∧ (twist C c).finiteMoment N p v x = z := by
  classical
  refine ⟨fun N' p' _ y => if (∀ i, ((y i).val : ℕ) = (x 0 i).val) then
    z / C.finiteMoment N p v x else 1, wilsonRegularity_twist h _, ?_⟩
  have h1 : ¬ ∀ i, ((x 1 i).val : ℕ) = (x 0 i).val := fun h' =>
    hx (funext fun i => (ZMod.val_injective _ (h' i)).symm)
  rw [finiteMoment_twist, Fin.prod_univ_two, if_pos (fun _ => rfl), if_neg h1, mul_one,
    div_mul_cancel₀ _ hm]

/-! ## 6. After the limit: positivity from the Wightman theory -/

section Continuum
variable {H : HilbertSpace} {L : FieldLabels} {T : WightmanTheory H L}

/-- `⟨ψ, e^{-sH} ψ⟩`, written with the energy-momentum measure. -/
def heat (T : WightmanTheory H L) (ψ : H.carrier) (s : ℝ) : ℝ :=
  ∫ p, Real.exp (-(s * time p)) ∂(T.energyMomentum.diagonal ψ)

theorem ae_time_nonneg (h : T.W0) (ψ : H.carrier) :
    ∀ᵐ p ∂(T.energyMomentum.diagonal ψ), 0 ≤ time p := by
  refine measure_mono_null (t := forwardConeᶜ) (fun p hp hc => hp ?_)
    (T.energyMomentum.diagonal_eq_zero measurableSet_forwardCone.compl h.positiveEnergy ψ)
  exact (norm_nonneg _).trans (show ‖spatial p‖ ≤ time p from hc)

theorem integrable_heat (h : T.W0) (ψ : H.carrier) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun p => Real.exp (-(s * time p))) (T.energyMomentum.diagonal ψ) := by
  refine Integrable.of_bound (C := 1)
    (Real.continuous_exp.comp (continuous_const.mul continuous_time).neg).aestronglyMeasurable ?_
  filter_upwards [ae_time_nonneg h ψ] with p hp
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  linarith [mul_nonneg hs hp]

/-- After the limit positivity is automatic, so the prefactor is the correlation itself. -/
theorem heat_refinement (h : T.W0) {ψ : H.carrier} {Δ : ℝ}
    (hψ : ∀ᵐ p ∂(T.energyMomentum.diagonal ψ), Δ ≤ time p) {s₀ s : ℝ} (h0 : 0 ≤ s₀)
    (hs : 0 ≤ s) : heat T ψ (s₀ + s) ≤ Real.exp (-(Δ * s)) * heat T ψ s₀ := by
  unfold heat
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_heat h ψ (by positivity))
    ((integrable_heat h ψ h0).const_mul _) ?_
  filter_upwards [hψ] with p hp
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith

/-- Decay with any constant, along any sequence of times, excludes energies below `Δ`. -/
theorem ae_le_time_of_decay (h : T.W0) {ψ : H.carrier} {Δ C : ℝ}
    (hdec : ∃ᶠ s in atTop, heat T ψ s ≤ C * Real.exp (-(Δ * s))) :
    ∀ᵐ p ∂(T.energyMomentum.diagonal ψ), Δ ≤ time p := by
  set μ := T.energyMomentum.diagonal ψ
  have low : ∀ Δ' < Δ, μ {p | time p ≤ Δ'} = 0 := fun Δ' hΔ => by
    have hm : MeasurableSet {p : Spacetime | time p ≤ Δ'} :=
      (isClosed_le continuous_time continuous_const).measurableSet
    rw [← measureReal_eq_zero_iff]
    by_contra hne
    have hpos : 0 < μ.real {p | time p ≤ Δ'} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    have h1 : Tendsto (fun s : ℝ => C * Real.exp (-((Δ - Δ') * s))) atTop (𝓝 (C * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (sub_pos.2 hΔ))).const_mul C
    rw [mul_zero] at h1
    obtain ⟨s, hs, hs1, hs0⟩ :=
      (hdec.and_eventually ((h1.eventually_lt_const hpos).and (eventually_ge_atTop 0))).exists
    have h2 : Real.exp (-(s * Δ')) * μ.real {p | time p ≤ Δ'} ≤ heat T ψ s := by
      have a := setIntegral_ge_of_const_le (μ := μ) (s := {p | time p ≤ Δ'})
        (f := fun p => Real.exp (-(s * time p))) (c := Real.exp (-(s * Δ'))) hm
        (measure_ne_top _ _)
        (fun p hp => Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hp hs0)))
        (integrable_heat h ψ hs0).integrableOn
      have b' := setIntegral_le_integral (s := {p | time p ≤ Δ'}) (integrable_heat h ψ hs0)
        (Eventually.of_forall fun p => (Real.exp_pos _).le)
      refine le_trans ?_ b'
      simpa [mul_comm, measureReal_def, smul_eq_mul] using a
    have h3 : C * Real.exp (-(Δ * s)) =
        Real.exp (-(s * Δ')) * (C * Real.exp (-((Δ - Δ') * s))) := by
      rw [mul_left_comm, ← Real.exp_add]; ring_nf
    rw [h3] at hs
    exact absurd (lt_of_mul_lt_mul_left ((h2.trans hs).trans_lt
      (mul_lt_mul_of_pos_left hs1 (Real.exp_pos _))) (Real.exp_pos _).le) (lt_irrefl _)
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto Δ
  refine measure_mono_null (fun p hp => ?_) (measure_iUnion_null fun n => low (u n) (hu n))
  have hp' : time p < Δ := not_le.1 hp
  obtain ⟨n, hn⟩ := (hlim.eventually_const_lt hp').exists
  exact Set.mem_iUnion.2 ⟨n, hn.le⟩

theorem projection_apply_eq_zero {ψ : H.carrier} {A : Set Spacetime} (hA : MeasurableSet A)
    (h : T.energyMomentum.diagonal ψ A = 0) : T.energyMomentum.projection A ψ = 0 := by
  have h1 := T.energyMomentum.diagonalIdentity hA ψ
  rw [measureReal_def, h] at h1
  have h2 : ⟪T.energyMomentum.projection A ψ, T.energyMomentum.projection A ψ⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, T.energyMomentum.selfAdjoint hA]
    have h3 := congrArg (fun P => P ψ) (T.energyMomentum.intersection hA hA)
    simp only [ContinuousLinearMap.comp_apply, Set.inter_self] at h3
    rw [h3, ← h1]
    simp
  exact inner_self_eq_zero.1 h2

/-- The vacuum has no energy. -/
theorem diagonal_vacuum_window (h : T.Axioms) (Δ : ℝ) :
    T.energyMomentum.diagonal T.fields.vacuum.1 (energyWindow Δ) = 0 := by
  set Ω := T.fields.vacuum.1
  have hinv : ∀ x, T.translations.operator x Ω = Ω := fun x => by
    rw [← T.translationCompatibility]; exact h.w2.vacuumInvariant _
  have he : T.energyMomentum.diagonal Ω = Measure.dirac 0 := by
    refine Measure.ext_of_charFun ?_
    ext x
    rw [h.w0.spectralRepresentation, hinv, inner_self_eq_norm_sq_to_K,
      h.w1.domain.normalizedVacuum, charFun_dirac]
    simp
  rw [he, Measure.dirac_apply' _ (measurableSet_energyWindow Δ), Set.indicator_of_notMem]
  rintro ⟨h0, -⟩
  exact lt_irrefl (0 : ℝ) (by simp [time] at h0)

theorem energyGap_of_decay (h : T.Axioms) {Δ : ℝ} (D : Set H.carrier)
    (hD : Dense (Submodule.span ℂ (insert T.fields.vacuum.1 D) : Set H.carrier))
    (hdec : ∀ ψ ∈ D, ∃ C : ℝ, ∃ᶠ s in atTop, heat T ψ s ≤ C * Real.exp (-(Δ * s))) :
    T.EnergyGap Δ := by
  have hm := measurableSet_energyWindow Δ
  refine ContinuousLinearMap.ext_on hD ?_
  rintro ψ (rfl | hψ)
  · exact projection_apply_eq_zero hm (diagonal_vacuum_window h Δ)
  · obtain ⟨C, hC⟩ := hdec ψ hψ
    refine projection_apply_eq_zero hm (measure_mono_null (fun p hp => ?_)
      (ae_le_time_of_decay h.w0 hC))
    exact not_le.2 hp.2

end Continuum

end YangMills.Clustering

section Audit
open YangMills.Clustering
#print axioms spectral_refinement
#print axioms periodic_refinement
#print axioms periodic_refinement_simple
#print axioms ReflectionConvex.prefactor
#print axioms phase_refinement
#print axioms exists_eigenbasis
#print axioms vacuum_refinement
#print axioms clustering_sup_norm
#print axioms reflected_cauchy_schwarz
#print axioms clustering_by_correlations
#print axioms wilsonRegularity_twist
#print axioms regularity_allows_any_two_point
#print axioms heat_refinement
#print axioms energyGap_of_decay
end Audit
