import Mathlib

/-!
# Track FH: a path from the Higgs regime to the pure theory

Abstract facts about a path of theories, `s ∈ [0, 1]`, with defect `D s L` on the box `L`.
Nothing here is about a concrete gauge theory. The one-loop flow in the last section is an input from
perturbation theory, not something proved from the lattice.
-/

set_option autoImplicit false

open Filter Topology Set Real

namespace YangMills.TrackFH

/-! ## What would be enough -/

/-- Closedness: if theories near `s₀` pass on boxes of bounded size, so does `s₀`. -/
theorem pass_of_bounded {S : Type*} [TopologicalSpace S] {D : S → ℕ → ℝ} {θ : ℝ} {K : ℕ} {s₀ : S}
    {A : Set S} (hD : ∀ L, Continuous fun s => D s L) (hs : s₀ ∈ closure A)
    (h : ∀ s ∈ A, ∃ L ≤ K, D s L ≤ θ) : ∃ L ≤ K, D s₀ L ≤ θ := by
  have hc : IsClosed (⋃ L ∈ Finset.range (K + 1), {s | D s L ≤ θ}) :=
    isClosed_biUnion_finset fun L _ => isClosed_le (hD L) continuous_const
  have hA : A ⊆ ⋃ L ∈ Finset.range (K + 1), {s | D s L ≤ θ} := fun s hsA => by
    obtain ⟨L, hL, hd⟩ := h s hsA
    simp only [mem_iUnion]
    exact ⟨L, Finset.mem_range.2 (by omega), hd⟩
  have := closure_minimal hA hc hs
  simp only [mem_iUnion] at this
  obtain ⟨L, hL, hd⟩ := this
  exact ⟨L, by have := Finset.mem_range.1 hL; omega, hd⟩

/-- A linear growth law keeps the box bounded. -/
theorem box_le_exp {ℓ ℓ' : ℝ → ℝ} {C : ℝ} (h : ∀ s, HasDerivAt ℓ (ℓ' s) s)
    (hC : ∀ s, ℓ' s ≤ C * ℓ s) {s : ℝ} (hs : 0 ≤ s) : ℓ s ≤ ℓ 0 * exp (C * s) := by
  have hd : ∀ x, HasDerivAt (fun x => ℓ x * exp (-(C * x)))
      (ℓ' x * exp (-(C * x)) + ℓ x * (exp (-(C * x)) * -C)) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => -(C * x)) (-C) x := by
      exact (((hasDerivAt_id x).const_mul C).neg).congr_deriv (by simp)
    exact (h x).mul h1.exp
  have ha : Antitone fun x => ℓ x * exp (-(C * x)) := by
    refine antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt) fun x => ?_
    rw [(hd x).deriv]
    nlinarith [hC x, exp_pos (-(C * x))]
  have := ha hs
  simp only [mul_zero, neg_zero, exp_zero, mul_one] at this
  calc ℓ s = ℓ s * exp (-(C * s)) * exp (C * s) := by
        rw [mul_assoc, ← exp_add]; simp
    _ ≤ ℓ 0 * exp (C * s) := mul_le_mul_of_nonneg_right this (exp_pos _).le

/-- The growth law of a mass term, `ℓ' = ℓ³ / 2`, allows the box to reach infinity at `s = 1`:
here `ℓ = 1 / m` with `m² = 1 - s`. -/
theorem cubic_blows_up :
    (∀ s < 1, HasDerivAt (fun s : ℝ => (√(1 - s))⁻¹) (((√(1 - s))⁻¹) ^ 3 / 2) s) ∧
      Tendsto (fun s : ℝ => (√(1 - s))⁻¹) (𝓝[<] 1) atTop := by
  constructor
  · intro s hs
    have h0 : 0 < 1 - s := by linarith
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    have h2 := (h1.sqrt h0.ne').inv (sqrt_pos.2 h0).ne'
    refine h2.congr_deriv ?_
    have := (sqrt_pos.2 h0).ne'
    field_simp
  · refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Continuous fun s : ℝ => √(1 - s) := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sqrt_pos.2 (by simpa using hs)

/-! ## Two phases that exchange dominance -/

/-- `a, b` are the weights of two phases on the short torus, `A, B` on the torus of twice the length.
Each phase obeys the trace bound `Z(2T) ≤ Z(T)²`. If the first phase dominates at one end of the path
and the second at the other end, the defect is at least `log 2` somewhere on the path, on this box. -/
theorem coexistence {a b A B : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (ha0 : ∀ s, 0 < a s) (hA0 : ∀ s, 0 < A s) (hB0 : ∀ s, 0 < B s)
    (hA : ∀ s, A s ≤ a s ^ 2) (hB : ∀ s, B s ≤ b s ^ 2)
    (h0 : b 0 ≤ a 0) (h1 : a 1 ≤ b 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, log 2 ≤ 2 * log (a s + b s) - log (A s + B s) := by
  obtain ⟨s, hs, he⟩ : ∃ s ∈ Icc (0 : ℝ) 1, b s - a s = 0 := by
    have := intermediate_value_Icc (zero_le_one' ℝ) (hb.sub ha).continuousOn
    exact this ⟨by simpa using h0, by simpa using h1⟩
  have hab : b s = a s := by linarith
  refine ⟨s, hs, ?_⟩
  have h2 : A s + B s ≤ 2 * a s ^ 2 := by
    have := hA s; have := hB s; rw [hab] at this; linarith
  have h3 := log_le_log (add_pos (hA0 s) (hB0 s)) h2
  have hp := ha0 s
  rw [log_mul two_ne_zero (by positivity), log_pow] at h3
  rw [hab, ← two_mul, log_mul two_ne_zero hp.ne']
  push_cast at h3
  linarith

/-- So no box passes the test `0.05` on the whole path. -/
theorem coexistence_fails {a b A B : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (ha0 : ∀ s, 0 < a s) (hA0 : ∀ s, 0 < A s) (hB0 : ∀ s, 0 < B s)
    (hA : ∀ s, A s ≤ a s ^ 2) (hB : ∀ s, B s ≤ b s ^ 2)
    (h0 : b 0 ≤ a 0) (h1 : a 1 ≤ b 1) :
    ¬ ∀ s ∈ Icc (0 : ℝ) 1, 2 * log (a s + b s) - log (A s + B s) ≤ 0.05 := fun h => by
  obtain ⟨s, hs, hl⟩ := coexistence ha hb ha0 hA0 hB0 hA hB h0 h1
  have := h s hs
  have := log_two_gt_d9
  norm_num at *
  linarith

/-! ## The one-loop flow of `ρ = λ / g²` for SU(2) with one doublet -/

/-- With any matter that leaves the gauge coupling asymptotically free (`b ≥ 0`), and no Yukawa
couplings, the ratio has no fixed point: no asymptotically free quartic coupling. -/
theorem no_fixed_ratio {b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) :
    0 < 24 * x ^ 2 - (9 - 2 * b) * x + 9 / 8 := by
  nlinarith [sq_nonneg (x - 3 / 16), mul_nonneg hb hx]

/-- `c² = 9/8/24 - 1/81`. -/
noncomputable def c : ℝ := √(179 / 5184)

theorem c_pos : 0 < c := sqrt_pos.2 (by norm_num)

theorem c_sq : c ^ 2 = 179 / 5184 := sq_sqrt (by norm_num)

/-- The largest flow time towards the infrared with `ρ ≥ 0`, whatever the start. -/
noncomputable def T₀ : ℝ := (π / 2 - arctan (1 / 9 / c)) / (24 * c)

/-- `τ` runs towards the infrared. If the ratio starts anywhere and stays nonnegative up to `T`, then
`T ≤ T₀`, and the gauge coupling has grown at most by the factor `exp (43 / 3 * T₀)`. -/
theorem flow_bound {ρ g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hρ : ∀ τ, HasDerivAt ρ (-(24 * ρ τ ^ 2 + 16 / 3 * ρ τ + 9 / 8)) τ)
    (hg : ∀ τ, HasDerivAt g (43 / 3 * g τ) τ) (hg0 : 0 ≤ g 0) (h : 0 ≤ ρ T) :
    T ≤ T₀ ∧ g T ≤ g 0 * exp (43 / 3 * T₀) := by
  have hc := c_pos
  have hd : ∀ τ, HasDerivAt (fun τ => arctan ((ρ τ + 1 / 9) / c) + 24 * c * τ) 0 τ := fun τ => by
    have h1 := (((hρ τ).add_const (1 / 9)).div_const c).arctan
    have h2 := h1.add ((hasDerivAt_id τ).const_mul (24 * c))
    refine h2.congr_deriv ?_
    have h3 : 1 + ((ρ τ + 1 / 9) / c) ^ 2 ≠ 0 := by positivity
    have h4 : 24 * ρ τ ^ 2 + 16 / 3 * ρ τ + 9 / 8 = 24 * c ^ 2 * (1 + ((ρ τ + 1 / 9) / c) ^ 2) := by
      rw [div_pow, mul_add, mul_one, mul_assoc 24, mul_div_cancel₀ _ (by positivity), c_sq]; ring
    rw [h4]
    field_simp
    ring
  have hk := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) T 0
  simp only [mul_zero, add_zero] at hk
  have h5 : arctan (1 / 9 / c) ≤ arctan ((ρ T + 1 / 9) / c) :=
    arctan_strictMono.monotone (by gcongr; linarith)
  have h6 := arctan_lt_pi_div_two ((ρ 0 + 1 / 9) / c)
  have h7 : T ≤ T₀ := by
    rw [T₀, le_div_iff₀ (by positivity)]
    linarith
  refine ⟨h7, ?_⟩
  refine (box_le_exp hg (fun s => le_rfl) hT).trans ?_
  gcongr

end YangMills.TrackFH

#print axioms YangMills.TrackFH.pass_of_bounded
#print axioms YangMills.TrackFH.cubic_blows_up
#print axioms YangMills.TrackFH.coexistence_fails
#print axioms YangMills.TrackFH.no_fixed_ratio
#print axioms YangMills.TrackFH.flow_bound
