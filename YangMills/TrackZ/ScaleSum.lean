import YangMills.TrackB.Equicontinuity

/-!
# Track Z: what must hold at a critical coupling, and one differential inequality that excludes it

`IsCritical G βc` is Track B's first failing coupling. The dyadic sum
`dyadicSum G β M N = Σ_{k<N} defect G β (2^(k+1) M)` plays the part of a susceptibility.

Proved outright, for every gauge group:

* `dyadicSum_le_two`: below `βc` (at any seeded coupling) the sum is at most `2`, for every `N`;
* `IsCritical.le_dyadicSum`: at `βc` it is at least `0.058 N`, so it diverges;
* `IsCritical.scale_derivative`: for every `β₀ < βc`, every constant `C` and every `L₁` there are
  `β ∈ [β₀, βc]` and `L ≥ L₁` with `∂_β defect(β, 2L) > C (defect(β, L) + defect(β, 2L))`.

Conditional: `allCouplings_of_scaleBound`, with the hypothesis `ScaleBound G` (the negation of the
last item, uniformly on `[0, B]`). It is an assumption, not a theorem, for SU(2).
-/

set_option autoImplicit false

noncomputable section

open YangMillsMassGap Set Filter Topology
open YangMills.TrackB

namespace YangMills.TrackZ

variable {d : ℕ} (G : G5A.UGroup d)

/-- The defect at the dyadic scale `2^k M`. -/
def dy (M k : ℕ) (b : ℝ) : ℝ := defect G b (2 ^ k * M)

/-- The sum of the defect over the dyadic scales `2M, 4M, …, 2^N M`. -/
def dyadicSum (β : ℝ) (M N : ℕ) : ℝ := ∑ k ∈ Finset.range N, dy G M (k + 1) β

/-- **The hypothesis.** On each `[0, B]`, at all large scales, the `β`-derivative of the defect at
scale `2L` is at most a constant times the defects at scales `L` and `2L`. -/
def ScaleBound : Prop :=
  ∀ B : ℝ, ∃ (C : ℝ) (L₁ : ℕ), ∀ β, 0 ≤ β → β ≤ B → ∀ L, L₁ ≤ L →
    deriv (fun b => defect G b (2 * L)) β ≤ C * (defect G β L + defect G β (2 * L))

theorem le_scale (M k : ℕ) : M ≤ 2 ^ k * M := Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) k)

theorem dy_nonneg {M : ℕ} (hM : 1 < M) (k : ℕ) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ dy G M k b :=
  defect_nonneg G hb (by have := le_scale M k; omega)

theorem dy_succ (M k : ℕ) : dy G M (k + 1) = fun b => defect G b (2 * (2 ^ k * M)) := by
  funext b
  have e : 2 ^ (k + 1) * M = 2 * (2 ^ k * M) := by ring
  simp only [dy, e]

theorem dy_zero (M : ℕ) (b : ℝ) : dy G M 0 b = defect G b M := by simp [dy]

/-- At a seeded coupling the defect is eventually below any `ε > 0`. -/
theorem exists_scale_small {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (h : SeedAt G β L₀) {ε : ℝ}
    (hε : 0 < ε) : ∃ M₀ : ℕ, L₀ ≤ M₀ ∧ ∀ S, M₀ ≤ S → defect G β S ≤ ε := by
  have hL0 : (0 : ℝ) < L₀ := by exact_mod_cast (by have := h.1; omega : 0 < L₀)
  have hlim : Tendsto (fun S : ℕ => 2 * Real.exp (-((S : ℝ) / (100 * L₀)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun S : ℕ => (S : ℝ) / (100 * L₀)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 2
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  exact ⟨max S₀ L₀, le_max_right _ _, fun S hS =>
    (defect_decay G hβ h ((le_max_right _ _).trans hS)).trans
      (hS₀ S ((le_max_left _ _).trans hS)).le⟩

theorem exp_neg_pow_le (k : ℕ) : Real.exp (-((2 : ℝ) ^ (k + 1))) ≤ (1 / 2) ^ (k + 1) := by
  have h1 : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ (k + 1) := by
    have : k + 1 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le
    exact_mod_cast this
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h3
  calc Real.exp (-((2 : ℝ) ^ (k + 1))) ≤ Real.exp (-((k : ℝ) + 1)) :=
        Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (-1) ^ (k + 1) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    _ ≤ (1 / 2) ^ (k + 1) := pow_le_pow_left₀ (Real.exp_pos _).le h2 _

theorem geom_half (N : ℕ) : ∑ k ∈ Finset.range N, (2 : ℝ) * (1 / 2) ^ (k + 1) = 2 - 2 * (1 / 2) ^ N := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- **Below `βc` the dyadic sum is bounded**: at a seeded coupling, with base scale `100 L₀`,
it is at most `2`, whatever the number of terms. -/
theorem dyadicSum_le_two {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (h : SeedAt G β L₀) (N : ℕ) :
    dyadicSum G β (100 * L₀) N ≤ 2 := by
  have hL0 : (0 : ℝ) < L₀ := by exact_mod_cast (by have := h.1; omega : 0 < L₀)
  have hterm : ∀ k ∈ Finset.range N, dy G (100 * L₀) (k + 1) β ≤ 2 * (1 / 2) ^ (k + 1) := by
    intro k _
    have h1 := defect_decay G hβ h (S := 2 ^ (k + 1) * (100 * L₀))
      (by have := le_scale (100 * L₀) (k + 1); omega)
    have e : -(((2 ^ (k + 1) * (100 * L₀) : ℕ) : ℝ) / (100 * L₀)) = -((2 : ℝ) ^ (k + 1)) := by
      push_cast; field_simp
    rw [e] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (exp_neg_pow_le k) (by norm_num))
  calc dyadicSum G β (100 * L₀) N ≤ ∑ k ∈ Finset.range N, (2 : ℝ) * (1 / 2) ^ (k + 1) :=
        Finset.sum_le_sum hterm
    _ = 2 - 2 * (1 / 2) ^ N := geom_half N
    _ ≤ 2 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]

variable {G}

/-- **At `βc` the dyadic sum diverges**: it is at least `0.058 N`. -/
theorem IsCritical.le_dyadicSum {βc : ℝ} (h : IsCritical G βc) {M : ℕ} (hM : 256 ≤ M) (N : ℕ) :
    0.058 * (N : ℝ) ≤ dyadicSum G βc M N := by
  have h1 : ∑ _k ∈ Finset.range N, (0.058 : ℝ) ≤ dyadicSum G βc M N :=
    Finset.sum_le_sum fun k _ => (h.2.2 _ (hM.trans (le_scale M (k + 1)))).le
  simpa [mul_comm] using h1

/-- **The differential inequality fails at `βc`, for every constant.** For each `β₀ < βc`, `C` and
`L₁` there are a coupling in `[β₀, βc]` and a scale `L ≥ L₁` at which the `β`-derivative of the
defect at scale `2L` exceeds `C` times the defects at scales `L` and `2L`. -/
theorem IsCritical.scale_derivative {βc : ℝ} (h : IsCritical G βc) {β₀ : ℝ} (h0 : 0 ≤ β₀)
    (hlt : β₀ < βc) (C : ℝ) (L₁ : ℕ) :
    ∃ β ∈ Icc β₀ βc, ∃ L, L₁ ≤ L ∧
      C * (defect G β L + defect G β (2 * L)) < deriv (fun b => defect G b (2 * L)) β := by
  by_contra hcon
  push Not at hcon
  set K : ℝ := 2 * max C 0 with hK
  have hK0 : 0 ≤ K := by positivity
  have hCK : C ≤ K / 2 := by rw [hK]; linarith [le_max_left C 0]
  set E : ℝ := Real.exp (K * (βc - β₀)) with hE
  have hEpos : 0 < E := Real.exp_pos _
  obtain ⟨L₀, hL₀⟩ := h.2.1 β₀ h0 hlt
  obtain ⟨M₀, hM₀L, hM₀⟩ := exists_scale_small G h0 hL₀ (ε := 0.029 / E) (by positivity)
  set M : ℕ := M₀ + L₁ with hM
  have hM256 : 256 ≤ M := by have := hL₀.1; omega
  have hM1 : 1 < M := by omega
  -- a bound for the base scale on the compact interval
  obtain ⟨U, hU⟩ := (isCompact_Icc (a := β₀) (b := βc)).bddAbove_image
    (continuous_defect G M).continuousOn
  have hU' : ∀ b ∈ Icc β₀ βc, dy G M 0 b ≤ U := fun b hb => by
    rw [dy_zero]; exact hU (mem_image_of_mem _ hb)
  have hU0 : 0 ≤ U := (dy_nonneg G hM1 0 h0).trans (hU' β₀ ⟨le_rfl, hlt.le⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt (E * U / 0.029)
  -- derivative of each term
  have hud : ∀ k b, HasDerivAt (dy G M k) (deriv (dy G M k) b) b := fun k b =>
    (analyticAt_defect G _ b).differentiableAt.hasDerivAt
  have hder : ∀ k, ∀ b ∈ Icc β₀ βc,
      deriv (dy G M (k + 1)) b ≤ K / 2 * (dy G M k b + dy G M (k + 1) b) := by
    intro k b hb
    have hb0 : 0 ≤ b := h0.trans hb.1
    have h1 := hcon b hb (2 ^ k * M) (by have := le_scale M k; omega)
    have hnn : 0 ≤ dy G M k b + dy G M (k + 1) b :=
      add_nonneg (dy_nonneg G hM1 k hb0) (dy_nonneg G hM1 (k + 1) hb0)
    have e : dy G M (k + 1) b = defect G b (2 * (2 ^ k * M)) := by rw [dy_succ]
    rw [e] at hnn
    rw [dy_succ]
    exact h1.trans (mul_le_mul_of_nonneg_right hCK hnn)
  set Φ : ℝ → ℝ := fun b => ∑ k ∈ Finset.range N, dy G M (k + 1) b with hΦ
  set Φ' : ℝ → ℝ := fun b => ∑ k ∈ Finset.range N, deriv (dy G M (k + 1)) b with hΦ'
  have hΦd : ∀ b, HasDerivAt Φ (Φ' b) b := fun b =>
    HasDerivAt.fun_sum fun k _ => hud (k + 1) b
  have hΦnn : ∀ b, 0 ≤ b → 0 ≤ Φ b := fun b hb =>
    Finset.sum_nonneg fun k _ => dy_nonneg G hM1 (k + 1) hb
  have hΦ'le : ∀ b ∈ Icc β₀ βc, Φ' b ≤ K * (Φ b + U) := by
    intro b hb
    have hb0 : 0 ≤ b := h0.trans hb.1
    have h1 : Φ' b ≤ ∑ k ∈ Finset.range N, K / 2 * (dy G M k b + dy G M (k + 1) b) :=
      Finset.sum_le_sum fun k _ => hder k b hb
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h1
    have h2 := Finset.sum_range_succ' (fun k => dy G M k b) N
    have h3 := Finset.sum_range_succ (fun k => dy G M k b) N
    have h4 := dy_nonneg G hM1 N hb0
    have h5 := hU' b hb
    have h6 : ∑ k ∈ Finset.range N, dy G M k b ≤ Φ b + U := by
      simp only [hΦ]; linarith
    have h7 := hΦnn b hb0
    have h8 : K / 2 * (∑ k ∈ Finset.range N, dy G M k b + Φ b) ≤ K / 2 * (Φ b + U + Φ b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h9 : K / 2 * (Φ b + U + Φ b) ≤ K * (Φ b + U) := by nlinarith
    exact h1.trans (h8.trans h9)
  -- the Gronwall function
  set g : ℝ → ℝ := fun b => Real.exp (-(K * b)) * (Φ b + U) with hg
  have hgd : ∀ b, HasDerivAt g
      (Real.exp (-(K * b)) * (-K) * (Φ b + U) + Real.exp (-(K * b)) * Φ' b) b := by
    intro b
    have h1 : HasDerivAt (fun b => Real.exp (-(K * b))) (Real.exp (-(K * b)) * (-K)) b := by
      have := ((hasDerivAt_id b).const_mul K).neg.exp
      simpa using this
    exact h1.mul ((hΦd b).add_const U)
  have hanti : AntitoneOn g (Icc β₀ βc) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun b _ => (hgd b).continuousAt.continuousWithinAt)
      (fun b _ => (hgd b).differentiableAt.differentiableWithinAt) fun b hb => ?_
    rw [(hgd b).deriv]
    have hb' := interior_subset hb
    have h1 := hΦ'le b hb'
    have h2 := Real.exp_pos (-(K * b))
    nlinarith
  have hend : g βc ≤ g β₀ := hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
  have hsplit : Real.exp (-(K * β₀)) = Real.exp (-(K * βc)) * E := by
    rw [hE, ← Real.exp_add]; congr 1; ring
  have hend2 : Real.exp (-(K * βc)) * (Φ βc + U)
      ≤ Real.exp (-(K * βc)) * (E * (Φ β₀ + U)) := by
    have e : Real.exp (-(K * β₀)) * (Φ β₀ + U) = Real.exp (-(K * βc)) * (E * (Φ β₀ + U)) := by
      rw [hsplit]; ring
    rw [← e]; exact hend
  have hend' : Φ βc + U ≤ E * (Φ β₀ + U) := le_of_mul_le_mul_left hend2 (Real.exp_pos _)
  have hlow : 0.058 * (N : ℝ) ≤ Φ βc := IsCritical.le_dyadicSum h hM256 N
  have hup : Φ β₀ ≤ ∑ _k ∈ Finset.range N, 0.029 / E :=
    Finset.sum_le_sum fun k _ => hM₀ _ (by have := le_scale M (k + 1); omega)
  have hup' : E * Φ β₀ ≤ 0.029 * (N : ℝ) := by
    have := mul_le_mul_of_nonneg_left hup hEpos.le
    refine this.trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hN' : E * U < 0.029 * (N : ℝ) := by
    rw [div_lt_iff₀ (by norm_num)] at hN
    linarith
  nlinarith

variable (G)

/-- **Conditional theorem.** The scale bound excludes a critical coupling, for any gauge group. -/
theorem allCouplings_of_scaleBound (hS : ScaleBound G) : AllCouplings G := by
  by_contra hn
  obtain ⟨βc, hc⟩ := (not_allCouplings_iff G).1 hn
  have hpos : 0 < βc := by linarith [hc.ge]
  obtain ⟨C, L₁, hCL⟩ := hS βc
  obtain ⟨β, hβ, L, hL, hlt⟩ := IsCritical.scale_derivative hc le_rfl hpos C L₁
  exact (hCL β hβ.1 hβ.2 L hL).not_gt hlt

/-- The converse direction as a statement about a failing group: where the seed fails at some
coupling, the scale bound is false. -/
theorem not_scaleBound_of_not_allCouplings (hn : ¬ AllCouplings G) : ¬ ScaleBound G :=
  fun hS => hn (allCouplings_of_scaleBound G hS)

end YangMills.TrackZ

#print axioms YangMills.TrackZ.dyadicSum_le_two
#print axioms YangMills.TrackZ.IsCritical.le_dyadicSum
#print axioms YangMills.TrackZ.IsCritical.scale_derivative
#print axioms YangMills.TrackZ.allCouplings_of_scaleBound
