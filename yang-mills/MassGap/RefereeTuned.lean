import MassGap.TunedAlong

/-! # Referee: what `TunedStepAlong` asks, and where its slack comes from

Nothing here proves or refutes the inequality.

* `orbit_passes_of_tunedStepAlong`: it gives a passing box for EVERY tuned weight, not only for the
  Wilson weight. So it is at least as strong as the seed along the couplings, for a whole family of weights.
* `le_drop`: the published slope forces the drop per step to be at least `(1 - ε) log 2` at all fine
  spacings, for every `k₁`. With `drop_le` the drop tends to `log 2`.
* `margin_eq`, `margin_le_along`: so the margin of a step is `M` times the fall of `Slk`, up to an error that vanishes
  as the spacing does. The numbers `k₀` and `k₁` give no slack at any fixed width; only `M` does. -/

set_option autoImplicit false
noncomputable section
open YangMillsMassGap
namespace YangMills
open Filter Topology TrackF TrackME TrackTD
open Sanity (SU2)
open TunedAlong WilsonFamily

namespace RefereeTuned

variable {C : WilsonFamily SU2}

/-- **Every tuned weight passes at its own box**, at the spacings where the inequality holds. -/
theorem orbit_passes_of_tunedStepAlong (reg : WilsonRegularity C) {k₀ k₁ L₀ : ℕ} {M δ : ℝ} (hM : 0 < M)
    (hδ : δ ≤ 0.058) (h : C.TunedStepAlong k₀ k₁ M δ L₀) :
    ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∀ n m : ℕ, n + m = k₀ + C.scaleSteps k₁ N →
      defectW G5A.UGroup.su2 (C.tunedOrbit k₀ k₁ M L₀ N p n) (2 ^ m * L₀) ≤ 0.058 := by
  refine h.mono fun p hp => (hp.and_eventually ((reg.tendsto_beta 1).and
    (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 2))).mono ?_
  rintro N ⟨step, hβ, hD⟩
  have hm : 0 < C.scaleSteps k₁ N := Nat.add_pos_left (Nat.clog_pos (by norm_num) hD) _
  have hend := orbit_end (G := G5A.UGroup.su2) (T := torusSU2) (β := C.beta N p)
    (w := C.tunedWidth k₀ k₁ M L₀ N p) (N := k₀ + C.scaleSteps k₁ N) (L₀ := L₀) (by omega)
    (width_end hM (endWidth_pos L₀) ((endWidth_lt_one L₀).le.trans (hβ p)) hm)
  exact (passes_iff_diagonal (ε := 0.0385) (δ := 0.058) (by norm_num) hend).1
    fun n m hnm => (step n m hnm.le).trans (max_le_max_left _ hδ)

/-- **The drop per step is at least `(1 - ε) log 2`** at all fine spacings, for every number `k₁` of extra steps. -/
theorem le_drop (h : Upstream.Realizes C) {M s ε : ℝ} (hM : 0 < M) (hs : 0 < s) (hs1 : s ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (k₁ : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ p,
      (1 - ε) * Real.log 2 ≤ drop M (C.beta N p) s (C.scaleSteps k₁ N) := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc := c₀_pos
  set a := (1 - ε / 4) * c₀ with ha
  have ha0 : 0 < a := mul_pos (by linarith) hc
  set K := (k₁ + 1) * Real.log 2 + |Psi s + 4 * M| with hK
  have hlog := Real.tendsto_log_atTop.comp C.tendsto_den
  -- the logarithm in `Psi` is small against `β`
  have hsmall : ∀ᶠ x : ℝ in atTop, a * x ≤ Psi x := by
    have h1 := Real.isLittleO_log_id_atTop.bound (show 0 < ε / 4 * c₀ / 2 by positivity)
    have h2 := (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id).eventually h1
    filter_upwards [h2, eventually_ge_atTop 1] with x h3 hx
    simp only [id, Real.norm_eq_abs] at h3
    rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_pos (by linarith)] at h3
    have h4 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
    have h5 : 0 < ε / 4 * c₀ := by positivity
    unfold Psi
    nlinarith
  obtain ⟨b, hb⟩ := eventually_atTop.1 hsmall
  filter_upwards [le_exp_beta h ha0 (show (1 - ε / 2) * scaleRate < a by
      rw [scaleRate_eq, ha]; nlinarith), h.construction.1.tendsto_beta (max b 1),
    hlog.eventually_ge_atTop (2 * K / ε),
    C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 2] with N h1 h2 h3 hD p
  simp only [Function.comp] at h3
  have hβb : b ≤ C.beta N p := (le_max_left _ _).trans (h2 p)
  have hβ1 : 1 ≤ C.beta N p := (le_max_right _ _).trans (h2 p)
  have hm : (0 : ℝ) < C.scaleSteps k₁ N := by
    exact_mod_cast Nat.add_pos_left (Nat.clog_pos (by norm_num) hD) _
  have h5 := Real.log_le_log (Real.rpow_pos_of_pos (C.spacingInv_pos N) _) (h1 p)
  rw [Real.log_exp, Real.log_rpow (C.spacingInv_pos N)] at h5
  have h6 := (fall_bounds hM hs hβ1).2 (hs1.trans hβ1)
  have h7 := hb _ hβb
  have h8 := le_log_den (C := C) k₁ (N := N) (by omega)
  have h9 := le_abs_self (Psi s + 4 * M)
  rw [div_le_iff₀ hε] at h3
  rw [drop, le_div_iff₀ hm]
  have h10 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 1 - ε by linarith)
  have h11 : 0 ≤ (k₁ + 1 : ℝ) * Real.log 2 := by positivity
  have h12 : 0 ≤ ε * ((k₁ + 1 : ℝ) * Real.log 2) := by positivity
  nlinarith

/-- The margin of a step after the free ones, exactly. -/
theorem margin_eq {k₀ m : ℕ} {M β s : ℝ} (hM : 0 < M) (hs : 0 < s) (hsβ : s ≤ β) {n : ℕ} (hn : k₀ ≤ n) :
    margin (width k₀ m M β s n) (width k₀ m M β s (n + 1)) =
      M * (Slk β (width k₀ m M β s n) - Slk β (width k₀ m M β s (n + 1))) +
        (Real.log 2 - drop M β s m) := by
  have h := width_step (m := m) hM hs hsβ hn
  unfold Pot at h
  unfold margin
  linarith

/-- **Only `M` gives slack.** For every `ε > 0`, at all fine spacings and for every step after the free ones, the margin is at
most `M` times the fall of `Slk`, plus `ε`. -/
theorem margin_le_along (h : Upstream.Realizes C) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (k₀ k₁ L₀ : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ p n, k₀ ≤ n →
      margin (C.tunedWidth k₀ k₁ M L₀ N p n) (C.tunedWidth k₀ k₁ M L₀ N p (n + 1)) ≤
        M * (Slk (C.beta N p) (C.tunedWidth k₀ k₁ M L₀ N p n) -
          Slk (C.beta N p) (C.tunedWidth k₀ k₁ M L₀ N p (n + 1))) + ε := by
  have he := endWidth_pos L₀
  filter_upwards [le_drop h hM he (endWidth_lt_one L₀).le (lt_min hε one_pos) (min_le_right _ _) k₁,
    h.construction.1.tendsto_beta 1] with N hd hβ p n hn
  have h1 := margin_eq (m := C.scaleSteps k₁ N) hM he ((endWidth_lt_one L₀).le.trans (hβ p)) hn
  have h2 := hd p
  have h3 : min ε 1 * Real.log 2 ≤ ε := by
    have := Real.log_two_lt_d9
    have h4 : 0 ≤ min ε 1 := (lt_min hε one_pos).le
    have h5 := min_le_left ε 1
    nlinarith
  unfold tunedWidth
  rw [h1]
  linarith

end RefereeTuned
end YangMills

#print axioms YangMills.RefereeTuned.orbit_passes_of_tunedStepAlong
#print axioms YangMills.RefereeTuned.le_drop
#print axioms YangMills.RefereeTuned.margin_eq
#print axioms YangMills.RefereeTuned.margin_le_along
