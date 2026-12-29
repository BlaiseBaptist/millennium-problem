import MassGap.WindingSource

/-! # Checks on the hypotheses of `Winding`, and why reflection positivity does not replace them

* `Winding.of_exp`: exponential winding bounds, the form in which the source proves them, give the power
  form used in `Winding.lean`, at every power.
* `toy`: all structures hold together, without winding, for a family whose bare couplings do not depend on
  the period. So they are consistent. It proves nothing about a real family.
* `no_upper_bound_of_positivity`: transfer-matrix positivity in all four directions bounds `log Z` of a
  small torus from **below** by a larger one, and gives no bound from above. -/

set_option autoImplicit false
noncomputable section
open YangMillsMassGap
namespace YangMills
open Filter MeasureTheory Topology Set

namespace WilsonFamily
variable {g : GaugeGroup} {C : WilsonFamily g}
namespace TorusFlow

/-- The factor in front of `(denominator m)^(-P)` obtained from an exponential winding bound. -/
def expErr (C : WilsonFamily g) (P : ℕ) (A c : ℝ) (q : ℕ) : ℝ :=
  A * ((2 * P).factorial : ℝ) / (c * ((C.period q : ℕ) : ℝ)) ^ (2 * P)

theorem expErr_nonneg {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (P q : ℕ) : 0 ≤ expErr C P A c q := by
  unfold expErr; positivity

theorem expErr_tendsto {A c : ℝ} (hc : 0 < c) {P : ℕ} (hP : 0 < P) :
    Tendsto (expErr C P A c) atTop (𝓝 0) := by
  have h1 : Tendsto (fun q : ℕ => ((C.period q : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop
  exact ((tendsto_pow_atTop (by omega)).comp (h1.const_mul_atTop hc)).const_div_atTop _

/-- **Exponential winding is enough.** The side of the torus at level `m` is `period q · denominator m`.
The source has rates like `exp (-side / (4 zz))` times a small power of the coupling, with
`zz = 1 + log log hatBeta`; the square root leaves room for both. -/
def Winding.of_exp {F : C.TorusFlow} {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (P : ℕ)
    (W : F.Winding fun q m => A * Real.exp (-(c * ((C.period q : ℕ) : ℝ) * Real.sqrt (C.den m)))) :
    F.Winding (powerErr C P (expErr C P A c)) :=
  W.mono fun q m => by
    have hq : (0 : ℝ) < ((C.period q : ℕ) : ℝ) := by exact_mod_cast (C.period q).pos
    have hd := C.den_pos m
    set y := c * ((C.period q : ℕ) : ℝ) * Real.sqrt (C.den m) with hy
    have hy0 : 0 < y := by positivity
    have h1 := Real.pow_div_factorial_le_exp y hy0.le (2 * P)
    have h2 : y ^ (2 * P) = (c * ((C.period q : ℕ) : ℝ)) ^ (2 * P) * C.den m ^ P := by
      rw [hy, mul_pow, pow_mul (Real.sqrt _), Real.sq_sqrt hd.le]
    have h3 : Real.exp (-y) ≤ ((2 * P).factorial : ℝ) / y ^ (2 * P) := by
      rw [Real.exp_neg, ← inv_div]
      exact inv_anti₀ (by positivity) h1
    refine (mul_le_mul_of_nonneg_left h3 hA).trans (le_of_eq ?_)
    unfold powerErr expErr
    rw [h2]; field_simp

/-! ## Consistency -/

section Toy
variable (C) (b : ℕ → ℝ)

/-- The whole coupling flow happens in the first step, and nothing else is kept. -/
def toy : C.TorusFlow where
  State _ _ := ℝ
  metric _ _ := inferInstance
  coupling s := s
  start _ _ β := β
  step N m _ s := if m + 1 = N then s + (b 0 - b N) else s
  cost _ _ _ _ := 0
  Live _ _ _ _ := True
  lo m := min (b 0) (b m) - 2
  hi m := max (b 0) (b m) + 2
  bar := b 0

theorem toy_traj (N q : ℕ) (β : ℝ) : ∀ m < N, (toy C b).traj N q β m = (β + (b 0 - b N) : ℝ) := by
  intro m hm
  have key : ∀ k m, m + k + 1 = N → (toy C b).traj N q β m = (β + (b 0 - b N) : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro m h
      have h' : m + 1 = N := by omega
      subst h'
      rw [(toy C b).traj_step (Nat.lt_succ_self m), (toy C b).traj_top]
      exact if_pos rfl
    | succ k ih =>
      intro m h
      rw [(toy C b).traj_step (by omega), ih (m + 1) (by omega)]
      exact if_neg (by omega)
  exact key (N - m - 1) m (by omega)

theorem toy_offset (N q : ℕ) (β : ℝ) : (toy C b).offset N q β = β - b N := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · unfold offset; rw [(toy C b).traj_top]; rfl
  · unfold offset
    rw [toy_traj C b N q β 0 h]
    show β + (b 0 - b N) - b 0 = β - b N
    ring

theorem toy_oneTorus (unit : (C.denominator 0 : ℕ) = 1)
    (block : ∀ m, 2 * (C.denominator m : ℕ) ≤ C.denominator (m + 1))
    (hb : ∀ N p, C.beta N p = b N) : (toy C b).OneTorus 1 0 where
  margin := one_pos
  unit := unit
  block := block
  start_live _ _ _ _ := trivial
  start_coupling _ _ _ := rfl
  step_live _ _ _ := trivial
  coupling_near s t := (Real.dist_eq s t).ge
  own_band N p m hm := by
    rcases hm.lt_or_eq with h | rfl
    · rw [toy_traj C b N p _ m h, hb]
      show b N + (b 0 - b N) ∈ Icc (min (b 0) (b m) - 2 + 1) (max (b 0) (b m) + 2 - 1)
      constructor <;> linarith [min_le_left (b 0) (b m), le_max_left (b 0) (b m)]
    · rw [(toy C b).traj_top, hb]
      show b m ∈ Icc (min (b 0) (b m) - 2 + 1) (max (b 0) (b m) + 2 - 1)
      constructor <;> linarith [min_le_right (b 0) (b m), le_max_right (b 0) (b m)]
  reaches N p := by
    have h := toy_offset C b N p (C.beta N p)
    rw [hb, sub_self] at h
    rw [hb]
    exact sub_eq_zero.1 h
  step_near {N m q} s t _ _ _ := by
    rw [pow_zero, one_mul]
    have key (x y : ℝ) : dist (if m + 1 = N then x + (b 0 - b N) else x)
        (if m + 1 = N then y + (b 0 - b N) else y) ≤ dist x y := by
      split_ifs
      · rw [dist_add_right]
      · exact le_rfl
    exact key s t
  cost_near s t _ _ _ := by
    show |(0 : ℝ) - 0| ≤ _
    rw [sub_zero, abs_zero, pow_zero, one_mul]
    exact dist_nonneg

/-- No winding at all: the step does not depend on the torus. -/
def toy_winding (P : ℕ) : (toy C b).Winding (powerErr C P fun _ => 0) where
  lift _ _ s := s
  lift_live _ _ _ := trivial
  lift_coupling _ _ := rfl
  lift_start β _ _ := by unfold powerErr; rw [zero_div]; exact (dist_self (β : ℝ)).le
  lift_dist s t _ _ _ := by unfold powerErr; rw [zero_div, add_zero]; exact le_rfl
  step_local s _ _ _ := by unfold powerErr; rw [zero_div]; exact (dist_self _).le
  cost_local _ _ _ _ := by
    unfold powerErr; rw [zero_div]; show |(0 : ℝ) - 0| ≤ 0; simp

theorem toy_limits : (toy C b).Limits 1 fun _ => 1 where
  pos := one_pos
  track_nonneg _ := zero_le_one
  track {N q n β β'} hn _ _ _ _ := by
    rw [toy_offset, toy_offset, one_mul]
    rcases hn.lt_or_eq with h | rfl
    · rw [toy_traj C b N q β n h, toy_traj C b N q β' n h]
      refine (Real.dist_eq _ _).trans_le (le_of_eq ?_)
      congr 1; ring
    · rw [(toy C b).traj_top, (toy C b).traj_top]
      refine (Real.dist_eq β β').trans_le (le_of_eq ?_)
      congr 1; ring
  covers N q x hx := by
    have hx' := abs_le.1 hx
    refine ⟨b N + x, fun m hm => ⟨trivial, ?_⟩, by rw [toy_offset]; ring⟩
    rcases hm.lt_or_eq with h | rfl
    · rw [toy_traj C b N q _ m h]
      show b N + x + (b 0 - b N) ∈ Icc (min (b 0) (b m) - 2) (max (b 0) (b m) + 2)
      constructor <;> linarith [min_le_left (b 0) (b m), le_max_left (b 0) (b m), hx'.1, hx'.2]
    · rw [(toy C b).traj_top]
      show b m + x ∈ Icc (min (b 0) (b m) - 2) (max (b 0) (b m) + 2)
      constructor <;> linarith [min_le_right (b 0) (b m), le_max_right (b 0) (b m), hx'.1, hx'.2]
  cauchy q n ε hε := by
    refine ⟨n + 1, fun N M hN hM β β' _ _ _ h => ?_⟩
    rw [toy_offset, toy_offset] at h
    rw [toy_traj C b N q β n hN, toy_traj C b M q β' n hM]
    refine (Real.dist_eq _ _).trans_le ?_
    rw [show β + (b 0 - b N) - (β' + (b 0 - b M)) = 0 by linarith, abs_zero]
    exact hε.le
  cost_cauchy q n ε hε := ⟨0, fun N M _ _ β β' _ _ _ _ => by
    show |(0 : ℝ) - 0| ≤ ε
    simpa using hε.le⟩

end Toy
end TorusFlow
end WilsonFamily

/-! ## Reflection positivity -/

/-- **No shortcut through positivity.** `OrdSpectralRep` is everything the corridor uses about `log Z`:
a positive trace formula in each of the four directions. It allows a degeneracy `k` of every state, which
adds `log k` to each `log Z`, so the defect has no upper bound. A `ℤ_k` gauge theory at zero temperature
is of this kind. The bound from above has to come from the ultraviolet analysis. -/
theorem no_upper_bound_of_positivity (U : ℝ) :
    ∃ F : ℕ → ℕ → ℕ → ℕ → ℝ, RPrime.OrdSpectralRep F ∧
      ∀ a : ℕ, U < 2 * F a (2 * a) (2 * a) (2 * a) - F (2 * a) (2 * a) (2 * a) (2 * a) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp U)
  have hk0 : 0 < k := by
    have : (0 : ℝ) < k := (Real.exp_pos U).trans hk
    exact_mod_cast this
  have rep : RPrime.OrdTraceRep fun _ => Real.log (k : ℝ) :=
    ⟨Fin k, fun _ => 1, ⟨0, hk0⟩, fun _ => zero_le_one, fun _ => le_rfl, one_pos,
      fun _ _ => Summable.of_finite, fun t _ => by simp⟩
  refine ⟨fun _ _ _ _ => Real.log k, ⟨fun _ _ _ _ _ _ => rep, fun _ _ _ _ _ _ => rep,
    fun _ _ _ _ _ _ => rep, fun _ _ _ _ _ _ => rep⟩, fun a => ?_⟩
  have := (Real.lt_log_iff_exp_lt (by exact_mod_cast hk0)).2 hk
  linarith

end YangMills
