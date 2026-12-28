import MassGap.FluxReachRare
import MassGap.RoughSeen

/-! # Calm configurations: every threshold and every window at once

**The mass gap is not proved.** `calm c K β D` is a set of configurations. In any window of radius `r`, the `n`-th largest plaquette action
is below `(K log D / n + c (1 + log β + log (2 r + 1))) / β`, for every `n` and every `r` up to the side.

* `calm_compl_le`: its complement has probability at most `6 l ^ 5 / D ^ K`, `l` the side, for `β ≥ 1`. This uses only `large_field`;
* `few_large`: for a fixed threshold `t`, a window of radius `(log₂ D) ^ 2 + 1` has fewer than `m` plaquettes with action at least `t`. The
  number `m` does **not** grow with `D`;
* `calm_subset_fluxCore`: so calm configurations lie in the flux core of every cover, for large `D`;
* `exceptions_le`: all but about `log D` plaquettes of a window have action below a multiple of `(1 + log β + log r) / β`;
* `action_le`: the total action of a window;
* `pattern_not_calm`: a `-1` pattern with one piece of a sheet, of a size that does not depend on `D`, is not calm. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Filter Finset Function
open YangMills.Transfer YangMills.FluxReach
open scoped Topology

variable {g : GaugeGroup}

/-- `β` times the bound for the `n`-th largest action in a window of radius `r`. -/
def allowance (c : ℝ) (K : ℕ) (β D : ℝ) (r n : ℕ) : ℝ :=
  K * Real.log D / n + c * (1 + Real.log β + Real.log (2 * r + 1))

/-- Every nonempty set of `n` plaquettes in a window of radius `r` has one with action below the allowance. -/
def calm (c : ℝ) (K : ℕ) (β D : ℝ) (l : ℕ+) : Set (Configuration g l) :=
  {U | ∀ (x : Site l), ∀ r ∈ range (l + 1), ∀ S ∈ (windowPlaq x r).powerset, S.Nonempty →
    ∃ p ∈ S, pterm U p < allowance c K β D r #S / β}

theorem continuous_pterm {l : ℕ+} (p : Site l × Directions) : Continuous fun U : Configuration g l => pterm U p := by
  unfold pterm plaquette
  have h : Continuous fun u : g.image => (u.val.val.trace).re :=
    Complex.continuous_re.comp (continuous_subtype_val.comp continuous_subtype_val).matrix_trace
  exact continuous_const.sub ((h.comp (by fun_prop)).div_const _)

theorem isOpen_calm (c : ℝ) (K : ℕ) (β D : ℝ) (l : ℕ+) : IsOpen (calm (g := g) c K β D l) := by
  have : calm (g := g) c K β D l = ⋂ (x : Site l), ⋂ r ∈ range (l + 1), ⋂ S ∈ (windowPlaq x r).powerset, ⋂ (_ : S.Nonempty),
      ⋃ p ∈ S, {U | pterm U p < allowance c K β D r #S / β} := by ext; simp [calm]
  rw [this]
  exact isOpen_iInter_of_finite fun x => isOpen_biInter_finset fun r _ => isOpen_biInter_finset fun S _ =>
    isOpen_iInter_of_finite fun _ => isOpen_biUnion fun p _ => isOpen_lt (continuous_pterm p) continuous_const

theorem measurableSet_calm (c : ℝ) (K : ℕ) (β D : ℝ) (l : ℕ+) : MeasurableSet (calm (g := g) c K β D l) := by
  haveI := borel_configuration (g := g) l
  exact (isOpen_calm c K β D l).measurableSet

/-- **Configurations that are not calm are rare**, at every coupling `β ≥ 1`. The constant `c` depends on the group only. -/
theorem calm_compl_le (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] : ∃ c : ℝ, 0 < c ∧
    ∀ β : ℝ, 1 ≤ β → ∀ l : ℕ+, Even l.val → ∀ (K : ℕ) (D : ℝ), 1 ≤ D →
      (wilsonLaw g l β haar).real (calm c K β D l)ᶜ ≤ 6 * (l : ℝ) ^ 5 / D ^ K := by
  classical
  obtain ⟨A, k, hA, large⟩ := large_field (g := g) haar
  refine ⟨k + |Real.log A| + 8, by positivity, fun β hβ l hl K D hD => ?_⟩
  set c : ℝ := k + |Real.log A| + 8 with hc
  haveI : IsProbabilityMeasure (wilsonLaw g l β haar) := Sanity.wilsonLaw_isProbability l β haar
  have hβ0 : 0 < β := by linarith
  have hD0 : 0 < D := by linarith
  have DK : 0 < D ^ K := by positivity
  have one : ∀ (x : Site l) (r : ℕ), ∀ S ∈ (windowPlaq x r).powerset, (wilsonLaw g l β haar).real
      (if S.Nonempty then {U | ∀ p ∈ S, allowance c K β D r #S / β ≤ pterm U p} else ∅) ≤
        (D ^ K)⁻¹ * ((6 * (2 * r + 1) ^ 4 : ℝ)⁻¹ ^ #S * 1 ^ (#(windowPlaq x r) - #S)) := fun x r S _ => by
    split_ifs with hS
    · have n0 : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
      refine (large β hβ l hl S _).trans ?_
      rw [one_pow, mul_one, mul_div_cancel₀ _ hβ0.ne']
      have lr : 0 ≤ Real.log (2 * r + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
      have lβ : 0 ≤ Real.log β := Real.log_nonneg hβ
      have l6 : Real.log 6 ≤ 5 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)]
      have r0 : (0 : ℝ) < 2 * r + 1 := by positivity
      have b : A * β ^ k * Real.exp (-allowance c K β D r #S) ≤
          Real.exp (-(K * Real.log D / #S)) * (6 * (2 * r + 1) ^ 4 : ℝ)⁻¹ := by
        have e1 : A * β ^ k = Real.exp (Real.log A + k * Real.log β) := by
          rw [Real.exp_add, Real.exp_log hA, ← Real.log_pow, Real.exp_log (by positivity)]
        have e2 : (6 * (2 * r + 1) ^ 4 : ℝ)⁻¹ = Real.exp (-(Real.log 6 + 4 * Real.log (2 * r + 1))) := by
          rw [Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
            Real.exp_log (by positivity)]
        rw [e1, e2, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        unfold allowance
        have a := le_abs_self (Real.log A)
        have a0 := abs_nonneg (Real.log A)
        have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have m1 := mul_nonneg (add_nonneg a0 (show (0 : ℝ) ≤ 8 by norm_num)) lβ
        have m2 := mul_nonneg (add_nonneg k0 a0) lr
        rw [hc]
        nlinarith
      refine (pow_le_pow_left₀ (by positivity) b _).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 1
      rw [show (#S : ℝ) * -(K * Real.log D / #S) = -(K * Real.log D) by field_simp, Real.exp_neg, ← Real.log_pow, Real.exp_log DK]
    · rw [measureReal_empty]; positivity
  have win : ∀ (x : Site l) (r : ℕ), (wilsonLaw g l β haar).real (⋃ S ∈ (windowPlaq x r).powerset,
      (if S.Nonempty then {U | ∀ p ∈ S, allowance c K β D r #S / β ≤ pterm U p} else ∅)) ≤ 3 / D ^ K := fun x r => by
    refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum (one x r)).trans ?_)
    rw [← mul_sum, sum_pow_mul_eq_add_pow, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have w0 : (0 : ℝ) < 6 * (2 * r + 1) ^ 4 := by positivity
    have cw : (#(windowPlaq x r) : ℝ) ≤ 6 * (2 * r + 1) ^ 4 := by exact_mod_cast card_windowPlaq x r
    calc _ ≤ Real.exp ((6 * (2 * r + 1) ^ 4 : ℝ)⁻¹) ^ #(windowPlaq x r) := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = Real.exp (#(windowPlaq x r) * (6 * (2 * r + 1) ^ 4 : ℝ)⁻¹) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.2 (by rw [← div_eq_mul_inv]; exact (div_le_one w0).2 cw)
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have sub : (calm (g := g) c K β D l)ᶜ ⊆ ⋃ x ∈ (univ : Finset (Site l)), ⋃ r ∈ range (l + 1), ⋃ S ∈ (windowPlaq x r).powerset,
      (if S.Nonempty then {U | ∀ p ∈ S, allowance c K β D r #S / β ≤ pterm U p} else ∅) := fun U hU => by
    simp only [calm, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_exists, not_and, not_lt] at hU
    obtain ⟨x, r, hr, S, hS, ne, h⟩ := hU
    refine Set.mem_iUnion₂.2 ⟨x, mem_univ _, Set.mem_iUnion₂.2 ⟨r, hr, Set.mem_iUnion₂.2 ⟨S, hS, ?_⟩⟩⟩
    rw [if_pos ne]; exact h
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((sum_le_sum fun x _ => (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun r _ => win x r)).trans ?_))
  rw [sum_const, sum_const, card_univ, card_range, nsmul_eq_mul, nsmul_eq_mul, card_site]
  have l1 : (1 : ℝ) ≤ l := by exact_mod_cast l.pos
  have : ((l + 1 : ℕ) : ℝ) ≤ 2 * l := by push_cast; linarith
  calc (l : ℝ) ^ 4 * (((l + 1 : ℕ) : ℝ) * (3 / D ^ K)) ≤ (l : ℝ) ^ 4 * (2 * l * (3 / D ^ K)) := by gcongr
    _ = _ := by ring

/-! ## The total action of a window -/

theorem sum_le_of_order {κ : Type*} [DecidableEq κ] (f : κ → ℝ) (τ : ℕ → ℝ) (n : ℕ) : ∀ S : Finset κ, #S = n →
    (∀ T ⊆ S, T.Nonempty → ∃ p ∈ T, f p ≤ τ #T) → ∑ p ∈ S, f p ≤ ∑ i ∈ range n, τ (i + 1) := by
  induction n with
  | zero => intro S hS _; rw [card_eq_zero.1 hS]; simp
  | succ n ih =>
    intro S hS h
    obtain ⟨p, hp, hf⟩ := h S subset_rfl (card_pos.1 (by omega))
    rw [← add_sum_erase _ _ hp, sum_range_succ, add_comm]
    exact add_le_add (ih _ (by rw [card_erase_of_mem hp, hS]; rfl) fun T hT => h T (hT.trans (erase_subset _ _))) (by rwa [hS] at hf)

/-- **The action of a window** of a calm configuration. The first term is for a few large plaquettes, the second is an average. -/
theorem action_le {c : ℝ} {K : ℕ} {β D : ℝ} {l : ℕ+} (hβ : 1 ≤ β) (hD : 1 ≤ D) {U : Configuration g l} (hU : U ∈ calm c K β D l)
    (x : Site l) {r : ℕ} (hr : r ≤ l) : ∑ p ∈ windowPlaq x r, pterm U p ≤
      (K * Real.log D * (1 + Real.log #(windowPlaq x r)) + #(windowPlaq x r) * (c * (1 + Real.log β + Real.log (2 * r + 1)))) / β := by
  classical
  have hβ0 : 0 < β := by linarith
  refine (sum_le_of_order (pterm U) (fun n => allowance c K β D r n / β) _ _ rfl fun T hT ne => ?_).trans ?_
  · obtain ⟨p, hp, h⟩ := hU x r (mem_range.2 (by omega)) T (mem_powerset.2 hT) ne
    exact ⟨p, hp, h.le⟩
  · rw [← sum_div]
    refine div_le_div_of_nonneg_right ?_ hβ0.le
    unfold allowance
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    refine add_le_add ?_ le_rfl
    have h := harmonic_le_one_add_log #(windowPlaq x r)
    have e : ∑ i ∈ range #(windowPlaq x r), K * Real.log D / ((i + 1 : ℕ) : ℝ) = K * Real.log D * (harmonic #(windowPlaq x r) : ℝ) := by
      rw [harmonic]; push_cast; rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [div_eq_mul_inv]
    rw [e]
    exact mul_le_mul_of_nonneg_left h (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hD))

/-- **Plaquettes above the noise level are few.** Here the threshold tends to zero with the spacing, for windows of radius a power of `log D`.
The number of exceptions in a window is at most of order `log D`. -/
theorem exceptions_le {c : ℝ} {K : ℕ} {β D : ℝ} {l : ℕ+} (hβ : 1 ≤ β) {U : Configuration g l} (hU : U ∈ calm c K β D l)
    (x : Site l) {r : ℕ} (hr : r ≤ l) {S : Finset (Site l × Directions)} (hS : S ⊆ windowPlaq x r) (ne : S.Nonempty)
    (big : ∀ p ∈ S, 2 * (c * (1 + Real.log β + Real.log (2 * r + 1))) / β ≤ pterm U p) :
    #S * (c * (1 + Real.log β + Real.log (2 * r + 1))) < K * Real.log D := by
  obtain ⟨p, hp, h⟩ := hU x r (mem_range.2 (by omega)) S (mem_powerset.2 hS) ne
  have h := (big p hp).trans_lt h
  have n0 : (0 : ℝ) < #S := by exact_mod_cast ne.card_pos
  rw [div_lt_div_iff_of_pos_right (by linarith)] at h
  unfold allowance at h
  have : c * (1 + Real.log β + Real.log (2 * r + 1)) < K * Real.log D / #S := by linarith
  rw [lt_div_iff₀ n0] at this
  linarith

/-! ## For a Wilson family -/

/-- The calm configurations of a family. -/
def calmSet (c : ℝ) (K : ℕ) (C : WilsonFamily g) (N p : ℕ) : Set (Configuration g (side C N p)) :=
  calm c K (C.beta N p) ((C.denominator N : ℕ) : ℝ) (side C N p)

theorem tendsto_denominator (C : WilsonFamily g) : Tendsto (fun N => ((C.denominator N : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop

/-- The coupling is at least a multiple of `log D`. -/
theorem beta_ge {C : WilsonFamily g} (reg : WilsonRegularity C) : ∃ s : ℝ, 0 < s ∧ ∀ p, ∀ᶠ N : ℕ in atTop,
    s * Real.log ((C.denominator N : ℕ) : ℝ) ≤ C.beta N p := by
  obtain ⟨s, hs, hrun⟩ := reg.running
  refine ⟨s / 2, by positivity, fun p => ?_⟩
  filter_upwards [hrun (s / 2) (by positivity), (Real.tendsto_log_atTop.comp (tendsto_denominator C)).eventually_gt_atTop 0] with N h h0
  have h0 : 0 < Real.log ((C.denominator N : ℕ) : ℝ) := h0
  have h := h p
  rw [show (C.mesh N)⁻¹ = ((C.denominator N : ℕ) : ℝ) from inv_inv _] at h
  have := (abs_lt.1 h).1
  exact ((lt_div_iff₀ h0).1 (by linarith : s / 2 < _)).le

theorem tendsto_beta {C : WilsonFamily g} (reg : WilsonRegularity C) (p : ℕ) : Tendsto (fun N => C.beta N p) atTop atTop := by
  obtain ⟨s, hs, h⟩ := beta_ge reg
  exact tendsto_atTop_mono' _ (h p) ((Real.tendsto_log_atTop.comp (tendsto_denominator C)).const_mul_atTop hs)

/-- The constant of `calm_compl_le` for the Haar measure of the family. It depends on the group only. -/
def noise (C : WilsonFamily g) : ℝ := by
  haveI := C.probability; haveI := C.invariantHaar
  exact (calm_compl_le (g := g) C.haar).choose

theorem noise_pos (C : WilsonFamily g) : 0 < noise C := by
  haveI := C.probability; haveI := C.invariantHaar
  exact (calm_compl_le (g := g) C.haar).choose_spec.1

/-- **The complement is rare**: at a fixed period its probability is at most a constant times `D ^ (5 - K)`. -/
theorem calmSet_compl_le {C : WilsonFamily g} (reg : WilsonRegularity C) (even : ∀ p, Even (C.period p).val) (K p : ℕ) :
    ∀ᶠ N : ℕ in atTop, (wilsonLaw g (side C N p) (C.beta N p) C.haar).real (calmSet (noise C) K C N p)ᶜ ≤
      6 * ((C.period p : ℕ) : ℝ) ^ 5 * ((C.denominator N : ℕ) : ℝ) ^ 5 / ((C.denominator N : ℕ) : ℝ) ^ K := by
  haveI := C.probability; haveI := C.invariantHaar
  have h := (calm_compl_le (g := g) C.haar).choose_spec.2
  filter_upwards [(tendsto_beta reg p).eventually_ge_atTop 1, (tendsto_denominator C).eventually_ge_atTop 1] with N h1 h2
  have ev : Even (side C N p).val := by
    show Even (C.period p * C.denominator N : ℕ+).val
    rw [PNat.mul_coe]; exact (even p).mul_right _
  refine (h _ h1 (side C N p) ev K _ h2).trans (le_of_eq ?_)
  rw [show (((side C N p : ℕ+) : ℕ) : ℝ) = ((C.period p : ℕ) : ℝ) * ((C.denominator N : ℕ) : ℝ) by
    show (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) = _; rw [PNat.mul_coe]; push_cast; rfl]
  ring

/-- **For a fixed threshold, a bounded number of large plaquettes.** The number `m` does not depend on the spacing or the period. -/
theorem few_large {C : WilsonFamily g} (reg : WilsonRegularity C) (even : ∀ p, Even (C.period p).val) (c : ℝ) (hc : 0 < c) (K : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ m : ℕ, 0 < m ∧ ∀ p, ∀ᶠ N : ℕ in atTop, ∀ U ∈ calmSet c K C N p, ∀ x, ∀ r ≤ Nat.log 2 (C.denominator N) ^ 2 + 1,
      ∀ S ⊆ windowPlaq x r, (∀ q ∈ S, t ≤ pterm U q) → #S < m := by
  classical
  obtain ⟨s, hs, hβ⟩ := beta_ge reg
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * K / (s * t))
  have m0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  refine ⟨m, by exact_mod_cast m0, fun p => ?_⟩
  have lim : ∀ᶠ b : ℝ in atTop, c * (1 + Real.log b + Real.log (11 * (b / s) ^ 2)) ≤ t / 2 * b := by
    have h := (Real.isLittleO_log_id_atTop.bound (show 0 < t / (12 * c) by positivity))
    filter_upwards [h, eventually_ge_atTop 1, eventually_ge_atTop (4 * c * (1 + |Real.log (11 / s ^ 2)|) / t)] with b h h1 h2
    have b0 : 0 < b := by linarith
    simp only [id, Real.norm_eq_abs, abs_of_pos b0] at h
    have h := (le_abs_self _).trans h
    rw [show 11 * (b / s) ^ 2 = 11 / s ^ 2 * b ^ 2 by ring, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    rw [div_le_iff₀ ht] at h2
    have h3 := mul_le_mul_of_nonneg_left h hc.le
    have h4 : c * (t / (12 * c) * b) = t * b / 12 := by field_simp
    have h5 := mul_le_mul_of_nonneg_left (le_abs_self (Real.log (11 / s ^ 2))) hc.le
    push_cast
    nlinarith
  have dl := tendsto_denominator C
  filter_upwards [hβ p, (tendsto_beta reg p).eventually lim, (tendsto_beta reg p).eventually_ge_atTop 1, dl.eventually_ge_atTop 16,
    (Real.tendsto_log_atTop.comp dl).eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp dl).eventually_gt_atTop 0] with N b1 b2 b3 d1 d2 d3 U hU x r hr S hS big
  by_contra hn
  obtain ⟨T, hT, cT⟩ := exists_subset_card_eq (not_lt.1 hn)
  have d1' : 16 ≤ (C.denominator N : ℕ) := by exact_mod_cast d1
  set y := Real.log ((C.denominator N : ℕ) : ℝ) with hy
  have d2 : 1 ≤ y := d2
  have w := (log_window (by omega : 8 ≤ (C.denominator N : ℕ))).2
  have hl : Nat.log 2 (C.denominator N) ^ 2 + 1 ≤ (side C N p : ℕ) := by
    have h1 := log_sq_le d1'
    have h2 : 2 ≤ (C.period p : ℕ) := by
      obtain ⟨j, hj⟩ := even p
      have := (C.period p).pos
      have hj : (C.period p : ℕ) = j + j := hj
      omega
    show _ ≤ ((C.period p * C.denominator N : ℕ+) : ℕ)
    rw [PNat.mul_coe]
    nlinarith
  obtain ⟨q, hq, h⟩ := hU x r (mem_range.2 (by omega)) T (mem_powerset.2 (hT.trans hS)) (card_pos.1 (by rw [cT]; exact_mod_cast m0))
  have h' := (big q (hT hq)).trans_lt h
  have β0 : 0 < C.beta N p := by linarith
  rw [lt_div_iff₀ β0, cT] at h'
  unfold allowance at h'
  have r1 : (2 * r + 1 : ℝ) ≤ 11 * (C.beta N p / s) ^ 2 := by
    have r2 : (r : ℝ) ≤ 4 * y ^ 2 + 1 := by
      have : (r : ℝ) ≤ ((Nat.log 2 (C.denominator N) ^ 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hr
      linarith
    have r3 : y ≤ C.beta N p / s := by rw [le_div_iff₀ hs]; linarith
    have r4 : y ^ 2 ≤ (C.beta N p / s) ^ 2 := pow_le_pow_left₀ (by linarith) r3 2
    nlinarith
  have r5 := Real.log_le_log (by positivity) r1
  have k1 : K * y / m ≤ t / 2 * C.beta N p := by
    rw [div_le_iff₀ m0]
    rw [div_lt_iff₀ (by positivity)] at hm
    have : 2 * K * y ≤ m * (s * t) * y := mul_le_mul_of_nonneg_right hm.le (by linarith)
    have := mul_le_mul_of_nonneg_left b1 (show 0 ≤ (m : ℝ) * t by positivity)
    nlinarith
  have k2 := mul_le_mul_of_nonneg_left r5 hc.le
  nlinarith

/-- **Calm configurations lie in the flux core** of every cover, for large `D`. -/
theorem calm_subset_fluxCore {C : WilsonFamily g} (reg : WilsonRegularity C) (even : ∀ p, Even (C.period p).val) {c : ℝ} (hc : 0 < c)
    (K : ℕ) (κ : Cover g) (hκ : κ.Round) {c₀ : ℕ} (h0 : 0 < c₀) (p : ℕ) :
    ∀ᶠ N : ℕ in atTop, calmSet c K C N p ⊆ fluxCoreBy c₀ C κ N p := by
  classical
  haveI := hκ.compact
  obtain ⟨t, ht, hclean⟩ := clean_of_small κ hκ.one hκ.conj
  obtain ⟨m, -, few⟩ := few_large reg even c hc K ht
  have big : Tendsto (fun N => Nat.log 2 (C.denominator N) ^ 2) atTop atTop := by
    have h1 : Tendsto (fun D : ℕ => Nat.log 2 D) atTop atTop := tendsto_atTop.2 fun b => by
      filter_upwards [eventually_ge_atTop (2 ^ b)] with D hD
      exact (Nat.le_log_iff_pow_le one_lt_two (by have : 0 < 2 ^ b := by positivity
                                                  omega)).2 hD
    exact (tendsto_pow_atTop two_ne_zero).comp (h1.comp C.denominatorStrict.tendsto_atTop)
  filter_upwards [few p, big.eventually_ge_atTop (20 * c₀ * m)] with N h1 h2 U hU x A hA hL
  by_contra hn
  push Not at hn
  have h2' : 2 ≤ (side C N p).val := by
    have e : Even (C.period p * C.denominator N : ℕ+).val := by rw [PNat.mul_coe]; exact (even p).mul_right _
    obtain ⟨j, hj⟩ := e
    have := (C.period p * C.denominator N).pos
    show 2 ≤ (C.period p * C.denominator N : ℕ+).val
    omega
  obtain ⟨S, hS, hbig⟩ := many_large_by h0 (fun d => hclean _ h2' U d) hA hL hn
  obtain ⟨hS, cS⟩ := mem_powersetCard.1 hS
  have := h1 U hU x _ le_rfl S hS hbig
  have h3 : m ≤ Nat.log 2 (C.denominator N) ^ 2 / (20 * c₀) := (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
  omega

/-! ## The `-1` pattern -/

section Pattern
open YangMills.LocalBox.Roughness
open scoped Quaternion

theorem pterm_neg_one {l : ℕ+} {U : Configuration Sanity.SU2 l} {q : Site l × Directions}
    (h : plaquette U q.1 q.2.val.1 q.2.val.2 = sg 1) : pterm U q = 2 := by
  unfold pterm
  rw [h]
  have h0 : FluxReach.quat (sg 1) = -1 := by rw [quat_sg]; simp
  have h2 : SO3.mat (sg 1) 1 1 = star (SO3.mat (sg 1) 0 0) := (sg 1).2.1
  have a0 := congrArg QuaternionAlgebra.re h0
  simp [FluxReach.quat] at a0
  have e : ((sg 1).val.val.trace).re = -2 := by
    change (SO3.mat (sg 1)).trace.re = -2
    rw [Matrix.trace_fin_two, h2, Complex.add_re, Complex.star_def, Complex.conj_re, a0]; norm_num
  change 1 - ((sg 1).val.val.trace).re / ((1 + 1 : ℕ) : ℝ) = 2
  rw [e]; norm_num

/-- **A piece of a sheet of side `s` has `s ^ 2` plaquettes equal to `-1`.** `W` may be any set of sites that contains the piece. -/
theorem pattern_large {P D : ℕ+} (W : Set (Site (P * D))) (x : Site (P * D)) {s : ℕ}
    (inside : (x 1).val + s < (P * D : ℕ+).val) (small : s < (P * D : ℕ+).val) (sheet : ∀ i ≤ s, ∀ k < s, walk x ![0, i, k, 0] ∈ W) :
    ∃ S ⊆ windowPlaq x s, #S = s ^ 2 ∧ ∀ q ∈ S, pterm (g := Sanity.SU2) (pattern W) q = 2 := by
  classical
  let d : Directions := ⟨(1, 2), by decide⟩
  let f : ℕ × ℕ → Site (P * D) × Directions := fun t => (walk x ![0, t.1, t.2, 0], d)
  have co : ∀ {a b : ℕ}, a < s → b < s → ((a : ℕ) : ZMod (P * D : ℕ+).val) = b → a = b := fun ha hb h => by
    have := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this
  have fi : Set.InjOn f (range s ×ˢ range s : Finset (ℕ × ℕ)) := fun t ht t' ht' e => by
    have h1 := mem_product.1 (mem_coe.1 ht)
    have h2 := mem_product.1 (mem_coe.1 ht')
    have e := congrArg Prod.fst e
    refine Prod.ext (co (mem_range.1 h1.1) (mem_range.1 h2.1) ?_) (co (mem_range.1 h1.2) (mem_range.1 h2.2) ?_)
    · have := congrFun e 1; exact add_left_cancel (a := x 1) (by simpa [f, walk] using this)
    · have := congrFun e 2; exact add_left_cancel (a := x 2) (by simpa [f, walk] using this)
  refine ⟨(range s ×ˢ range s).image f, fun q hq => ?_, by rw [card_image_of_injOn fi, card_product, card_range, sq], fun q hq => ?_⟩
  · obtain ⟨⟨i, k⟩, hk, rfl⟩ := mem_image.1 hq
    have h1 := mem_range.1 (mem_product.1 hk).1
    have h2 := mem_range.1 (mem_product.1 hk).2
    refine mem_product.2 ⟨mem_ball.2 fun a => ?_, mem_univ _⟩
    refine (cdist_le_of_eq (m := ((![0, i, k, 0] : Axis → ℕ) a : ℤ)) (by simp only [f, walk, Int.cast_natCast]; ring)).trans ?_
    fin_cases a <;> simp <;> omega
  · obtain ⟨⟨i, k⟩, hk, rfl⟩ := mem_image.1 hq
    have h1 : i < s := mem_range.1 (mem_product.1 hk).1
    have h2 : k < s := mem_range.1 (mem_product.1 hk).2
    refine pterm_neg_one ?_
    set y : Site (P * D) := walk x ![0, i, k, 0] with hy
    have y1 : (y 1).val = (x 1).val + i := by
      have : y 1 = (((x 1).val + i : ℕ) : ZMod (P * D : ℕ+).val) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]; rfl
      rw [this, ZMod.val_cast_of_lt (by omega)]
    have yy : (y + Pi.single 1 1 : Site (P * D)) = walk x ![0, i + 1, k, 0] := by
      rw [hy, walk_step]; congr 1; funext a; fin_cases a <;> rfl
    have y2 : ((y + Pi.single 1 1 : Site (P * D)) 1).val = (x 1).val + i + 1 := by
      have : (y + Pi.single 1 1 : Site (P * D)) 1 = (((x 1).val + (i + 1) : ℕ) : ZMod (P * D : ℕ+).val) := by
        rw [yy, Nat.cast_add, ZMod.natCast_zmod_val]; rfl
      rw [this, ZMod.val_cast_of_lt (by omega)]; omega
    have w1 : y ∈ W := sheet i h1.le k h2
    have w2 : (y + Pi.single 1 1 : Site (P * D)) ∈ W := by rw [yy]; exact sheet (i + 1) h1 k h2
    have s2 : (sg 1)⁻¹ = sg 1 := by
      rw [inv_eq_iff_mul_eq_one, ← sg_add]; simp [sg, show (1 : ZMod 2) + 1 = 0 from rfl]
    have p1 : ∀ z : Site (P * D), pattern W (z, 1) = 1 := fun z => by simp [pattern]
    have p2 : ∀ z ∈ W, pattern W (z, 2) = if Odd (z 1).val then sg 1 else 1 := fun z hz => by simp [pattern, hz]
    show plaquette (g := Sanity.SU2) (pattern W) y 1 2 = sg 1
    unfold plaquette
    rw [p1, p1, p2 _ w1, p2 _ w2, y1, y2]
    rcases Nat.even_or_odd ((x 1).val + i) with e | o
    · rw [if_pos e.add_one, if_neg (Nat.not_odd_iff_even.2 e)]; simp
    · rw [if_neg (Nat.not_odd_iff_even.2 o.add_one), if_pos o, s2]; simp

/-- **A `-1` pattern with one small piece of a sheet is not calm**, for large `D`. The side `s` of the piece does not depend on the spacing or the
period. So sheets, thinned sheets and networks of walls of this kind are all excluded. -/
theorem pattern_not_calm {C : WilsonFamily Sanity.SU2} (reg : WilsonRegularity C) (even : ∀ p, Even (C.period p).val) {c : ℝ} (hc : 0 < c)
    (K : ℕ) : ∃ s : ℕ, 0 < s ∧ ∀ p, ∀ᶠ N : ℕ in atTop, ∀ (W : Set (Site (C.period p * C.denominator N)))
      (x : Site (C.period p * C.denominator N)), (x 1).val + s < (C.period p * C.denominator N : ℕ+).val →
        (∀ i ≤ s, ∀ k < s, walk x ![0, i, k, 0] ∈ W) →
          (pattern W : Configuration Sanity.SU2 (C.period p * C.denominator N)) ∉ calmSet c K C N p := by
  obtain ⟨m, hm, few⟩ := few_large reg even c hc K two_pos
  refine ⟨m, hm, fun p => ?_⟩
  filter_upwards [few p, C.denominatorStrict.tendsto_atTop.eventually_ge_atTop (2 ^ m)] with N h1 h2 W x inside sheet hU
  have h2 : 2 ^ m ≤ (C.denominator N : ℕ) := h2
  have h3 : m ≤ Nat.log 2 (C.denominator N) := (Nat.le_log_iff_pow_le one_lt_two (C.denominator N).ne_zero).2 h2
  obtain ⟨S, hS, cS, big⟩ := pattern_large W x inside (by omega) sheet
  have h4 := h1 _ hU x m (by nlinarith) S hS fun q hq => (big q hq).ge
  rw [cS] at h4
  nlinarith

end Pattern

end YangMills.LocalBox

#print axioms YangMills.LocalBox.calm_compl_le
#print axioms YangMills.LocalBox.calmSet_compl_le
#print axioms YangMills.LocalBox.few_large
#print axioms YangMills.LocalBox.calm_subset_fluxCore
#print axioms YangMills.LocalBox.exceptions_le
#print axioms YangMills.LocalBox.action_le
#print axioms YangMills.LocalBox.pattern_not_calm
