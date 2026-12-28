import YangMills.TrackPF.Order
import YangMills.TrackD.IBP
import YangMillsMassGap.R5_Wilson
import YangMills.Target

/-!
# Track PF: no Poincaré inequality uniform in the frozen links, at weak coupling

`CondPoincare β ι ζ C`: the SU(2) Wilson measure on the links `ι y`, all other links frozen at `ζ`,
satisfies `Var F ≤ C E |∇F|²` for smooth `F` (gradient of the unit sphere `S³`, one copy per link).

`condPoincare_slab`: on the `T × N³` torus, freeze every link at `1` except the time links of one
time layer. If `β ≥ 27/2` and `N = 2(m+1) ≥ 4` then `C ≥ N³/6`. The free links form the `O(4)` spin
model on `(ℤ/N)³`, which is ordered at large `β`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Quaternion YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMillsMassGap.R5 YangMills.TrackD
open scoped InnerProductSpace ContDiff

namespace YangMills.TrackPF

instance : MeasurableSpace ℍ[ℝ] := borel _
instance : BorelSpace ℍ[ℝ] := ⟨rfl⟩

/-! ## Conditional laws and their Poincaré inequality -/

section defs
variable {X : Type*} [Lattice4D X] [Fintype X] {Λ : Type*} [Fintype Λ]

/-- The configuration with the links `ι y` free and all others frozen at `ζ`. -/
def frz (ι : Λ → Link X) (ζ : GaugeConfig UGroup.su2 X) (W : Λ → S2) : GaugeConfig UGroup.su2 X :=
  Function.extend ι W ζ

/-- The conditional weight of the free links. -/
def condW (β : ℝ) (ι : Λ → Link X) (ζ : GaugeConfig UGroup.su2 X) (W : Λ → S2) : ℝ :=
  Real.exp (-wilsonAction β (frz ι ζ W))

/-- Conditional expectation given the frozen links. -/
def condE (β : ℝ) (ι : Λ → Link X) (ζ : GaugeConfig UGroup.su2 X) (F : (Λ → S2) → ℝ) : ℝ :=
  (∫ W, F W * condW β ι ζ W ∂(Measure.pi fun _ => sig)) /
    ∫ W, condW β ι ζ W ∂(Measure.pi fun _ => sig)

/-- `|∇F|²` for `F = H ∘ qt`: on each link the three derivatives along `u ↦ n u`, `n = i, j, k`,
which are an orthonormal frame of the unit sphere `S³ ⊂ ℍ`. -/
def gradSq [DecidableEq Λ] (H : (Λ → ℍ[ℝ]) → ℝ) (W : Λ → S2) : ℝ :=
  ∑ y, ∑ n : Fin 3, (fderiv ℝ H (fun y => qt (W y))
    (Pi.single y ((![qi, qj, qk] : Fin 3 → ℍ[ℝ]) n * qt (W y)))) ^ 2

/-- Poincaré inequality with constant `C` for the conditional law. A spectral gap `γ` of the
Langevin dynamics of the free links is the case `C = 1/γ`. -/
def CondPoincare [DecidableEq Λ] (β : ℝ) (ι : Λ → Link X) (ζ : GaugeConfig UGroup.su2 X)
    (C : ℝ) : Prop :=
  ∀ H : (Λ → ℍ[ℝ]) → ℝ, ContDiff ℝ ∞ H →
    condE β ι ζ (fun W => H (fun y => qt (W y)) ^ 2) - condE β ι ζ (fun W => H fun y => qt (W y)) ^ 2
      ≤ C * condE β ι ζ (gradSq H)

end defs

/-! ## One layer of time links -/

section slab
variable {T N : ℕ} [NeZero T] [NeZero N]

/-- The `T × N³` torus. -/
abbrev TN (T N : ℕ) := RTorus T (fun _ : Fin 3 => N)

/-- The time link at `y` in layer `0`. -/
def tl (T N : ℕ) (y : T3 N) : Link (TN T N) := ⟨((0 : ZMod T), y), 0⟩

theorem tl_injective : Function.Injective (tl T N) := by
  intro a b h
  have := congrArg (fun l : Link (TN T N) => l.site.2) h
  exact this

theorem frz_time (W : T3 N → S2) (t : ZMod T) (y : T3 N) :
    frz (tl T N) (fun _ => 1) W ⟨(t, y), 0⟩ = if t = 0 then W y else 1 := by
  split_ifs with h
  · subst h; exact tl_injective.extend_apply _ _ _
  · refine Function.extend_apply' _ _ _ ?_
    rintro ⟨z, hz⟩
    have := congrArg (fun l : Link (TN T N) => l.site.1) hz
    exact h this.symm

theorem frz_space (W : T3 N → S2) (x : TN T N) (j : Fin 3) :
    frz (tl T N) (fun _ => 1) W ⟨x, j.succ⟩ = 1 := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨z, hz⟩
  have := congrArg (fun l : Link (TN T N) => l.dir) hz
  exact Fin.succ_ne_zero j this.symm

theorem sshift_eq (y : T3 N) (j : Fin 3) :
    sshift (S := fun _ : Fin 3 => N) y j = y + Pi.single j 1 := by
  funext i
  simp only [sshift, Pi.add_apply, Pi.single_apply]

/-- **The conditional action is the nearest-neighbour `O(4)` model.** -/
theorem action_slab (β : ℝ) (W : T3 N → S2) :
    wilsonAction β (frz (tl T N) (fun _ => 1) W) =
      β * ∑ y : T3 N, ∑ j : Fin 3, (1 - ⟪qt (W y), qt (W (y + Pi.single j 1))⟫_ℝ) := by
  unfold wilsonAction
  congr 1
  rw [← (plaqSplit (n := T) (S := fun _ : Fin 3 => N)).symm.sum_comp, Fintype.sum_sum_type]
  have h1 : ∀ a : ZMod T × SPlaq (fun _ : Fin 3 => N),
      plaqTerm (frz (tl T N) (fun _ => 1) W)
        ((plaqSplit (n := T) (S := fun _ : Fin 3 => N)).symm (.inl a)) = 0 := by
    intro a
    simp only [plaqSplit, Equiv.coe_fn_symm_mk, Sum.elim_inl, plaqTerm, plaquetteHolonomy,
      frz_space]
    simp
  have h2 : ∀ (t : ZMod T) (y : T3 N) (j : Fin 3),
      plaqTerm (frz (tl T N) (fun _ => 1) W)
        ((plaqSplit (n := T) (S := fun _ : Fin 3 => N)).symm (.inr (t, (y, j)))) =
        if t = 0 then 1 - ⟪qt (W y), qt (W (y + Pi.single j 1))⟫_ℝ else 0 := by
    intro t y j
    have s : Lattice4D.shift (site (S := fun _ : Fin 3 => N) t y) j.succ =
        ((t, y + Pi.single j 1) : TN T N) := by
      rw [shift_rtorus, torusShift_site_succ, sshift_eq]; rfl
    simp only [plaqSplit, Equiv.coe_fn_symm_mk, Sum.elim_inr, plaqTerm, plaquetteHolonomy,
      frz_space, s]
    rw [show site (S := fun _ : Fin 3 => N) t y = ((t, y) : TN T N) from rfl, frz_time, frz_time]
    split_ifs with h
    · rw [mul_one, inv_one, mul_one, trace_eq, qt_mul, qt_inv, re_mul_star]
      push_cast; ring
    · simp
  simp_rw [h1]
  rw [Finset.sum_const_zero, zero_add, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have h3 : ∀ t : ZMod T, (∑ y : T3 N, ∑ j : Fin 3, plaqTerm (frz (tl T N) (fun _ => 1) W)
      ((plaqSplit (n := T) (S := fun _ : Fin 3 => N)).symm (.inr (t, (y, j))))) =
      if t = 0 then ∑ y : T3 N, ∑ j : Fin 3, (1 - ⟪qt (W y), qt (W (y + Pi.single j 1))⟫_ℝ)
        else 0 := by
    intro t
    simp_rw [h2]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun t _ => h3 t]
  simp

/-- A constant that drops out. -/
def k0 (β : ℝ) (N : ℕ) [NeZero N] : ℝ := Real.exp (-(β * ∑ _y : T3 N, ∑ _j : Fin 3, (1 : ℝ)))

theorem condW_slab (β : ℝ) (W : T3 N → S2) :
    condW β (tl T N) (fun _ => 1) W = k0 β N * cw β qt W := by
  unfold condW k0 cw
  rw [action_slab, ← Real.exp_add]
  congr 1
  simp_rw [Finset.sum_sub_distrib]
  ring

theorem condE_slab (β : ℝ) (F : (T3 N → S2) → ℝ) :
    condE β (tl T N) (fun _ => 1) F =
      (∫ W, F W * cw β qt W ∂(Measure.pi fun _ => sig)) /
        ∫ W : T3 N → S2, cw β qt W ∂(Measure.pi fun _ => sig) := by
  unfold condE
  have hk : k0 β N ≠ 0 := (Real.exp_pos _).ne'
  simp_rw [condW_slab, integral_const_mul,
    show ∀ W : T3 N → S2, F W * (k0 β N * cw β qt W) = k0 β N * (F W * cw β qt W) from
      fun W => by ring, integral_const_mul]
  exact mul_div_mul_left _ _ hk

/-! ## The four components of the total spin -/

/-- `q ↦ Σ_y ⟨v, q_y⟩`. -/
def tot (N : ℕ) [NeZero N] (v : ℍ[ℝ]) : (T3 N → ℍ[ℝ]) →L[ℝ] ℝ :=
  ∑ y, (innerSL ℝ v).comp (ContinuousLinearMap.proj y)

theorem tot_apply (v : ℍ[ℝ]) (q : T3 N → ℍ[ℝ]) : tot N v q = ∑ y, ⟪v, q y⟫_ℝ := by
  simp [tot]

/-- The standard frame of `ℍ`. -/
def fr : Fin 4 → ℍ[ℝ] := ![1, qi, qj, qk]

theorem fr_sum (x : ℍ[ℝ]) : ∑ a, ⟪fr a, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
  rw [sq ‖x‖, ← normSq_eq_norm_mul_self, Quaternion.normSq_def', Fin.sum_univ_four]
  simp only [fr, inner_eq, qi, qj, qk, Matrix.cons_val]
  simp

theorem norm_unit (n : Fin 3) : ‖(![qi, qj, qk] : Fin 3 → ℍ[ℝ]) n‖ = 1 := by
  have h : ‖(![qi, qj, qk] : Fin 3 → ℍ[ℝ]) n‖ ^ 2 = 1 := by
    rw [sq, ← normSq_eq_norm_mul_self, Quaternion.normSq_def']
    fin_cases n <;> simp [qi, qj, qk]
  nlinarith [norm_nonneg ((![qi, qj, qk] : Fin 3 → ℍ[ℝ]) n)]

theorem gradSq_tot (W : T3 N → S2) :
    ∑ a, gradSq (fun q => tot N (fr a) q) W = 3 * (N : ℝ) ^ 3 := by
  classical
  unfold gradSq
  have h : ∀ (a : Fin 4) (y : T3 N) (n : Fin 3), fderiv ℝ (fun q => tot N (fr a) q)
      (fun y => qt (W y)) (Pi.single y ((![qi, qj, qk] : Fin 3 → ℍ[ℝ]) n * qt (W y))) =
      ⟪fr a, (![qi, qj, qk] : Fin 3 → ℍ[ℝ]) n * qt (W y)⟫_ℝ := by
    intro a y n
    rw [ContinuousLinearMap.fderiv, tot_apply, Finset.sum_eq_single y]
    · rw [Pi.single_eq_same]
    · intro z _ hz; rw [Pi.single_eq_of_ne hz, inner_zero_right]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h]
  rw [Finset.sum_comm]
  have h2 : ∀ y : T3 N, ∑ a, ∑ n : Fin 3,
      ⟪fr a, (![qi, qj, qk] : Fin 3 → ℍ[ℝ]) n * qt (W y)⟫_ℝ ^ 2 = 3 := by
    intro y
    rw [Finset.sum_comm]
    simp_rw [fr_sum, norm_mul, norm_qt, norm_unit]
    simp
  simp_rw [h2]
  simp [ZMod.card]; ring

/-- The centre flip `W ↦ -W` kills the mean of the total spin. -/
theorem mean_zero (β : ℝ) (v : ℍ[ℝ]) :
    ∫ W : T3 N → S2, tot N v (fun y => qt (W y)) * cw β qt W ∂(Measure.pi fun _ => sig) = 0 := by
  obtain ⟨c, hc⟩ := exists_qt (q := -1) (by simp)
  have mp : MeasurePreserving (fun (W : T3 N → S2) (y : T3 N) => c * W y)
      (Measure.pi fun _ => sig) (Measure.pi fun _ => sig) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_mul_left sig c
  have h := integral_map (μ := Measure.pi fun _ : T3 N => sig) mp.measurable.aemeasurable
    (f := fun W : T3 N → S2 => tot N v (fun y => qt (W y)) * cw β qt W)
    (by
      refine Measurable.aestronglyMeasurable (Measurable.mul ?_ (measurable_cw
        continuous_qt.measurable))
      simp_rw [tot_apply]
      have := continuous_qt.measurable
      fun_prop)
  rw [mp.map_eq] at h
  have e : ∀ W : T3 N → S2, tot N v (fun y => qt (c * W y)) * cw β qt (fun y => c * W y) =
      -(tot N v (fun y => qt (W y)) * cw β qt W) := by
    intro W
    have e1 : cw β qt (fun y => c * W y) = cw β qt W := by
      unfold cw; simp_rw [qt_mul, hc, neg_mul, one_mul, inner_neg_neg]
    rw [e1, tot_apply, tot_apply]
    simp_rw [qt_mul, hc, neg_mul, one_mul, inner_neg_right, Finset.sum_neg_distrib]
    ring
  simp_rw [e, integral_neg] at h
  linarith

/-- **The conditional Poincaré constant is at least `N³/6`.** -/
theorem condPoincare_slab {β : ℝ} (hβ : 27 / 2 ≤ β) {m : ℕ} (hm : 1 ≤ m) (hN : N = 2 * (m + 1))
    {C : ℝ} (hC : CondPoincare β (tl T N) (fun _ => 1) C) : (N : ℝ) ^ 3 / 6 ≤ C := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨2 * m + 1, by omega⟩
  have hβ0 : 0 < β := by linarith
  have mq : Measurable qt := continuous_qt.measurable
  set P : Measure (T3 (k + 1) → S2) := Measure.pi fun _ => sig with hP
  set Z := ∫ W, cw β qt W ∂P with hZ
  have hZ0 : 0 < Z := by
    have hi : Integrable (cw β qt) P := by
      simpa using int_cw (μ := sig) (N := k + 1) (F := fun _ => 1) (b := 1) hβ0.le mq norm_qt
        measurable_const (by simp)
    refine (integral_pos_iff_support_of_nonneg (fun W => (cw_pos W).le) hi).2 ?_
    have : Function.support (cw β qt : (T3 (k + 1) → S2) → ℝ) = Set.univ := by
      ext W; simp [(cw_pos W).ne']
    rw [this]; simp [hP]
  have lro := long_range_order (μ := sig) (k := k) hβ0 mq norm_qt hm hN
  rw [Quaternion.finrank_eq_four] at lro
  have bd : ∀ (a : Fin 4) (W : T3 (k + 1) → S2), |tot (k + 1) (fr a) (fun y => qt (W y)) ^ 2| ≤
      (∑ _y : T3 (k + 1), ‖fr a‖) ^ 2 := by
    intro a W
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [tot_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun y _ => abs_inner_qt_le _ _)
  have mt : ∀ a : Fin 4, Measurable fun W : T3 (k + 1) → S2 =>
      tot (k + 1) (fr a) (fun y => qt (W y)) ^ 2 := by
    intro a; simp_rw [tot_apply]; fun_prop
  have i1 : ∀ a : Fin 4, Integrable (fun W : T3 (k + 1) → S2 =>
      tot (k + 1) (fr a) (fun y => qt (W y)) ^ 2 * cw β qt W) P := fun a =>
    int_cw hβ0.le mq norm_qt (mt a) (bd a)
  -- the second moments
  have sum2 : ∑ a, ∫ W, tot (k + 1) (fr a) (fun y => qt (W y)) ^ 2 * cw β qt W ∂P =
      ∫ W, ‖∑ y, qt (W y)‖ ^ 2 * cw β qt W ∂P := by
    rw [← integral_finsetSum _ fun a _ => i1 a]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    simp only []
    rw [← Finset.sum_mul]
    congr 1
    rw [← fr_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [tot_apply, inner_sum]
  -- the energies
  have i2 : ∀ a : Fin 4, Integrable (fun W : T3 (k + 1) → S2 =>
      gradSq (fun q => tot (k + 1) (fr a) q) W * cw β qt W) P := by
    intro a
    have e : ∀ W : T3 (k + 1) → S2, gradSq (fun q => tot (k + 1) (fr a) q) W =
        ∑ y, ∑ n : Fin 3, ⟪fr a, (![qi, qj, qk] : Fin 3 → ℍ[ℝ]) n * qt (W y)⟫_ℝ ^ 2 := by
      intro W
      unfold gradSq
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun n _ => ?_
      rw [ContinuousLinearMap.fderiv, tot_apply, Finset.sum_eq_single y]
      · rw [Pi.single_eq_same]
      · intro z _ hz; rw [Pi.single_eq_of_ne hz, inner_zero_right]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [e]
    refine int_cw (b := ∑ _y : T3 (k + 1), ∑ _n : Fin 3, ‖fr a‖ ^ 2) hβ0.le mq norm_qt ?_ ?_
    · have c1 : ∀ n : Fin 3, Measurable fun q : ℍ[ℝ] =>
          ⟪fr a, (![qi, qj, qk] : Fin 3 → ℍ[ℝ]) n * q⟫_ℝ ^ 2 := fun n =>
        (Continuous.measurable (by fun_prop))
      exact Finset.measurable_sum _ fun y _ => Finset.measurable_sum _ fun n _ =>
        (c1 n).comp (mq.comp (measurable_pi_apply y))
    · intro W
      rw [abs_of_nonneg (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun n _ => sq_nonneg _)]
      refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun n _ => ?_
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have := abs_real_inner_le_norm (fr a) ((![qi, qj, qk] : Fin 3 → ℍ[ℝ]) n * qt (W y))
      rwa [norm_mul, norm_unit, norm_qt, mul_one, mul_one] at this
  have sumG : ∑ a, ∫ W, gradSq (fun q => tot (k + 1) (fr a) q) W * cw β qt W ∂P =
      3 * ((k + 1 : ℕ) : ℝ) ^ 3 * Z := by
    rw [← integral_finsetSum _ fun a _ => i2 a, hZ, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    simp only []
    rw [← Finset.sum_mul, gradSq_tot]
  -- apply the inequality to the four components
  have use : ∀ a : Fin 4, ∫ W, tot (k + 1) (fr a) (fun y => qt (W y)) ^ 2 * cw β qt W ∂P ≤
      C * ∫ W, gradSq (fun q => tot (k + 1) (fr a) q) W * cw β qt W ∂P := by
    intro a
    have h := hC (fun q => tot (k + 1) (fr a) q) (tot (k + 1) (fr a)).contDiff
    rw [condE_slab, condE_slab, condE_slab, mean_zero, zero_div] at h
    rw [← hP, ← hZ] at h
    rw [zero_pow two_ne_zero, sub_zero, ← mul_div_assoc] at h
    exact (div_le_div_iff_of_pos_right hZ0).1 h
  have tot' := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => use a
  rw [sum2, ← Finset.mul_sum, sumG] at tot'
  have hn : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos k)
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 27 * ((4 : ℕ) : ℝ) / (16 * β) := by
    have : 27 * ((4 : ℕ) : ℝ) / (16 * β) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; push_cast; linarith
    linarith
  have h3 : 1 / 2 * ((k + 1 : ℕ) : ℝ) ^ 6 * Z ≤ C * (3 * ((k + 1 : ℕ) : ℝ) ^ 3 * Z) := by
    refine le_trans ?_ (lro.trans tot')
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhalf (by positivity)) hZ0.le
  have hp : 0 < 3 * ((k + 1 : ℕ) : ℝ) ^ 3 * Z := by positivity
  refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) h3) hp
  ring

end slab

/-! ## No uniform constant -/

/-- One constant for every torus, every set of free links and every frozen configuration. Every
single-scale criterion whose hypothesis survives conditioning (Bakry-Émery with a pointwise Hessian
bound, Dobrushin, Otto-Reznikoff with worst-case boundary) proves this statement. -/
def UniformPoincare (β C : ℝ) : Prop :=
  ∀ (T N : ℕ) [NeZero T] [NeZero N] (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (ι : Λ → Link (TN T N)) (_ : Function.Injective ι) (ζ : GaugeConfig UGroup.su2 (TN T N)),
    CondPoincare β ι ζ C

/-- **Obstruction.** For `β ≥ 27/2` no constant works. -/
theorem not_uniformPoincare {β : ℝ} (hβ : 27 / 2 ≤ β) (C : ℝ) : ¬ UniformPoincare β C := by
  intro h
  obtain ⟨m, hm⟩ := exists_nat_gt (6 * C)
  haveI : NeZero (2 * (m + 1 + 1)) := ⟨by omega⟩
  have := condPoincare_slab (T := 1) (N := 2 * (m + 1 + 1)) hβ (m := m + 1) (by omega) rfl
    (h 1 _ (T3 (2 * (m + 1 + 1))) (tl 1 _) tl_injective fun _ => 1)
  have h1 : (m : ℝ) ≤ ((2 * (m + 1 + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have h2 : (1 : ℝ) ≤ ((2 * (m + 1 + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have h3 : ((2 * (m + 1 + 1) : ℕ) : ℝ) ≤ ((2 * (m + 1 + 1) : ℕ) : ℝ) ^ 3 :=
    le_self_pow₀ h2 (by norm_num)
  linarith

end YangMills.TrackPF

#print axioms YangMills.TrackPF.condPoincare_slab
#print axioms YangMills.TrackPF.not_uniformPoincare
