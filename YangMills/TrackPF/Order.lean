import YangMills.TrackPF.Infrared
import YangMills.TrackPF.Modes

/-!
# Track PF: long-range order on the three-dimensional cube

`long_range_order`: for unit spins `φ (σ x) ∈ E` with the ferromagnetic weight
`exp(β Σ_{x,d} ⟨φ σ_x, φ σ_{x+d}⟩)` on `(ℤ/N)³`, `N = 2(m+1) ≥ 4`,
`E |Σ_x φ σ_x|² ≥ (1 - 27 dim E / (16 β)) N⁶`. No symmetry of the single-spin measure is used.
This is the theorem of Fröhlich, Simon and Spencer with crude constants.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace YangMills.TrackPF

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {β : ℝ} {φ : S → E}

/-- The ferromagnetic weight on the cube. -/
def cw {N : ℕ} [NeZero N] (β : ℝ) (φ : S → E) (σ : T3 N → S) : ℝ :=
  Real.exp (β * ∑ x, ∑ d, ⟪φ (σ x), φ (σ (x + Pi.single d 1))⟫_ℝ)

/-- Direction `d` first. -/
def dir (k : ℕ) (d : Fin 3) : T3 (k + 1) ≃ Fin (k + 1) × (Fin 2 → ZMod (k + 1)) :=
  (Fin.insertNthEquiv (fun _ : Fin 3 => ZMod (k + 1)) d).symm.trans
    (Equiv.prodCongr (ZMod.finEquiv (k + 1)).symm.toEquiv (Equiv.refl _))

theorem dir_apply (d : Fin 3) (x : T3 (k + 1)) :
    dir k d x = ((ZMod.finEquiv (k + 1)).symm (x d), fun j => x (d.succAbove j)) := rfl

theorem dir_symm_same (d : Fin 3) (i : Fin (k + 1)) (y : Fin 2 → ZMod (k + 1)) :
    (dir k d).symm (i, y) d = ZMod.finEquiv (k + 1) i := by
  simp [dir, Fin.insertNthEquiv]

theorem dir_symm_above (d : Fin 3) (i : Fin (k + 1)) (y : Fin 2 → ZMod (k + 1)) (j : Fin 2) :
    (dir k d).symm (i, y) (d.succAbove j) = y j := by
  simp [dir, Fin.insertNthEquiv]

theorem nx_dir (d : Fin 3) (x : T3 (k + 1)) : nx (dir k d) x = x + Pi.single d 1 := by
  unfold nx
  rw [Equiv.symm_apply_eq, dir_apply, dir_apply]
  ext1
  · simp
  · funext j; simp

theorem dir_symm_shift (d : Fin 3) (i : Fin (k + 1)) (y : Fin 2 → ZMod (k + 1)) (j : Fin 2) :
    (dir k d).symm (i, y) + Pi.single (d.succAbove j) 1 =
      (dir k d).symm (i, y + Pi.single j 1) := by
  funext l
  rcases Fin.eq_self_or_eq_succAbove d l with rfl | ⟨j', rfl⟩
  · rw [Pi.add_apply, dir_symm_same, dir_symm_same,
      Pi.single_eq_of_ne (Fin.succAbove_ne l j).symm, add_zero]
  · rw [Pi.add_apply, dir_symm_above, dir_symm_above, Pi.add_apply]
    congr 1
    by_cases h : j' = j
    · subst h; simp
    · rw [Pi.single_eq_of_ne h,
        Pi.single_eq_of_ne fun h' => h (Fin.succAbove_right_injective h')]

/-- The weight inside a slice. -/
def sw (β : ℝ) (φ : S → E) (s : (Fin 2 → ZMod (k + 1)) → S) : ℝ :=
  Real.exp (β * ∑ y, ∑ j, ⟪φ (s y), φ (s (y + Pi.single j 1))⟫_ℝ)

theorem cw_eq_wt (d : Fin 3) (σ : T3 (k + 1) → S) :
    cw β φ σ = wt β φ (sw β φ) (dir k d) σ := by
  unfold cw wt sw
  rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, ← mul_add]
  congr 2
  simp_rw [Fin.sum_univ_succAbove _ d, nx_dir]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [← (dir k d).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [dir_symm_shift]

theorem cw_pos {N : ℕ} [NeZero N] (σ : T3 N → S) : 0 < cw β φ σ := Real.exp_pos _

theorem measurable_cw {N : ℕ} [NeZero N] (hφ : Measurable φ) :
    Measurable (cw β φ : (T3 N → S) → ℝ) := by unfold cw; fun_prop

theorem cw_le {N : ℕ} [NeZero N] (hβ : 0 ≤ β) (h1 : ∀ s, ‖φ s‖ = 1) (σ : T3 N → S) :
    cw β φ σ ≤ Real.exp (β * ∑ _x : T3 N, ∑ _d : Fin 3, (1 : ℝ)) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum fun d _ => (le_abs_self _).trans (abs_inner_le h1 _ _)) hβ)

/-- Bounded observables are integrable against the weight. -/
theorem int_cw {N : ℕ} [NeZero N] (hβ : 0 ≤ β) (hφ : Measurable φ) (h1 : ∀ s, ‖φ s‖ = 1)
    {F : (T3 N → S) → ℝ} {b : ℝ} (hF : Measurable F) (hb : ∀ σ, |F σ| ≤ b) :
    Integrable (fun σ => F σ * cw β φ σ) (Measure.pi fun _ => μ) := by
  refine Integrable.of_bound (hF.mul (measurable_cw hφ)).aestronglyMeasurable
    (b * Real.exp (β * ∑ _x : T3 N, ∑ _d : Fin 3, (1 : ℝ))) (Filter.Eventually.of_forall fun σ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cw_pos σ)]
  exact mul_le_mul (hb σ) (cw_le hβ h1 σ) (cw_pos σ).le ((abs_nonneg _).trans (hb σ))

/-- One component of the spin field. -/
def cmp {N : ℕ} (φ : S → E) (v : E) (σ : T3 N → S) (x : T3 N) : ℝ := ⟪v, φ (σ x)⟫_ℝ

theorem amp_bound {N : ℕ} [NeZero N] (h1 : ∀ s, ‖φ s‖ = 1) {v : E} (hv : ‖v‖ = 1)
    (σ : T3 N → S) (p : T3 N) : ‖amp (cmp φ v σ) p‖ ≤ (N : ℝ) ^ 3 := by
  unfold amp
  calc _ ≤ ∑ x : T3 N, ‖ch p x * ((cmp φ v σ x : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _x : T3 N, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
        rw [norm_mul, norm_ch, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have := abs_real_inner_le_norm v (φ (σ x))
        rwa [hv, h1, one_mul] at this
    _ = _ := by simp [ZMod.card]

theorem measurable_amp {N : ℕ} [NeZero N] (hφ : Measurable φ) (v : E) (p : T3 N) :
    Measurable fun σ : T3 N → S => ‖amp (cmp φ v σ) p‖ ^ 2 := by
  unfold amp cmp
  refine (Measurable.norm (Finset.measurable_sum _ fun x _ => ?_)).pow_const 2
  exact measurable_const.mul (Complex.measurable_ofReal.comp (by fun_prop))

/-- Summation by parts: the difference in direction `d` multiplies the mode by `1 - conj χ`. -/
theorem lin_amp (v : E) (d : Fin 3) (p : T3 (k + 1)) (σ : T3 (k + 1) → S) :
    ‖1 - (ZMod.stdAddChar (p d) : ℂ)‖ ^ 2 * ‖amp (cmp φ v σ) p‖ ^ 2 =
      lin φ (dir k d) (fun x => (ch p x).re • v) σ ^ 2 +
        lin φ (dir k d) (fun x => (ch p x).im • v) σ ^ 2 := by
  have h : (((lin φ (dir k d) (fun x => (ch p x).re • v) σ : ℝ) : ℂ) +
      ((lin φ (dir k d) (fun x => (ch p x).im • v) σ : ℝ) : ℂ) * Complex.I) =
      (1 - (starRingEnd ℂ) (ZMod.stdAddChar (p d) : ℂ)) * amp (cmp φ v σ) p := by
    have e : ∑ x : T3 (k + 1), ch p x * ((cmp φ v σ (x + Pi.single d 1) : ℝ) : ℂ) =
        (starRingEnd ℂ) (ZMod.stdAddChar (p d) : ℂ) * amp (cmp φ v σ) p := by
      unfold amp
      rw [Finset.mul_sum, ← (Equiv.subRight (Pi.single d (1 : ZMod (k + 1)))).sum_comp]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Equiv.subRight_apply, sub_add_cancel]
      rw [sub_eq_add_neg, ch_add, ch_neg, ch_single]; ring
    rw [sub_mul, one_mul, ← e]
    unfold lin amp
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [nx_dir]
    simp only [inner_smul_left, inner_sub_right, cmp, RCLike.conj_to_real]
    push_cast
    conv_rhs => rw [← Complex.re_add_im (ch p x)]
    ring
  have h2 := congrArg (fun z : ℂ => ‖z‖ ^ 2) h
  simp only [norm_mul, mul_pow] at h2
  rw [← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj] at h2
  rw [← h2, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

/-- The infrared bound for one mode and one component. -/
theorem mode_bound (hβ : 0 < β) (hφ : Measurable φ) (h1 : ∀ s, ‖φ s‖ = 1) {m : ℕ} (hm : 1 ≤ m)
    (hk : k + 1 = 2 * (m + 1)) {v : E} (hv : ‖v‖ = 1) (p : T3 (k + 1)) (hp : p ≠ 0) :
    ∫ σ, ‖amp (cmp φ v σ) p‖ ^ 2 * cw β φ σ ∂(Measure.pi fun _ => μ) ≤
      ((k + 1 : ℕ) : ℝ) ^ 5 / (16 * β) * (1 / (sz p : ℝ) ^ 2) *
        ∫ σ, cw β φ σ ∂(Measure.pi fun _ : T3 (k + 1) => μ) := by
  obtain ⟨d, hd⟩ := sz_attained p
  set Z := ∫ σ, cw β φ σ ∂(Measure.pi fun _ : T3 (k + 1) => μ) with hZ
  have hZ0 : 0 ≤ Z := integral_nonneg fun σ => (cw_pos σ).le
  have msw : Measurable (sw β φ : ((Fin 2 → ZMod (k + 1)) → S) → ℝ) := by unfold sw; fun_prop
  have bsw : ∀ s : (Fin 2 → ZMod (k + 1)) → S, sw β φ s ≤
      Real.exp (β * ∑ _y : Fin 2 → ZMod (k + 1), ∑ _j : Fin 2, (1 : ℝ)) := fun s =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
      Finset.sum_le_sum fun d _ => (le_abs_self _).trans (abs_inner_le h1 _ _)) hβ.le)
  have ir : ∀ h : T3 (k + 1) → E, ∫ σ, lin φ (dir k d) h σ ^ 2 * cw β φ σ ∂(Measure.pi fun _ => μ) ≤
      (1 / β * ∑ x, ‖h x‖ ^ 2) * Z := by
    intro h
    have := infrared (μ := μ) hβ hφ h1 msw (fun s => (Real.exp_pos _).le) bsw (dir k d) hm hk h
    simp_rw [← cw_eq_wt] at this
    exact this
  have lb : ∀ (g : T3 (k + 1) → E) (σ : T3 (k + 1) → S), |lin φ (dir k d) g σ ^ 2| ≤
      (∑ x, ‖g x‖ * 2) ^ 2 := by
    intro g σ
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_sub_le _ _).trans ?_
    rw [h1, h1]; norm_num
  have i : ∀ g : T3 (k + 1) → E, Integrable (fun σ => lin φ (dir k d) g σ ^ 2 * cw β φ σ)
      (Measure.pi fun _ => μ) := fun g =>
    int_cw hβ.le hφ h1 ((measurable_lin hφ _ g).pow_const 2) (lb g)
  have hs : ∑ x : T3 (k + 1), ‖(ch p x).re • v‖ ^ 2 + ∑ x : T3 (k + 1), ‖(ch p x).im • v‖ ^ 2 =
      ((k + 1 : ℕ) : ℝ) ^ 3 := by
    rw [← Finset.sum_add_distrib]
    calc _ = ∑ _x : T3 (k + 1), (1 : ℝ) := Finset.sum_congr rfl fun x _ => by
          rw [norm_smul, norm_smul, hv, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
            sq_abs, sq_abs]
          have := norm_ch p x
          have h2 : ‖ch p x‖ ^ 2 = 1 := by rw [this, one_pow]
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
          linarith
      _ = _ := by simp [ZMod.card]
  set A := ∫ σ, ‖amp (cmp φ v σ) p‖ ^ 2 * cw β φ σ ∂(Measure.pi fun _ : T3 (k + 1) => μ) with hA
  have hA0 : 0 ≤ A := integral_nonneg fun σ => mul_nonneg (sq_nonneg _) (cw_pos σ).le
  have main : ‖1 - (ZMod.stdAddChar (p d) : ℂ)‖ ^ 2 * A ≤ (1 / β * ((k + 1 : ℕ) : ℝ) ^ 3) * Z := by
    rw [hA, ← integral_const_mul]
    have e : ∀ σ : T3 (k + 1) → S, ‖1 - (ZMod.stdAddChar (p d) : ℂ)‖ ^ 2 *
        (‖amp (cmp φ v σ) p‖ ^ 2 * cw β φ σ) =
        lin φ (dir k d) (fun x => (ch p x).re • v) σ ^ 2 * cw β φ σ +
          lin φ (dir k d) (fun x => (ch p x).im • v) σ ^ 2 * cw β φ σ := by
      intro σ; rw [← mul_assoc, lin_amp, add_mul]
    simp_rw [e]
    rw [integral_add (i _) (i _)]
    refine (add_le_add (ir _) (ir _)).trans (le_of_eq ?_)
    rw [← add_mul, ← mul_add, hs]
  have c := one_sub_char (p d)
  have hsz : (0 : ℝ) < sz p := Nat.cast_pos.2 (sz_pos hp)
  have hN0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos k)
  rw [← hd] at c
  have m2 := (mul_le_mul_of_nonneg_right c hA0).trans main
  have hq : 0 < 16 * (sz p : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
  refine le_of_mul_le_mul_left (m2.trans (le_of_eq ?_)) hq
  field_simp

/-- **Long-range order.** -/
theorem long_range_order (hβ : 0 < β) (hφ : Measurable φ) (h1 : ∀ s, ‖φ s‖ = 1) {m : ℕ}
    (hm : 1 ≤ m) (hk : k + 1 = 2 * (m + 1)) :
    (1 - 27 * Module.finrank ℝ E / (16 * β)) * ((k + 1 : ℕ) : ℝ) ^ 6 *
        ∫ σ, cw β φ σ ∂(Measure.pi fun _ : T3 (k + 1) => μ) ≤
      ∫ σ, ‖∑ x, φ (σ x)‖ ^ 2 * cw β φ σ ∂(Measure.pi fun _ : T3 (k + 1) => μ) := by
  classical
  set Z := ∫ σ, cw β φ σ ∂(Measure.pi fun _ : T3 (k + 1) => μ) with hZ
  have hZ0 : 0 ≤ Z := integral_nonneg fun σ => (cw_pos σ).le
  have hN0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos k)
  let b := stdOrthonormalBasis ℝ E
  let D := Module.finrank ℝ E
  have hb : ∀ a, ‖b a‖ = 1 := fun a => b.orthonormal.1 a
  let I : Fin D → T3 (k + 1) → ℝ := fun a p =>
    ∫ σ, ‖amp (cmp φ (b a) σ) p‖ ^ 2 * cw β φ σ ∂(Measure.pi fun _ : T3 (k + 1) => μ)
  have i : ∀ a p, Integrable (fun σ => ‖amp (cmp φ (b a) σ) p‖ ^ 2 * cw β φ σ)
      (Measure.pi fun _ : T3 (k + 1) => μ) := fun a p =>
    int_cw (b := (((k + 1 : ℕ) : ℝ) ^ 3) ^ 2) hβ.le hφ h1 (measurable_amp hφ _ p) fun σ => by
      rw [abs_pow, abs_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (amp_bound h1 (hb a) σ p) 2
  -- the sum rule
  have total : ∑ a, ∑ p, I a p = ((k + 1 : ℕ) : ℝ) ^ 6 * Z := by
    simp only [I]
    simp_rw [← integral_finsetSum _ fun p _ => i _ p]
    rw [← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun p _ => i a p, hZ,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
    simp only []
    simp_rw [← Finset.sum_mul, parseval, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    have : ∀ x, ∑ a, cmp φ (b a) σ x ^ 2 = 1 := fun x => by
      unfold cmp; rw [b.sum_sq_inner_right, h1, one_pow]
    simp_rw [this]
    simp [ZMod.card]; ring
  -- the zero mode
  have zero : ∑ a, I a 0 = ∫ σ, ‖∑ x, φ (σ x)‖ ^ 2 * cw β φ σ ∂(Measure.pi fun _ : T3 (k + 1) => μ) := by
    simp only [I]
    rw [← integral_finsetSum _ fun a _ => i a 0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
    simp only []
    rw [← Finset.sum_mul]
    congr 1
    rw [← b.sum_sq_inner_right]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold amp cmp
    simp_rw [ch_zero_left, one_mul]
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs, inner_sum]
  -- the other modes
  have rest : ∀ a, ∑ p, I a p ≤ I a 0 + 27 / (16 * β) * ((k + 1 : ℕ) : ℝ) ^ 6 * Z := by
    intro a
    have hb' : ∀ p, I a p ≤ (if p = 0 then I a 0 else 0) +
        ((k + 1 : ℕ) : ℝ) ^ 5 / (16 * β) * Z * (if p = 0 then 0 else 1 / (sz p : ℝ) ^ 2) := by
      intro p
      split_ifs with hp
      · subst hp; simp
      · have := mode_bound (μ := μ) hβ hφ h1 hm hk (hb a) p hp
        rw [zero_add]
        refine this.trans (le_of_eq ?_)
        ring
    refine (Finset.sum_le_sum fun p _ => hb' p).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ (0 : T3 (k + 1))]
    simp only [Finset.mem_univ, if_true]
    have h27 := lattice_sum (N := k + 1)
    have : ((k + 1 : ℕ) : ℝ) ^ 5 / (16 * β) * Z * ∑ p : T3 (k + 1), (if p = 0 then (0 : ℝ) else 1 / (sz p : ℝ) ^ 2)
        ≤ ((k + 1 : ℕ) : ℝ) ^ 5 / (16 * β) * Z * (27 * ((k + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left h27 (by positivity)
    have e : ((k + 1 : ℕ) : ℝ) ^ 5 / (16 * β) * Z * (27 * ((k + 1 : ℕ) : ℝ)) = 27 / (16 * β) * ((k + 1 : ℕ) : ℝ) ^ 6 * Z := by ring
    linarith
  have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => rest a
  rw [total, Finset.sum_add_distrib, zero] at this
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have e : (1 - 27 * (Module.finrank ℝ E : ℝ) / (16 * β)) * ((k + 1 : ℕ) : ℝ) ^ 6 * Z =
      ((k + 1 : ℕ) : ℝ) ^ 6 * Z - (D : ℝ) * (27 / (16 * β) * ((k + 1 : ℕ) : ℝ) ^ 6 * Z) := by
    simp only [D]; ring
  rw [e]; linarith

end YangMills.TrackPF
