import MassGap.FluxSectorsMix
import MassGap.FluxSectorsRule

/-! # `LocalDecay` from sectors with a core

`localDecay_of_core`: for a published family, sectors with the same local rule and a set `G` of
configurations (the core) give `LocalDecay`, from

* `CoreBox`: the finite-box condition in each sector (as `BoxCondition`). **Open.**
* `CoreSmooth`: the ultraviolet clause (as `SmoothInBoxes`). **Open.**
* `CoreReached`: a statement about configurations only, no measure: each configuration of the core is
  joined inside its sector, by a number of cell changes polynomial in the period, to a reference
  configuration, and the references agree on a cube of a quarter period.
* `CoreRare`: at fixed period, as the spacing tends to zero, the complement of the core has probability
  smaller than every power of the inverse sup norm of a word. An ultraviolet statement.

`SectorsInvisible` is not assumed. That local means agree between sectors follows from `CoreBox`
(`means_agree`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Filter Finset Function
open YangMills.Transfer
open scoped ComplexConjugate InnerProductSpace Topology

variable {g : GaugeGroup}

/-! ## Algebra of a mixture with a small part left out -/

theorem cov_identity {J : Type*} (A : Finset J) (s a b : J → ℂ) :
    ∑ i ∈ A, ∑ j ∈ A, s i * s j * ((a i - a j) * (b i - b j)) =
      2 * ((∑ i ∈ A, s i) * (∑ i ∈ A, s i * (a i * b i)) -
        (∑ i ∈ A, s i * a i) * ∑ i ∈ A, s i * b i) := by
  have e : ∀ i j, s i * s j * ((a i - a j) * (b i - b j)) =
      (s i * (a i * b i)) * s j + s i * (s j * (a j * b j)) -
        (s i * a i) * (s j * b j) - (s i * b i) * (s j * a j) := fun i j => by ring
  simp_rw [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  ring

/-- The connected value of a mixture is the mean of the connected values, up to the part left out
(`e`) and the spread of the one-point values (`θ`). -/
theorem mixture_error {J : Type*} (A : Finset J) {s mA mB : J → ℝ} {q a b : J → ℂ} {P x : ℂ}
    {e ζ θ B : ℝ} (hs : ∀ j ∈ A, 0 ≤ s j) (hsum : ∑ j ∈ A, s j = 1 - ζ) (h0 : 0 ≤ ζ) (h1 : ζ ≤ e)
    (he : e ≤ 1) (hθ : 0 ≤ θ) (hP : ‖P - ∑ j ∈ A, (s j : ℂ) * q j‖ ≤ e)
    (hxa : ‖x - ∑ j ∈ A, (s j : ℂ) * a j‖ ≤ e) (hxb : ‖x - ∑ j ∈ A, (s j : ℂ) * b j‖ ≤ e)
    (ha : ∀ j ∈ A, ‖a j‖ ^ 2 ≤ mA j) (hb : ∀ j ∈ A, ‖b j‖ ^ 2 ≤ mB j)
    (haa : ∀ i ∈ A, ∀ j ∈ A, ‖a i - a j‖ ^ 2 ≤ θ * (mA i + mA j))
    (hbb : ∀ i ∈ A, ∀ j ∈ A, ‖b i - b j‖ ^ 2 ≤ θ * (mB i + mB j))
    (hA : ∑ j ∈ A, s j * mA j ≤ B) (hB : ∑ j ∈ A, s j * mB j ≤ B) :
    ‖P - conj x * x‖ ≤ ∑ j ∈ A, s j * ‖q j - conj (a j) * b j‖ + e * (4 + 3 * B) + θ * B := by
  set ā := ∑ j ∈ A, (s j : ℂ) * a j with hā
  set b' := ∑ j ∈ A, (s j : ℂ) * b j with hb'
  have he0 : 0 ≤ e := h0.trans h1
  have hs1 : ∑ j ∈ A, s j ≤ 1 := by linarith
  have ns : ∀ j ∈ A, ‖(s j : ℂ)‖ = s j := fun j hj => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hs j hj)]
  have one : ∀ (c : J → ℂ) (m : J → ℝ), (∀ j ∈ A, ‖c j‖ ^ 2 ≤ m j) → ∑ j ∈ A, s j * m j ≤ B →
      ‖∑ j ∈ A, (s j : ℂ) * c j‖ ≤ (1 + B) / 2 := fun c m hc hm => by
    refine (norm_sum_le _ _).trans ?_
    have h2 : ∀ j ∈ A, ‖(s j : ℂ) * c j‖ ≤ (s j + s j * m j) / 2 := fun j hj => by
      rw [norm_mul, ns j hj]
      have h3 : ‖c j‖ ≤ (1 + m j) / 2 := by nlinarith [hc j hj, sq_nonneg (‖c j‖ - 1)]
      calc _ ≤ s j * ((1 + m j) / 2) := mul_le_mul_of_nonneg_left h3 (hs j hj)
        _ = _ := by ring
    refine (sum_le_sum h2).trans ?_
    rw [← sum_div, sum_add_distrib]
    linarith
  have na := one a mA ha hA
  have nb := one b mB hb hB
  have hB0 : 0 ≤ B := (sum_nonneg fun j hj => mul_nonneg (hs j hj)
    ((sq_nonneg _).trans (ha j hj))).trans hA
  have cs : ∀ j ∈ A, ‖conj (a j) * b j‖ ≤ (mA j + mB j) / 2 := fun j hj => by
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [ha j hj, hb j hj, sq_nonneg (‖a j‖ - ‖b j‖)]
  -- the four pieces
  set m := ∑ j ∈ A, (s j : ℂ) * (conj (a j) * b j) with hm
  have hmn : ‖m‖ ≤ B := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j hj => ?_).trans
      (?_ : ∑ j ∈ A, (s j * mA j + s j * mB j) / 2 ≤ B))
    · rw [norm_mul, ns j hj]
      exact (mul_le_mul_of_nonneg_left (cs j hj) (hs j hj)).trans_eq (by ring)
    · rw [← sum_div, sum_add_distrib]; linarith
  have d2 : ‖∑ j ∈ A, (s j : ℂ) * (q j - conj (a j) * b j)‖ ≤
      ∑ j ∈ A, s j * ‖q j - conj (a j) * b j‖ :=
    (norm_sum_le _ _).trans (sum_le_sum fun j hj => by rw [norm_mul, ns j hj])
  have hac : conj ā = ∑ j ∈ A, (s j : ℂ) * conj (a j) := by
    rw [hā, map_sum]; exact sum_congr rfl fun j _ => by rw [map_mul, Complex.conj_ofReal]
  have d3 : ‖((1 - ζ : ℝ) : ℂ) * m - conj ā * b'‖ ≤ θ * B := by
    have id := cov_identity A (fun j => (s j : ℂ)) (fun j => conj (a j)) b
    rw [← hac, ← hm, ← hb', show ∑ j ∈ A, (s j : ℂ) = ((1 - ζ : ℝ) : ℂ) by
      rw [← hsum]; push_cast; rfl] at id
    have h2 : ‖∑ i ∈ A, ∑ j ∈ A, (s i : ℂ) * s j * ((conj (a i) - conj (a j)) * (b i - b j))‖ ≤
        2 * (θ * B) := by
      have t : ∀ i ∈ A, ∀ j ∈ A, ‖(s i : ℂ) * s j * ((conj (a i) - conj (a j)) * (b i - b j))‖ ≤
          θ / 2 * ((s i * mA i + s i * mB i) * s j + s i * (s j * mA j + s j * mB j)) :=
        fun i hi j hj => by
          rw [norm_mul, norm_mul, norm_mul, ns i hi, ns j hj, ← map_sub, RCLike.norm_conj]
          have h3 : ‖a i - a j‖ * ‖b i - b j‖ ≤ θ / 2 * (mA i + mA j + (mB i + mB j)) := by
            nlinarith [haa i hi j hj, hbb i hi j hj, sq_nonneg (‖a i - a j‖ - ‖b i - b j‖)]
          exact (mul_le_mul_of_nonneg_left h3 (mul_nonneg (hs i hi) (hs j hj))).trans_eq (by ring)
      refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi => (norm_sum_le _ _).trans
        (sum_le_sum (t i hi))).trans ?_)
      simp_rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_mul, sum_add_distrib]
      have hS0 : 0 ≤ ∑ j ∈ A, s j := sum_nonneg hs
      have hAB0 : 0 ≤ ∑ j ∈ A, s j * mA j + ∑ j ∈ A, s j * mB j := add_nonneg
        (sum_nonneg fun j hj => mul_nonneg (hs j hj) ((sq_nonneg _).trans (ha j hj)))
        (sum_nonneg fun j hj => mul_nonneg (hs j hj) ((sq_nonneg _).trans (hb j hj)))
      have h4 : (∑ j ∈ A, s j * mA j + ∑ j ∈ A, s j * mB j) * ∑ j ∈ A, s j ≤ 2 * B := by
        calc _ ≤ (∑ j ∈ A, s j * mA j + ∑ j ∈ A, s j * mB j) * 1 :=
              mul_le_mul_of_nonneg_left hs1 hAB0
          _ ≤ _ := by linarith
      calc _ = θ / 2 * (2 * ((∑ j ∈ A, s j * mA j + ∑ j ∈ A, s j * mB j) * ∑ j ∈ A, s j)) := by ring
        _ ≤ θ / 2 * (2 * (2 * B)) := by gcongr
        _ = _ := by ring
    rw [id, norm_mul, Complex.norm_ofNat] at h2
    linarith
  have d4 : ‖conj ā * b' - conj x * x‖ ≤ e * (2 + B) := by
    have e1 : conj ā * b' - conj x * x = conj (ā - x) * b' + conj x * (b' - x) := by
      rw [map_sub]; ring
    have h2 : ‖ā - x‖ ≤ e := by rw [norm_sub_rev]; exact hxa
    have h3 : ‖b' - x‖ ≤ e := by rw [norm_sub_rev]; exact hxb
    have h4 : ‖x‖ ≤ e + (1 + B) / 2 := by
      calc ‖x‖ = ‖ā - (ā - x)‖ := by congr 1; ring
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
    calc _ ≤ e * ((1 + B) / 2) + (e + (1 + B) / 2) * e := by gcongr
      _ ≤ _ := by nlinarith
  have e1 : P - conj x * x = (P - ∑ j ∈ A, (s j : ℂ) * q j) +
      ∑ j ∈ A, (s j : ℂ) * (q j - conj (a j) * b j) + (ζ : ℂ) * m +
        (((1 - ζ : ℝ) : ℂ) * m - conj ā * b') + (conj ā * b' - conj x * x) := by
    have : ∑ j ∈ A, (s j : ℂ) * (q j - conj (a j) * b j) = ∑ j ∈ A, (s j : ℂ) * q j - m := by
      rw [hm, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [this]; push_cast; ring
  have d5 : ‖(ζ : ℂ) * m‖ ≤ e * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    exact mul_le_mul h1 hmn (norm_nonneg _) he0
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  have t1 := norm_add_le ((P - ∑ j ∈ A, (s j : ℂ) * q j) +
      ∑ j ∈ A, (s j : ℂ) * (q j - conj (a j) * b j) + (ζ : ℂ) * m)
    (((1 - ζ : ℝ) : ℂ) * m - conj ā * b')
  have t2 := norm_add_le ((P - ∑ j ∈ A, (s j : ℂ) * q j) +
      ∑ j ∈ A, (s j : ℂ) * (q j - conj (a j) * b j)) ((ζ : ℂ) * m)
  have t3 := norm_add_le (P - ∑ j ∈ A, (s j : ℂ) * q j)
    (∑ j ∈ A, (s j : ℂ) * (q j - conj (a j) * b j))
  nlinarith

/-! ## Speed on the torus -/

section Speed
variable {P : ℕ+}

/-- A weight on cells that changes by at most `e` per cell has growth constant `growth R`. -/
theorem step_of_slow {R : ℕ} {ψ : Site P → ℝ} (hψ : ∀ z, 0 ≤ ψ z)
    (slow : ∀ z z' : Site P, (∀ a, cdist (z a) (z' a) ≤ 2 * R + 1) →
      ψ z' ≤ Real.exp (2 * R + 1) * ψ z) (z : Site P) :
    ∑ i with z ∈ ball i R, ∑ z' ∈ thick (ball i R), ψ z' ≤ growth R * ψ z := by
  have c1 : (#{i | z ∈ ball i R} : ℝ) ≤ (2 * R + 1) ^ 4 := by
    have e : ({i | z ∈ ball i R} : Finset (Site P)) = ball z R := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_ball]
      exact forall_congr' fun a => by rw [cdist_comm]
    rw [e]; exact_mod_cast card_ball z R
  have c2 : ∀ i, z ∈ ball i R → ∑ z' ∈ thick (ball i R), ψ z' ≤
      (2 * R + 3) ^ 4 * (Real.exp (2 * R + 1) * ψ z) := fun i hi => by
    have h1 : ∀ z' ∈ thick (ball i R), ψ z' ≤ Real.exp (2 * R + 1) * ψ z := fun z' hz' =>
      slow z z' fun a => by
        have a1 := mem_ball.1 (thick_ball i R hz') a
        have a2 := mem_ball.1 hi a
        have a3 := cdist_triangle (z a) (i a) (z' a)
        rw [cdist_comm (i a) (z' a)] at a3
        omega
    have h2 : ((thick (ball i R)).card : ℝ) ≤ (2 * R + 3) ^ 4 := by
      have := (card_le_card (thick_ball i R)).trans (card_ball i (R + 1))
      calc ((thick (ball i R)).card : ℝ) ≤ ((2 * (R + 1) + 1) ^ 4 : ℕ) := by exact_mod_cast this
        _ = _ := by push_cast; ring
    calc _ ≤ ∑ _z' ∈ thick (ball i R), Real.exp (2 * R + 1) * ψ z := sum_le_sum h1
      _ = (thick (ball i R)).card * (Real.exp (2 * R + 1) * ψ z) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (mul_nonneg (Real.exp_pos _).le (hψ z))
  calc _ ≤ ∑ i with z ∈ ball i R, (2 * R + 3) ^ 4 * (Real.exp (2 * R + 1) * ψ z) :=
        sum_le_sum fun i hi => c2 i (mem_filter.1 hi).2
    _ = #{i | z ∈ ball i R} * ((2 * R + 3) ^ 4 * (Real.exp (2 * R + 1) * ψ z)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * R + 1) ^ 4 * ((2 * R + 3) ^ 4 * (Real.exp (2 * R + 1) * ψ z)) :=
        mul_le_mul_of_nonneg_right c1 (by have := hψ z; positivity)
    _ = _ := by unfold growth; ring

/-- Small on the cells near the time `t`, at least one near the origin. -/
def ψnear (r : ℕ) (z : Site P) : ℝ := Real.exp ((r : ℝ) - cdist (z timeAxis) 0)

theorem ψnear_slow {R : ℕ} (r : ℕ) (z z' : Site P) (h : ∀ a, cdist (z a) (z' a) ≤ 2 * R + 1) :
    ψnear r z' ≤ Real.exp (2 * R + 1) * ψnear r z := by
  unfold ψnear
  have a1 := cdist_triangle (z timeAxis) (z' timeAxis) 0
  have a2 : (cdist (z timeAxis) 0 : ℝ) ≤ 2 * R + 1 + cdist (z' timeAxis) 0 := by
    exact_mod_cast a1.trans (Nat.add_le_add_right (h _) _)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

theorem ψnear_sum (r t : ℕ) (ht : 2 * t ≤ (P : ℕ)) : ∑ z ∈ ball (timeCell P t) r, ψnear r z ≤
    (2 * r + 1) ^ 4 * Real.exp (2 * r) * Real.exp (-t) := by
  have h2 : ∀ z ∈ ball (timeCell P t) r, ψnear r z ≤ Real.exp (2 * r) * Real.exp (-t) :=
    fun z hz => by
      have a1 := mem_ball.1 hz timeAxis
      have a2 := cdist_triangle ((t : ℕ) : ZMod P.val) (z timeAxis) 0
      have e1 : timeCell P t timeAxis = ((t : ℕ) : ZMod P.val) := by simp [timeCell]
      have e2 : cdist ((t : ℕ) : ZMod P.val) 0 = t := by
        unfold cdist
        rw [sub_zero, ZMod.valMinAbs_natCast_of_le_half (show t ≤ P.val / 2 by omega)]
        rfl
      rw [e1, cdist_comm] at a1
      rw [e2] at a2
      have a3 : (t : ℝ) ≤ r + cdist (z timeAxis) 0 := by
        exact_mod_cast (by omega : t ≤ r + cdist (z timeAxis) 0)
      unfold ψnear
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
  calc _ ≤ ∑ _z ∈ ball (timeCell P t) r, Real.exp (2 * r) * Real.exp (-t) := sum_le_sum h2
    _ = (ball (timeCell P t) r).card * (Real.exp (2 * r) * Real.exp (-t)) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * r + 1) ^ 4 * (Real.exp (2 * r) * Real.exp (-t)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_ball _ r) (by positivity)
    _ = _ := by ring

/-- At least one outside `ball 0 q`, small near the origin. -/
def ψfar (q : ℕ) (z : Site P) : ℝ := ∑ a, Real.exp ((cdist (z a) 0 : ℝ) - q)

theorem ψfar_slow {R : ℕ} (q : ℕ) (z z' : Site P) (h : ∀ a, cdist (z a) (z' a) ≤ 2 * R + 1) :
    ψfar q z' ≤ Real.exp (2 * R + 1) * ψfar q z := by
  unfold ψfar
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  have a1 := cdist_triangle (z' a) (z a) 0
  rw [cdist_comm (z' a) (z a)] at a1
  have a2 : (cdist (z' a) 0 : ℝ) ≤ 2 * R + 1 + cdist (z a) 0 := by
    exact_mod_cast a1.trans (Nat.add_le_add_right (h _) _)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

theorem one_le_ψfar {q : ℕ} {z : Site P} (hz : z ∉ ball (0 : Site P) q) : 1 ≤ ψfar q z := by
  rw [mem_ball] at hz
  push Not at hz
  obtain ⟨a, ha⟩ := hz
  have h1 : (q : ℝ) ≤ cdist (z a) 0 := by exact_mod_cast ha.le
  exact (Real.one_le_exp (by linarith)).trans
    (single_le_sum (f := fun a => Real.exp ((cdist (z a) 0 : ℝ) - q))
      (fun _ _ => (Real.exp_pos _).le) (mem_univ a))

theorem ψfar_sum (r q : ℕ) : ∑ z ∈ ball (0 : Site P) r, ψfar q z ≤
    (2 * r + 1) ^ 4 * (4 * Real.exp r) * Real.exp (-q) := by
  have h2 : ∀ z ∈ ball (0 : Site P) r, ψfar q z ≤ 4 * (Real.exp r * Real.exp (-q)) := fun z hz => by
    unfold ψfar
    calc _ ≤ ∑ _a : Axis, Real.exp r * Real.exp (-q) := sum_le_sum fun a _ => by
          have : (cdist (z a) 0 : ℝ) ≤ r := by exact_mod_cast mem_ball.1 hz a
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      _ = _ := by simp
  calc _ ≤ ∑ _z ∈ ball (0 : Site P) r, 4 * (Real.exp r * Real.exp (-q)) := sum_le_sum h2
    _ = (ball (0 : Site P) r).card * (4 * (Real.exp r * Real.exp (-q))) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * r + 1) ^ 4 * (4 * (Real.exp r * Real.exp (-q))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_ball _ r) (by positivity)
    _ = _ := by ring

/-- The number of sweeps for a distance `t`. -/
def sweeps (R t : ℕ) : ℕ := t / (2 * ⌈growth R⌉₊)

theorem sweeps_bounds (R t : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Real.exp (-(δ * sweeps R t)) ≤ Real.exp δ * Real.exp (-(boxRate R δ * t)) ∧
      Real.exp (-t) * Real.exp (growth R * sweeps R t) ≤ Real.exp (-(boxRate R δ * t)) := by
  set c : ℕ := ⌈growth R⌉₊ with hc
  have hc0 : 0 < c := Nat.ceil_pos.2 (growth_pos R)
  have hcg : growth R ≤ c := Nat.le_ceil _
  have hs : sweeps R t = t / (2 * c) := rfl
  set m : ℕ := sweeps R t
  have m1 : (m : ℝ) * (2 * c) ≤ t := by
    rw [hs]; exact_mod_cast Nat.div_mul_le_self t (2 * c)
  have m2 : (t : ℝ) ≤ (m + 1) * (2 * c) := by
    exact_mod_cast (Nat.lt_div_mul_add (a := t) (b := 2 * c) (by omega)).le.trans_eq
      (by rw [hs]; ring)
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc0
  constructor
  · rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have r1 : boxRate R δ * t ≤ δ / (2 * c) * t :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
    have r2 : δ / (2 * c) * t ≤ δ * (m + 1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left m2 hδ.le
    linarith
  · rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have r1 : boxRate R δ * t ≤ 1 / 2 * t :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
    have r2 : growth R * m ≤ c * m := mul_le_mul_of_nonneg_right hcg (Nat.cast_nonneg _)
    linarith

end Speed

/-! ## Quantities of a sector -/

section Defs
variable {C : WilsonFamily g} {N p : ℕ}

/-- The unnormalized density. -/
def LocalSector.density (S : LocalSector C N p) (U : Configuration g (side C N p)) : ℝ :=
  S.chi U * boltzmann (C.beta N p) U

theorem LocalSector.chi_nonneg (S : LocalSector C N p) (U) : 0 ≤ S.chi U := by
  rcases S.sharp U with h | h <;> rw [h]; exact zero_le_one

theorem LocalSector.chi_le_one (S : LocalSector C N p) (U) : S.chi U ≤ 1 := by
  rcases S.sharp U with h | h <;> rw [h]; exact zero_le_one

/-- The sector as a weight. -/
def LocalSector.weight (S : LocalSector C N p) : Weight (Site (side C N p) × Axis) C.haar where
  toFun := S.density
  meas := S.meas.mul (measurable_boltzmann _)
  nonneg U := mul_nonneg (S.chi_nonneg U) (Real.exp_pos _).le
  bdd := by
    obtain ⟨M, hM⟩ := (wholeSector C N p).weight.bdd
    exact ⟨M, fun U => (mul_le_mul_of_nonneg_right (S.chi_le_one U) (Real.exp_pos _).le).trans (hM U)⟩
  pos := S.pos

/-- The Markov property of the density. -/
def LocalSector.splits (S : LocalSector C N p) (c : Site (C.period p)) {r : ℕ}
    (h : 2 * r + 4 ≤ (C.period p : ℕ)) :
    Split (linkCell (C.period p) (C.denominator N)) S.weight.toFun (ball c r) (thick (ball c r)) :=
  (S.split c r h).mul (splitWilson (C.period p) (C.denominator N) (C.beta N p) (ball c r))

/-- The probability of the sector in the Wilson law. -/
def LocalSector.share (S : LocalSector C N p) : ℝ :=
  (∫ U, S.density U ∂(Measure.pi fun _ => C.haar)) /
    ∫ U, boltzmann (C.beta N p) U ∂(Measure.pi fun _ : Site (side C N p) × Axis => C.haar)

/-- Heat bath of the sector in the cells of `Y`. -/
def LocalSector.average (S : LocalSector C N p) (Y : Finset (Site (C.period p)))
    (F : Configuration g (side C N p) → ℂ) : Configuration g (side C N p) → ℂ :=
  heat C.haar (linkCell (C.period p) (C.denominator N)) S.density Y F

/-- The probability, in the Wilson law, that a configuration is not in `G` (`offCore_eq`). -/
def offCore (C : WilsonFamily g) (N p : ℕ) (G : Set (Configuration g (side C N p))) : ℝ :=
  (wholeSector C N p).weight.gap G

theorem offCore_eq (C : WilsonFamily g) (N p : ℕ) {G : Set (Configuration g (side C N p))}
    (hG : MeasurableSet G) :
    offCore C N p G = (wilsonLaw g (side C N p) (C.beta N p) C.haar).real Gᶜ := by
  have h := mean_whole C N p (Gᶜ.indicator fun _ => (1 : ℂ))
  rw [integral_indicator hG.compl, setIntegral_const] at h
  have h2 : (wholeSector C N p).weight.mean (Gᶜ.indicator fun _ => (1 : ℂ)) =
      ((offCore C N p G : ℝ) : ℂ) := by
    unfold offCore Weight.gap Weight.mean
    rw [Complex.ofReal_div]
    congr 1
    rw [← integral_complex_ofReal]
    congr 1; funext U
    by_cases hU : U ∈ Gᶜ
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU, one_mul]
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, zero_mul, Complex.ofReal_zero]
  rw [h2] at h
  simpa using h

/-! ## The clauses -/

/-- **OPEN. The finite-box condition** in every sector; the same as `BoxCondition`. -/
def CoreBox (C : WilsonFamily g) (S : ∀ N p, LocalSectors C N p) : Prop :=
  ∃ (R : ℕ) (δ : ℝ), 0 < δ ∧ ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∀ j,
    BlockContracts C.haar (linkCell (C.period p) (C.denominator N)) ((S N p).sector j).density
      (fun i : Site (C.period p) => ball i R) δ

/-- **OPEN. The ultraviolet clause**; the same as `SmoothInBoxes`. -/
def CoreSmooth (C : WilsonFamily g) (S : ∀ N p, LocalSectors C N p) : Prop :=
  ∀ (n : ℕ) (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n), PosTime f →
    ∀ r₀ : ℕ, ∃ r ≥ r₀, ∃ B : ℝ, ∀ s : ℕ, ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∑ j, ((S N p).sector j).share * meanSq C.haar ((S N p).sector j).density
        (((S N p).sector j).average (ball 0 r) (early C N p (word C N p v f))) ≤ B ∧
      ∑ j, ((S N p).sector j).share * meanSq C.haar ((S N p).sector j).density
        (((S N p).sector j).average (ball (timeCell _ s) r) (late C N p s (word C N p v f))) ≤ B

/-- **OPEN. About configurations only.** At all large periods and small spacings: there are at most
`κ` sectors, with a reference configuration in each; the references agree on the cube of a quarter
period around the origin; each configuration of the core `G` lies in a sector and is joined to its
reference inside the sector, by at most `K * P ^ K` changes of one cell. -/
def CoreReached (C : WilsonFamily g) (S : ∀ N p, LocalSectors C N p)
    (G : ∀ N p, Set (Configuration g (side C N p))) : Prop :=
  ∃ κ K : ℕ, ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, Fintype.card (S N p).J ≤ κ ∧
    ∃ ref : (S N p).J → Configuration g (side C N p),
      (∀ i j e, linkCell (C.period p) (C.denominator N) e ∈ ball 0 ((C.period p : ℕ) / 4) →
        ref i e = ref j e) ∧
      (∀ U ∈ G N p, ∃ j, 0 < ((S N p).sector j).density U) ∧
      ∀ j, ∀ U ∈ G N p, 0 < ((S N p).sector j).density U →
        Linked (linkCell (C.period p) (C.denominator N)) {U | 0 < ((S N p).sector j).density U}
          (K * (C.period p : ℕ) ^ K) U (ref j)

/-- **OPEN. An ultraviolet statement at fixed period.** The probability of leaving the core tends to zero
faster than every power of the inverse of a bound `b` on the word. -/
def CoreRare (C : WilsonFamily g) (G : ∀ N p, Set (Configuration g (side C N p))) : Prop :=
  ∀ (n : ℕ) (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n), PosTime f → ∀ K : ℕ,
    ∀ᶠ p : ℕ in atTop, ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, ∃ b : ℝ, 1 ≤ b ∧
      (∀ U, ‖word C N p v f U‖ ≤ b) ∧ b ^ K * offCore C N p (G N p) ≤ η

end Defs

end YangMills.LocalBox
