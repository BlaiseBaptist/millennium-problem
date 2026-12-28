import MassGap.PairRefereeControl

/-! # Positive controls for `PairDecay`

**The mass gap is not proved.** The clause holds, for all words and all tests, for two real families with gauge group `ℤ₂` and coupling `0`.

* `window_pairDecay`: the insertion at `x` is `exp (± i θ · sum of signs)` over the links in direction `0` at time distance at most `4` from `x`.
  Its pair moments depend on the distance (`window_moves`), and do not change any more beyond distance `9`. So `PairDecay m` holds for every `m`;
* `sector_pairDecay`, `sector_not_localDecay`: the insertion is a global sign, equal at all points. It labels two sectors. `PairDecay m` holds and
  `LocalDecay m` fails, for every `m > 0`. This is the case for which `PairDecay` was made;
* `two_phases_never_settle`: a mixture of a phase with a gap and a phase with correlation `1 / (1 + s)` never settles. This is a statement about
  sequences of numbers only.

These insertions are not local and the coupling does not run. So these are not published families. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.PairReferee
open MeasureTheory Filter Finset
open scoped Topology

/-! ## Signs -/

abbrev ZZ := Sanity.Z2

/-- The sign as a real number. -/
def sig (u : ZZ.image) : ℝ := (Sanity.sgn u).re

theorem sig_cases (u : ZZ.image) : sig u = 1 ∨ sig u = -1 := by
  unfold sig; rcases Sanity.sgn_cases u with h | h <;> simp [h]

theorem integral_sig (haar : Measure ZZ.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (φ : ℝ → ℂ) :
    ∫ u, φ (sig u) ∂haar = (φ 1 + φ (-1)) / 2 := by
  haveI : MeasurableSingletonClass ZZ.image := inferInstance
  rw [integral_fintype (Integrable.of_finite)]
  simp_rw [Sanity.haar_singleton haar]
  have e : (univ : Finset ZZ.image) = {1, Sanity.minus} := by
    refine (eq_univ_of_card _ ?_).symm
    rw [Sanity.card_Z2, card_pair]
    intro h
    have := congrArg Sanity.bit h
    rw [Sanity.bit_one, Sanity.bit_minus] at this
    exact absurd this (by decide)
  have h1 : sig 1 = 1 := by unfold sig; rw [Sanity.sgn_one]; rfl
  have h2 : sig Sanity.minus = -1 := by
    rcases Sanity.sgn_cases Sanity.minus with h | h
    · have := Sanity.bit_minus; unfold Sanity.bit at this; rw [if_pos h] at this; exact absurd this (by decide)
    · unfold sig; rw [h]; simp
  rw [e, sum_pair, h1, h2]
  · simp only [Complex.real_smul]; push_cast; ring
  · intro h
    rw [← h, h1] at h2; norm_num at h2

/-- Independent links: a product over the links in direction `0`. -/
theorem integral_line {haar : Measure ZZ.image} [IsProbabilityMeasure haar] {l : ℕ+} (φ : Site l → ZZ.image → ℂ) :
    ∫ U : Configuration ZZ l, ∏ y, φ y (U (y, 0)) ∂wilsonLaw ZZ l 0 haar = ∏ y, ∫ u, φ y u ∂haar := by
  rw [wilsonLaw_zero]
  let Φ : Site l × Axis → ZZ.image → ℂ := fun e u => if e.2 = 0 then φ e.1 u else 1
  have h := integral_fintype_prod_eq_prod (μ := fun _ : Site l × Axis => haar) Φ
  have e : ∀ a : Site l × Axis → ℂ, (∀ q, q.2 ≠ 0 → a q = 1) → ∏ q, a q = ∏ y, a (y, 0) := fun a ha => by
    rw [Fintype.prod_prod_type]
    exact prod_congr rfl fun y _ => Fintype.prod_eq_single 0 fun j hj => ha (y, j) hj
  rw [e _ fun q hq => by simp [Φ, hq]] at h
  simp only [Φ, if_true] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  show _ = ∏ q, Φ q (U q)
  rw [e _ fun q hq => by simp [Φ, hq]]
  simp [Φ]

/-! ## The window -/

section Window
variable {l : ℕ+}

def sg (b : Bool) : ℝ := if b then 1 else -1

/-- The links of the time window of `x`, `R` lattice steps to both sides. -/
def ind (R : ℕ) (x y : Site l) : ℝ := if len (y timeAxis - x timeAxis) ≤ R then 1 else 0

def cnt (R : ℕ) {n : ℕ} (w : Fin n → Bool) (x : Fin n → Site l) (y : Site l) : ℝ := ∑ i, sg (w i) * ind R (x i) y

/-- The moments of the window insertions. -/
def mom (R : ℕ) (θ : ℝ) {n : ℕ} (w : Fin n → Bool) (x : Fin n → Site l) : ℝ := ∏ y, Real.cos (θ * cnt R w x y)

/-- The window insertion. -/
def win (R : ℕ) (θ : ℝ) (b : Bool) (x : Site l) (U : Configuration ZZ l) : ℂ :=
  Complex.exp (Complex.I * ((θ * (sg b * ∑ y, ind R x y * sig (U (y, 0))) : ℝ) : ℂ))

theorem integral_win {haar : Measure ZZ.image} [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (R : ℕ) (θ : ℝ) {n : ℕ} (w : Fin n → Bool)
    (x : Fin n → Site l) : ∫ U, ∏ i, win R θ (w i) (x i) U ∂wilsonLaw ZZ l 0 haar = (mom R θ w x : ℂ) := by
  have e : ∀ U : Configuration ZZ l, ∏ i, win R θ (w i) (x i) U =
      ∏ y, Complex.exp (Complex.I * ((θ * cnt R w x y * sig (U (y, 0)) : ℝ) : ℂ)) := fun U => by
    unfold win
    rw [← Complex.exp_sum, ← Complex.exp_sum, ← mul_sum, ← mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum]
    congr 3
    unfold cnt
    simp_rw [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    exact sum_congr rfl fun i _ => by ring
  simp_rw [e]
  rw [integral_line fun y u => Complex.exp (Complex.I * ((θ * cnt R w x y * sig u : ℝ) : ℂ))]
  unfold mom
  push_cast
  refine prod_congr rfl fun y _ => ?_
  refine (integral_sig haar fun t => Complex.exp (Complex.I * ((θ : ℂ) * (cnt R w x y : ℂ) * (t : ℂ)))).trans ?_
  rw [Complex.cos]
  congr 2 <;> congr 1 <;> push_cast <;> ring

theorem abs_mom_le (R : ℕ) (θ : ℝ) {n : ℕ} (w : Fin n → Bool) (x : Fin n → Site l) : |mom R θ w x| ≤ 1 := by
  unfold mom
  rw [abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => Real.abs_cos_le_one _

theorem mom_shift (R : ℕ) (θ : ℝ) {n : ℕ} (w : Fin n → Bool) (x : Fin n → Site l) (b : Site l) :
    mom R θ w (fun i => x i + b) = mom R θ w x := by
  unfold mom
  rw [← Equiv.prod_comp (Equiv.addRight b)]
  refine prod_congr rfl fun y _ => ?_
  unfold cnt ind
  simp only [Equiv.coe_addRight, Pi.add_apply, add_sub_add_right_eq_sub]

/-- Blocks at distance more than `2 R` are independent. -/
theorem mom_append (R : ℕ) (θ : ℝ) {n k : ℕ} (w : Fin n → Bool) (w' : Fin k → Bool) (x : Fin n → Site l) (x' : Fin k → Site l)
    (far : ∀ i j, 2 * R < len (x i timeAxis - x' j timeAxis)) :
    mom R θ (Fin.append w w') (Fin.append x x') = mom R θ w x * mom R θ w' x' := by
  unfold mom
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun y _ => ?_
  have e : cnt R (Fin.append w w') (Fin.append x x') y = cnt R w x y + cnt R w' x' y := by
    unfold cnt; rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]
  rw [e]
  by_cases h : ∃ i, len (y timeAxis - x i timeAxis) ≤ R
  · obtain ⟨i, hi⟩ := h
    have : cnt R w' x' y = 0 := sum_eq_zero fun j _ => by
      have a := far i j
      have b := len_sub (x i timeAxis) (x' j timeAxis) (y timeAxis)
      unfold ind; rw [if_neg (by omega), mul_zero]
    rw [this]; simp
  · push Not at h
    have : cnt R w x y = 0 := sum_eq_zero fun i _ => by unfold ind; rw [if_neg (not_le.2 (h i)), mul_zero]
    rw [this]; simp

theorem ind_mirror (R : ℕ) (x y : Site l) : ind R (timeMirror x) (timeMirror y) = ind R x y := by
  unfold ind
  have : timeMirror y timeAxis - timeMirror x timeAxis = -(y timeAxis - x timeAxis) := by simp only [timeMirror, if_true]; ring
  rw [this, len_neg]

theorem win_add (R : ℕ) (θ : ℝ) (b : Bool) (x a : Site l) (U : Configuration ZZ l) :
    win R θ b (x + a) U = win R θ b x fun e => U (e.1 + a, e.2) := by
  have e : ∑ y, ind R (x + a) y * sig (U (y, 0)) = ∑ y, ind R x y * sig (U (y + a, 0)) := by
    rw [← Equiv.sum_comp (Equiv.addRight a)]
    refine sum_congr rfl fun y _ => ?_
    unfold ind
    simp only [Equiv.coe_addRight, Pi.add_apply, add_sub_add_right_eq_sub]
  unfold win
  rw [e]

theorem win_mirror (R : ℕ) (θ : ℝ) (b : Bool) (x : Site l) (U : Configuration ZZ l) :
    win R θ (!b) (timeMirror x) U = star (win R θ b x (timeMirrorLinks U)) := by
  let M : Site l ≃ Site l := ⟨timeMirror, timeMirror, timeMirror_timeMirror, timeMirror_timeMirror⟩
  have e : ∑ y, ind R (timeMirror x) y * sig (U (y, 0)) = ∑ y, ind R x y * sig (timeMirrorLinks U (y, 0)) := by
    rw [← M.sum_comp]
    refine sum_congr rfl fun y _ => ?_
    have e2 : timeMirrorLinks U (y, 0) = U (M y, 0) := if_neg (show ¬ ((0 : Axis) = timeAxis) by decide)
    rw [e2]; exact congrArg (· * _) (ind_mirror R x y)
  unfold win
  rw [e, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  have : sg (!b) = -sg b := by cases b <;> simp [sg]
  rw [this]; push_cast; ring

end Window

/-! ## The family -/

/-- The angle: every link in a window costs a factor `exp (-h / (sites of a slice))`. -/
def angle (l : ℕ+) (N : ℕ) : ℝ := Real.arccos (Real.exp (-(((N + 1 : ℕ) : ℝ)⁻¹ / Fintype.card (Rest l))))

/-- **The window family.** -/
abbrev windowFamily (haar : Measure ZZ.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] : WilsonFamily ZZ :=
  base haar Bool fun N p b x U => win (4 * (N + 1)) (angle (p.succPNat * N.succPNat) N) b x U

variable {haar : Measure ZZ.image} [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

theorem window_tokenLaws : TokenLaws (windowFamily haar) not where
  translate _ := Eventually.of_forall fun _ _ x b U => win_add _ _ _ x b U
  reflection _ := Eventually.of_forall fun _ _ x U => win_mirror _ _ _ x U

theorem window_moment (N p : ℕ) {n : ℕ} (w : Fin n → Bool) (x : Fin n → Site ((windowFamily haar).period p * (windowFamily haar).denominator N)) :
    (windowFamily haar).finiteMoment N p w x = (mom (4 * (N + 1)) (angle (p.succPNat * N.succPNat) N) w x : ℂ) :=
  integral_win _ _ w x

/-! ## No wrapping around -/

/-- Moving a site `s` units later in time moves its position by `s`, if the site or the moved site is in a bounded time zone. -/
theorem place_add {g : GaugeGroup} {haar : Measure g.image} [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {Tok : Type} {ins}
    {N p s T : ℕ} (big : 2 * (s + T) < p + 1) (x b : Site ((base haar Tok ins).period p * (base haar Tok ins).denominator N))
    (hb : b = Pi.single timeAxis (((s * (N + 1) : ℕ) : ZMod _)))
    (h : (0 < time ((base haar Tok ins).place N p x) ∧ time ((base haar Tok ins).place N p x) < T) ∨
      (0 < time ((base haar Tok ins).place N p (x + b)) - s ∧ time ((base haar Tok ins).place N p (x + b)) - s < T)) :
    (base haar Tok ins).place N p (x + b) - EuclideanSpace.single timeAxis (s : ℝ) = (base haar Tok ins).place N p x := by
  set m := (base haar Tok ins).mesh N with hm
  have hD : m * ((N + 1 : ℕ) : ℝ) = 1 := inv_mul_cancel₀ (by positivity)
  have m0 : 0 < m := by show (0 : ℝ) < ((N.succPNat : ℕ) : ℝ)⁻¹; positivity
  haveI : NeZero ((base haar Tok ins).period p * (base haar Tok ins).denominator N).val := ⟨PNat.ne_zero _⟩
  have eL : (((base haar Tok ins).period p * (base haar Tok ins).denominator N).val : ℤ) = (p + 1) * (N + 1) := by
    show (((p.succPNat * N.succPNat : ℕ+) : ℕ) : ℤ) = _
    rw [PNat.mul_coe]; push_cast; rfl
  have bigR : 2 * ((s : ℝ) + T) < p + 1 := by exact_mod_cast big
  have cube : m * (((p : ℝ) + 1) * (N + 1)) = p + 1 := by push_cast at hD; linear_combination (p + 1 : ℝ) * hD
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have tp : ∀ x, time ((base haar Tok ins).place N p x) = m * ((x timeAxis).valMinAbs : ℝ) := fun _ => rfl
  have bt : b timeAxis = ((s * (N + 1) : ℕ) : ZMod _) := by rw [hb, Pi.single_eq_same]
  have sD : m * (((s * (N + 1) : ℕ) : ℤ) : ℝ) = s := by push_cast; push_cast at hD; linear_combination (s : ℝ) * hD
  -- the integers behind the times
  have key : ((x + b) timeAxis).valMinAbs = (x timeAxis).valMinAbs + ((s * (N + 1) : ℕ) : ℤ) := by
    have small : ∀ z : ℤ, 0 < m * (z : ℝ) → m * (z : ℝ) < s + T → z * 2 ∈ Set.Ioc (-(((base haar Tok ins).period p * (base haar Tok ins).denominator N).val : ℤ)) ((base haar Tok ins).period p * (base haar Tok ins).denominator N).val :=
      fun z h1 h2 => by
        have a : 0 < z := by exact_mod_cast pos_of_mul_pos_right h1 m0.le
        have b : m * ((z : ℝ) * 2) < m * (((p : ℝ) + 1) * (N + 1)) := by rw [cube]; linarith
        have b := lt_of_mul_lt_mul_left b m0.le
        have b : z * 2 < ((p : ℤ) + 1) * (N + 1) := by exact_mod_cast b
        rw [eL]
        constructor
        · nlinarith [mul_pos (show (0 : ℤ) < p + 1 by positivity) (show (0 : ℤ) < N + 1 by positivity)]
        · exact b.le
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [tp] at h1 h2
      refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, small _ ?_ ?_⟩
      · rw [Int.cast_add, ZMod.coe_valMinAbs, Pi.add_apply, bt, Int.cast_natCast]
      · rw [Int.cast_add, mul_add, sD]; linarith
      · rw [Int.cast_add, mul_add, sD]; linarith
    · rw [tp] at h1 h2
      have : (x timeAxis).valMinAbs = ((x + b) timeAxis).valMinAbs - ((s * (N + 1) : ℕ) : ℤ) := by
        refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, small _ ?_ ?_⟩
        · rw [Int.cast_sub, ZMod.coe_valMinAbs, Pi.add_apply, bt, Int.cast_natCast, add_sub_cancel_right]
        · rw [Int.cast_sub, mul_sub, sD]; linarith
        · rw [Int.cast_sub, mul_sub, sD]; linarith
      omega
  ext a
  by_cases ha : a = timeAxis
  · subst ha
    show m * (((x + b) timeAxis).valMinAbs : ℝ) - (EuclideanSpace.single timeAxis (s : ℝ) : Spacetime) timeAxis = m * ((x timeAxis).valMinAbs : ℝ)
    rw [key, Int.cast_add, mul_add, sD]; simp
  · show m * (((x + b) a).valMinAbs : ℝ) - (EuclideanSpace.single timeAxis (s : ℝ) : Spacetime) a = m * ((x a).valMinAbs : ℝ)
    rw [Pi.add_apply, hb, Pi.single_eq_of_ne ha, add_zero]; simp [ha]

/-! ## The clause holds -/

section Holds
variable {n : ℕ} (v : Fin n → Bool) (f : WilsonFamily.SeparatedTest n)

/-- The value of all pair moments at distance at least `9`. -/
def still (N p : ℕ) (star' : Bool → Bool) : ℂ :=
  ((windowFamily haar).mesh N : ℂ) ^ (4 * (n + n)) *
    ∑ q : (Fin n → Site ((windowFamily haar).period p * (windowFamily haar).denominator N)) ×
        (Fin n → Site ((windowFamily haar).period p * (windowFamily haar).denominator N)),
      star (f (reflectBlock ((windowFamily haar).places N p q.1))) * f ((windowFamily haar).places N p q.2) *
        ((mom (4 * (N + 1)) (angle (p.succPNat * N.succPNat) N) (fun i => star' (v i.rev)) q.1 *
          mom (4 * (N + 1)) (angle (p.succPNat * N.succPNat) N) v q.2 : ℝ) : ℂ)

/-- The two blocks of a pair are more than `8` apart. -/
theorem far_apart {N p s T : ℕ} (hs : 9 ≤ s) (big : 2 * (s + 2 * T) < p + 1)
    (x y b : Site ((windowFamily haar).period p * (windowFamily haar).denominator N))
    (hb : b = Pi.single timeAxis (((s * (N + 1) : ℕ) : ZMod _)))
    (h1 : 0 < -time ((windowFamily haar).place N p x) ∧ -time ((windowFamily haar).place N p x) < T)
    (h2 : 0 < time ((windowFamily haar).place N p y) ∧ time ((windowFamily haar).place N p y) < T) :
    2 * (4 * (N + 1)) < len (x timeAxis - (y + b) timeAxis) := by
  have hD : (windowFamily haar).mesh N * ((N + 1 : ℕ) : ℝ) = 1 := inv_mul_cancel₀ (by positivity)
  have m0 : 0 < (windowFamily haar).mesh N := by show (0 : ℝ) < ((N.succPNat : ℕ) : ℝ)⁻¹; positivity
  set m := (windowFamily haar).mesh N with hm
  haveI : NeZero ((windowFamily haar).period p * (windowFamily haar).denominator N).val := ⟨PNat.ne_zero _⟩
  have a2 : time ((windowFamily haar).place N p (y + b)) = time ((windowFamily haar).place N p y) + s := by
    have := congrArg time (place_add (s := s) (T := T) (by omega) y b hb (Or.inl h2))
    have e : time ((windowFamily haar).place N p (y + b) - EuclideanSpace.single timeAxis (s : ℝ)) =
      time ((windowFamily haar).place N p (y + b)) - s := by simp [time]
    rw [e] at this; linarith
  set u := (x timeAxis).valMinAbs with hu
  set w := ((y + b) timeAxis).valMinAbs with hw
  have eu : time ((windowFamily haar).place N p x) = m * (u : ℝ) := rfl
  have ew : time ((windowFamily haar).place N p (y + b)) = m * (w : ℝ) := rfl
  rw [eu] at h1
  rw [ew] at a2
  have eN : (((windowFamily haar).period p * (windowFamily haar).denominator N).val : ℤ) = (p + 1) * (N + 1) := by
    show (((p.succPNat * N.succPNat : ℕ+) : ℕ) : ℤ) = _
    rw [PNat.mul_coe]; push_cast; rfl
  have bigR : 2 * ((s : ℝ) + 2 * T) < p + 1 := by exact_mod_cast big
  have cube : m * (((p : ℝ) + 1) * (N + 1)) = p + 1 := by push_cast at hD; linear_combination (p + 1 : ℝ) * hD
  have hs' : (9 : ℝ) ≤ s := by exact_mod_cast hs
  have l0 : m * ((8 * (N + 1) : ℕ) : ℝ) = 8 := by push_cast; push_cast at hD; linear_combination 8 * hD
  have l1 : m * ((8 * (N + 1) : ℕ) : ℝ) < m * ((w - u : ℤ) : ℝ) := by rw [l0]; push_cast; linarith [h1.1, h2.1]
  have l1 : ((8 * (N + 1) : ℕ) : ℤ) < w - u := by exact_mod_cast lt_of_mul_lt_mul_left l1 m0.le
  have l2 : m * (((w - u : ℤ) : ℝ) * 2) < m * (((p : ℝ) + 1) * (N + 1)) := by rw [cube]; push_cast; linarith [h1.2, h2.2]
  have l2 : (w - u) * 2 < ((p : ℤ) + 1) * (N + 1) := by exact_mod_cast lt_of_mul_lt_mul_left l2 m0.le
  have vm : (x timeAxis - (y + b) timeAxis).valMinAbs = u - w := by
    refine (ZMod.valMinAbs_spec _ _).2 ⟨by rw [Int.cast_sub, hu, hw, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs], ?_⟩
    rw [eN]
    constructor
    · linarith
    · nlinarith [mul_pos (show (0 : ℤ) < p + 1 by positivity) (show (0 : ℤ) < N + 1 by positivity)]
  unfold len
  rw [vm]; omega

/-- The right test function does not see the shift. -/
theorem test_shift {T : ℕ} (tf : ∀ x ∈ tsupport f, ∀ i, 0 < time (x i) ∧ time (x i) < T) {N p s : ℕ} (big : 2 * (s + T) < p + 1)
    (y : Fin n → Site ((windowFamily haar).period p * (windowFamily haar).denominator N))
    (b : Site ((windowFamily haar).period p * (windowFamily haar).denominator N))
    (hb : b = Pi.single timeAxis (((s * (N + 1) : ℕ) : ZMod _))) :
    f (shiftBlock (s : ℝ) ((windowFamily haar).places N p fun i => y i + b)) = f ((windowFamily haar).places N p y) := by
  have eR : ∀ i, shiftBlock (s : ℝ) ((windowFamily haar).places N p fun i => y i + b) i =
      (windowFamily haar).place N p (y i + b) - EuclideanSpace.single timeAxis (s : ℝ) := fun i => rfl
  by_cases h1 : f ((windowFamily haar).places N p y) = 0
  · by_contra h2
    rw [h1] at h2
    have t := tf _ (subset_tsupport _ h2)
    refine h2 (Eq.trans (congrArg f (PiLp.ext fun i => ?_)) h1)
    rw [eR]
    refine place_add big _ _ hb (Or.inr ?_)
    have := t i
    rw [eR] at this
    have e : time ((windowFamily haar).place N p (y i + b) - EuclideanSpace.single timeAxis (s : ℝ)) =
      time ((windowFamily haar).place N p (y i + b)) - s := by simp [time]
    rwa [e] at this
  · have t := tf _ (subset_tsupport _ h1)
    refine congrArg f (PiLp.ext fun i => ?_)
    rw [eR]
    exact place_add big _ _ hb (Or.inl (t i))

theorem left_append {N p : ℕ} (x y : Fin n → Site ((windowFamily haar).period p * (windowFamily haar).denominator N)) :
    leftBlock ((windowFamily haar).places N p (Fin.append x y)) = (windowFamily haar).places N p x := PiLp.ext fun i => by
  change (windowFamily haar).place N p (Fin.append x y (Fin.castAdd n i)) = (windowFamily haar).place N p (x i)
  rw [Fin.append_left]

theorem right_append {N p : ℕ} (x y : Fin n → Site ((windowFamily haar).period p * (windowFamily haar).denominator N)) :
    rightBlock ((windowFamily haar).places N p (Fin.append x y)) = (windowFamily haar).places N p y := PiLp.ext fun i => by
  change (windowFamily haar).place N p (Fin.append x y (Fin.natAdd n i)) = (windowFamily haar).place N p (y i)
  rw [Fin.append_right]

/-- One term of the sum. -/
theorem term_still {T : ℕ} (tf : ∀ x ∈ tsupport f, ∀ i, 0 < time (x i) ∧ time (x i) < T) (star' : Bool → Bool)
    {N p s : ℕ} (hs : 9 ≤ s) (big : 2 * (s + 2 * T) < p + 1)
    (x y : Fin n → Site ((windowFamily haar).period p * (windowFamily haar).denominator N))
    (b : Site ((windowFamily haar).period p * (windowFamily haar).denominator N))
    (hb : b = Pi.single timeAxis (((s * (N + 1) : ℕ) : ZMod _))) (θ : ℝ) :
    pairFun f s ((windowFamily haar).places N p (Fin.append x fun i => y i + b)) *
        ((mom (4 * (N + 1)) θ (pairTokens star' v) (Fin.append x fun i => y i + b) : ℝ) : ℂ) =
      star (f (reflectBlock ((windowFamily haar).places N p x))) * f ((windowFamily haar).places N p y) *
        ((mom (4 * (N + 1)) θ (fun i => star' (v i.rev)) x * mom (4 * (N + 1)) θ v y : ℝ) : ℂ) := by
  unfold pairFun
  rw [left_append, right_append, test_shift f tf (by omega) y b hb]
  by_cases h1 : f (reflectBlock ((windowFamily haar).places N p x)) = 0
  · rw [h1, star_zero, zero_mul, zero_mul, zero_mul]
  by_cases h2 : f ((windowFamily haar).places N p y) = 0
  · rw [h2, mul_zero, zero_mul, zero_mul]
  have t1 := tf _ (subset_tsupport _ h1)
  have t2 := tf _ (subset_tsupport _ h2)
  have key : mom (4 * (N + 1)) θ (pairTokens star' v) (Fin.append x fun i => y i + b) =
      mom (4 * (N + 1)) θ (fun i => star' (v i.rev)) x * mom (4 * (N + 1)) θ v fun i => y i + b := by
    unfold pairTokens
    refine mom_append _ _ _ _ _ _ fun i j => far_apart hs big (x i) (y j) b hb ?_ (t2 j)
    have := t1 i.rev
    have e : time (reflectBlock ((windowFamily haar).places N p x) i.rev) = -time ((windowFamily haar).place N p (x i)) := by
      change time (mirror ((windowFamily haar).place N p (x i.rev.rev))) = _
      rw [Fin.rev_rev, time_mirror]
    rwa [e] at this
  rw [key, mom_shift]

/-- **Beyond distance `9` nothing changes**, on every torus that is large enough. -/
theorem smear_still {T : ℕ} (tf : ∀ x ∈ tsupport f, ∀ i, 0 < time (x i) ∧ time (x i) < T) (hf : PosTime f) (star' : Bool → Bool)
    {N p s : ℕ} (hs : 9 ≤ s) (big : 2 * (s + 2 * T) < p + 1) :
    (windowFamily haar).smear N p (pairTokens star' v) (pairTest f hf s) = still (haar := haar) v f N p star' := by
  let b : Site ((windowFamily haar).period p * (windowFamily haar).denominator N) := Pi.single timeAxis (((s * (N + 1) : ℕ) : ZMod _))
  unfold WilsonFamily.smear still
  refine congrArg (HMul.hMul _) ?_
  refine (((Equiv.refl _).prodCongr (Equiv.addRight fun _ : Fin n => b)).trans (Fin.appendEquiv n n)).sum_comp _ |>.symm.trans ?_
  refine sum_congr rfl fun q _ => ?_
  refine Eq.trans ?_ (term_still v f tf star' hs big q.1 q.2 b rfl _)
  exact congrArg (HMul.hMul _) (window_moment N p (pairTokens star' v) _)

end Holds

/-- **Positive control with moving correlations: `PairDecay m` holds for every `m`**, for all words and all tests. -/
theorem window_pairDecay (m : ℝ) : (windowFamily haar).PairDecay m := by
  intro star' _ n v f hf
  obtain ⟨M, hM⟩ := f.hasCompactSupport.isCompact.isBounded.exists_norm_le
  obtain ⟨T, hT⟩ := exists_nat_gt M
  have tf : ∀ x ∈ tsupport f, ∀ i, 0 < time (x i) ∧ time (x i) < T := fun x hx i => by
    refine ⟨(hf x hx).1 i, lt_of_le_of_lt ?_ hT⟩
    exact (le_abs_self _).trans ((PiLp.norm_apply_le (x i) timeAxis).trans ((PiLp.norm_apply_le x i).trans (hM x hx)))
  let B : ℕ → ℝ := fun s => 2 * ∫ z, ‖pairTest f hf s z‖
  have B0 : ∀ s, 0 ≤ B s := fun s => mul_nonneg two_pos.le (integral_nonneg fun _ => norm_nonneg _)
  set B' := ∑ s ∈ range 10, B s
  have hB : ∀ s < 10, ∀ᶠ N in atTop, ∀ p, ‖(windowFamily haar).smear N p (pairTokens star' v) (pairTest f hf s)‖ ≤ B' := fun s hs => by
    filter_upwards [WilsonFamily.eventually_riemann_le (windowFamily haar) (pairTest f hf s)] with N hN p
    refine le_trans ?_ ((hN p).trans (single_le_sum (fun s _ => B0 s) (mem_range.2 hs)))
    have m0 : 0 ≤ (windowFamily haar).mesh N := by show (0 : ℝ) ≤ ((N.succPNat : ℕ) : ℝ)⁻¹; positivity
    unfold WilsonFamily.smear
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg m0]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)) (by positivity)
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [window_moment, Complex.norm_real]
    exact abs_mom_le _ _ _ _
  have B'0 : 0 ≤ B' := sum_nonneg fun s _ => B0 s
  refine ⟨2 * B' * Real.exp (|m| * 9), fun s s' _ hs' η hη => ?_⟩
  filter_upwards [eventually_ge_atTop (2 * (s' + 9 + 2 * T))] with p hp
  refine Eventually.frequently ?_
  rcases le_or_gt 9 s with h | h
  · refine Eventually.of_forall fun N => ?_
    rw [smear_still v f tf hf star' h (by omega), smear_still v f tf hf star' (h.trans hs') (by omega), sub_self, norm_zero]
    positivity
  · filter_upwards [hB s (by omega), hB (min s' 9) (by omega)] with N h1 h2
    have e : (windowFamily haar).smear N p (pairTokens star' v) (pairTest f hf s') = (windowFamily haar).smear N p (pairTokens star' v) (pairTest f hf (min s' 9)) := by
      rcases le_total s' 9 with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, smear_still v f tf hf star' h (by omega), smear_still v f tf hf star' le_rfl (by omega)]
    rw [e]
    have ex : 1 ≤ Real.exp (|m| * 9) * Real.exp (-(m * s)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have a := le_abs_self m
      have b : (s : ℝ) ≤ 9 := by exact_mod_cast h.le
      have := mul_le_mul a b (Nat.cast_nonneg s) (abs_nonneg m)
      linarith
    have := mul_le_mul_of_nonneg_left ex (show 0 ≤ 2 * B' by positivity)
    rw [mul_one, ← mul_assoc] at this
    exact (norm_sub_le _ _).trans (by linarith [h1 p, h2 p])

/-! ## The correlations of the window family move -/

section Count
variable {L : ℕ} [NeZero L]

/-- The times seen from `i`. -/
def seen (R : ℕ) (i : ZMod L) : Finset (ZMod L) := univ.filter fun k => len (k - i) ≤ R

theorem cast_inj {R : ℕ} (hL : 2 * R < L) : Set.InjOn (fun z : ℤ => (z : ZMod L)) (Icc (-(R : ℤ)) R) := fun a ha b hb h => by
  have ha := mem_Icc.1 (mem_coe.1 ha)
  have hb := mem_Icc.1 (mem_coe.1 hb)
  have a1 : (a : ZMod L).valMinAbs = a := (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩
  have b1 : (b : ZMod L).valMinAbs = b := (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩
  rw [← a1, ← b1]; exact congrArg _ h

theorem len_cast {R : ℕ} (hL : 2 * R < L) {z : ℤ} (hz : z.natAbs ≤ R) : len (z : ZMod L) = z.natAbs := by
  unfold len
  rw [(ZMod.valMinAbs_spec (z : ZMod L) z).2 ⟨rfl, by constructor <;> omega⟩]

theorem card_seen {R : ℕ} (hL : 2 * R < L) (i : ZMod L) : (seen R i).card = 2 * R + 1 := by
  have e : seen R i = ((Icc (-(R : ℤ)) R).image fun z : ℤ => (z : ZMod L)).image (i + ·) := by
    ext k
    simp only [seen, mem_filter, mem_univ, true_and, mem_image, mem_Icc]
    constructor
    · intro h
      refine ⟨k - i, ⟨(k - i).valMinAbs, ?_, ZMod.coe_valMinAbs _⟩, by ring⟩
      unfold len at h; omega
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [add_sub_cancel_left, len_cast hL (by omega)]; omega
  rw [e, card_image_of_injective _ (add_right_injective i), card_image_of_injOn (cast_inj hL), Int.card_Icc]
  omega

/-- Two times at distance at most `R` see at least `R + 1` common times. -/
theorem card_common {R : ℕ} (hL : 4 * R < L) {i j : ZMod L} (h : len (i - j) ≤ R) : R + 1 ≤ (seen R i ∩ seen R j).card := by
  set t := (i - j).valMinAbs with ht
  have ht' : t.natAbs ≤ R := h
  have et : (t : ZMod L) = i - j := ZMod.coe_valMinAbs _
  let I := Icc (max (-(R : ℤ)) (t - R)) (min (R : ℤ) (t + R))
  have hI : R + 1 ≤ I.card := by rw [Int.card_Icc]; omega
  have sub : I ⊆ Icc (-(R : ℤ)) R := fun z hz => by rw [mem_Icc] at hz ⊢; omega
  have im : (I.image fun z : ℤ => (z : ZMod L)).image (j + ·) ⊆ seen R i ∩ seen R j := by
    intro k hk
    simp only [mem_image] at hk
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hk
    have hz := mem_Icc.1 hz
    simp only [seen, mem_inter, mem_filter, mem_univ, true_and]
    constructor
    · have : j + (z : ZMod L) - i = ((z - t : ℤ) : ZMod L) := by rw [Int.cast_sub, et]; ring
      rw [this, len_cast (R := R) (by omega) (by omega)]; omega
    · rw [add_sub_cancel_left, len_cast (R := R) (by omega) (by omega)]; omega
  refine hI.trans (le_trans (le_of_eq ?_) (card_le_card im))
  rw [card_image_of_injective _ (add_right_injective j), card_image_of_injOn ((cast_inj (R := R) (by omega)).mono (by exact_mod_cast sub))]

end Count

/-- The two-point moment is the exponential of the number of times that only one of the two points sees. -/
theorem mom_two {l : ℕ+} {N R : ℕ} (x : Fin (1 + 1) → Site l) :
    mom R (angle l N) (pairTokens not fun _ : Fin 1 => true) x =
      Real.exp (-(((N + 1 : ℕ) : ℝ)⁻¹ * ∑ k : ZMod l.val, ((if len (k - x 0 timeAxis) ≤ R then 1 else 0) - (if len (k - x 1 timeAxis) ≤ R then 1 else 0) : ℝ) ^ 2)) := by
  have c : (0 : ℝ) < Fintype.card (Rest l) := by exact_mod_cast Fintype.card_pos
  have q : Real.cos (angle l N) = Real.exp (-(((N + 1 : ℕ) : ℝ)⁻¹ / Fintype.card (Rest l))) :=
    Real.cos_arccos (by linarith [Real.exp_pos (-(((N + 1 : ℕ) : ℝ)⁻¹ / Fintype.card (Rest l)))]) (Real.exp_le_one_iff.2 (by
      have : 0 ≤ ((N + 1 : ℕ) : ℝ)⁻¹ / Fintype.card (Rest l) := by positivity
      linarith))
  let F : ZMod l.val → ℝ := fun k => ((if len (k - x 0 timeAxis) ≤ R then 1 else 0) - (if len (k - x 1 timeAxis) ≤ R then 1 else 0) : ℝ) ^ 2
  have pt : ∀ y : Site l, Real.cos (angle l N * cnt R (pairTokens not fun _ : Fin 1 => true) x y) =
      Real.exp (-(((N + 1 : ℕ) : ℝ)⁻¹ / Fintype.card (Rest l)) * F (y timeAxis)) := fun y => by
    have e : cnt R (pairTokens not fun _ : Fin 1 => true) x y = ind R (x 1) y - ind R (x 0) y := by
      unfold cnt
      show ∑ i : Fin 2, _ = _
      rw [Fin.sum_univ_two]
      show sg false * _ + sg true * _ = _
      simp only [sg]; norm_num; ring
    rw [e]
    simp only [F, ind]
    split_ifs <;> simp [q, Real.cos_neg]
  unfold mom
  rw [prod_congr rfl fun y _ => pt y, ← Real.exp_sum, ← mul_sum, sum_time F]
  congr 1
  simp only [F]
  field_simp

theorem sum_sq {L R : ℕ} [NeZero L] (i j : ZMod L) :
    ∑ k : ZMod L, ((if len (k - i) ≤ R then 1 else 0) - (if len (k - j) ≤ R then 1 else 0) : ℝ) ^ 2 =
      (seen R i).card + (seen R j).card - 2 * (seen R i ∩ seen R j).card := by
  have e : ∀ k : ZMod L, ((if len (k - i) ≤ R then 1 else 0) - (if len (k - j) ≤ R then 1 else 0) : ℝ) ^ 2 =
      (if len (k - i) ≤ R then 1 else 0) + (if len (k - j) ≤ R then 1 else 0) - 2 * (if len (k - i) ≤ R ∧ len (k - j) ≤ R then 1 else 0) :=
    fun k => by by_cases a : len (k - i) ≤ R <;> by_cases b : len (k - j) ≤ R <;> simp [a, b]; norm_num
  have f : seen R i ∩ seen R j = univ.filter fun k => len (k - i) ≤ R ∧ len (k - j) ≤ R := by
    ext k; simp [seen]
  simp_rw [e]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, f]
  simp [seen]

/-- **The control is not trivial**: for one test, the pair moments at the distances `1` and `9` stay apart, on all large tori and small spacings. -/
theorem window_moves : ∃ (f : WilsonFamily.SeparatedTest 1) (hf : PosTime f) (c : ℝ), 0 < c ∧ ∀ᶠ p in atTop, ∀ᶠ N in atTop,
    c ≤ ‖(windowFamily haar).smear N p (pairTokens not fun _ : Fin 1 => true) (pairTest f hf 1) -
      (windowFamily haar).smear N p (pairTokens not fun _ : Fin 1 => true) (pairTest f hf 9)‖ := by
  set C := windowFamily haar
  obtain ⟨f, tf, hf, If⟩ := exists_test
  have pos : PosTime f := fun y hy => by
    have := abs_le.1 (show |time (y 0) - 1| ≤ 1 / 2 from tf hy)
    refine ⟨fun i => ?_, fun i j hij => absurd hij (by have := Subsingleton.elim i j; simp [this])⟩
    rw [Subsingleton.elim i 0]; linarith
  set I := (∫ y, ‖f y‖) ^ 2 with hI
  have I0 : 0 < I := by positivity
  have small : Real.exp (-16) ≤ Real.exp (-8) / 8 := by
    have a : Real.exp (-16) = Real.exp (-8) * Real.exp (-8) := by rw [← Real.exp_add]; norm_num
    have b : Real.exp (-8) ≤ 1 / 8 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (8 : ℝ)])
    rw [a]; nlinarith [Real.exp_pos (-8)]
  have e8 := Real.exp_pos (-8)
  refine ⟨f, pos, Real.exp (-8) * I / 2, by positivity, ?_⟩
  have su : ∀ s, ∀ᶠ p in atTop, C.suitable p (pairTest f pos s) := fun s => Sanity.eventually_suitable C id strictMono_id _
  filter_upwards [su 1, su 9, eventually_ge_atTop 40] with p h1 h9 hp
  filter_upwards [(wt_limit f C hf pos h1).eventually_const_lt (show I * (3 / 4) < I by linarith),
    (wt_limit f C hf pos h9).eventually_lt_const (show I < I * 2 by linarith)] with N l1 l2
  have hD : C.mesh N * ((N + 1 : ℕ) : ℝ) = 1 := inv_mul_cancel₀ (by positivity)
  have m0 : 0 < C.mesh N := by show (0 : ℝ) < ((N.succPNat : ℕ) : ℝ)⁻¹; positivity
  haveI : NeZero (C.period p * C.denominator N).val := ⟨PNat.ne_zero _⟩
  have hL : 4 * (4 * (N + 1)) < (C.period p * C.denominator N).val := by
    show _ < ((p.succPNat * N.succPNat : ℕ+) : ℕ)
    rw [PNat.mul_coe]
    show 4 * (4 * (N + 1)) < (p + 1) * (N + 1)
    nlinarith
  let μ : (Fin (1 + 1) → Site (C.period p * C.denominator N)) → ℝ := fun x =>
    mom (4 * (N + 1)) (angle (p.succPNat * N.succPNat) N) (pairTokens not fun _ : Fin 1 => true) x
  have sm : ∀ s, C.smear N p (pairTokens not fun _ : Fin 1 => true) (pairTest f pos s) = ((C.mesh N ^ 8 * ∑ x, wt f C N p s x * μ x : ℝ) : ℂ) :=
    fun s => by
      unfold WilsonFamily.smear
      push_cast
      congr 1
      refine sum_congr rfl fun x _ => ?_
      congr 1
      · exact pairFun_eq f hf s _
      · exact window_moment N p _ x
  have val : ∀ x, μ x = Real.exp (-(C.mesh N * ((2 * (4 * (N + 1)) + 1 : ℕ) + (2 * (4 * (N + 1)) + 1 : ℕ) -
      2 * (seen (4 * (N + 1)) (x 0 timeAxis) ∩ seen (4 * (N + 1)) (x 1 timeAxis)).card))) := fun x => by
    refine (mom_two x).trans ?_
    rw [sum_sq, card_seen (by omega), card_seen (by omega)]
    rfl
  have wt0 : ∀ s x, 0 ≤ wt f C N p s x := fun _ _ => norm_nonneg _
  have near : Real.exp (-8) * (C.mesh N ^ 8 * ∑ x, wt f C N p 1 x) ≤ C.mesh N ^ 8 * ∑ x, wt f C N p 1 x * μ x := by
    rw [mul_left_comm, mul_sum _ _ (Real.exp (-8))]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
    by_cases hx : wt f C N p 1 x = 0
    · rw [hx]; simp
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (wt0 _ _)
    rw [val]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have t := (sep f tf (by omega) hx).2
    have t' : C.mesh N * (len (x 0 timeAxis - x 1 timeAxis) : ℝ) ≤ C.mesh N * ((4 * (N + 1) : ℕ) : ℝ) := by
      refine t.trans (le_of_eq ?_)
      push_cast; push_cast at hD; linear_combination -4 * hD
    have t' : len (x 0 timeAxis - x 1 timeAxis) ≤ 4 * (N + 1) := by exact_mod_cast le_of_mul_le_mul_left t' m0
    have cc : ((4 * (N + 1) + 1 : ℕ) : ℝ) ≤ (seen (4 * (N + 1)) (x 0 timeAxis) ∩ seen (4 * (N + 1)) (x 1 timeAxis)).card := by
      exact_mod_cast card_common hL t'
    have := mul_le_mul_of_nonneg_left cc m0.le
    push_cast at this hD ⊢
    linear_combination 2 * this + 8 * hD
  have far : C.mesh N ^ 8 * ∑ x, wt f C N p 9 x * μ x ≤ Real.exp (-16) * (C.mesh N ^ 8 * ∑ x, wt f C N p 9 x) := by
    rw [mul_left_comm (Real.exp (-16)), mul_sum _ _ (Real.exp (-16))]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
    by_cases hx : wt f C N p 9 x = 0
    · rw [hx]; simp
    rw [mul_comm (Real.exp (-16))]
    refine mul_le_mul_of_nonneg_left ?_ (wt0 _ _)
    rw [val]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have t := (sep f tf (by omega) hx).1
    have t' : C.mesh N * ((8 * (N + 1) : ℕ) : ℝ) < C.mesh N * (len (x 0 timeAxis - x 1 timeAxis) : ℝ) := by
      refine lt_of_lt_of_le ?_ t
      push_cast; push_cast at hD; linarith
    have t' : 8 * (N + 1) < len (x 0 timeAxis - x 1 timeAxis) := by exact_mod_cast lt_of_mul_lt_mul_left t' m0.le
    have dj : seen (4 * (N + 1)) (x 0 timeAxis) ∩ seen (4 * (N + 1)) (x 1 timeAxis) = ∅ := by
      ext k
      simp only [seen, mem_inter, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
      intro a b
      have := len_sub (x 0 timeAxis) (x 1 timeAxis) k
      omega
    rw [dj, card_empty]
    push_cast; push_cast at hD
    nlinarith
  rw [sm, sm, ← Complex.ofReal_sub, Complex.norm_real]
  refine le_trans ?_ (le_abs_self _)
  have b1 := mul_lt_mul_of_pos_left l1 e8
  have b2 := mul_lt_mul_of_pos_left l2 (Real.exp_pos (-16))
  have b3 := mul_le_mul_of_nonneg_right small (show 0 ≤ I * 2 by positivity)
  linarith

/-! ## Two sectors -/

/-- A global sign: the product of all links in direction `0`. -/
def glob {l : ℕ+} (U : Configuration ZZ l) : ℂ := ∏ y : Site l, (sig (U (y, 0)) : ℂ)

/-- **The sector family**: the insertion is the global sign, at every point. -/
abbrev sectorFamily (haar : Measure ZZ.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] : WilsonFamily ZZ :=
  base haar Unit fun _ _ _ _ U => glob U

theorem glob_sq {l : ℕ+} (U : Configuration ZZ l) : glob U * glob U = 1 := by
  unfold glob
  rw [← prod_mul_distrib]
  refine prod_eq_one fun y _ => ?_
  rcases sig_cases (U (y, 0)) with h | h <;> simp [h]

theorem sector_tokenLaws : TokenLaws (sectorFamily haar) id where
  translate _ := Eventually.of_forall fun _ _ x b U => (Equiv.prod_comp (Equiv.addRight b) fun y => (sig (U (y, 0)) : ℂ)).symm
  reflection _ := Eventually.of_forall fun N p x U => by
    let M : Site ((p.succPNat) * N.succPNat) ≃ Site _ := ⟨timeMirror, timeMirror, timeMirror_timeMirror, timeMirror_timeMirror⟩
    refine (M.prod_comp fun y => (sig (U (y, 0)) : ℂ)).symm.trans ?_
    refine Eq.trans ?_ (map_prod (starRingEnd ℂ) _ _).symm
    refine prod_congr rfl fun y _ => ?_
    rw [Complex.conj_ofReal]
    have e2 : timeMirrorLinks U (y, 0) = U (M y, 0) := if_neg (show ¬ ((0 : Axis) = timeAxis) by decide)
    rw [e2]

theorem sector_pair {n : ℕ} (N p : ℕ) (v : Fin (n + n) → Unit) (x) : (sectorFamily haar).finiteMoment N p v x = 1 := by
  haveI := Sanity.wilsonLaw_isProbability (g := ZZ) (p.succPNat * N.succPNat) 0 haar
  have : ∀ U : Configuration ZZ (p.succPNat * N.succPNat), ∏ _i : Fin (n + n), glob U = 1 := fun U => by
    rw [prod_const, card_univ, Fintype.card_fin, pow_add, ← mul_pow, glob_sq, one_pow]
  show ∫ U : Configuration ZZ (p.succPNat * N.succPNat), ∏ _i : Fin (n + n), glob U ∂wilsonLaw ZZ (p.succPNat * N.succPNat) 0 haar = 1
  simp_rw [this]; simp

theorem sector_mean (N p : ℕ) (v : Fin 1 → Unit) (x) : (sectorFamily haar).finiteMoment N p v x = 0 := by
  show ∫ U : Configuration ZZ (p.succPNat * N.succPNat), ∏ _i : Fin 1, glob U ∂wilsonLaw ZZ (p.succPNat * N.succPNat) 0 haar = 0
  simp_rw [Fin.prod_univ_one, glob]
  rw [integral_line fun _ u => (sig u : ℂ)]
  refine prod_eq_zero (mem_univ 0) ?_
  rw [integral_sig haar fun t => (t : ℂ)]; simp

/-- All pair moments have the same limit `|∫ f|²`. -/
theorem sector_limit {n : ℕ} (v : Fin n → Unit) (f : WilsonFamily.SeparatedTest n) (hf : PosTime f) (star' : Unit → Unit) {p s : ℕ}
    (hs : (sectorFamily haar).suitable p (pairTest f hf s)) :
    Tendsto (fun N => (sectorFamily haar).smear N p (pairTokens star' v) (pairTest f hf s)) atTop (𝓝 (star (∫ y, f y) * ∫ y, f y)) := by
  have h := Sanity.riemann (sectorFamily haar) p (pairTest f hf s) hs
  have e : ∫ z, pairTest f hf s z = star (∫ y, f y) * ∫ y, f y := by
    change ∫ z, pairFun f s z = _
    rw [← Spectrum.integral_pairs (s : ℝ)]
    simp_rw [Spectrum.pairFun_glue]
    refine (integral_prod_mul (μ := volume) (ν := volume) (fun y => (starRingEnd ℂ) (f y)) fun y => f y).trans ?_
    rw [integral_conj]; rfl
  rw [e] at h
  refine h.congr fun N => ?_
  unfold WilsonFamily.smear
  congr 1
  exact sum_congr rfl fun x _ => by rw [sector_pair, mul_one]

/-- **`PairDecay` holds with two sectors**, at every rate. -/
theorem sector_pairDecay (m : ℝ) : (sectorFamily haar).PairDecay m := fun star' _ n v f hf => by
  refine ⟨0, fun s s' _ _ η hη => ?_⟩
  have su : ∀ s, ∀ᶠ p in atTop, (sectorFamily haar).suitable p (pairTest f hf s) := fun s => Sanity.eventually_suitable _ id strictMono_id _
  filter_upwards [su s, su s'] with p h1 h2
  have := ((sector_limit v f hf star' h1).sub (sector_limit v f hf star' h2)).norm
  rw [sub_self, norm_zero] at this
  refine ((this.eventually_le_const hη).mono fun N h => ?_).frequently
  rw [zero_mul, zero_add]; exact h

/-- **`LocalDecay` fails with two sectors**, at every rate. -/
theorem sector_not_localDecay {m : ℝ} (hm : 0 < m) : ¬ (sectorFamily haar).LocalDecay m := by
  intro dec
  obtain ⟨f, tf, hf, If⟩ := exists_test
  have pos : PosTime f := fun y hy => by
    have := abs_le.1 (show |time (y 0) - 1| ≤ 1 / 2 from tf hy)
    refine ⟨fun i => ?_, fun i j hij => absurd hij (by have := Subsingleton.elim i j; simp [this])⟩
    rw [Subsingleton.elim i 0]; linarith
  obtain ⟨K, hK⟩ := dec id sector_tokenLaws 1 (fun _ => ()) f pos
  have eI : ∫ y, f y = ((∫ y, ‖f y‖ : ℝ) : ℂ) := by rw [← integral_complex_ofReal]; exact integral_congr_ae (Eventually.of_forall hf)
  set I := (∫ y, ‖f y‖) ^ 2 with hI
  have I0 : 0 < I := by positivity
  obtain ⟨s, h1, h2⟩ : ∃ s : ℕ, 1 ≤ s ∧ K * Real.exp (-(m * s)) ≤ I / 4 := by
    have t : Tendsto (fun s : ℕ => K * Real.exp (-(m * s))) atTop (𝓝 (K * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hm)).const_mul K
    rw [mul_zero] at t
    exact ((eventually_ge_atTop 1).and (t.eventually_le_const (show 0 < I / 4 by positivity))).exists
  have su : ∀ᶠ p in atTop, (sectorFamily haar).suitable p (pairTest f pos s) := Sanity.eventually_suitable _ id strictMono_id _
  obtain ⟨p, h3, h4⟩ := ((hK s h1 (I / 4) (by positivity)).and su).exists
  have l := (sector_limit (haar := haar) (fun _ => ()) f pos id h4).norm
  have n1 : ‖star (∫ y, f y) * ∫ y, f y‖ = I := by rw [norm_mul, norm_star, eI, Complex.norm_real, Real.norm_of_nonneg If.le, hI, sq]
  rw [n1] at l
  obtain ⟨N, h5, h6⟩ := (h3.and_eventually (l.eventually_const_lt (show I * (3 / 4) < I by linarith))).exists
  have z : (sectorFamily haar).smear N p (fun _ : Fin 1 => ()) f = 0 := by
    unfold WilsonFamily.smear
    rw [sum_eq_zero fun x _ => by rw [sector_mean, mul_zero], mul_zero]
  rw [z, mul_zero, sub_zero] at h5
  linarith

/-! ## A gapped selected phase does not save the clause -/

/-- The correlation `1 / (1 + s)` is a positive mixture of decays `exp (-s E)` with energies down to `0`: a phase without a gap. -/
theorem massless_mixture (s : ℕ) : ∫ E in Set.Ioi (0 : ℝ), Real.exp (-(s * E)) * Real.exp (-E) = 1 / (1 + (s : ℝ)) := by
  have h : (0 : ℝ) < 1 + s := by positivity
  have := integral_exp_mul_Ioi (a := -(1 + (s : ℝ))) (by linarith) 0
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq] at this
  rw [← this]
  congr 1; funext E
  rw [← Real.exp_add]; congr 1; ring

/-- **Numbers only.** The mixture of a phase with gap `μ` and a phase with correlation `1 / (1 + s)`, with weights `w` and `u > 0` and one-point
values `a`, `b`, never settles exponentially, although the first phase has a gap. -/
theorem two_phases_never_settle {w u a b μ : ℝ} (hμ : 0 < μ) (hu : 0 < u) {m : ℝ} (hm : 0 < m) :
    let pair : ℕ → ℝ := fun s => w * (a ^ 2 + Real.exp (-(μ * s))) + u * (b ^ 2 + 1 / (1 + (s : ℝ)))
    ¬ ∃ K : ℝ, ∀ s s' : ℕ, 1 ≤ s → s ≤ s' → |pair s - pair s'| ≤ K * Real.exp (-(m * s)) := by
  intro pair ⟨K, hK⟩
  have ex : ∀ {c : ℝ}, 0 < c → Tendsto (fun s : ℕ => Real.exp (-(c * s))) atTop (𝓝 0) := fun hc =>
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have inv : Tendsto (fun s : ℕ => 1 / (1 + (s : ℝ))) atTop (𝓝 0) := by
    simpa [add_comm] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have lim : Tendsto pair atTop (𝓝 (w * (a ^ 2 + 0) + u * (b ^ 2 + 0))) :=
    (((ex hμ).const_add _).const_mul w).add ((inv.const_add _).const_mul u)
  have bd : ∀ s : ℕ, 1 ≤ s → |w * Real.exp (-(μ * s)) + u * (1 / (1 + (s : ℝ)))| ≤ K * Real.exp (-(m * s)) := fun s hs => by
    have h := ((tendsto_const_nhds (x := pair s)).sub lim).abs
    have := le_of_tendsto h ((eventually_ge_atTop s).mono fun s' hs' => hK s s' hs hs')
    refine le_trans (le_of_eq (congrArg abs ?_)) this
    simp only [pair]; ring
  have pw : ∀ {c : ℝ}, 0 < c → Tendsto (fun s : ℕ => (1 + (s : ℝ)) * Real.exp (-(c * s))) atTop (𝓝 0) := fun {c} hc => by
    have a := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_natCast_atTop_atTop (R := ℝ) |>.const_mul_atTop hc)
    have b := (ex hc).add (a.const_mul c⁻¹)
    rw [mul_zero, add_zero] at b
    refine b.congr fun s => ?_
    show Real.exp (-(c * s)) + c⁻¹ * ((c * s) ^ 1 * Real.exp (-(c * s))) = _
    field_simp
  have t := ((pw hm).const_mul K).sub ((pw hμ).const_mul w)
  rw [mul_zero, mul_zero, sub_zero] at t
  obtain ⟨s, h1, h2⟩ := ((eventually_ge_atTop 1).and (t.eventually_lt_const hu)).exists
  have p : (0 : ℝ) < 1 + s := by positivity
  have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (bd s h1)) p.le
  have e : (1 + (s : ℝ)) * (u * (1 / (1 + (s : ℝ)))) = u := by field_simp
  rw [mul_add, e] at this
  linarith

end YangMills.PairReferee

#print axioms YangMills.PairReferee.window_pairDecay
#print axioms YangMills.PairReferee.window_moves
#print axioms YangMills.PairReferee.sector_pairDecay
#print axioms YangMills.PairReferee.sector_not_localDecay
#print axioms YangMills.PairReferee.two_phases_never_settle
