import MassGap.PairReferee
import MassGap.Sanity
import MassGap.Limit

/-! # Negative control for `PairDecay`: correlations with a power law

**The mass gap is not proved.** For every gauge group with more than one element there is a real `WilsonFamily`, with `TokenLaws`, for which
`PairDecay m` is **false** for every `m > 0` (`exists_not_pairDecay`). So the clause is not true by its form, also for `SO(3)` and `SU(2)`.

The family: coupling `0`, so the links are independent. The insertion at `x` is a sum of independent noise over all links in direction `0`, with the
weight `(1 + |t|)⁻²` at time distance `t` from `x`. Its two-point function falls like a power of the distance.

**What this control does not have**: the insertion is not local and not gauge invariant, and the coupling does not run. So it is not one of the
published families. For those, `Strong.Realizes.pairDecay_iff` says when the clause fails. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.PairReferee
open MeasureTheory Filter Finset
open scoped Topology

/-! ## The weight on a cycle -/

section Cycle
variable {L : ℕ} [NeZero L]

/-- Distance to `0` on the cycle. -/
def len (z : ZMod L) : ℕ := z.valMinAbs.natAbs

theorem len_neg (z : ZMod L) : len (-z) = len z := ZMod.natAbs_valMinAbs_neg z

theorem len_add (a b : ZMod L) : len (a + b) ≤ len a + len b := (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)

theorem len_sub (i j k : ZMod L) : len (i - j) ≤ len (k - i) + len (k - j) := by
  have := len_add (-(k - i)) (k - j)
  rw [len_neg] at this
  rwa [show i - j = -(k - i) + (k - j) by ring]

def ker (h : ℝ) (z : ZMod L) : ℝ := ((1 + h * len z) ^ 2)⁻¹

theorem ker_pos {h : ℝ} (h0 : 0 < h) (z : ZMod L) : 0 < ker h z := by unfold ker; positivity

theorem ker_neg (h : ℝ) (z : ZMod L) : ker h (-z) = ker h z := by unfold ker; rw [len_neg]

/-- The two-point function of the model at times `i`, `j`. -/
def corr (h : ℝ) (i j : ZMod L) : ℝ := h * ∑ k, ker h (k - i) * ker h (k - j)

theorem tele {h : ℝ} (h0 : 0 < h) (n : ℕ) : h * ∑ j ∈ range n, ((1 + h * ((j + 1 : ℕ) : ℝ)) ^ 2)⁻¹ ≤ 1 - (1 + h * n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    have : h * ((1 + h * ((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹ ≤ (1 + h * n)⁻¹ - (1 + h * ((n + 1 : ℕ) : ℝ))⁻¹ := by
      have a : 0 < 1 + h * (n : ℝ) := by positivity
      have b : 0 < 1 + h * ((n + 1 : ℕ) : ℝ) := by positivity
      rw [inv_sub_inv a.ne' b.ne', ← div_eq_mul_inv]
      have e : 1 + h * ((n + 1 : ℕ) : ℝ) - (1 + h * n) = h := by push_cast; ring
      rw [e, sq]
      refine div_le_div_of_nonneg_left h0.le (mul_pos a b) (mul_le_mul_of_nonneg_right ?_ b.le)
      push_cast; nlinarith
    linarith

theorem sum_ker {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) : h * ∑ z : ZMod L, ker h z ≤ 4 := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  let F : ℕ → ℝ := fun j => ((1 + h * (j : ℝ)) ^ 2)⁻¹
  have F0 : ∀ j, 0 ≤ F j := fun j => by positivity
  have pt : ∀ z : ZMod (n + 1), ker h z ≤ F z.val + F (n + 1 - z.val) := fun z => by
    have e : len z = min z.val (n + 1 - z.val) := ZMod.valMinAbs_natAbs_eq_min z
    show F (len z) ≤ _
    rw [e]
    rcases min_choice z.val (n + 1 - z.val) with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (F0 _)
    · exact le_add_of_nonneg_left (F0 _)
  have s1 : ∑ z : ZMod (n + 1), F z.val = ∑ j ∈ range (n + 1), F j := Fin.sum_univ_eq_sum_range F (n + 1)
  have s2 : ∑ z : ZMod (n + 1), F (n + 1 - z.val) = ∑ j ∈ range (n + 1), F (j + 1) := by
    rw [← sum_range_reflect]
    refine (Fin.sum_univ_eq_sum_range (fun j => F (n + 1 - j)) (n + 1)).trans (sum_congr rfl fun j hj => ?_)
    have := mem_range.1 hj
    congr 1; omega
  have t := tele h0 (n + 1)
  have t' := tele h0 n
  have i1 : (0 : ℝ) ≤ (1 + h * ((n + 1 : ℕ) : ℝ))⁻¹ := by positivity
  have i2 : (0 : ℝ) ≤ (1 + h * (n : ℝ))⁻¹ := by positivity
  have r1 : h * ∑ j ∈ range (n + 1), F j ≤ 2 := by
    rw [sum_range_succ', mul_add]
    have : F 0 = 1 := by simp [F]
    rw [this]
    change h * ∑ j ∈ range n, ((1 + h * ((j + 1 : ℕ) : ℝ)) ^ 2)⁻¹ + h * 1 ≤ 2
    linarith
  have r2 : h * ∑ j ∈ range (n + 1), F (j + 1) ≤ 1 := by
    change h * ∑ j ∈ range (n + 1), ((1 + h * ((j + 1 : ℕ) : ℝ)) ^ 2)⁻¹ ≤ 1
    linarith
  calc h * ∑ z : ZMod (n + 1), ker h z ≤ h * ∑ z : ZMod (n + 1), (F z.val + F (n + 1 - z.val)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => pt z) h0.le
    _ ≤ 4 := by rw [sum_add_distrib, s1, s2, mul_add]; linarith

/-- The two-point function falls at least like the inverse square of the distance. -/
theorem corr_le {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (i j : ZMod L) : corr h i j ≤ 8 * ((1 + h * len (i - j) / 2) ^ 2)⁻¹ := by
  set q := ((1 + h * len (i - j) / 2) ^ 2)⁻¹ with hq
  have q0 : 0 ≤ q := by positivity
  have far : ∀ z : ZMod L, len (i - j) ≤ 2 * len z → ker h z ≤ q := fun z hz => by
    have : (len (i - j) : ℝ) ≤ 2 * len z := by exact_mod_cast hz
    unfold ker
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
    nlinarith
  have pt : ∀ k, ker h (k - i) * ker h (k - j) ≤ q * (ker h (k - i) + ker h (k - j)) := fun k => by
    have a := (ker_pos h0 (k - i)).le
    have b := (ker_pos h0 (k - j)).le
    rcases le_total (len (k - i)) (len (k - j)) with c | c
    · have := mul_le_mul_of_nonneg_left (far (k - j) (by have := len_sub i j k; omega)) a
      nlinarith [mul_nonneg q0 b]
    · have := mul_le_mul_of_nonneg_right (far (k - i) (by have := len_sub i j k; omega)) b
      nlinarith [mul_nonneg q0 a]
  have sh : ∀ i : ZMod L, ∑ k, ker h (k - i) = ∑ k, ker h k := fun i => (Equiv.subRight i).sum_comp (ker h)
  have t := sum_ker (L := L) h0 h1
  calc corr h i j ≤ h * ∑ k, q * (ker h (k - i) + ker h (k - j)) := mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => pt k) h0.le
    _ = q * (2 * (h * ∑ k : ZMod L, ker h k)) := by rw [← mul_sum, sum_add_distrib, sh, sh]; ring
    _ ≤ q * (2 * 4) := by gcongr
    _ = _ := by ring

/-- The two-point function falls at most like the inverse square of the distance. -/
theorem le_corr {D : ℕ} (hD : 0 < D) (hL : D ≤ L) (i j : ZMod L) :
    1 / 4 * ((2 + (D : ℝ)⁻¹ * len (i - j)) ^ 2)⁻¹ ≤ corr (D : ℝ)⁻¹ i j := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  set h := (D : ℝ)⁻¹ with hh
  have h0 : 0 < h := by positivity
  set q := ((2 + h * len (i - j)) ^ 2)⁻¹ with hq
  have q0 : 0 ≤ q := by positivity
  let e : ℕ → ZMod L := fun m => i + m
  have inj : Set.InjOn e (range D) := fun a ha b hb hab => by
    have ha := mem_range.1 (mem_coe.1 ha)
    have hb := mem_range.1 (mem_coe.1 hb)
    have := congrArg ZMod.val (add_left_cancel hab)
    rwa [ZMod.val_natCast_of_lt (ha.trans_le hL), ZMod.val_natCast_of_lt (hb.trans_le hL)] at this
  have pt : ∀ m ∈ range D, 1 / 4 * q ≤ ker h (e m - i) * ker h (e m - j) := fun m hm => by
    have hm := mem_range.1 hm
    have l1 : len ((m : ℕ) : ZMod L) ≤ m := by
      have : len ((m : ℕ) : ZMod L) = min _ _ := ZMod.valMinAbs_natAbs_eq_min _
      rw [this, ZMod.val_natCast_of_lt (hm.trans_le hL)]; exact min_le_left _ _
    have m1 : h * (m : ℝ) ≤ 1 := by
      rw [hh, inv_mul_le_iff₀ hD', mul_one]; exact_mod_cast hm.le
    have e1 : e m - i = m := by simp [e]
    have l2 : len (e m - j) ≤ m + len (i - j) := by
      rw [show e m - j = (m : ZMod L) + (i - j) by simp only [e]; ring]
      exact (len_add _ _).trans (by omega)
    have r1 : (len ((m : ℕ) : ZMod L) : ℝ) ≤ m := by exact_mod_cast l1
    have r2 : (len (e m - j) : ℝ) ≤ m + len (i - j) := by exact_mod_cast l2
    have a : 1 / 4 ≤ ker h (e m - i) := by
      rw [e1]; unfold ker
      rw [one_div]
      refine inv_anti₀ (by positivity) ?_
      have : 1 + h * (len ((m : ℕ) : ZMod L) : ℝ) ≤ 2 := by nlinarith
      calc _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        _ = 4 := by norm_num
    have b : q ≤ ker h (e m - j) := by
      unfold ker
      refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
      nlinarith
    exact mul_le_mul a b q0 (ker_pos h0 _).le
  have s : (D : ℝ) * (1 / 4 * q) ≤ ∑ k, ker h (k - i) * ker h (k - j) := by
    calc (D : ℝ) * (1 / 4 * q) = ∑ _m ∈ range D, 1 / 4 * q := by simp
      _ ≤ ∑ m ∈ range D, ker h (e m - i) * ker h (e m - j) := sum_le_sum pt
      _ = ∑ k ∈ (range D).image e, ker h (k - i) * ker h (k - j) := (sum_image (f := fun k => ker h (k - i) * ker h (k - j)) inj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => (mul_pos (ker_pos h0 _) (ker_pos h0 _)).le
  calc 1 / 4 * q = h * ((D : ℝ) * (1 / 4 * q)) := by rw [hh]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left s h0.le

end Cycle

/-! ## Independent links -/

section Links
variable {g : GaugeGroup} {haar : Measure g.image} [IsProbabilityMeasure haar] {l : ℕ+}

theorem wilsonLaw_zero : wilsonLaw g l 0 haar = Measure.pi fun _ => haar := by
  unfold wilsonLaw
  simp

/-- Noise with mean `0` and variance `1`. -/
structure Noise (haar : Measure g.image) where
  ξ : g.image → ℝ
  cont : Continuous ξ
  bound : ℝ
  le (u) : |ξ u| ≤ bound
  mean : ∫ u, ξ u ∂haar = 0
  var : ∫ u, ξ u * ξ u ∂haar = 1

variable (X : Noise haar)

theorem noise_two (e e' : Site l × Axis) :
    ∫ U : Configuration g l, X.ξ (U e) * X.ξ (U e') ∂(Measure.pi fun _ => haar) = if e = e' then 1 else 0 := by
  have ev : ∀ (φ : g.image → ℝ), Measurable φ → ∀ e : Site l × Axis,
      ∫ U : Configuration g l, φ (U e) ∂(Measure.pi fun _ => haar) = ∫ u, φ u ∂haar := fun φ hφ e => by
    have mp := measurePreserving_eval (fun _ : Site l × Axis => haar) e
    have h := integral_map (μ := Measure.pi fun _ : Site l × Axis => haar) (f := φ) mp.measurable.aemeasurable hφ.aestronglyMeasurable
    rw [mp.map_eq] at h
    exact h.symm
  have m := X.cont.measurable
  split_ifs with h
  · subst h; rw [ev (fun u => X.ξ u * X.ξ u) (m.mul m), X.var]
  · have ind := (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Site l × Axis => haar) (X := fun _ => X.ξ) fun _ => m.aemeasurable).indepFun h
    rw [ind.integral_fun_mul_eq_mul_integral (m.comp (measurable_pi_apply _)).aestronglyMeasurable
      (m.comp (measurable_pi_apply _)).aestronglyMeasurable, ev _ m, X.mean, zero_mul]

theorem noise_sum (A B : Site l → ℝ) : ∫ U : Configuration g l, (∑ y, A y * X.ξ (U (y, 0))) * (∑ y, B y * X.ξ (U (y, 0)))
    ∂(Measure.pi fun _ => haar) = ∑ y, A y * B y := by
  have m := X.cont.measurable
  have b0 : 0 ≤ X.bound := (abs_nonneg _).trans (X.le 1)
  have i : ∀ y z : Site l, Integrable (fun U : Configuration g l => A y * B z * (X.ξ (U (y, 0)) * X.ξ (U (z, 0)))) (Measure.pi fun _ => haar) :=
    fun y z => (Integrable.of_bound ((m.comp (measurable_pi_apply _)).mul (m.comp (measurable_pi_apply _))).aestronglyMeasurable
      (X.bound * X.bound) (Eventually.of_forall fun U => by
        show |X.ξ (U (y, 0)) * X.ξ (U (z, 0))| ≤ _
        rw [abs_mul]; exact mul_le_mul (X.le _) (X.le _) (abs_nonneg _) b0)).const_mul _
  have e : ∀ U : Configuration g l, (∑ y, A y * X.ξ (U (y, 0))) * (∑ y, B y * X.ξ (U (y, 0))) =
      ∑ y, ∑ z, A y * B z * (X.ξ (U (y, 0)) * X.ξ (U (z, 0))) := fun U => by
    rw [sum_mul_sum]; exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun z _ => i y z]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ fun z _ => i y z]
  simp_rw [integral_const_mul, noise_two X]
  simp [Prod.ext_iff]

end Links

/-! ## The family -/

/-- The number of sites of one time slice. -/
abbrev Rest (l : ℕ+) := {j : Axis // j ≠ timeAxis} → ZMod l.val

theorem sum_time {l : ℕ+} (F : ZMod l.val → ℝ) : ∑ y : Site l, F (y timeAxis) = Fintype.card (Rest l) * ∑ k, F k := by
  rw [← (Equiv.funSplitAt timeAxis (ZMod l.val)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.funSplitAt, Equiv.piSplitAt_symm_apply, dite_true]
  simp [mul_sum]

variable {g : GaugeGroup}

/-- The field: noise, averaged with the weight `ker` in time and evenly in space. -/
def field {haar : Measure g.image} (X : Noise haar) {l : ℕ+} (h : ℝ) (x : Site l) (U : Configuration g l) : ℝ :=
  √(h / Fintype.card (Rest l)) * ∑ y : Site l, ker h (y timeAxis - x timeAxis) * X.ξ (U (y, 0))

theorem field_two {haar : Measure g.image} [IsProbabilityMeasure haar] (X : Noise haar) {l : ℕ+} {h : ℝ} (h0 : 0 < h) (x x' : Site l) :
    ∫ U, field X h x U * field X h x' U ∂wilsonLaw g l 0 haar = corr h (x timeAxis) (x' timeAxis) := by
  have c : (0 : ℝ) < Fintype.card (Rest l) := by exact_mod_cast Fintype.card_pos
  have e : ∀ U : Configuration g l, field X h x U * field X h x' U = h / Fintype.card (Rest l) *
      ((∑ y : Site l, ker h (y timeAxis - x timeAxis) * X.ξ (U (y, 0))) * ∑ y : Site l, ker h (y timeAxis - x' timeAxis) * X.ξ (U (y, 0))) :=
    fun U => by
      have := Real.mul_self_sqrt (div_pos h0 c).le
      unfold field
      linear_combination ((∑ y : Site l, ker h (y timeAxis - x timeAxis) * X.ξ (U (y, 0))) *
        ∑ y : Site l, ker h (y timeAxis - x' timeAxis) * X.ξ (U (y, 0))) * this
  rw [wilsonLaw_zero]
  simp_rw [e]
  rw [integral_const_mul, noise_sum X, sum_time fun k => ker h (k - x timeAxis) * ker h (k - x' timeAxis), corr]
  field_simp

theorem field_add {haar : Measure g.image} (X : Noise haar) {l : ℕ+} (h : ℝ) (x b : Site l) (U : Configuration g l) :
    field X h (x + b) U = field X h x fun e => U (e.1 + b, e.2) := by
  unfold field
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight b)]
  refine sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_addRight, Pi.add_apply, add_sub_add_right_eq_sub]

theorem field_mirror {haar : Measure g.image} (X : Noise haar) {l : ℕ+} (h : ℝ) (x : Site l) (U : Configuration g l) :
    field X h (timeMirror x) U = field X h x (timeMirrorLinks U) := by
  unfold field
  congr 1
  let M : Site l ≃ Site l := ⟨timeMirror, timeMirror, timeMirror_timeMirror, timeMirror_timeMirror⟩
  rw [← M.sum_comp]
  refine sum_congr rfl fun y _ => ?_
  have e1 : ker h (M y timeAxis - timeMirror x timeAxis) = ker h (y timeAxis - x timeAxis) := by
    rw [← ker_neg]; congr 1
    simp only [M, Equiv.coe_fn_mk, timeMirror, if_true]; ring
  have e2 : timeMirrorLinks U (y, 0) = U (M y, 0) := if_neg (show ¬ ((0 : Axis) = timeAxis) by decide)
  rw [e1, e2]

/-- A family with coupling `0`, periods `p + 1` and spacings `1 / (N + 1)`. The insertions are free. -/
abbrev base (haar : Measure g.image) [hp : IsProbabilityMeasure haar] [hh : haar.IsHaarMeasure] (Tok : Type)
    (ins : (N p : ℕ) → Tok → Site (p.succPNat * N.succPNat) → Configuration g (p.succPNat * N.succPNat) → ℂ) : WilsonFamily g where
  period p := p.succPNat
  denominator N := N.succPNat
  periodStrict _ _ h := Nat.succ_lt_succ h
  denominatorStrict _ _ h := Nat.succ_lt_succ h
  beta _ _ := 0
  haar := haar
  probability := hp
  invariantHaar := hh
  Token := Tok
  insertion := ins

variable {haar : Measure g.image} [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (X : Noise haar)

/-- **The control**: one insertion, the averaged noise. -/
abbrev noiseFamily (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (X : Noise haar) : WilsonFamily g :=
  base haar Unit fun N _ _ x U => (field X ((N.succPNat : ℕ) : ℝ)⁻¹ x U : ℂ)

theorem noise_continuous (N p v x) : Continuous ((noiseFamily haar X).insertion N p v x) := by
  refine Complex.continuous_ofReal.comp (continuous_const.mul (continuous_finsetSum _ fun y _ => continuous_const.mul ?_))
  exact X.cont.comp (continuous_apply _)

theorem noise_tokenLaws : TokenLaws (noiseFamily haar X) id where
  translate _ := Eventually.of_forall fun _ _ x b U => congrArg Complex.ofReal (field_add X _ x b U)
  reflection _ := Eventually.of_forall fun _ _ x U => (congrArg Complex.ofReal (field_mirror X _ x U)).trans (Complex.conj_ofReal _).symm

/-! ## One pair of points -/

section Pair
variable (f : WilsonFamily.SeparatedTest 1)

/-- The absolute value of the test of the pair at one lattice configuration. -/
def wt (C : WilsonFamily g) (N p s : ℕ) (x : Fin (1 + 1) → Site (C.period p * C.denominator N)) : ℝ :=
  ‖pairFun f s (WithLp.toLp 2 fun i => C.place N p (x i))‖

theorem pairFun_eq (hf : ∀ y, f y = (‖f y‖ : ℂ)) (s : ℕ) (z : Points (1 + 1)) : pairFun f s z = (‖pairFun f s z‖ : ℂ) := by
  unfold pairFun
  rw [norm_mul, norm_star, hf (reflectBlock _), hf (shiftBlock _ _)]
  simp

theorem smear_noise (hf : ∀ y, f y = (‖f y‖ : ℂ)) (hp : PosTime f) (N p s : ℕ) :
    (noiseFamily haar X).smear N p (pairTokens id fun _ : Fin 1 => ()) (pairTest f hp s) =
      (((noiseFamily haar X).mesh N ^ 8 * ∑ x, wt f (noiseFamily haar X) N p s x * corr ((noiseFamily haar X).mesh N) (x 0 timeAxis) (x 1 timeAxis) : ℝ) : ℂ) := by
  unfold WilsonFamily.smear
  push_cast
  congr 1
  refine sum_congr rfl fun x _ => ?_
  congr 1
  · exact pairFun_eq f hf s _
  · unfold WilsonFamily.finiteMoment
    have h0 : 0 < (noiseFamily haar X).mesh N := by
      show (0 : ℝ) < ((N.succPNat : ℕ) : ℝ)⁻¹
      positivity
    refine Eq.trans ?_ (integral_complex_ofReal.trans (congrArg Complex.ofReal (field_two X h0 (x 0) (x 1))))
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    show ∏ i : Fin 2, _ = _
    rw [Fin.prod_univ_two]
    push_cast; rfl

/-- The time separation of the two points of a pair, if the test function sits near time `1`. -/
theorem sep {Tok : Type} {ins} (tf : tsupport f ⊆ {y | |time (y 0) - 1| ≤ 1 / 2}) {N p s : ℕ} (big : 2 * (s + 3) < p + 1) {x} (hx : wt f (base haar Tok ins) N p s x ≠ 0) :
    (s : ℝ) + 1 ≤ (base haar Tok ins).mesh N * len (x 0 timeAxis - x 1 timeAxis) ∧
      (base haar Tok ins).mesh N * len (x 0 timeAxis - x 1 timeAxis) ≤ s + 3 := by
  set h := (base haar Tok ins).mesh N with hh
  have hD : h * ((N + 1 : ℕ) : ℝ) = 1 := inv_mul_cancel₀ (by positivity)
  have h0 : 0 < h := by show (0 : ℝ) < ((N.succPNat : ℕ) : ℝ)⁻¹; positivity
  have hx' := norm_ne_zero_iff.1 hx
  unfold pairFun at hx'
  have a := tf (subset_tsupport _ (star_ne_zero.1 (left_ne_zero_of_mul hx')))
  have b := tf (subset_tsupport _ (right_ne_zero_of_mul hx'))
  set u := (x 0 timeAxis).valMinAbs with hu
  set v := (x 1 timeAxis).valMinAbs with hv
  have ea : time ((reflectBlock (leftBlock (WithLp.toLp 2 fun i => (base haar Tok ins).place N p (x i)))) 0) = -(h * u) := time_mirror _
  have eb : time ((shiftBlock (s : ℝ) (rightBlock (WithLp.toLp 2 fun i => (base haar Tok ins).place N p (x i)))) 0) = h * v - s := by
    change h * v - (EuclideanSpace.single timeAxis (s : ℝ) : Spacetime) timeAxis = _
    simp
  rw [Set.mem_setOf_eq, ea, abs_le] at a
  rw [Set.mem_setOf_eq, eb, abs_le] at b
  haveI : NeZero ((base haar Tok ins).period p * (base haar Tok ins).denominator N).val := ⟨PNat.ne_zero _⟩
  have eL : (((base haar Tok ins).period p * (base haar Tok ins).denominator N).val : ℤ) = (p + 1) * (N + 1) := by
    show (((p.succPNat * N.succPNat : ℕ+) : ℕ) : ℤ) = _
    rw [PNat.mul_coe]; push_cast; rfl
  have bigR : 2 * ((s : ℝ) + 3) < p + 1 := by exact_mod_cast big
  have cube : h * (((p : ℝ) + 1) * (N + 1)) = p + 1 := by push_cast at hD; linear_combination (p + 1 : ℝ) * hD
  have key : (x 0 timeAxis - x 1 timeAxis).valMinAbs = u - v := by
    refine (ZMod.valMinAbs_spec _ _).2 ⟨by rw [Int.cast_sub, hu, hv, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs], ?_⟩
    rw [eL]
    have l1 : h * (((v - u : ℤ) : ℝ) * 2) < h * (((p : ℝ) + 1) * (N + 1)) := by rw [cube]; push_cast; linarith
    have l1 := lt_of_mul_lt_mul_left l1 h0.le
    have l2 : (0 : ℝ) < h * ((v - u : ℤ) : ℝ) := by push_cast; have : (0 : ℝ) ≤ s := Nat.cast_nonneg s; linarith
    have l2 := pos_of_mul_pos_right l2 h0.le
    have m1 : (v - u) * 2 < ((p : ℤ) + 1) * (N + 1) := by exact_mod_cast l1
    have m2 : 0 < v - u := by exact_mod_cast l2
    constructor <;> [linarith; nlinarith [mul_pos (show (0 : ℤ) < p + 1 by positivity) (show (0 : ℤ) < N + 1 by positivity)]]
  have el : h * (len (x 0 timeAxis - x 1 timeAxis) : ℝ) = h * v - h * u := by
    have l2 : (0 : ℝ) < h * ((v - u : ℤ) : ℝ) := by push_cast; have : (0 : ℝ) ≤ s := Nat.cast_nonneg s; linarith
    have m2 : 0 < v - u := by exact_mod_cast pos_of_mul_pos_right l2 h0.le
    have : ((len (x 0 timeAxis - x 1 timeAxis) : ℕ) : ℤ) = v - u := by unfold len; rw [key]; omega
    have : (len (x 0 timeAxis - x 1 timeAxis) : ℝ) = ((v - u : ℤ) : ℝ) := by exact_mod_cast this
    rw [this]; push_cast; ring
  rw [el]
  constructor <;> linarith

/-- The sum of the weights tends to `(∫ f)²`. -/
theorem wt_limit (C : WilsonFamily g) (hf : ∀ y, f y = (‖f y‖ : ℂ)) (hp : PosTime f) {p s : ℕ} (hs : C.suitable p (pairTest f hp s)) :
    Tendsto (fun N => C.mesh N ^ 8 * ∑ x, wt f C N p s x) atTop (𝓝 ((∫ y, ‖f y‖) ^ 2)) := by
  have h := Sanity.riemann C p (pairTest f hp s) hs
  have e : ∫ z, pairTest f hp s z = (((∫ y, ‖f y‖) ^ 2 : ℝ) : ℂ) := by
    change ∫ z, pairFun f s z = _
    rw [← Spectrum.integral_pairs (s : ℝ)]
    have : (fun q : Points 1 × Points 1 => pairFun f s (Spectrum.glue Spectrum.mirrorIso q.1 (q.2 + Spectrum.lift 1 s))) =
        fun q => ((‖f q.1‖ : ℝ) : ℂ) * ((‖f q.2‖ : ℝ) : ℂ) := by
      funext q
      rw [Spectrum.pairFun_glue, hf q.1, hf q.2]; simp
    rw [this]
    refine (integral_prod_mul (μ := volume) (ν := volume) (fun y : Points 1 => ((‖f y‖ : ℝ) : ℂ)) fun y => ((‖f y‖ : ℝ) : ℂ)).trans ?_
    rw [integral_complex_ofReal]; push_cast; ring
  rw [e] at h
  have h' := (Complex.continuous_re.tendsto _).comp h
  rw [Complex.ofReal_re] at h'
  refine h'.congr fun N => ?_
  have : (C.mesh N : ℂ) ^ (4 * (1 + 1)) * ∑ x : Fin (1 + 1) → Site (C.period p * C.denominator N),
      pairTest f hp s (WithLp.toLp 2 fun i => C.place N p (x i)) =
        ((C.mesh N ^ 8 * ∑ x, wt f C N p s x : ℝ) : ℂ) := by
    push_cast
    congr 1
    exact sum_congr rfl fun x _ => pairFun_eq f hf s _
  exact (congrArg Complex.re this).trans (Complex.ofReal_re _)

end Pair

/-! ## The clause fails -/

theorem exists_test : ∃ f : WilsonFamily.SeparatedTest 1, tsupport f ⊆ {y | |time (y 0) - 1| ≤ 1 / 2} ∧
    (∀ y, f y = (‖f y‖ : ℂ)) ∧ 0 < ∫ y, ‖f y‖ := by
  let c : Points 1 := WithLp.toLp 2 fun _ => EuclideanSpace.single timeAxis 1
  obtain ⟨f, h1, h2, h3⟩ := WilsonFamily.exists_bump (x := c) (ρ := 1 / 2) (by norm_num) fun y _ => Function.injective_of_subsingleton _
  refine ⟨f, h1.trans fun y hy => ?_, h2, h3⟩
  have a : ‖(y - c) 0 timeAxis‖ ≤ ‖y - c‖ := (PiLp.norm_apply_le _ _).trans (PiLp.norm_apply_le _ _)
  have b : (y - c) 0 timeAxis = time (y 0) - 1 := by
    change y 0 timeAxis - (EuclideanSpace.single timeAxis (1 : ℝ) : Spacetime) timeAxis = _
    simp [time]
  rw [b, Real.norm_eq_abs] at a
  exact a.trans (by simpa [dist_eq_norm] using hy)

/-- **`PairDecay` fails for the noise family**, at every rate. -/
theorem not_pairDecay_noise {m : ℝ} (hm : 0 < m) : ¬ (noiseFamily haar X).PairDecay m := by
  intro dec
  set C := noiseFamily haar X
  obtain ⟨f, tf, hf, If⟩ := exists_test
  have pos : PosTime f := fun y hy => by
    have := abs_le.1 (show |time (y 0) - 1| ≤ 1 / 2 from tf hy)
    refine ⟨fun i => ?_, fun i j hij => absurd hij (by have := Subsingleton.elim i j; simp [this])⟩
    rw [Subsingleton.elim i 0]; linarith
  obtain ⟨K, hK⟩ := dec id (noise_tokenLaws X) 1 (fun _ => ()) f pos
  set I := (∫ y, ‖f y‖) ^ 2 with hI
  have I0 : 0 < I := by positivity
  let lo : ℕ → ℝ := fun s => 1 / 4 * (((s : ℝ) + 5) ^ 2)⁻¹
  let up : ℕ → ℝ := fun s => 8 * ((1 + ((s : ℝ) + 1) / 2) ^ 2)⁻¹
  have lo0 : ∀ s, 0 < lo s := fun s => by positivity
  have up0 : ∀ s, 0 < up s := fun s => by positivity
  -- the exponential loses against the power
  obtain ⟨s, hs1, hs⟩ : ∃ s : ℕ, 1 ≤ s ∧ K * Real.exp (-(m * s)) ≤ lo s * I / 8 := by
    have t : Tendsto (fun s : ℕ => (((s : ℝ) + 5) ^ 2) * Real.exp (-(m * s))) atTop (𝓝 0) := by
      have a := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        ((tendsto_atTop_add_const_right atTop (5 * m) (tendsto_natCast_atTop_atTop (R := ℝ) |>.const_mul_atTop hm)))
      have b := a.const_mul (Real.exp (5 * m) / m ^ 2)
      rw [mul_zero] at b
      refine b.congr fun s => ?_
      show Real.exp (5 * m) / m ^ 2 * ((m * (s : ℝ) + 5 * m) ^ 2 * Real.exp (-(m * s + 5 * m))) = _
      have : Real.exp (-(m * s)) = Real.exp (5 * m) * Real.exp (-(m * s + 5 * m)) := by rw [← Real.exp_add]; congr 1; ring
      rw [this]; field_simp
    have t' := (t.const_mul K).eventually_le_const (show K * 0 < I / 32 by rw [mul_zero]; positivity)
    obtain ⟨s, h1, h2⟩ := ((eventually_ge_atTop 1).and t').exists
    refine ⟨s, h1, ?_⟩
    have p5 : (0 : ℝ) < ((s : ℝ) + 5) ^ 2 := by positivity
    have : K * Real.exp (-(m * s)) = K * (((s : ℝ) + 5) ^ 2 * Real.exp (-(m * s))) * (((s : ℝ) + 5) ^ 2)⁻¹ := by field_simp
    rw [this]
    calc _ ≤ I / 32 * (((s : ℝ) + 5) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by simp only [lo]; ring
  obtain ⟨s', hs', hup⟩ : ∃ s' : ℕ, s ≤ s' ∧ up s' ≤ lo s / 8 := by
    have t : Tendsto up atTop (𝓝 0) := by
      have a : Tendsto (fun s : ℕ => (1 + ((s : ℝ) + 1) / 2) ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_left _ _
          ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_div_const two_pos))
      simpa using a.inv_tendsto_atTop.const_mul 8
    obtain ⟨s', h⟩ := ((eventually_ge_atTop s).and (t.eventually_le_const (show 0 < lo s / 8 by have := lo0 s; positivity))).exists
    exact ⟨s', h⟩
  have hη : 0 < lo s * I / 8 := by have := lo0 s; positivity
  have su : ∀ s, ∀ᶠ p in atTop, C.suitable p (pairTest f pos s) := fun s => Sanity.eventually_suitable C id strictMono_id _
  obtain ⟨p, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((hK s s' hs1 hs' _ hη).and (su s)).and (su s')).and (eventually_ge_atTop (2 * (s' + 3))) |>.exists
  have l1 := (wt_limit f C hf pos h2).eventually_const_lt (show I * (3 / 4) < I by linarith)
  have l2 := (wt_limit f C hf pos h3).eventually_lt_const (show I < I * 2 by linarith)
  obtain ⟨N, ⟨bad, l1⟩, l2⟩ := ((h1.and_eventually l1).and_eventually l2).exists
  have mesh : C.mesh N = ((N + 1 : ℕ) : ℝ)⁻¹ := rfl
  have h0 : 0 < C.mesh N := by rw [mesh]; positivity
  have hle : C.mesh N ≤ 1 := by rw [mesh]; exact inv_le_one_of_one_le₀ (by push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  haveI : NeZero (C.period p * C.denominator N).val := ⟨PNat.ne_zero _⟩
  have wt0 : ∀ s x, 0 ≤ wt f (noiseFamily haar X) N p s x := fun _ _ => norm_nonneg _
  have low : lo s * (C.mesh N ^ 8 * ∑ x, wt f (noiseFamily haar X) N p s x) ≤
      C.mesh N ^ 8 * ∑ x, wt f (noiseFamily haar X) N p s x * corr (C.mesh N) (x 0 timeAxis) (x 1 timeAxis) := by
    rw [mul_left_comm, mul_sum _ _ (lo s)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
    by_cases hx : wt f (noiseFamily haar X) N p s x = 0
    · rw [hx]; simp
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (wt0 _ _)
    have t := (sep f tf (by omega) hx).2
    refine le_trans ?_ (le_corr (D := N + 1) (Nat.succ_pos N) ?_ _ _)
    · refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)) (by norm_num)
      change 2 + C.mesh N * _ ≤ _
      linarith
    · show N + 1 ≤ ((p.succPNat * N.succPNat : ℕ+) : ℕ)
      rw [PNat.mul_coe]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos p)
  have high : C.mesh N ^ 8 * ∑ x, wt f (noiseFamily haar X) N p s' x * corr (C.mesh N) (x 0 timeAxis) (x 1 timeAxis) ≤
      up s' * (C.mesh N ^ 8 * ∑ x, wt f (noiseFamily haar X) N p s' x) := by
    rw [mul_left_comm (up s'), mul_sum _ _ (up s')]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
    by_cases hx : wt f (noiseFamily haar X) N p s' x = 0
    · rw [hx]; simp
    rw [mul_comm (up s')]
    refine mul_le_mul_of_nonneg_left ((corr_le h0 hle _ _).trans ?_) (wt0 _ _)
    have t := (sep f tf (by omega) hx).1
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)) (by norm_num)
    linarith
  rw [smear_noise X f hf pos, smear_noise X f hf pos, ← Complex.ofReal_sub, Complex.norm_real] at bad
  have b1 := (le_abs_self _).trans bad
  have b2 := mul_lt_mul_of_pos_left l1 (lo0 s)
  have b3 := mul_lt_mul_of_pos_left l2 (up0 s')
  have b4 := mul_le_mul_of_nonneg_right hup (show 0 ≤ I * 2 by positivity)
  have b5 := mul_pos (lo0 s) I0
  linarith

/-- Every group with more than one element carries noise. -/
theorem exists_noise [Nontrivial g.image] : Nonempty (Noise haar) := by
  haveI := compactSpace_image g
  obtain ⟨u, hu⟩ := exists_ne (1 : g.image)
  let ψ : g.image → ℝ := fun x => ∑ i, ∑ j, ‖(x.1.1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) i j - (1 : Matrix _ _ ℂ) i j‖
  have cψ : Continuous ψ := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (((continuous_subtype_val.comp continuous_subtype_val).matrix_elem i j).sub continuous_const).norm
  have ii : ∀ {φ : g.image → ℝ}, Continuous φ → Integrable φ haar := fun hφ =>
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let φ : g.image → ℝ := fun x => ψ x - ∫ y, ψ y ∂haar
  have cφ : Continuous φ := cψ.sub continuous_const
  have mφ : ∫ x, φ x ∂haar = 0 := by
    show ∫ x, (ψ x - _) ∂haar = 0
    rw [integral_sub (ii cψ) (integrable_const _)]; simp
  have hv : 0 < ∫ x, φ x * φ x ∂haar := by
    have nz : ∃ x, φ x ≠ 0 := by
      by_contra h
      push Not at h
      have a := h u; have b := h 1
      have one : ψ 1 = 0 := sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
        show ‖(1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) i j - (1 : Matrix _ _ ℂ) i j‖ = 0
        rw [sub_self, norm_zero]
      have two : ψ u = 0 := by simp only [φ] at a b; linarith
      have t := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => norm_nonneg _).1 two
      refine hu (Subtype.ext (Subtype.ext (Matrix.ext fun i j => sub_eq_zero.1 (norm_eq_zero.1 ?_))))
      exact (sum_eq_zero_iff_of_nonneg fun j _ => norm_nonneg _).1 (t i (mem_univ i)) j (mem_univ j)
    obtain ⟨x, hx⟩ := nz
    exact (cφ.mul cφ).integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
      (fun x => mul_self_nonneg _) (x := x) (mul_self_ne_zero.2 hx)
  set v := ∫ x, φ x * φ x ∂haar
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun x => (√v)⁻¹ * φ x) (continuous_const.mul cφ).continuousOn
  refine ⟨⟨fun x => (√v)⁻¹ * φ x, continuous_const.mul cφ, b, fun x => hb x trivial, ?_, ?_⟩⟩
  · rw [integral_const_mul, mφ, mul_zero]
  · have : ∀ x, (√v)⁻¹ * φ x * ((√v)⁻¹ * φ x) = v⁻¹ * (φ x * φ x) := fun x => by
      have : (√v)⁻¹ * (√v)⁻¹ = v⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hv.le]
      rw [← this]; ring
    simp_rw [this]
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hv.ne'

/-- **Negative control, real definition.** Every gauge group with more than one element, simple or not, has a Wilson family with continuous
insertions and `TokenLaws` for which `PairDecay` fails at every rate. -/
theorem exists_not_pairDecay (g : GaugeGroup) [Nontrivial g.image] : ∃ C : WilsonFamily g, TokenLaws C id ∧
    (∀ N p v x, Continuous (C.insertion N p v x)) ∧ ∀ m : ℝ, 0 < m → ¬ C.PairDecay m := by
  haveI := compactSpace_image g
  let μ : Measure g.image := Measure.haarMeasure ⊤
  haveI : IsProbabilityMeasure μ := ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts g.image))⟩
  obtain ⟨X⟩ := exists_noise (haar := μ)
  exact ⟨noiseFamily μ X, noise_tokenLaws X, noise_continuous X, fun m hm => not_pairDecay_noise X hm⟩

end YangMills.PairReferee

#print axioms YangMills.PairReferee.not_pairDecay_noise
#print axioms YangMills.PairReferee.exists_not_pairDecay
