import MassGap.UltraSlab

/-! # The seed of the box test from two typical boundary slices, in one step

**The mass gap is not proved.** Take the torus of the box test and hold its first slice fixed. `TypicalPair` says: for **two typical** choices of that slice
the laws of the opposite slice differ by at most `ε` in total variation. Typical means outside a set of probability at most `θ`. No influence is
counted per changed link or per changed cell, and no intermediate boundary occurs.

* `slabIndep_of_typicalPair`: then the two slices are independent up to `ε + 4 θ`;
* `typicalPair_of_slabIndep`: conversely, independence up to `η` gives `TypicalPair` with `ε = 2 t` and `θ = η / t`, for every `t > 0`;
* `seedAlongCouplings_iff_onePair`: so for fixed `ε, θ > 0` with `ε + 4 θ ≤ 0.0142` the seed of the box test holds **exactly if** `OnePair C Q ε θ` holds
  for some physical size `Q`. The condition is **open**, and it asks nothing that the seed does not give. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.Converse
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 BoxBridge
open YangMills.Transfer YangMills.Transfer.Slab YangMills.UltraSlab

/-! ## Two variables with a symmetric joint density -/

section Abstract
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {k : Y × Y → ℝ}

/-- The density of one variable. -/
def side (ν : Measure Y) (k : Y × Y → ℝ) (x : Y) : ℝ := ∫ y, k (x, y) ∂ν

/-- The mean of `f` in the law of the second variable, if the first one is `x`. -/
def cond (ν : Measure Y) (k : Y × Y → ℝ) (x : Y) (f : Y → ℝ) : ℝ := (∫ y, f y * k (x, y) ∂ν) / side ν k x

/-- Outside a set `A` of probability at most `θ`, two values of the first variable give laws of the second one that differ by at most `ε`. -/
def Pairs (ν : Measure Y) (k : Y × Y → ℝ) (ε θ : ℝ) : Prop :=
  ∃ A : Set Y, MeasurableSet A ∧ (∫ x, Aᶜ.indicator (fun _ => 1) x * side ν k x ∂ν) / (∫ x, side ν k x ∂ν) ≤ θ ∧
    ∀ x ∈ A, ∀ x' ∈ A, ∀ f : Y → ℝ, Measurable f → (∀ y, |f y| ≤ 1) → |cond ν k x f - cond ν k x' f| ≤ ε

variable (mk : Measurable k) (k0 : ∀ q, 0 ≤ k q) (k1 : ∀ q, k q ≤ 1) (sym : ∀ x y, k (x, y) = k (y, x))
include mk k0 k1

theorem side_meas : Measurable (side ν k) := (mk.stronglyMeasurable.integral_prod_right').measurable

theorem side_nonneg (x : Y) : 0 ≤ side ν k x := integral_nonneg fun _ => k0 _

theorem int_of_le {Z : Type*} [MeasurableSpace Z] {m : Measure Z} [IsFiniteMeasure m] {f : Z → ℝ} (mf : Measurable f) {c : ℝ} (h : ∀ z, |f z| ≤ c) :
    Integrable f m := Integrable.of_bound mf.aestronglyMeasurable c (Eventually.of_forall h)

theorem abs_mul_k {f : Y × Y → ℝ} (hf : ∀ q, |f q| ≤ 1) (q : Y × Y) : |f q * k q| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (k0 q)]; exact mul_le_one₀ (hf q) (k0 q) (k1 q)

theorem side_le (x : Y) : side ν k x ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun y => k (x, y)) (C := 1) (Eventually.of_forall fun y => by
    rw [Real.norm_of_nonneg (k0 _)]; exact k1 _)
  simpa [side] using (le_abs_self _).trans this

theorem cond_mul (x : Y) (f : Y → ℝ) : side ν k x * cond ν k x f = ∫ y, f y * k (x, y) ∂ν := by
  by_cases h : side ν k x = 0
  · have : ∀ᵐ y ∂ν, k (x, y) = 0 := (integral_eq_zero_iff_of_nonneg (fun _ => k0 _)
      (int_of_le mk k0 k1 (mk.comp measurable_prodMk_left) (c := 1) fun y => by rw [abs_of_nonneg (k0 _)]; exact k1 _)).1 h
    rw [h, zero_mul]
    refine (integral_eq_zero_of_ae ?_).symm
    filter_upwards [this] with y hy
    rw [hy, mul_zero]; rfl
  · rw [cond, mul_div_cancel₀ _ h]

theorem abs_cond_le (x : Y) {f : Y → ℝ} (hf : ∀ y, |f y| ≤ 1) : |cond ν k x f| ≤ 1 := by
  have h : |∫ y, f y * k (x, y) ∂ν| ≤ side ν k x := by
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      (int_of_le mk k0 k1 (mk.comp measurable_prodMk_left) (c := 1) fun y => by rw [abs_of_nonneg (k0 _)]; exact k1 _)
      (Eventually.of_forall fun y => ?_))
    dsimp only
    rw [abs_mul, abs_of_nonneg (k0 _)]
    exact mul_le_of_le_one_left (k0 _) (hf y)
  rw [cond, abs_div, abs_of_nonneg (side_nonneg mk k0 k1 x)]
  exact div_le_one_of_le₀ h (side_nonneg mk k0 k1 x)

include sym

/-- **Two typical values are enough for near independence.** -/
theorem near_of_pairs {ε θ : ℝ} (hε : 0 ≤ ε) (h : Pairs ν k ε θ) {F : Y × Y → ℝ} (mF : Measurable F) (hF : ∀ q, |F q| ≤ 1) :
    |(∫ q, F q * k q ∂(ν.prod ν)) / (∫ x, side ν k x ∂ν) -
      (∫ q, F q * (side ν k q.1 * side ν k q.2) ∂(ν.prod ν)) / (∫ x, side ν k x ∂ν) ^ 2| ≤ ε + 4 * θ := by
  obtain ⟨A, mA, hA, h⟩ := h
  set s := side ν k with hs
  have ms : Measurable s := side_meas mk k0 k1
  have s0 : ∀ x, 0 ≤ s x := side_nonneg mk k0 k1
  have s1 : ∀ x, |s x| ≤ 1 := fun x => by rw [abs_of_nonneg (s0 x)]; exact side_le mk k0 k1 x
  set Z := ∫ x, s x ∂ν with hZ
  have Z0 : 0 ≤ Z := integral_nonneg s0
  let I : Y → ℝ := Aᶜ.indicator fun _ => 1
  have mI : Measurable I := measurable_const.indicator mA.compl
  have I0 : ∀ x, 0 ≤ I x := Set.indicator_nonneg fun _ _ => zero_le_one
  have I1 : ∀ x, I x ≤ 1 := Set.indicator_le_self' fun _ _ => zero_le_one
  have θ0 : 0 ≤ θ := (div_nonneg (integral_nonneg fun x => mul_nonneg (I0 x) (s0 x)) Z0).trans hA
  rcases Z0.eq_or_lt with hz | hz
  · rw [← hz]; simp; positivity
  let c : Y × Y → ℝ := fun q => ∫ y, F (q.1, y) * k (q.2, y) ∂ν
  have mc : Measurable c := by
    have : Measurable fun q : (Y × Y) × Y => F (q.1.1, q.2) * k (q.1.2, q.2) :=
      (mF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (mk.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact (this.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have mFx : ∀ x, Measurable fun y => F (x, y) := fun x => mF.comp measurable_prodMk_left
  have ec : ∀ x x', c (x, x') = s x' * cond ν k x' fun y => F (x, y) := fun x x' =>
    (cond_mul mk k0 k1 x' _).symm
  have c1 : ∀ q, |c q| ≤ 1 := fun q => by
    rw [show c q = c (q.1, q.2) from rfl, ec, abs_mul]
    exact mul_le_one₀ (s1 _) (abs_nonneg _) (abs_cond_le mk k0 k1 _ fun y => hF _)
  have m2 : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun ha hb => abs_mul_le_one ha hb
  have e1 : ∫ q, F q * k q ∂(ν.prod ν) = ∫ x, c (x, x) ∂ν :=
    integral_prod _ (int_of_le mk k0 k1 (mF.mul mk) (abs_mul_k mk k0 k1 hF))
  have e2 : ∫ q, F q * (s q.1 * s q.2) ∂(ν.prod ν) = ∫ x, s x * ∫ x', c (x, x') ∂ν ∂ν := by
    have i0 : Integrable (fun q : Y × Y => F q * (s q.1 * s q.2)) (ν.prod ν) :=
      int_of_le mk k0 k1 (mF.mul ((ms.comp measurable_fst).mul (ms.comp measurable_snd))) fun q => m2 (hF q) (m2 (s1 _) (s1 _))
    rw [integral_prod _ i0]
    congr 1; funext x
    have : ∫ x', c (x, x') ∂ν = ∫ y, F (x, y) * s y ∂ν := by
      show ∫ x', ∫ y, F (x, y) * k (x', y) ∂ν ∂ν = _
      rw [integral_integral_swap (int_of_le mk k0 k1 (((mFx x).comp measurable_snd).mul mk) (c := 1) fun q => by
        show |F (x, q.2) * k q| ≤ 1
        rw [abs_mul, abs_of_nonneg (k0 q)]; exact mul_le_one₀ (hF _) (k0 q) (k1 q))]
      congr 1; funext y
      rw [integral_const_mul]
      congr 1
      show _ = ∫ x', k (y, x') ∂ν
      congr 1; funext x'; exact sym _ _
    rw [this, ← integral_const_mul]
    congr 1; funext y; ring
  let g : Y × Y → ℝ := fun q => s q.2 * c (q.1, q.1) - s q.1 * c q
  have mcd : Measurable fun q : Y × Y => c (q.1, q.1) := mc.comp (measurable_fst.prodMk measurable_fst)
  have i1 : Integrable (fun q : Y × Y => s q.2 * c (q.1, q.1)) (ν.prod ν) :=
    int_of_le mk k0 k1 ((ms.comp measurable_snd).mul mcd) fun q => m2 (s1 _) (c1 _)
  have i2 : Integrable (fun q : Y × Y => s q.1 * c q) (ν.prod ν) :=
    int_of_le mk k0 k1 ((ms.comp measurable_fst).mul mc) fun q => m2 (s1 _) (c1 _)
  have e3 : ∫ q, g q ∂(ν.prod ν) = Z * (∫ x, c (x, x) ∂ν) - ∫ x, s x * ∫ x', c (x, x') ∂ν ∂ν := by
    rw [integral_sub i1 i2, integral_prod _ i1, integral_prod _ i2]
    congr 1
    · rw [hZ, ← integral_const_mul]
      congr 1; funext x
      dsimp only
      rw [integral_mul_const]
    · congr 1; funext x
      exact integral_const_mul (s x) fun x' => c (x, x')
  have pw : ∀ q, |g q| ≤ s q.1 * s q.2 * (ε + 2 * (I q.1 + I q.2)) := fun ⟨x, x'⟩ => by
    have e : g (x, x') = s x * s x' * (cond ν k x (fun y => F (x, y)) - cond ν k x' fun y => F (x, y)) := by
      show s x' * c (x, x) - s x * c (x, x') = _
      rw [ec, ec]; ring
    rw [e, abs_mul, abs_of_nonneg (mul_nonneg (s0 x) (s0 x'))]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (s0 x) (s0 x'))
    by_cases h1 : x ∈ A ∧ x' ∈ A
    · have := h x h1.1 x' h1.2 _ (mFx x) fun y => hF _
      have a := I0 x; have b := I0 x'
      show _ ≤ ε + 2 * (I x + I x')
      linarith
    · have big : 1 ≤ I x + I x' := by
        have a := I0 x; have b := I0 x'
        rcases not_and_or.1 h1 with h1 | h1
        · have : I x = 1 := Set.indicator_of_mem (show x ∈ Aᶜ from h1) _
          linarith
        · have : I x' = 1 := Set.indicator_of_mem (show x' ∈ Aᶜ from h1) _
          linarith
      have t := (abs_sub _ _).trans (add_le_add (abs_cond_le (ν := ν) mk k0 k1 x fun y => hF (x, y)) (abs_cond_le (ν := ν) mk k0 k1 x' fun y => hF (x, y)))
      show _ ≤ ε + 2 * (I x + I x')
      linarith
  have ii : Integrable (fun x => I x * s x) ν := int_of_le mk k0 k1 (mI.mul ms) fun x => m2 (by rw [abs_of_nonneg (I0 x)]; exact I1 x) (s1 x)
  have is : Integrable s ν := int_of_le mk k0 k1 ms s1
  have j1 : Integrable (fun q : Y × Y => s q.1 * s q.2) (ν.prod ν) := is.mul_prod is
  have j2 := ii.mul_prod is
  have j3 := is.mul_prod ii
  have total : ∫ q, s q.1 * s q.2 * (ε + 2 * (I q.1 + I q.2)) ∂(ν.prod ν) = Z ^ 2 * ε + 4 * (Z * ∫ x, I x * s x ∂ν) := by
    have e : (fun q : Y × Y => s q.1 * s q.2 * (ε + 2 * (I q.1 + I q.2))) =
        fun q => ε * (s q.1 * s q.2) + 2 * (I q.1 * s q.1 * s q.2) + 2 * (s q.1 * (I q.2 * s q.2)) := by funext q; ring
    have j12 : Integrable (fun q : Y × Y => ε * (s q.1 * s q.2) + 2 * (I q.1 * s q.1 * s q.2)) (ν.prod ν) := (j1.const_mul ε).add (j2.const_mul 2)
    rw [e, integral_add j12 (j3.const_mul 2), integral_add (j1.const_mul ε) (j2.const_mul 2),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_prod_mul, integral_prod_mul (μ := ν) (ν := ν) (fun x => I x * s x) s,
      integral_prod_mul (μ := ν) (ν := ν) s fun x => I x * s x, ← hZ]
    ring
  have ig : Integrable (fun q => s q.1 * s q.2 * (ε + 2 * (I q.1 + I q.2))) (ν.prod ν) := by
    refine (((j1.const_mul ε).add (j2.const_mul 2)).add (j3.const_mul 2)).congr (Eventually.of_forall fun q => ?_)
    show ε * (s q.1 * s q.2) + 2 * (I q.1 * s q.1 * s q.2) + 2 * (s q.1 * (I q.2 * s q.2)) = _
    ring
  have bd : |∫ q, g q ∂(ν.prod ν)| ≤ Z ^ 2 * ε + 4 * (Z * ∫ x, I x * s x ∂ν) := by
    rw [← total]
    exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) ig (Eventually.of_forall pw))
  have hA' : ∫ x, I x * s x ∂ν ≤ θ * Z := (div_le_iff₀ hz).1 hA
  have fin : (∫ q, F q * k q ∂(ν.prod ν)) / Z - (∫ q, F q * (s q.1 * s q.2) ∂(ν.prod ν)) / Z ^ 2 = (∫ q, g q ∂(ν.prod ν)) / Z ^ 2 := by
    rw [e1, e2, e3]; field_simp
  rw [fin, abs_div, abs_of_pos (pow_pos hz 2), div_le_iff₀ (pow_pos hz 2)]
  refine bd.trans ?_
  have := mul_le_mul_of_nonneg_left hA' hz.le
  nlinarith

/-- **Near independence gives the bound for typical pairs**, for every `t > 0`. -/
theorem pairs_of_near {η t : ℝ} (hη : 0 ≤ η) (ht : 0 < t) (h : ∀ F : Y × Y → ℝ, Measurable F → (∀ q, |F q| ≤ 1) →
      |(∫ q, F q * k q ∂(ν.prod ν)) / (∫ x, side ν k x ∂ν) -
        (∫ q, F q * (side ν k q.1 * side ν k q.2) ∂(ν.prod ν)) / (∫ x, side ν k x ∂ν) ^ 2| ≤ η) : Pairs ν k (2 * t) (η / t) := by
  set s := side ν k with hs
  have ms : Measurable s := side_meas mk k0 k1
  have s0 : ∀ x, 0 ≤ s x := side_nonneg mk k0 k1
  have s1 : ∀ x, |s x| ≤ 1 := fun x => by rw [abs_of_nonneg (s0 x)]; exact side_le mk k0 k1 x
  set Z := ∫ x, s x ∂ν with hZ
  have Z0 : 0 ≤ Z := integral_nonneg s0
  rcases Z0.eq_or_lt with hz | hz
  · refine ⟨∅, MeasurableSet.empty, ?_, fun x hx => hx.elim⟩
    rw [← hs, ← hZ, ← hz, div_zero]; positivity
  let D : Y × Y → ℝ := fun q => k q / Z - s q.1 * s q.2 / Z ^ 2
  have mD : Measurable D := (mk.div_const _).sub (((ms.comp measurable_fst).mul (ms.comp measurable_snd)).div_const _)
  have ik : Integrable k (ν.prod ν) := int_of_le mk k0 k1 mk (c := 1) fun q => by rw [abs_of_nonneg (k0 q)]; exact k1 q
  have is : Integrable s ν := int_of_le mk k0 k1 ms s1
  have iD : Integrable D (ν.prod ν) := (ik.div_const _).sub ((is.mul_prod is).div_const _)
  -- the best test function
  let F : Y × Y → ℝ := fun q => if 0 ≤ D q then 1 else -1
  have mF : Measurable F := Measurable.ite (measurableSet_le measurable_const mD) measurable_const measurable_const
  have hF : ∀ q, |F q| ≤ 1 := fun q => by simp only [F]; split_ifs <;> simp
  have FD : ∀ q, F q * D q = |D q| := fun q => by
    simp only [F]; split_ifs with hq
    · rw [one_mul, abs_of_nonneg hq]
    · rw [neg_one_mul, abs_of_neg (not_le.1 hq)]
  have tot : ∫ q, |D q| ∂(ν.prod ν) ≤ η := by
    have e : ∫ q, |D q| ∂(ν.prod ν) = (∫ q, F q * k q ∂(ν.prod ν)) / Z - (∫ q, F q * (s q.1 * s q.2) ∂(ν.prod ν)) / Z ^ 2 := by
      rw [← integral_div, ← integral_div, ← integral_sub]
      · congr 1; funext q; rw [← FD]; simp only [D]; ring
      · exact (int_of_le mk k0 k1 (mF.mul mk) (abs_mul_k mk k0 k1 hF)).div_const _
      · exact (int_of_le mk k0 k1 (mF.mul ((ms.comp measurable_fst).mul (ms.comp measurable_snd))) fun q =>
          abs_mul_le_one (hF q) (abs_mul_le_one (s1 _) (s1 _))).div_const _
    rw [e]; exact (le_abs_self _).trans (h F mF hF)
  let T : Y → ℝ := fun x => ∫ y, |D (x, y)| ∂ν
  have mT : Measurable T := ((mD.abs).stronglyMeasurable.integral_prod_right').measurable
  have iT : Integrable T ν := iD.abs.integral_prod_left
  have T0 : ∀ x, 0 ≤ T x := fun x => integral_nonneg fun _ => abs_nonneg _
  have eT : ∫ x, T x ∂ν ≤ η := by rw [← integral_prod _ iD.abs]; exact tot
  refine ⟨{x | 0 < s x ∧ T x ≤ t * (s x / Z)}, (measurableSet_lt measurable_const ms).inter (measurableSet_le mT ((ms.div_const _).const_mul _)), ?_, ?_⟩
  · set A : Set Y := {x | 0 < s x ∧ T x ≤ t * (s x / Z)}
    have mA : MeasurableSet A := (measurableSet_lt measurable_const ms).inter (measurableSet_le mT ((ms.div_const _).const_mul _))
    have pw : ∀ x, Aᶜ.indicator (fun _ => (1 : ℝ)) x * s x ≤ Z / t * T x := fun x => by
      have r0 : 0 ≤ Z / t * T x := mul_nonneg (by positivity) (T0 x)
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx), zero_mul]; exact r0
      · rw [Set.indicator_of_mem (show x ∈ Aᶜ from hx), one_mul]
        rcases (s0 x).eq_or_lt with h0 | h0
        · rw [← h0]; exact r0
        · have : t * (s x / Z) < T x := not_le.1 fun h' => hx ⟨h0, h'⟩
          rw [div_mul_eq_mul_div, le_div_iff₀ ht]
          have := mul_le_mul_of_nonneg_left this.le hz.le
          have e : Z * (t * (s x / Z)) = s x * t := by field_simp
          rwa [e] at this
    rw [div_le_iff₀ hz]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) x) (s0 x))
      (iT.const_mul (Z / t)) (Eventually.of_forall pw)).trans ?_
    rw [integral_const_mul]
    calc Z / t * ∫ x, T x ∂ν ≤ Z / t * η := mul_le_mul_of_nonneg_left eT (by positivity)
      _ = _ := by ring
  · have near : ∀ x, 0 < s x → T x ≤ t * (s x / Z) → ∀ f : Y → ℝ, Measurable f → (∀ y, |f y| ≤ 1) →
        |cond ν k x f - (∫ y, f y * s y ∂ν) / Z| ≤ t := fun x h0 hx f mf hf => by
      have i1 : Integrable (fun y => f y * k (x, y)) ν := int_of_le mk k0 k1 (mf.mul (mk.comp measurable_prodMk_left)) (c := 1) fun y => by
        rw [abs_mul, abs_of_nonneg (k0 _)]; exact mul_le_one₀ (hf y) (k0 _) (k1 _)
      have i2 : Integrable (fun y => f y * s y) ν := int_of_le mk k0 k1 (mf.mul ms) fun y => abs_mul_le_one (hf y) (s1 y)
      have e : cond ν k x f - (∫ y, f y * s y ∂ν) / Z = Z / s x * ∫ y, f y * D (x, y) ∂ν := by
        have : (fun y => f y * D (x, y)) = fun y => f y * k (x, y) / Z - s x / Z ^ 2 * (f y * s y) := by funext y; simp only [D]; ring
        rw [this, integral_sub (i1.div_const _) (i2.const_mul _), integral_div, integral_const_mul, cond, ← hs]
        field_simp
      have b : |∫ y, f y * D (x, y) ∂ν| ≤ T x := by
        refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (((((mk.comp measurable_prodMk_left).div_const Z).sub ((ms.const_mul (s x)).div_const (Z ^ 2))).abs.aestronglyMeasurable |>
            fun m => Integrable.of_bound m (1 / Z + 1 / Z ^ 2) (Eventually.of_forall fun y => ?_))) (Eventually.of_forall fun y => ?_))
        · show ‖|k (x, y) / Z - s x * s y / Z ^ 2|‖ ≤ _
          rw [Real.norm_eq_abs, abs_abs]
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_div, abs_of_pos hz, abs_of_nonneg (k0 _)]; exact div_le_div_of_nonneg_right (k1 _) hz.le
          · rw [abs_div, abs_of_pos (pow_pos hz 2)]; exact div_le_div_of_nonneg_right (abs_mul_le_one (s1 _) (s1 _)) (by positivity)
        · show |f y * D (x, y)| ≤ |D (x, y)|
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hf y)
      rw [e, abs_mul, abs_of_pos (div_pos hz h0)]
      calc Z / s x * |∫ y, f y * D (x, y) ∂ν| ≤ Z / s x * (t * (s x / Z)) := mul_le_mul_of_nonneg_left (b.trans hx) (by positivity)
        _ = t := by field_simp
    rintro x ⟨h1, h2⟩ x' ⟨h1', h2'⟩ f mf hf
    have a := near x h1 h2 f mf hf
    have b := near x' h1' h2' f mf hf
    rw [abs_sub_comm] at b
    exact (abs_sub_le _ ((∫ y, f y * s y ∂ν) / Z) _).trans (by linarith)

end Abstract

/-! ## The two slices of the box test -/

section Slab
variable {d : ℕ} (G : YangMillsMassGap.G5A.UGroup d) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)]

/-- **Two typical first slices give nearly the same law of the opposite slice.** The torus has time length `2 (m + 1)` and cross-section `S`. The square of the
kernel is the joint density of the two slices (`integral_pair`), so `Converse.cond` is the law of the second slice, given the first. -/
def TypicalPair (β : ℝ) (m : ℕ) (ε θ : ℝ) : Prop := Pairs (sHaarG G (S := S)) (fun q => kpowG G β m q ^ 2) ε θ

variable {G S}

theorem slabIndep_of_typicalPair {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {ε θ : ℝ} (hε : 0 ≤ ε) (h : TypicalPair G S β m ε θ) :
    SlabIndep G S β m (ε + 4 * θ) := fun F mF hF => by
  rw [slabMean_sub hβ m mF hF]
  exact near_of_pairs ((measurable_kpow β m).pow_const 2) (fun _ => sq_nonneg _) (fun q => (le_abs_self _).trans (kpow_sq_le hβ m q))
    (fun x y => by rw [kpow_symm hβ m]) hε h mF hF

theorem typicalPair_of_slabIndep {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {η t : ℝ} (hη : 0 ≤ η) (ht : 0 < t) (h : SlabIndep G S β m η) :
    TypicalPair G S β m (2 * t) (η / t) :=
  pairs_of_near ((measurable_kpow β m).pow_const 2) (fun _ => sq_nonneg _) (fun q => (le_abs_self _).trans (kpow_sq_le hβ m q))
    (fun x y => by rw [kpow_symm hβ m]) hη ht fun F mF hF => by
      have := h F mF hF
      rw [slabMean_sub hβ m mF hF] at this
      exact this

theorem TypicalPair.mono {β : ℝ} {m : ℕ} {ε ε' θ θ' : ℝ} (h : TypicalPair G S β m ε θ) (h1 : ε ≤ ε') (h2 : θ ≤ θ') : TypicalPair G S β m ε' θ' := by
  obtain ⟨A, mA, hA, h⟩ := h
  exact ⟨A, mA, hA.trans h2, fun x hx x' hx' f mf hf => (h x hx x' hx' f mf hf).trans h1⟩

end Slab

/-! ## One physical size -/

variable {g : GaugeGroup}

/-- **OPEN. One step between two typical boundaries**, on the torus of the box test of physical size `2 Q × (4 Q)³`, at every large period, for infinitely many
spacings. -/
def OnePair (C : WilsonFamily g) (Q : ℕ+) (ε θ : ℝ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
    TypicalPair (toUGroup g) (Sl (2 * (2 * (Q * C.denominator N)))) (C.beta N p) (((Q * C.denominator N : ℕ+) : ℕ) - 1) ε θ

theorem oneSlab_of_onePair {C : WilsonFamily g} (reg : WilsonRegularity C) {Q : ℕ+} {ε θ : ℝ} (hε : 0 ≤ ε) (h : OnePair C Q ε θ) :
    OneSlab C Q (ε + 4 * θ) :=
  h.mono fun p hp => (hp.and_eventually reg.eventually_beta_pos).mono fun _ hN => slabIndep_of_typicalPair (hN.2 p).le hε hN.1

theorem onePair_of_oneSlab {C : WilsonFamily g} (reg : WilsonRegularity C) {Q : ℕ+} {η t : ℝ} (hη : 0 ≤ η) (ht : 0 < t) (h : OneSlab C Q η) :
    OnePair C Q (2 * t) (η / t) :=
  h.mono fun p hp => (hp.and_eventually reg.eventually_beta_pos).mono fun _ hN => typicalPair_of_slabIndep (hN.2 p).le hη ht hN.1

/-- **The seed of the box test holds exactly if one pair does**, at some physical size, for any fixed `ε, θ > 0` with `ε + 4 θ ≤ 0.0142`. -/
theorem seedAlongCouplings_iff_onePair {C : WilsonFamily g} (reg : WilsonRegularity C) {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) (h : ε + 4 * θ ≤ 0.0142) :
    C.SeedAlongCouplings ↔ ∃ Q : ℕ+, OnePair C Q ε θ := by
  refine ⟨fun seed => ?_, fun ⟨Q, hQ⟩ => seedAlongCouplings_of_oneSlab reg h (oneSlab_of_onePair reg hε.le hQ)⟩
  obtain ⟨Q, hQ⟩ := oneSlab_of_seedAlongCouplings reg seed (show 0 < ε / 2 * θ by positivity)
  refine ⟨Q, (onePair_of_oneSlab reg (by positivity) (half_pos hε) hQ).mono fun p hp => hp.mono fun N hN => hN.mono (by linarith) (le_of_eq ?_)⟩
  field_simp

/-- **SU(2)** from the published theorem (not verified here) and one pair in each published family. The pair is **open**. -/
theorem su2_massGapStrong_of_onePair (published : UpstreamFullExistence)
    (openPair : ∀ (B : Strong.Maxwell.Reference Sanity.SU2) (C : WilsonFamily Sanity.SU2), Strong.Realizes B C → ∃ Q : ℕ+, OnePair C Q 0.01 0.001) :
    YangMillsMassGapStrongFor Sanity.SU2 :=
  su2_massGapStrong published fun B C hC =>
    (seedAlongCouplings_iff_onePair hC.upstream.construction.1 (by norm_num) (by norm_num) (by norm_num)).2 (openPair B C hC)

end YangMills.Converse

#print axioms YangMills.Converse.slabIndep_of_typicalPair
#print axioms YangMills.Converse.typicalPair_of_slabIndep
#print axioms YangMills.Converse.seedAlongCouplings_iff_onePair
#print axioms YangMills.Converse.su2_massGapStrong_of_onePair
