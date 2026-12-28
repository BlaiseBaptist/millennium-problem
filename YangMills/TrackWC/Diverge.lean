import YangMills.TrackWC.Comm

/-!
# Track WC, part 8: the commutator integral diverges

`Jc_div`: `β³ Jc N β ρ → ∞`. The four vectors are taken nearly parallel: `h 0 = a` with largest coordinate
`a 0 ≥ 1` and the others in a tube of width `1/a 0` and length `a 0` around the line of `a`. The volume is
`∫ 256 da₀ / a₀ = ∞`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace YangMills.TrackWC

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The tube around the line of `a`. -/
def Tb (a : V3) : Set V3 := {x | x 0 ∈ Set.Icc 0 (a 0) ∧
  ∀ j : Fin 2, x j.succ - x 0 * (a j.succ / a 0) ∈ Set.Icc (-(1 / a 0)) (1 / a 0)}

/-- The cone around the first axis. -/
def Cn : Set V3 := {a | a 0 ∈ Set.Ici 1 ∧ ∀ j : Fin 2, a j.succ ∈ Set.Icc (-(a 0)) (a 0)}

theorem self_mem_Tb {a : V3} (ha : a ∈ Cn) : a ∈ Tb a := by
  have h1 : (1 : ℝ) ≤ a 0 := ha.1
  have h0 : 0 < a 0 := by linarith
  refine ⟨⟨h0.le, le_rfl⟩, fun j => ?_⟩
  rw [mul_div_cancel₀ _ h0.ne', sub_self]
  have : 0 < 1 / a 0 := by positivity
  exact ⟨by linarith, this.le⟩

theorem cv_Tb {a x y : V3} (ha : a ∈ Cn) (hx : x ∈ Tb a) (hy : y ∈ Tb a) : nsq (cv x y) ≤ 176 := by
  have h1 : (1 : ℝ) ≤ a 0 := ha.1
  have h0 : 0 < a 0 := by linarith
  have r : ∀ j : Fin 2, |a j.succ / a 0| ≤ 1 := fun j => by
    rw [abs_div, abs_of_pos h0, div_le_one h0]; exact abs_le.2 (ha.2 j)
  have hd1 : 1 / a 0 ≤ 1 := by rw [div_le_one h0]; exact h1
  have hd0 : 0 < 1 / a 0 := by positivity
  have hd : a 0 * (1 / a 0) = 1 := mul_one_div_cancel h0.ne'
  have ex1 := fun j => abs_le.2 (hx.2 j)
  have ey1 := fun j => abs_le.2 (hy.2 j)
  have x0 : |x 0| ≤ a 0 := by rw [abs_of_nonneg hx.1.1]; exact hx.1.2
  have y0 : |y 0| ≤ a 0 := by rw [abs_of_nonneg hy.1.1]; exact hy.1.2
  have r1 := r 0
  have r2 := r 1
  have a1 := ex1 0
  have a2 := ex1 1
  have b1 := ey1 0
  have b2 := ey1 1
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at r1 r2 a1 a2 b1 b2
  set δ := 1 / a 0
  obtain ⟨u1, hu1⟩ : ∃ u, u = x 1 - x 0 * (a 1 / a 0) := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u, u = x 2 - x 0 * (a 2 / a 0) := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ u, u = y 1 - y 0 * (a 1 / a 0) := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ u, u = y 2 - y 0 * (a 2 / a 0) := ⟨_, rfl⟩
  rw [← hu1] at a1; rw [← hu2] at a2; rw [← hv1] at b1; rw [← hv2] at b2
  set s := a 1 / a 0
  set t := a 2 / a 0
  have m1 : ∀ p q : ℝ, |p| ≤ a 0 → |q| ≤ δ → |p * q| ≤ 1 := fun p q hp hq => by
    rw [abs_mul, ← hd]; exact mul_le_mul hp hq (abs_nonneg _) h0.le
  have m2 : ∀ p q : ℝ, |p| ≤ 1 → |q| ≤ 1 → |p * q| ≤ 1 := fun p q hp hq => by
    rw [abs_mul]; exact mul_le_one₀ hp (abs_nonneg _) hq
  have e1 : x 1 = x 0 * s + u1 := by rw [hu1]; ring
  have e2 : x 2 = x 0 * t + u2 := by rw [hu2]; ring
  have e3 : y 1 = y 0 * s + v1 := by rw [hv1]; ring
  have e4 : y 2 = y 0 * t + v2 := by rw [hv2]; ring
  have c0 : cv x y 0 = 2 * ((x 0 * v2) * s + (y 0 * u1) * t + u1 * v2 - (x 0 * v1) * t - (y 0 * u2) * s
      - u2 * v1) := by simp only [cv, Matrix.cons_val_zero]; rw [e1, e2, e3, e4]; ring
  have c1 : cv x y 1 = 2 * (y 0 * u2 - x 0 * v2) := by
    simp only [cv, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [e2, e4]; ring
  have c2 : cv x y 2 = 2 * (x 0 * v1 - y 0 * u1) := by
    simp only [cv, Matrix.cons_val]; rw [e1, e3]; ring
  have k1 := abs_le.1 (m2 _ _ (m1 _ _ x0 b2) r1)
  have k2 := abs_le.1 (m2 _ _ (m1 _ _ y0 a1) r2)
  have k3 := abs_le.1 (m2 _ _ (a1.trans hd1) (b2.trans hd1))
  have k4 := abs_le.1 (m2 _ _ (m1 _ _ x0 b1) r2)
  have k5 := abs_le.1 (m2 _ _ (m1 _ _ y0 a2) r1)
  have k6 := abs_le.1 (m2 _ _ (a2.trans hd1) (b1.trans hd1))
  have j1 := abs_le.1 (m1 _ _ y0 a2)
  have j2 := abs_le.1 (m1 _ _ x0 b2)
  have j3 := abs_le.1 (m1 _ _ x0 b1)
  have j4 := abs_le.1 (m1 _ _ y0 a1)
  have s0 : cv x y 0 ^ 2 ≤ 12 ^ 2 := sq_le_sq' (by rw [c0]; linarith) (by rw [c0]; linarith)
  have s1 : cv x y 1 ^ 2 ≤ 4 ^ 2 := sq_le_sq' (by rw [c1]; linarith) (by rw [c1]; linarith)
  have s2 : cv x y 2 ^ 2 ≤ 4 ^ 2 := sq_le_sq' (by rw [c2]; linarith) (by rw [c2]; linarith)
  rw [nsq_eq]; linarith

theorem continuous_coord (j : Fin 3) : Measurable fun x : V3 => x j := measurable_pi_apply j

/-- Indicator function. -/
def ind {X : Type*} (S : Set X) : X → ℝ≥0∞ := S.indicator fun _ => 1

theorem measurable_ind {X : Type*} [MeasurableSpace X] {S : Set X} (h : MeasurableSet S) :
    Measurable (ind S) := measurable_const.indicator h

theorem ind_prod2 (P : Prop) (p : Fin 2 → Prop) [Decidable P] [DecidablePred p] :
    (if P ∧ ∀ j, p j then (1 : ℝ≥0∞) else 0) = (if P then 1 else 0) * ∏ j, if p j then 1 else 0 := by
  rw [Fin.prod_univ_two]
  by_cases h : P <;> by_cases h0 : p 0 <;> by_cases h1 : p 1 <;> simp [h, h0, h1, Fin.forall_fin_two]

theorem vol_slab (c r : ℝ) :
    ∫⁻ x : ℝ, ind {x : ℝ | x - c ∈ Set.Icc (-r) r} x = ENNReal.ofReal (2 * r) := by
  have : {x : ℝ | x - c ∈ Set.Icc (-r) r} = Set.Icc (c - r) (c + r) := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [this, ind, lintegral_indicator measurableSet_Icc, setLIntegral_const, one_mul, Real.volume_Icc]
  congr 1; ring

/-- Volume of a set given by a base coordinate and two slabs. -/
theorem vol_slabs {S : Set ℝ} (hS : MeasurableSet S) {c : Fin 2 → ℝ → ℝ} (hc : ∀ j, Measurable (c j))
    {r : ℝ → ℝ} (hr : Measurable r) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : V3, ind {x : V3 | x 0 ∈ S ∧ ∀ j : Fin 2, x j.succ - c j (x 0) ∈ Set.Icc (-(r (x 0))) (r (x 0))} x
      * g (x 0) = ∫⁻ t in S, ENNReal.ofReal (2 * r t) ^ 2 * g t := by
  classical
  have hms : MeasurableSet {x : V3 | x 0 ∈ S ∧ ∀ j : Fin 2, x j.succ - c j (x 0) ∈
      Set.Icc (-(r (x 0))) (r (x 0))} := by
    have : {x : V3 | x 0 ∈ S ∧ ∀ j : Fin 2, x j.succ - c j (x 0) ∈ Set.Icc (-(r (x 0))) (r (x 0))} =
        {x : V3 | x 0 ∈ S} ∩ ⋂ j : Fin 2, ({x : V3 | -(r (x 0)) ≤ x j.succ - c j (x 0)} ∩
          {x : V3 | x j.succ - c j (x 0) ≤ r (x 0)}) := by
      ext x; simp [Set.mem_Icc]
    rw [this]
    have k0 := measurable_pi_apply (X := fun _ : Fin 3 => ℝ) 0
    refine (k0 hS).inter (MeasurableSet.iInter fun j => ?_)
    have k1 : Measurable fun x : V3 => x j.succ - c j (x 0) :=
      (measurable_pi_apply _).sub ((hc j).comp k0)
    exact (measurableSet_le (hr.comp k0).neg k1).inter (measurableSet_le k1 (hr.comp k0))
  have hm := (measurable_ind hms).mul (hg.comp (measurable_pi_apply (X := fun _ : Fin 3 => ℝ) 0))
  have hv := lintegral_insertNth (volume : Measure ℝ) (0 : Fin 3) hm
  rw [← volume_pi] at hv
  refine hv.trans ?_
  rw [← lintegral_indicator hS]
  refine lintegral_congr fun t => ?_
  have e : ∀ w : Fin 2 → ℝ, (ind {x : V3 | x 0 ∈ S ∧ ∀ j : Fin 2, x j.succ - c j (x 0) ∈
      Set.Icc (-(r (x 0))) (r (x 0))} * (g ∘ fun x : V3 => x 0)) ((0 : Fin 3).insertNth t w) =
      ind S t * g t * ∏ j, ind {x : ℝ | x - c j t ∈ Set.Icc (-(r t)) (r t)} (w j) := fun w => by
    have h0 : ((0 : Fin 3).insertNth t w : V3) 0 = t := Fin.insertNth_apply_same _ _ _
    have h1 : ∀ j : Fin 2, ((0 : Fin 3).insertNth t w : V3) j.succ = w j := fun j => by
      have := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : Fin 3) t w j
      rwa [Fin.succAbove_zero] at this
    simp only [Pi.mul_apply, Function.comp, ind, Set.indicator_apply, Set.mem_setOf_eq, h0, h1]
    rw [ind_prod2]; ring
  refine (lintegral_congr e).trans ?_
  by_cases ht : t ∈ S
  · rw [Set.indicator_of_mem ht]
    have hs : ∀ j, MeasurableSet {x : ℝ | x - c j t ∈ Set.Icc (-(r t)) (r t)} := fun j =>
      (measurable_id.sub_const _) measurableSet_Icc
    have hi : ind S t = 1 := Set.indicator_of_mem ht _
    simp only [hi, one_mul]
    refine (lintegral_const_mul _ (Finset.measurable_fun_prod _ fun j _ =>
        (measurable_ind (hs j)).comp (measurable_pi_apply j))).trans ?_
    refine (congrArg (g t * ·) (lintegral_pi_prod (volume : Measure ℝ)
      (f := fun j => ind {x : ℝ | x - c j t ∈ Set.Icc (-(r t)) (r t)}) fun j => measurable_ind (hs j))).trans ?_
    simp only [vol_slab, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_comm]
  · rw [Set.indicator_of_notMem ht]; simp [ind, Set.indicator_of_notMem ht]

theorem vol_Tb {a : V3} (ha : a ∈ Cn) : ∫⁻ x, ind (Tb a) x = ENNReal.ofReal (4 / a 0) := by
  have h1 : (1 : ℝ) ≤ a 0 := ha.1
  have h0 : 0 < a 0 := by linarith
  have h := vol_slabs (S := Set.Icc 0 (a 0)) measurableSet_Icc (c := fun j t => t * (a j.succ / a 0))
    (fun j => by fun_prop) (r := fun _ => 1 / a 0) measurable_const
    (g := fun _ => 1) measurable_const
  simp only [mul_one] at h
  refine h.trans ?_
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp; ring

/-- `∫_{a ∈ Cn} (4 / a₀)³ da = ∞`. -/
theorem cone_diverges : ∫⁻ a : V3, ind Cn a * ENNReal.ofReal (4 / a 0) ^ 3 = ∞ := by
  have hg : Measurable fun t : ℝ => ENNReal.ofReal (4 / t) ^ 3 := by fun_prop
  have h := vol_slabs (S := Set.Ici 1) measurableSet_Ici (c := fun _ _ => 0) (fun _ => measurable_const)
    (r := fun t => t) measurable_id hg
  simp only [sub_zero] at h
  refine h.trans ?_
  by_contra hne
  refine not_integrableOn_Ioi_inv (a := (1 : ℝ)) ⟨by fun_prop, ?_⟩
  refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.2 hne)
  refine le_trans ?_ (lintegral_mono_set Set.Ioi_subset_Ici_self)
  refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 1 < t) => ?_
  have h0 : 0 < t := by linarith
  rw [Real.enorm_eq_ofReal (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show (2 * t) ^ 2 * (4 / t) ^ 3 = 256 * t⁻¹ by field_simp; ring]
  linarith [inv_pos.2 h0]

theorem measurableSet_Tb (a : V3) : MeasurableSet (Tb a) := by
  have : Tb a = {x : V3 | x 0 ∈ Set.Icc 0 (a 0)} ∩ ⋂ j : Fin 2,
      {x : V3 | x j.succ - x 0 * (a j.succ / a 0) ∈ Set.Icc (-(1 / a 0)) (1 / a 0)} := by
    ext x; simp [Tb]
  rw [this]
  refine ((measurable_pi_apply (X := fun _ : Fin 3 => ℝ) 0) measurableSet_Icc).inter
    (MeasurableSet.iInter fun j => ?_)
  exact ((measurable_pi_apply (X := fun _ : Fin 3 => ℝ) _).sub
    ((measurable_pi_apply (X := fun _ : Fin 3 => ℝ) 0).mul_const _)) measurableSet_Icc

theorem measurableSet_Cn : MeasurableSet Cn := by
  have : Cn = {x : V3 | x 0 ∈ Set.Ici 1} ∩ ⋂ j : Fin 2,
      ({x : V3 | -(x 0) ≤ x j.succ} ∩ {x : V3 | x j.succ ≤ x 0}) := by
    ext x; simp [Cn]
  rw [this]
  have k := fun i => measurable_pi_apply (X := fun _ : Fin 3 => ℝ) i
  exact ((k 0) measurableSet_Ici).inter (MeasurableSet.iInter fun j =>
    (measurableSet_le (k 0).neg (k _)).inter (measurableSet_le (k _) (k 0)))

/-- **The commutator integral over all of `(ℝ³)⁴` diverges.** -/
theorem lintegral_exW : ∫⁻ h : Fin 4 → V3, ex (-(1 / 2 * Wh N h)) = ∞ := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ a ∈ Cn, ∀ h : Fin 4 → V3, (∀ μ, h μ ∈ Tb a) → Wh N h ≤ C := by
    refine ⟨∑ p : YangMillsMassGap.G5A.Plaquette (YangMillsMassGap.R5.QTorus N),
      ph N p.dir1 p.dir2 ^ 2 * 176, fun a ha h hh => ?_⟩
    exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (cv_Tb ha (hh _) (hh _)) (sq_nonneg _)
  have hv := lintegral_insertNth (volume : Measure V3) (0 : Fin 4) (measurable_exW (N := N) 1)
  rw [← volume_pi] at hv
  rw [hv]
  have key : ∀ a : V3, ex (-(1 / 2 * C)) * (ind Cn a * ENNReal.ofReal (4 / a 0) ^ 3) ≤
      ∫⁻ w : Fin 3 → V3, ex (-(1 / 2 * Wh N ((0 : Fin 4).insertNth a w)))
        ∂(Measure.pi fun _ => volume) := fun a => by
    by_cases ha : a ∈ Cn
    · have hi : ind Cn a = 1 := Set.indicator_of_mem ha _
      have h1 := lintegral_pi_prod (ι := Fin 3) (volume : Measure V3) (f := fun _ => ind (Tb a))
        fun _ => measurable_ind (measurableSet_Tb a)
      simp only [vol_Tb ha, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      rw [hi, one_mul, ← h1, ← lintegral_const_mul' _ _ (ex_ne_top _)]
      refine lintegral_mono fun w => ?_
      by_cases hw : ∀ j, w j ∈ Tb a
      · have : ∏ j, ind (Tb a) (w j) = 1 := Finset.prod_eq_one fun j _ => Set.indicator_of_mem (hw j) _
        dsimp only
        rw [this, mul_one]
        refine ex_mono (neg_le_neg (mul_le_mul_of_nonneg_left (hC a ha _ fun μ => ?_) (by norm_num)))
        refine Fin.succAboveCases (0 : Fin 4) ?_ (fun j => ?_) μ
        · rw [Fin.insertNth_apply_same]; exact self_mem_Tb ha
        · rw [Fin.insertNth_apply_succAbove]; exact hw j
      · push Not at hw
        obtain ⟨j, hj⟩ := hw
        dsimp only
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _), mul_zero]
        exact zero_le
    · have hi : ind Cn a = 0 := Set.indicator_of_notMem ha _
      rw [hi]; simp
  refine top_le_iff.1 (le_trans (le_of_eq ?_) (lintegral_mono key))
  rw [lintegral_const_mul' _ _ (ex_ne_top _), cone_diverges, ENNReal.mul_top (ex_pos _).ne']

/-- `Jc` at `β = 1` is unbounded in the region. -/
theorem Jc_one_unbounded (M : ℝ≥0∞) (hM : M ≠ ∞) : ∃ R : ℝ, 0 < R ∧ M ≤ Jc N 1 R := by
  have hU : ⋃ n : ℕ, Rg (n : ℝ) = Set.univ := by
    refine Set.eq_univ_of_forall fun h => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (1 + ∑ μ, nsq (h μ))
    refine Set.mem_iUnion.2 ⟨n, fun μ => ?_⟩
    have h1 : nsq (h μ) ≤ ∑ μ, nsq (h μ) := Finset.single_le_sum (f := fun μ => nsq (h μ))
      (fun _ _ => nsq_nonneg _) (Finset.mem_univ μ)
    have h2 := nsq_nonneg (h μ)
    nlinarith
  have hd : Directed (· ⊆ ·) fun n : ℕ => (Rg (n : ℝ)) :=
    (monotone_nat_of_le_succ fun n => Rg_mono (Nat.cast_nonneg n) (by push_cast; linarith)).directed_le
  have h := setLIntegral_iUnion_of_directed (fun h : Fin 4 → V3 => ex (-(1 / 2 * Wh N h))) hd
    (μ := volume)
  rw [hU, Measure.restrict_univ, lintegral_exW] at h
  have h2 : M < ⨆ n : ℕ, ∫⁻ h in Rg (n : ℝ), ex (-(1 / 2 * Wh N h)) := h ▸ lt_top_iff_ne_top.2 hM
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 h2
  exact ⟨n + 1, by positivity, hn.le.trans (lintegral_mono_set (Rg_mono (Nat.cast_nonneg n) (by linarith)))⟩

/-- **`β³ Jc β ρ → ∞`.** -/
theorem Jc_div {ρ : ℝ} (hρ : 0 < ρ) (M : ℝ) : ∀ᶠ β : ℝ in atTop, ENNReal.ofReal (M / β ^ 3) ≤ Jc N β ρ := by
  obtain ⟨R, hR, h⟩ := Jc_one_unbounded (N := N) (ENNReal.ofReal M) ENNReal.ofReal_ne_top
  filter_upwards [eventually_ge_atTop (max 1 ((R / ρ) ^ 4))] with β hβ
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβ0 : 0 ≤ β := by linarith
  set u := √(√β) with hu
  have hu4 : u ^ 4 = β := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hβ0]
  have hu0 : 0 < u := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by linarith))
  have hR2 : R ≤ u * ρ := by
    rw [← div_le_iff₀ hρ]
    refine (pow_le_pow_iff_left₀ (by positivity) hu0.le (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    rw [hu4]; exact (le_max_right _ _).trans hβ
  have hs := Jc_scaling (N := N) (β := 1) (ρ := ρ) hu0
  rw [mul_one, hu4] at hs
  rw [hs, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ← hu4, ← pow_mul]
  exact mul_le_mul_right (h.trans (lintegral_mono_set (Rg_mono hR.le hR2))) _

end YangMills.TrackWC
