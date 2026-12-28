import YangMills.TrackWC.Meas
import YangMills.TrackD.Quat
import YangMills.TrackE.Balls

/-!
# Track WC, part 4: Haar measure of SU(2) in the gnomonic chart

`toH (t, v) = t + v₀ i + v₁ j + v₂ k`. Haar measure is the image of Lebesgue measure on the unit ball of
`ℝ × ℝ³` under the radial projection (`lintegral_haar`). In the chart `ug q = (1 + q)/√(1 + |q|²)` of the
open upper half sphere it is `cH (1 + |q|²)⁻² dq` (`lintegral_upper`), with one constant `cH > 0`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Quaternion YangMillsMassGap.G5A YangMillsMassGap.G5B YangMills.TrackD
open scoped ENNReal

namespace YangMills.TrackWC

/-- Imaginary quaternions as triples. -/
abbrev V3 := Fin 3 → ℝ
/-- Quaternions as pairs. -/
abbrev X4 := ℝ × V3

/-- Squared Euclidean norm. -/
def nsq (q : V3) : ℝ := ∑ i, q i ^ 2

theorem nsq_nonneg (q : V3) : 0 ≤ nsq q := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem nsq_eq (q : V3) : nsq q = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by simp [nsq, Fin.sum_univ_three]
theorem nsq_smul (r : ℝ) (q : V3) : nsq (r • q) = r ^ 2 * nsq q := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
theorem continuous_nsq : Continuous nsq := by unfold nsq; fun_prop
theorem nsq_eq_zero {q : V3} : nsq q = 0 ↔ q = 0 := by
  unfold nsq
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  constructor
  · intro h; funext i; simpa using h i (Finset.mem_univ i)
  · rintro rfl; simp

/-- The linear isomorphism with the quaternions. -/
def toH : X4 ≃ₗ[ℝ] ℍ[ℝ] where
  toFun x := ⟨x.1, x.2 0, x.2 1, x.2 2⟩
  invFun q := (q.re, ![q.imI, q.imJ, q.imK])
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp
  left_inv x := by
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> rfl
  right_inv q := by ext <;> simp

theorem toH_apply (x : X4) : toH x = ⟨x.1, x.2 0, x.2 1, x.2 2⟩ := rfl

/-- Squared Euclidean norm on pairs. -/
def n4 (x : X4) : ℝ := x.1 ^ 2 + nsq x.2

theorem normSq_toH (x : X4) : normSq (toH x) = n4 x := by
  rw [Quaternion.normSq_def', n4, nsq_eq, toH_apply]; ring
theorem n4_nonneg (x : X4) : 0 ≤ n4 x := add_nonneg (sq_nonneg _) (nsq_nonneg _)
theorem n4_eq_zero {x : X4} : n4 x = 0 ↔ x = 0 := by
  rw [← normSq_toH, Quaternion.normSq_eq_zero, LinearEquiv.map_eq_zero_iff]
theorem continuous_n4 : Continuous n4 :=
  (continuous_fst.pow 2).add (continuous_nsq.comp continuous_snd)
theorem n4_smul (r : ℝ) (x : X4) : n4 (r • x) = r ^ 2 * n4 x := by
  show (r * x.1) ^ 2 + nsq (r • x.2) = _
  rw [nsq_smul, n4]; ring

/-- An SU(2) element as a pair. -/
def c4 (u : S2) : X4 := toH.symm (qt u)

theorem toH_c4 (u : S2) : toH (c4 u) = qt u := toH.apply_symm_apply _
theorem n4_c4 (u : S2) : n4 (c4 u) = 1 := by rw [← normSq_toH, toH_c4, normSq_qt]
theorem c4_injective : Function.Injective c4 := toH.symm.injective.comp qt_injective
theorem continuous_c4 : Continuous c4 := by
  have h := continuous_qt
  refine (continuous_re.comp h).prodMk (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_imI.comp h
  · exact continuous_imJ.comp h
  · exact continuous_imK.comp h
theorem c4_embedding : MeasurableEmbedding c4 :=
  (continuous_c4.isClosedEmbedding c4_injective).measurableEmbedding

theorem exists_c4 {x : X4} (h : n4 x = 1) : ∃ u, c4 u = x := by
  obtain ⟨u, hu⟩ := exists_qt (q := toH x) (by
    have h1 : ‖toH x‖ * ‖toH x‖ = 1 := by rw [← normSq_eq_norm_mul_self, normSq_toH, h]
    nlinarith [norm_nonneg (toH x)])
  exact ⟨u, by rw [c4, hu, LinearEquiv.symm_apply_apply]⟩

theorem n4_normalize {x : X4} (h : x ≠ 0) : n4 ((√(n4 x))⁻¹ • x) = 1 := by
  have h0 : n4 x ≠ 0 := fun e => h (n4_eq_zero.1 e)
  rw [n4_smul, inv_pow, Real.sq_sqrt (n4_nonneg x), inv_mul_cancel₀ h0]

open Classical in
/-- Radial projection to SU(2). -/
def prj (x : X4) : S2 := if h : x = 0 then 1 else (exists_c4 (n4_normalize h)).choose

theorem c4_prj {x : X4} (h : x ≠ 0) : c4 (prj x) = (√(n4 x))⁻¹ • x := by
  rw [prj, dif_neg h]; exact (exists_c4 (n4_normalize h)).choose_spec

theorem measurable_prj : Measurable prj := by
  rw [← c4_embedding.measurable_comp_iff]
  have : c4 ∘ prj = fun x => if x = 0 then c4 1 else (√(n4 x))⁻¹ • x := by
    funext x
    by_cases h : x = 0
    · simp [h, prj]
    · simp only [Function.comp, c4_prj h, if_neg h]
  rw [this]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    ((continuous_n4.sqrt.measurable.inv).smul measurable_id)

/-- The unit ball. -/
def B4 : Set X4 := {x | n4 x ≤ 1}

theorem measurableSet_B4 : MeasurableSet B4 := (isClosed_le continuous_n4 continuous_const).measurableSet

theorem B4_sub : B4 ⊆ Metric.closedBall 0 1 := fun x hx => by
  have h : x.1 ^ 2 + (x.2 0 ^ 2 + x.2 1 ^ 2 + x.2 2 ^ 2) ≤ 1 := by
    have : n4 x ≤ 1 := hx
    rwa [n4, nsq_eq] at this
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  have k : ∀ a : ℝ, a ^ 2 ≤ 1 → ‖a‖ ≤ 1 := fun a ha => by
    rw [Real.norm_eq_abs]; exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  refine ⟨k _ (by nlinarith [sq_nonneg (x.2 0), sq_nonneg (x.2 1), sq_nonneg (x.2 2)]), fun i => k _ ?_⟩
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    nlinarith [sq_nonneg (x.2 0), sq_nonneg (x.2 1), sq_nonneg (x.2 2), sq_nonneg x.1]

theorem vol_B4_ne_top : volume B4 ≠ ∞ :=
  ((measure_mono B4_sub).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne

theorem vol_B4_pos : 0 < volume B4 := by
  have ho : IsOpen {x : X4 | n4 x < 1} := isOpen_lt continuous_n4 continuous_const
  refine (ho.measure_pos volume ⟨0, ?_⟩).trans_le (measure_mono fun x (hx : n4 x < 1) => (le_of_lt hx : n4 x ≤ 1))
  show n4 0 < 1
  rw [n4_eq_zero.2 rfl]; norm_num

instance : (volume : Measure X4).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- Left multiplication on pairs. -/
def Lm (g : S2) : X4 →ₗ[ℝ] X4 :=
  toH.symm.toLinearMap ∘ₗ (LinearMap.mulLeft ℝ (qt g)) ∘ₗ toH.toLinearMap

theorem toH_Lm (g : S2) (x : X4) : toH (Lm g x) = qt g * toH x := by simp [Lm]
theorem n4_Lm (g : S2) (x : X4) : n4 (Lm g x) = n4 x := by
  rw [← normSq_toH, toH_Lm, map_mul, normSq_qt, one_mul, normSq_toH]
theorem Lm_mul (g h : S2) : Lm g ∘ₗ Lm h = Lm (g * h) := by
  refine LinearMap.ext fun x => toH.injective ?_
  rw [LinearMap.comp_apply, toH_Lm, toH_Lm, toH_Lm, qt_mul, mul_assoc]
theorem Lm_one : Lm 1 = LinearMap.id :=
  LinearMap.ext fun x => toH.injective (by rw [toH_Lm, qt_one, one_mul, LinearMap.id_apply])

theorem Lm_preserving (g : S2) : MeasurePreserving (Lm g) (volume : Measure X4) volume := by
  have hm : Measurable (Lm g) := (Lm g).continuous_of_finiteDimensional.measurable
  have hd : LinearMap.det (Lm g) ≠ 0 := fun h => by
    have := congrArg LinearMap.det (Lm_mul g⁻¹ g)
    rw [LinearMap.det_comp, h, mul_zero, inv_mul_cancel, Lm_one, LinearMap.det_id] at this
    exact zero_ne_one this
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure X4) hd
  refine ⟨hm, ?_⟩
  have h1 := congrArg (fun μ : Measure X4 => μ B4) h
  have h2 : Lm g ⁻¹' B4 = B4 := by ext x; simp only [B4, Set.mem_preimage, Set.mem_setOf_eq, n4_Lm]
  simp only [Measure.map_apply hm measurableSet_B4, h2, Measure.smul_apply, smul_eq_mul] at h1
  have h3 : ENNReal.ofReal |(LinearMap.det (Lm g))⁻¹| = 1 := by
    have h4 := congrArg (· * (volume B4)⁻¹) h1
    simp only [mul_assoc, ENNReal.mul_inv_cancel vol_B4_pos.ne' vol_B4_ne_top, mul_one] at h4
    exact h4.symm
  rw [h, h3, one_smul]

theorem prj_Lm (g : S2) {x : X4} (h : x ≠ 0) : prj (Lm g x) = g * prj x := by
  have h' : Lm g x ≠ 0 := fun e => h (n4_eq_zero.1 (by rw [← n4_Lm g, e]; exact n4_eq_zero.2 rfl))
  apply c4_injective
  apply toH.injective
  rw [c4_prj h', toH_c4, qt_mul, ← toH_c4 (prj x), c4_prj h, n4_Lm, map_smul, map_smul, toH_Lm,
    mul_smul_comm]

/-- **Haar measure as a cone measure.** -/
theorem haar_eq : sig = (volume B4)⁻¹ • ((volume : Measure X4).restrict B4).map prj := by
  set ν := (volume B4)⁻¹ • ((volume : Measure X4).restrict B4).map prj with hν
  have h1 : ν Set.univ = 1 := by
    rw [hν, Measure.smul_apply, Measure.map_apply measurable_prj MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel vol_B4_pos.ne' vol_B4_ne_top]
  haveI : IsProbabilityMeasure ν := ⟨h1⟩
  haveI : ν.IsMulLeftInvariant := ⟨fun g => by
    have hg : Measurable (g * · : S2 → S2) := (continuous_const_mul g).measurable
    have hL := (Lm_preserving g).restrict_preimage measurableSet_B4
    have h2 : Lm g ⁻¹' B4 = B4 := by ext x; simp only [B4, Set.mem_preimage, Set.mem_setOf_eq, n4_Lm]
    rw [h2] at hL
    rw [hν, Measure.map_smul, Measure.map_map hg measurable_prj]
    congr 1
    conv_rhs => rw [← hL.map_eq, Measure.map_map measurable_prj hL.measurable]
    refine Measure.map_congr ?_
    have : ∀ᵐ x : X4 ∂(volume.restrict B4), x ≠ 0 :=
      ae_restrict_of_ae (by simp [ae_iff])
    filter_upwards [this] with x hx
    exact (prj_Lm g hx).symm⟩
  exact (eq_haarSU2 (G := UGroup.su2) ν).symm

/-- Haar integrals over the unit ball. -/
theorem lintegral_haar {φ : S2 → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ u, φ u ∂sig = (volume B4)⁻¹ * ∫⁻ x in B4, φ (prj x) := by
  rw [haar_eq, lintegral_smul_measure, lintegral_map hφ measurable_prj, smul_eq_mul]

/-! ## The gnomonic chart -/

/-- The gnomonic chart. -/
def ug (q : V3) : S2 := prj (1, q)

theorem measurable_ug : Measurable ug := measurable_prj.comp measurable_prodMk_left

theorem c4_ug (q : V3) : c4 (ug q) = (√(1 + nsq q))⁻¹ • ((1, q) : X4) := by
  have h : ((1, q) : X4) ≠ 0 := fun e => one_ne_zero (congrArg Prod.fst e)
  rw [ug, c4_prj h, n4]; simp

theorem prj_smul {t : ℝ} (ht : 0 < t) (q : V3) : prj (t, t • q) = ug q := by
  apply c4_injective
  have h : ((t, t • q) : X4) ≠ 0 := fun e => ht.ne' (congrArg Prod.fst e)
  have e : ((t, t • q) : X4) = t • ((1, q) : X4) := by ext <;> simp
  rw [c4_prj h, c4_ug, e, n4_smul, Real.sqrt_mul' _ (n4_nonneg _), Real.sqrt_sq ht.le, smul_smul,
    mul_inv, mul_right_comm, inv_mul_cancel₀ ht.ne', one_mul]
  simp [n4]

/-- The open upper half sphere. -/
def Up : Set S2 := {u | 0 < (c4 u).1}

theorem measurableSet_Up : MeasurableSet Up :=
  (isOpen_lt continuous_const (continuous_fst.comp continuous_c4)).measurableSet

theorem prj_mem_Up {t : ℝ} (ht : t ≠ 0) {v : V3} : prj (t, v) ∈ Up ↔ 0 < t := by
  have h : ((t, v) : X4) ≠ 0 := fun e => ht (congrArg Prod.fst e)
  show 0 < (c4 (prj (t, v))).1 ↔ _
  have hp : 0 < (√(n4 (t, v)))⁻¹ := inv_pos.2 (Real.sqrt_pos.2
    (lt_of_le_of_ne (n4_nonneg _) fun e => h (n4_eq_zero.1 e.symm)))
  rw [c4_prj h]
  exact mul_pos_iff_of_pos_left hp

theorem ug_mem_Up (q : V3) : ug q ∈ Up := (prj_mem_Up one_ne_zero).2 one_pos

/-- Radial integral. -/
def rad0 : ℝ≥0∞ := ∫⁻ s : ℝ, (Set.Ioc (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal (s ^ 3)) s

theorem rad0_ne_top : rad0 ≠ ∞ := by
  unfold rad0
  rw [lintegral_indicator measurableSet_Ioc]
  refine ((setLIntegral_mono measurable_const fun s hs => ENNReal.ofReal_le_ofReal
    (pow_le_one₀ hs.1.le hs.2)).trans_lt ?_).ne
  simp

theorem rad0_pos : 0 < rad0 := by
  unfold rad0
  rw [lintegral_indicator measurableSet_Ioc, setLIntegral_pos_iff (by fun_prop)]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioc (0 : ℝ) 1) fun s hs => ⟨?_, hs⟩)
  · simp
  · exact (ENNReal.ofReal_pos.2 (pow_pos hs.1 3)).ne'

/-- The constant of the chart. -/
def cH : ℝ≥0∞ := (volume B4)⁻¹ * rad0

theorem cH_ne_top : cH ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 vol_B4_pos.ne') rad0_ne_top
theorem cH_pos : cH ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.2 vol_B4_ne_top) rad0_pos.ne'

/-- The density of the chart. -/
def dens (q : V3) : ℝ≥0∞ := ENNReal.ofReal (((1 + nsq q) ^ 2)⁻¹)

theorem measurable_dens : Measurable dens :=
  (((continuous_const.add continuous_nsq).pow 2).measurable.inv).ennreal_ofReal

/-- **Haar measure on the upper half sphere in the gnomonic chart.** -/
theorem lintegral_upper {φ : S2 → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ u in Up, φ u ∂sig = cH * ∫⁻ q, φ (ug q) * dens q := by
  classical
  have hφ' : Measurable (Up.indicator φ) := hφ.indicator measurableSet_Up
  rw [← lintegral_indicator measurableSet_Up, lintegral_haar hφ',
    ← lintegral_indicator measurableSet_B4, cH, mul_assoc]
  congr 1
  have hG : Measurable (B4.indicator fun x => Up.indicator φ (prj x)) :=
    (hφ'.comp measurable_prj).indicator measurableSet_B4
  rw [Measure.volume_eq_prod, lintegral_prod _ hG.aemeasurable]
  -- the slice at height `t`
  let W : ℝ → V3 → ℝ≥0∞ := fun t q =>
    (Set.Ioc (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal (s ^ 3)) (√(1 + nsq q) * t) *
      (φ (ug q) * ENNReal.ofReal ((√(1 + nsq q) ^ 3)⁻¹))
  have hW : Measurable (Function.uncurry W) := by
    have a1 : Measurable fun p : ℝ × V3 => √(1 + nsq p.2) :=
      (continuous_const.add (continuous_nsq.comp continuous_snd)).sqrt.measurable
    refine Measurable.mul (Measurable.comp (g := (Set.Ioc (0 : ℝ) 1).indicator
      fun s => ENNReal.ofReal (s ^ 3)) ((by fun_prop : Measurable fun s : ℝ =>
        ENNReal.ofReal (s ^ 3)).indicator measurableSet_Ioc) (a1.mul measurable_fst)) ?_
    exact ((hφ.comp measurable_ug).comp measurable_snd).mul (a1.pow_const 3).inv.ennreal_ofReal
  have key : ∀ᵐ t : ℝ, ∫⁻ v, (B4.indicator fun x => Up.indicator φ (prj x)) (t, v) = ∫⁻ q, W t q := by
    have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    filter_upwards [h0] with t ht
    rcases lt_or_gt_of_ne ht with h | h
    · have e1 : ∀ v : V3, (B4.indicator fun x => Up.indicator φ (prj x)) (t, v) = 0 := fun v => by
        rw [Set.indicator_apply]
        split_ifs
        · exact Set.indicator_of_notMem (fun hm => absurd ((prj_mem_Up ht).1 hm) h.not_gt) _
        · rfl
      have e2 : ∀ q, W t q = 0 := fun q => by
        simp only [W]
        rw [Set.indicator_of_notMem, zero_mul]
        intro hm
        have : 0 < √(1 + nsq q) := Real.sqrt_pos.2 (by linarith [nsq_nonneg q])
        nlinarith [hm.1]
      simp only [e1, e2]
    · have hs := lintegral_scale (volume : Measure V3) (f := fun v =>
        (B4.indicator fun x => Up.indicator φ (prj x)) (t, v)) (hG.comp measurable_prodMk_left) h
      have h3 : Module.finrank ℝ V3 = 3 := by simp
      rw [h3] at hs
      have ht3 : ENNReal.ofReal (t ^ 3) * ENNReal.ofReal ((t ^ 3)⁻¹) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
      rw [← one_mul (∫⁻ v, _), ← ht3, mul_assoc, ← hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun q => ?_
      have hp : 0 < 1 + nsq q := by linarith [nsq_nonneg q]
      have hsq : 0 < √(1 + nsq q) := Real.sqrt_pos.2 hp
      have hn : n4 (t, t • q) = (√(1 + nsq q) * t) ^ 2 := by
        rw [n4, nsq_smul, mul_pow, Real.sq_sqrt hp.le]; ring
      have hmem : ((t, t • q) : X4) ∈ B4 ↔ √(1 + nsq q) * t ∈ Set.Ioc (0 : ℝ) 1 := by
        show n4 _ ≤ 1 ↔ _
        rw [hn, sq_le_one_iff₀ (by positivity)]
        exact ⟨fun h' => ⟨by positivity, h'⟩, fun h' => h'.2⟩
      simp only [W]
      by_cases hm : ((t, t • q) : X4) ∈ B4
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hmem.1 hm), prj_smul h,
          Set.indicator_of_mem (ug_mem_Up q), mul_comm (φ _), ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem fun h' => hm (hmem.2 h'), mul_zero,
          zero_mul]
  rw [lintegral_congr_ae key, lintegral_lintegral_swap hW.aemeasurable, ← lintegral_const_mul' _ _ rad0_ne_top]
  refine lintegral_congr fun q => ?_
  have hp : 0 < 1 + nsq q := by linarith [nsq_nonneg q]
  have hsq : 0 < √(1 + nsq q) := Real.sqrt_pos.2 hp
  have hi : Measurable ((Set.Ioc (0 : ℝ) 1).indicator fun s => ENNReal.ofReal (s ^ 3)) :=
    (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal (s ^ 3)).indicator measurableSet_Ioc
  simp only [W]
  refine (lintegral_mul_const _ (hi.comp (measurable_const_mul _))).trans ?_
  have hs := lintegral_scale (volume : Measure ℝ) hi hsq
  simp only [smul_eq_mul, Module.finrank_self, pow_one] at hs
  refine (congrArg (· * _) hs).trans ?_
  have hd : dens q = ENNReal.ofReal (√(1 + nsq q))⁻¹ * ENNReal.ofReal ((√(1 + nsq q) ^ 3)⁻¹) := by
    rw [dens, ← ENNReal.ofReal_mul (by positivity), ← mul_inv, ← pow_succ',
      show √(1 + nsq q) ^ (3 + 1) = (√(1 + nsq q) ^ 2) ^ 2 by ring, Real.sq_sqrt hp.le]
  rw [hd]
  show _ * rad0 * _ = _
  ring

end YangMills.TrackWC
