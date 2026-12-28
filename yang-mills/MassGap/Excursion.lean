import MassGap.ExcursionTorus

/-! # A finite-box criterion that allows rough boundary conditions

**The mass gap is not proved.** `BoxCondition` asks a block heat bath to contract for every boundary condition, which is
probably false (`RefereeBox.md`). Here a roughness `h` is chosen, and two things are asked of one box:

1. contraction for boundary conditions with `h ≤ K` near the box (`PairContracts`);
2. on average over the positions of the box, roughness heals: the new roughness is at most `B + ∑ c j * h j` with
   `∑ c j ≤ c₀ < 1` (`Heals`).

`K` must be at least `healing R δ c₀ * B`. That number depends on the box size and the two margins only.

* `ExcursionCondition` (**open**): both hold with constants uniform in the period and the spacing;
* `gapCondition_of_excursion`: it gives `GapCondition`, the clause on the whole torus proposed by the referee;
* `localDecay_of_excursion`, `localDecay_of_excursion_whole`: hence `LocalDecay`;
* `excursionCondition_of_tiny`: it holds at strong coupling, so it is not contradictory.

`Excursion.md` has the proof on paper, the kill tests and what is open. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Filter Finset
open YangMills.Transfer
open scoped ENNReal

variable {g : GaugeGroup}

/-! ## The criterion -/

/-- The two hypotheses in one sector of one torus, for some roughness `h`. `h y` reads the links of the cells next to
`y`. It may depend on the torus and the spacing; the constants may not (`ExcursionCondition`). -/
def Sector.Excursion {C : WilsonFamily g} {N p : ℕ} (S : Sector C N p) (R : ℕ) (δ c₀ B K : ℝ) : Prop :=
  ∃ h : Site (C.period p) → Configuration g (side C N p) → ℝ, (∀ y, Rough (h y)) ∧
    ReadsNear (linkCell (C.period p) (C.denominator N)) h ∧
    PairContracts C.haar (linkCell (C.period p) (C.denominator N)) S.density (fun i : Site (C.period p) => ball i R)
      (fun i => ball i (R + 2)) h K δ ∧
    Heals C.haar (linkCell (C.period p) (C.denominator N)) S.density (fun i : Site (C.period p) => ball i R)
      (touching R) (Reaches R) h B c₀

/-- **OPEN for every group at weak coupling.** One box size `R`, margins `δ` and `1 - c₀`, a typical roughness `B` and a
level `K ≥ healing R δ c₀ * B` work at all large periods for infinitely many spacings, in every sector. Each inequality
speaks about one box and its surroundings. -/
def ExcursionCondition (C : WilsonFamily g) (S : ∀ N p, Sectors C N p) : Prop :=
  ∃ (R : ℕ) (δ c₀ B K : ℝ), 0 < δ ∧ 0 ≤ c₀ ∧ c₀ < 1 ∧ 0 < B ∧ healing R δ c₀ * B ≤ K ∧
    ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∀ j, ((S N p).sector j).Excursion R δ c₀ B K

/-- Every box has positive partition function at every allowed configuration. A theorem for one sector
(`boxesPositive_whole`). -/
def BoxesPositive (C : WilsonFamily g) (S : ∀ N p, Sectors C N p) : Prop :=
  ∀ N p j (R : ℕ) (i : Site (C.period p)) (U : Configuration g (side C N p)), 0 < ((S N p).sector j).density U →
    0 < ∫ W, ((S N p).sector j).density (glue (linkCell (C.period p) (C.denominator N)) (ball i R) U W)
      ∂(Measure.pi fun _ => C.haar)

theorem measurableEq_image (g : GaugeGroup) : MeasurableEq g.image := by
  haveI := Transfer.secondCountable_image g
  infer_instance

/-- **The finite-box criterion gives the clause on the whole torus.** -/
theorem gapCondition_of_excursion {C : WilsonFamily g} {S : ∀ N p, Sectors C N p} (pos : BoxesPositive C S)
    (h : ExcursionCondition C S) : GapCondition C S := by
  haveI := C.probability
  haveI := measurableEq_image g
  obtain ⟨R, δ, c₀, B, K, hδ, hc, hc1, hB, hK, h⟩ := h
  refine ⟨R, healRate δ c₀, healRate_pos hδ hc1, h.mono fun p hp => hp.mono fun N hN j hR => ?_⟩
  obtain ⟨r, rough, near, h1, h2⟩ := hN j
  exact torus_relaxes (w := ((S N p).sector j).weight) (fun i => ((S N p).sector j).splits i hR)
    (fun i U hU => pos N p j R i U hU) rough near hδ hc hc1 hB hK h1 h2

/-- **The criterion gives `LocalDecay`**, for any sectors. `excursion`, `smooth` and `blind` are **open**. -/
theorem localDecay_of_excursion {C : WilsonFamily g} (real : Upstream.Realizes C) {S : ∀ N p, Sectors C N p}
    (pos : BoxesPositive C S) (excursion : ExcursionCondition C S) (smooth : SmoothInBoxes C S)
    (blind : SectorsInvisible C S) : ∃ m : ℝ, 0 < m ∧ C.LocalDecay m :=
  localDecay_of_gapCondition real (gapCondition_of_excursion pos excursion) smooth blind

/-! ## One sector -/

/-- For a positive weight all boxes have positive partition function. -/
theorem integral_glue_pos {T X Q : Type*} [Fintype T] [DecidableEq Q] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {cell : T → Q} {w : (T → X) → ℝ} {D D' : Finset Q} (s : Split cell w D D')
    (hw : ∀ U, 0 < w U) (U : T → X) : 0 < ∫ W, w (glue cell D U W) ∂(Measure.pi fun _ : T => μ) := by
  have e : ∀ W, w (glue cell D U W) = s.inner (glue cell D U W) * s.outer U := fun W => by
    rw [s.eq, s.outer_glue]
  have int : Integrable (fun W => w (glue cell D U W)) (Measure.pi fun _ : T => μ) := by
    simp_rw [e]; exact (s.integrable_inner U).mul_const _
  rw [integral_pos_iff_support_of_nonneg (fun W => (hw _).le) int]
  have : Function.support (fun W => w (glue cell D U W)) = Set.univ := Set.eq_univ_of_forall fun W => (hw _).ne'
  rw [this, measure_univ]
  exact one_pos

theorem density_whole (C : WilsonFamily g) (N p : ℕ) (j : (whole C N p).J) :
    ((whole C N p).sector j).density = boltzmann (C.beta N p) := by funext U; exact one_mul _

theorem boxesPositive_whole (C : WilsonFamily g) : BoxesPositive C (whole C) := by
  haveI := C.probability
  intro N p j R i U _
  rw [density_whole]
  exact integral_glue_pos (splitWilson (C.period p) (C.denominator N) (C.beta N p) (ball i R))
    (fun _ => Real.exp_pos _) U

/-- **For one sector: the criterion and the ultraviolet clause give `LocalDecay`.** Both are **open**. This is meant for
simply connected groups. -/
theorem localDecay_of_excursion_whole {C : WilsonFamily g} (real : Upstream.Realizes C)
    (excursion : ExcursionCondition C (whole C)) (smooth : SmoothInBoxes C (whole C)) :
    ∃ m : ℝ, 0 < m ∧ C.LocalDecay m :=
  localDecay_of_excursion real (boxesPositive_whole C) excursion smooth (sectorsInvisible_whole real.construction.1)

/-- **SU(2)**, from the published theorem (not verified here) and the two clauses (**open**). -/
theorem su2_massGapStrong_of_excursion (published : UpstreamFullExistence)
    (openBox : ∀ (B : Strong.Maxwell.Reference Sanity.SU2) (C : WilsonFamily Sanity.SU2),
      Strong.Realizes B C → ExcursionCondition C (whole C) ∧ SmoothInBoxes C (whole C)) :
    YangMillsMassGapStrongFor Sanity.SU2 :=
  su2_massGapStrong_of_localDecay published fun B C hC =>
    localDecay_of_excursion_whole hC.upstream (openBox B C hC).1 (openBox B C hC).2

/-! ## Strong coupling: the criterion holds -/

section Tiny
variable {T X Q : Type*} [Fintype T] [Fintype Q] [DecidableEq Q] [MeasurableSpace X] [MeasurableEq X] {μ : Measure X}
  [IsProbabilityMeasure μ] {cell : T → Q} {w : (T → X) → ℝ} {D D' : Finset Q}

/-- If the density of the block is at least `1 - ε` for both boundary conditions, the two heat baths can be coupled so
that they differ in the block with probability at most `ε`. -/
theorem coupling_close (s : Split cell w D D') (hw : Measurable w) {U V : T → X} (hU : 0 < w U) (hV : 0 < w V)
    (ZU : 0 < s.Z μ U) (ZV : 0 < s.Z μ V) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (dU : ∀ W, 1 - ε ≤ s.inner (glue cell D U W) / s.Z μ U) (dV : ∀ W, 1 - ε ≤ s.inner (glue cell D V W) / s.Z μ V) :
    ∃ γ, Coupling μ cell w D U V γ ∧ ∀ z ∈ D, ∫ q, dis cell z q.1 q.2 ∂γ ≤ ε := by
  set ν : Measure (T → X) := Measure.pi fun _ : T => μ with hν
  have mΔ : Measurable fun W : T → X => (W, W) := measurable_id.prodMk measurable_id
  have e0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 h0).ne'
  have e1 : ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) h0.le]; simp
  -- what is left of each law
  let rest : (T → X) → Measure (T → X) := fun U =>
    ν.withDensity fun W => ENNReal.ofReal (s.inner (glue cell D U W) / s.Z μ U - (1 - ε))
  have mr : ∀ U, Measurable fun W => ENNReal.ofReal (s.inner (glue cell D U W) / s.Z μ U - (1 - ε)) := fun U =>
    ENNReal.measurable_ofReal.comp (((s.inner_meas.comp (Split.meas_glue U)).div_const _).sub_const _)
  have split : ∀ U, (∀ W, 1 - ε ≤ s.inner (glue cell D U W) / s.Z μ U) →
      ENNReal.ofReal (1 - ε) • ν + rest U = s.base μ U := fun U dU => by
    unfold Split.base
    rw [← withDensity_const, ← withDensity_add_left measurable_const]
    congr 1; funext W
    rw [Pi.add_apply, ← ENNReal.ofReal_add (by linarith) (by linarith [dU W])]
    congr 1; ring
  have mass : ∀ U, 0 < s.Z μ U → (∀ W, 1 - ε ≤ s.inner (glue cell D U W) / s.Z μ U) →
      rest U Set.univ = ENNReal.ofReal ε := fun U ZU dU => by
    haveI := s.prob_base (μ := μ) ZU
    have h := congrArg (fun m : Measure (T → X) => m Set.univ) (split U dU)
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] at h
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (h.trans e1.symm)
  haveI fU : IsFiniteMeasure (rest U) := ⟨by rw [mass U ZU dU]; exact ENNReal.ofReal_lt_top⟩
  haveI fV : IsFiniteMeasure (rest V) := ⟨by rw [mass V ZV dV]; exact ENNReal.ofReal_lt_top⟩
  let π : Measure ((T → X) × (T → X)) :=
    ENNReal.ofReal (1 - ε) • ν.map (fun W => (W, W)) + (ENNReal.ofReal ε)⁻¹ • (rest U).prod (rest V)
  have p1 : π.map Prod.fst = s.base μ U := by
    show Measure.map Prod.fst (_ + _) = _
    rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul, Measure.map_map measurable_fst mΔ,
      Measure.map_fst_prod, mass V ZV dV, smul_smul, ENNReal.inv_mul_cancel e0 ENNReal.ofReal_ne_top, one_smul,
      ← split U dU]
    congr 2; exact Measure.map_id
  have p2 : π.map Prod.snd = s.base μ V := by
    show Measure.map Prod.snd (_ + _) = _
    rw [Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul, Measure.map_map measurable_snd mΔ,
      Measure.map_snd_prod, mass U ZU dU, smul_smul, ENNReal.inv_mul_cancel e0 ENNReal.ofReal_ne_top, one_smul,
      ← split V dV]
    congr 2; exact Measure.map_id
  have mp : Measurable (Prod.map (glue cell D U) (glue cell D V) : (T → X) × (T → X) → _) :=
    (Split.meas_glue U).prodMap (Split.meas_glue V)
  refine ⟨_, s.coupling_of_base hU hV hw ZU ZV π p1 p2, fun z hz => ?_⟩
  rw [integral_map mp.aemeasurable measurable_dis.aestronglyMeasurable]
  have md : Measurable fun q : (T → X) × (T → X) =>
      dis cell z (Prod.map (glue cell D U) (glue cell D V) q).1 (Prod.map (glue cell D U) (glue cell D V) q).2 :=
    measurable_dis.comp mp
  have bd : ∀ (m : Measure ((T → X) × (T → X))) [IsFiniteMeasure m], Integrable (fun q : (T → X) × (T → X) =>
      dis cell z (Prod.map (glue cell D U) (glue cell D V) q).1 (Prod.map (glue cell D U) (glue cell D V) q).2) m :=
    fun m _ => Integrable.of_bound md.aestronglyMeasurable 1 (Eventually.of_forall fun q => by
      rw [Real.norm_of_nonneg dis_nonneg]; exact dis_le_one)
  haveI : IsFiniteMeasure (ν.map fun W => (W, W)) := inferInstance
  have i1 := (bd (ν.map fun W => (W, W))).smul_measure (c := ENNReal.ofReal (1 - ε)) ENNReal.ofReal_ne_top
  have i2 := (bd ((rest U).prod (rest V))).smul_measure (c := (ENNReal.ofReal ε)⁻¹) (ENNReal.inv_ne_top.2 e0)
  show ∫ q, _ ∂(_ + _) ≤ ε
  rw [integral_add_measure i1 i2, integral_smul_measure, integral_smul_measure,
    integral_map mΔ.aemeasurable md.aestronglyMeasurable]
  have z1 : ∫ W, dis cell z (Prod.map (glue cell D U) (glue cell D V) (W, W)).1
      (Prod.map (glue cell D U) (glue cell D V) (W, W)).2 ∂ν = 0 := by
    have : ∀ W : T → X, dis cell z (glue cell D U W) (glue cell D V W) = 0 := fun W =>
      dis_eq_zero fun e he => by simp [glue, he, hz]
    simp [this]
  have z2 : ∫ q, dis cell z (Prod.map (glue cell D U) (glue cell D V) q).1
      (Prod.map (glue cell D U) (glue cell D V) q).2 ∂((rest U).prod (rest V)) ≤ ε * ε := by
    refine (integral_mono (bd _) (integrable_const (1 : ℝ)) fun _ => dis_le_one).trans (le_of_eq ?_)
    rw [integral_const, smul_eq_mul, mul_one, Measure.real, ← Set.univ_prod_univ, Measure.prod_prod, mass U ZU dU,
      mass V ZV dV, ENNReal.toReal_mul, ENNReal.toReal_ofReal h0.le]
  rw [z1, smul_zero, zero_add, ENNReal.toReal_inv, ENNReal.toReal_ofReal h0.le, smul_eq_mul, inv_mul_le_iff₀ h0]
  exact z2

/-- Blocks of one cell, weak interaction: boundary conditions need not be excluded. -/
theorem pairContracts_of_close {Λ Λ' J : Q → Finset Q} (hΛ : ∀ i, Λ i = {i}) (hw : ∀ U, 0 < w U) (hm : Measurable w)
    (s : ∀ i, Split cell w (Λ i) (Λ' i)) {κ M ε : ℝ} (h1 : ∀ i U, Real.exp (-κ) ≤ (s i).inner U)
    (h2 : ∀ i U, (s i).inner U ≤ Real.exp κ) (hM : ∀ i, (#(Λ' i) : ℝ) ≤ M) (ε0 : 0 < ε) (ε1 : ε ≤ 1)
    (hε : 1 - ε ≤ Real.exp (-(2 * κ))) (small : M * ε ≤ 1 / 2) (h : Q → (T → X) → ℝ) (K : ℝ) :
    PairContracts μ cell w Λ J h K (1 / 2) := by
  classical
  refine ⟨fun i y _ => if y ∈ Λ' i then ε else 0, fun i y z => by dsimp only; split_ifs <;> linarith,
    fun i U V hU hV _ => ?_, fun z => ?_⟩
  · have Zp : ∀ U, 0 < (s i).Z μ U := fun U => (s i).Z_pos (integral_glue_pos (s i) hw U)
    have den : ∀ U W, 1 - ε ≤ (s i).inner (glue cell (Λ i) U W) / (s i).Z μ U := fun U W => by
      have Z2 : (s i).Z μ U ≤ Real.exp κ := by
        have := integral_mono (μ := Measure.pi fun _ : T => μ) ((s i).integrable_inner U)
          (integrable_const (Real.exp κ)) fun V => h2 i _
        unfold Split.Z; simpa using this
      rw [le_div_iff₀ (Zp U)]
      calc (1 - ε) * (s i).Z μ U ≤ Real.exp (-(2 * κ)) * Real.exp κ :=
            mul_le_mul hε Z2 (Zp U).le (Real.exp_pos _).le
        _ = Real.exp (-κ) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := h1 i _
    by_cases same : ∀ d, cell d ∈ Λ' i → cell d ∉ Λ i → U d = V d
    · obtain ⟨γ, c, hγ⟩ := (s i).coupling_diag hU hV hm (Zp U) (Zp V) same
      refine ⟨γ, c, fun z hz => ?_⟩
      have : ∀ᵐ q ∂γ, dis cell z q.1 q.2 = 0 := by
        filter_upwards [hγ] with q hq
        exact dis_eq_zero (cell := cell) fun d hd => hq d (hd ▸ hz)
      rw [integral_congr_ae this]
      simp only [integral_zero]
      exact sum_nonneg fun y _ => mul_nonneg (by split_ifs <;> linarith) dis_nonneg
    · push Not at same
      obtain ⟨d, hd, -, hne⟩ := same
      obtain ⟨γ, c, hγ⟩ := coupling_close (s i) hm hU hV (Zp U) (Zp V) ε0 ε1 (den U) (den V)
      refine ⟨γ, c, fun z hz => (hγ z hz).trans ?_⟩
      have := single_le_sum (f := fun y => (if y ∈ Λ' i then ε else 0) * dis cell y U V)
        (fun y _ => mul_nonneg (by split_ifs <;> linarith) dis_nonneg) (mem_univ (cell d))
      simpa only [if_pos hd, dis_eq_one hne, mul_one] using this
  · have e : ({i | z ∈ Λ i} : Finset Q) = {z} := by ext i; simp [hΛ, eq_comm]
    rw [e, sum_singleton, card_singleton, ← sum_filter, sum_const, nsmul_eq_mul]
    have : (#{y | y ∈ Λ' z} : ℝ) ≤ M := by simpa using hM z
    have := mul_le_mul_of_nonneg_right this ε0.le
    push_cast; linarith

/-- No roughness heals. -/
theorem heals_zero {ι : Type*} {Λ : ι → Finset Q} {touch : Q → Finset ι} {reach : Q → Q → Prop} {B : ℝ} (hB : 0 ≤ B) :
    Heals μ cell w Λ touch reach (fun _ _ => 0) B 0 := by
  refine ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ h => absurd rfl h, fun _ => by simp, fun y U _ => ?_⟩
  have : ∀ i, heatR μ cell w (Λ i) (fun _ => (0 : ℝ)) U = 0 := fun i => by
    unfold heatR heat; split_ifs <;> simp
  simp only [this, sum_const_zero, mul_zero, add_zero]
  exact mul_nonneg (Nat.cast_nonneg _) hB

end Tiny

/-- **Sanity: the criterion is not contradictory.** It holds for one sector if the coupling is tiny for the number of sites
of a cell, with roughness `0`. This is the case of `boxCondition_of_tiny`, not the continuum regime. -/
theorem excursionCondition_of_tiny (C : WilsonFamily g)
    (h : ∀ᶠ N : ℕ in atTop, ∀ p, |C.beta N p| * (3200 * (plaqs (C.denominator N) : ℝ)) ≤ 1) :
    ExcursionCondition C (whole C) := by
  classical
  haveI := C.probability
  haveI := measurableEq_image g
  refine ⟨0, 1 / 2, 0, 1, healing 0 (1 / 2) 0 * 1, by norm_num, le_rfl, by norm_num, one_pos, le_rfl,
    Eventually.of_forall fun p => (h.mono fun N hN => ?_).frequently⟩
  intro j
  refine ⟨fun _ _ => 0, fun _ => ⟨measurable_const, fun _ => le_rfl, 0, fun _ => le_rfl⟩, fun _ _ _ _ => rfl, ?_,
    heals_zero zero_le_one⟩
  rw [density_whole]
  set β := C.beta N p
  set P := C.period p
  set D := C.denominator N
  have hβ := hN p
  set κ : ℝ := |β| * (2 * plaqs D) with hκ
  have k0 : 0 ≤ κ := by positivity
  have en : ∀ (i : Site P) (U : Configuration g (P * D)),
      |-β * ∑ p, ({p | ∃ x ∈ corners p, cellOf P D x ∈ ball i 0} : Set (Site (P * D) × Directions)).indicator
        (fun p => plaqTerm p U) p| ≤ κ := fun i U => by
    rw [abs_mul, abs_neg, hκ]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
    have t : ∀ p, |({p | ∃ x ∈ corners p, cellOf P D x ∈ ball i 0} : Set (Site (P * D) × Directions)).indicator
        (fun p => plaqTerm p U) p| ≤ if ∃ x ∈ corners p, cellOf P D x = i then 2 else 0 := fun p => by
      by_cases hp : ∃ x ∈ corners p, cellOf P D x = i
      · rw [if_pos hp, Set.indicator_of_mem (by simpa [ball_zero] using hp)]; exact plaqTerm_bounds p U
      · rw [if_neg hp, Set.indicator_of_notMem (by simpa [ball_zero] using hp), abs_zero]
    refine (sum_le_sum fun p _ => t p).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_touching i) (by norm_num)
  have h2 : 2 * κ ≤ 1 / 800 := by rw [hκ]; linarith
  exact pairContracts_of_close (Λ' := fun i => thick (ball i 0)) (κ := κ) (M := 81) (ε := 1 / 200) ball_zero
    (fun U => Real.exp_pos _) (measurable_boltzmann β) (fun i => splitWilson P D β (ball i 0))
    (fun i U => Real.exp_le_exp.2 (abs_le.1 (en i U)).1) (fun i U => Real.exp_le_exp.2 (abs_le.1 (en i U)).2)
    (fun i => by exact_mod_cast (card_le_card (thick_ball i 0)).trans (card_ball i (0 + 1))) (by norm_num) (by norm_num)
    (by linarith [Real.add_one_le_exp (-(2 * κ))]) (by norm_num) _ _

end YangMills.LocalBox

#print axioms YangMills.LocalBox.relaxes_of_excursion
#print axioms YangMills.LocalBox.torus_relaxes
#print axioms YangMills.LocalBox.gapCondition_of_excursion
#print axioms YangMills.LocalBox.localDecay_of_excursion
#print axioms YangMills.LocalBox.localDecay_of_excursion_whole
#print axioms YangMills.LocalBox.su2_massGapStrong_of_excursion
#print axioms YangMills.LocalBox.excursionCondition_of_tiny
