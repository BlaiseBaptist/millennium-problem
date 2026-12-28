import MassGap.GradedTorus
import MassGap.Excursion

/-! # The box criterion without a level for the roughness

**The mass gap is not proved.** `ExcursionCondition` has a level `K` of roughness, above which the box may do anything, and
`K / B` had to be of order `R ^ 48`. Here:

* `GradedCondition` (**open**): the contraction may degrade linearly with the roughness near the box (`GradedContracts`).
  There is no level. The only smallness is `amplify R c₀ * B * φ₀ ≤ δ`, where `φ₀` is the mean sensitivity to roughness,
  and `amplify` is of order `R ^ 4` (`amplify_le`);
* `localDecay_of_graded`, `localDecay_of_graded_whole`: it gives `LocalDecay`;
* `gradedContracts_of_near`: a level `K` for the roughness within `r` cells of the affected cell is a special case, with
  `φ₀ = (2 r + 1) ^ 4 / K`;
* `gradedContracts_of_budget`: more generally, nothing is asked where a weighted sum of the roughness reaches `1`;
* `LevelCondition`: the old criterion with the lower threshold `level`; `ExcursionCondition` implies it
  (`levelCondition_of_excursion`) and it implies the graded one (`gradedCondition_of_level`);
* `gradedCondition_of_tiny`: the graded criterion holds at strong coupling.

Notes: `Graded.md`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Filter Finset
open YangMills.Transfer

variable {g : GaugeGroup}

/-! ## The criterion -/

/-- The two hypotheses in one sector of one torus, for some roughness `h`. -/
def Sector.Graded {C : WilsonFamily g} {N p : ℕ} (S : Sector C N p) (R : ℕ) (δ c₀ B φ₀ : ℝ) : Prop :=
  ∃ h : Site (C.period p) → Configuration g (side C N p) → ℝ, (∀ y, Rough (h y)) ∧
    ReadsNear (linkCell (C.period p) (C.denominator N)) h ∧
    GradedContracts C.haar (linkCell (C.period p) (C.denominator N)) S.density
      (fun i : Site (C.period p) => ball i R) (fun i => thick (ball i R)) (fun i => ball i (R + 2)) h δ φ₀ ∧
    Heals C.haar (linkCell (C.period p) (C.denominator N)) S.density (fun i : Site (C.period p) => ball i R)
      (touching R) (Reaches R) h B c₀

/-- **OPEN for every group at weak coupling.** The box contracts with relative margin `δ`, up to an error linear in the
roughness with mean coefficient `φ₀`; roughness heals to the typical value `B`; and `amplify R c₀ * B * φ₀ ≤ δ`. The
constants are uniform in the period and the spacing. Each inequality speaks about one box and its surroundings. -/
def GradedCondition (C : WilsonFamily g) (S : ∀ N p, Sectors C N p) : Prop :=
  ∃ (R : ℕ) (δ c₀ B φ₀ : ℝ), 0 < δ ∧ 0 ≤ c₀ ∧ c₀ < 1 ∧ 0 < B ∧ 0 ≤ φ₀ ∧ amplify R c₀ * B * φ₀ ≤ δ ∧
    ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∀ j, ((S N p).sector j).Graded R δ c₀ B φ₀

/-- **The graded criterion gives the clause on the whole torus.** -/
theorem gapCondition_of_graded {C : WilsonFamily g} {S : ∀ N p, Sectors C N p} (pos : BoxesPositive C S)
    (h : GradedCondition C S) : GapCondition C S := by
  haveI := C.probability
  haveI := measurableEq_image g
  obtain ⟨R, δ, c₀, B, φ₀, hδ, hc, hc1, hB, hφ, small, h⟩ := h
  refine ⟨R, healRate δ c₀, healRate_pos hδ hc1, h.mono fun p hp => hp.mono fun N hN j hR => ?_⟩
  obtain ⟨r, rough, near, h1, h2⟩ := hN j
  exact graded_torus (w := ((S N p).sector j).weight) (by omega) (fun i => ((S N p).sector j).splits i hR)
    (fun i U hU => pos N p j R i U hU) rough near hδ hc hc1 hB hφ small h1 h2

/-- **The graded criterion gives `LocalDecay`**, for any sectors. `graded`, `smooth` and `blind` are **open**. -/
theorem localDecay_of_graded {C : WilsonFamily g} (real : Upstream.Realizes C) {S : ∀ N p, Sectors C N p}
    (pos : BoxesPositive C S) (graded : GradedCondition C S) (smooth : SmoothInBoxes C S)
    (blind : SectorsInvisible C S) : ∃ m : ℝ, 0 < m ∧ C.LocalDecay m :=
  localDecay_of_gapCondition real (gapCondition_of_graded pos graded) smooth blind

/-- **For one sector.** `graded` and `smooth` are **open**. -/
theorem localDecay_of_graded_whole {C : WilsonFamily g} (real : Upstream.Realizes C)
    (graded : GradedCondition C (whole C)) (smooth : SmoothInBoxes C (whole C)) :
    ∃ m : ℝ, 0 < m ∧ C.LocalDecay m :=
  localDecay_of_graded real (boxesPositive_whole C) graded smooth (sectorsInvisible_whole real.construction.1)

/-- **SU(2)**, from the published theorem (not verified here) and the two clauses (**open**). -/
theorem su2_massGapStrong_of_graded (published : UpstreamFullExistence)
    (openBox : ∀ (B : Strong.Maxwell.Reference Sanity.SU2) (C : WilsonFamily Sanity.SU2),
      Strong.Realizes B C → GradedCondition C (whole C) ∧ SmoothInBoxes C (whole C)) :
    YangMillsMassGapStrongFor Sanity.SU2 :=
  su2_massGapStrong_of_localDecay published fun B C hC =>
    localDecay_of_graded_whole hC.upstream (openBox B C hC).1 (openBox B C hC).2

/-! ## Levels are special cases -/

section Level
variable {T X : Type*} [Fintype T] [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsProbabilityMeasure μ]
  {P : ℕ+} {cell : T → Site P} {w : (T → X) → ℝ} {h : Site P → (T → X) → ℝ} {R : ℕ}

theorem integral_dis_le_one {D : Finset (Site P)} {U V : T → X} {γ : Measure ((T → X) × (T → X))}
    (c : Coupling μ cell w D U V γ) (z : Site P) : ∫ q, dis cell z q.1 q.2 ∂γ ≤ 1 := by
  haveI := c.prob
  exact (integral_mono_of_nonneg (Eventually.of_forall fun _ => dis_nonneg) (integrable_const (1 : ℝ))
    (Eventually.of_forall fun _ => dis_le_one)).trans (by simp)

/-- **A level near the affected cell only.** The coupling must respect the influences at `z` only if no cell within `r` of
`z` is rougher than `K`. `δ` is the relative margin. -/
def NearContracts (μ : Measure X) (cell : T → Site P) (w : (T → X) → ℝ) (R r : ℕ) (h : Site P → (T → X) → ℝ)
    (K δ : ℝ) : Prop :=
  ∃ k : Site P → Site P → Site P → ℝ, (∀ i y z, 0 ≤ k i y z) ∧
    (∀ i U V, 0 < w U → 0 < w V → (∃ d, cell d ∈ thick (ball i R) ∧ cell d ∉ ball i R ∧ U d ≠ V d) →
      ∃ γ, Coupling μ cell w (ball i R) U V γ ∧ ∀ z ∈ ball i R,
        (∀ j ∈ ball i (R + 2), j ∈ ball z r → h j U ≤ K ∧ h j V ≤ K) →
          ∫ q, dis cell z q.1 q.2 ∂γ ≤ ∑ y, k i y z * dis cell y U V) ∧
    ∀ z, ∑ i with z ∈ ball i R, ∑ y, k i y z ≤ (1 - δ) * #{i | z ∈ ball i R}

theorem gradedContracts_of_near {r : ℕ} {K δ : ℝ} (hK : 0 < K) (rough : ∀ y, Rough (h y))
    (n : NearContracts μ cell w R r h K δ) :
    GradedContracts μ cell w (fun i : Site P => ball i R) (fun i => thick (ball i R)) (fun i => ball i (R + 2)) h δ
      ((2 * r + 1) ^ 4 / K) := by
  classical
  obtain ⟨k, k0, k1, k2⟩ := n
  have i0 : 0 ≤ K⁻¹ := inv_nonneg.2 hK.le
  have φ0 : ∀ j z : Site P, 0 ≤ if j ∈ ball z r then K⁻¹ else 0 := fun j z => by split_ifs; exacts [i0, le_rfl]
  have H0 : ∀ j U V, 0 ≤ h j U + h j V := fun j U V => add_nonneg ((rough j).nonneg _) ((rough j).nonneg _)
  refine ⟨k, fun _ j z => if j ∈ ball z r then K⁻¹ else 0, k0, fun _ j z => φ0 j z, fun i U V hU hV hd => ?_, k2,
    fun z => ?_⟩
  · obtain ⟨γ, c, hγ⟩ := k1 i U V hU hV hd
    refine ⟨γ, c, fun z hz => ?_⟩
    have r1 : 0 ≤ ∑ y, k i y z * dis cell y U V := sum_nonneg fun y _ => mul_nonneg (k0 _ _ _) dis_nonneg
    by_cases good : ∀ j ∈ ball i (R + 2), j ∈ ball z r → h j U ≤ K ∧ h j V ≤ K
    · exact (hγ z hz good).trans (le_add_of_nonneg_right (sum_nonneg fun j _ => mul_nonneg (φ0 j z) (H0 j U V)))
    · push Not at good
      obtain ⟨j, hj, hjz, bad⟩ := good
      have big : K ≤ h j U + h j V := by
        by_cases h1 : h j U ≤ K
        · linarith [bad h1, (rough j).nonneg U]
        · linarith [(rough j).nonneg V]
      refine (integral_dis_le_one c z).trans (le_trans ?_ (le_add_of_nonneg_left r1))
      refine le_trans ?_ (single_le_sum (f := fun j => (if j ∈ ball z r then K⁻¹ else 0) * (h j U + h j V))
        (fun j _ => mul_nonneg (φ0 j z) (H0 j U V)) hj)
      rw [if_pos hjz, inv_mul_eq_div, one_le_div hK]
      exact big
  · have t : ∀ i : Site P, ∑ j ∈ ball i (R + 2), (if j ∈ ball z r then K⁻¹ else 0) ≤ (2 * r + 1) ^ 4 / K := fun i => by
      calc _ ≤ ∑ j, (if j ∈ ball z r then K⁻¹ else 0) :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => φ0 j z
        _ = #(ball z r) * K⁻¹ := by rw [← sum_mem_ite, sum_const, nsmul_eq_mul]
        _ ≤ (2 * r + 1) ^ 4 * K⁻¹ := mul_le_mul_of_nonneg_right (card_ball' z r _ rfl) i0
        _ = _ := (div_eq_mul_inv _ _).symm
    refine (sum_le_sum fun i _ => t i).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, mul_comm]

/-- **What the graded form allows.** At a cell `z` where the weighted roughness `∑ φ j z * (h j U + h j V)` reaches `1`, the
influences may be anything, for instance of order one from every cell of a face. Below `1` they must obey `k`. -/
theorem gradedContracts_of_budget {δ φ₀ : ℝ} (rough : ∀ y, Rough (h y)) {k φ : Site P → Site P → Site P → ℝ}
    (k0 : ∀ i y z, 0 ≤ k i y z) (φ0 : ∀ i j z, 0 ≤ φ i j z)
    (k1 : ∀ i U V, 0 < w U → 0 < w V → (∃ d, cell d ∈ thick (ball i R) ∧ cell d ∉ ball i R ∧ U d ≠ V d) →
      ∃ γ, Coupling μ cell w (ball i R) U V γ ∧ ∀ z ∈ ball i R,
        ∑ j ∈ ball i (R + 2), φ i j z * (h j U + h j V) < 1 →
          ∫ q, dis cell z q.1 q.2 ∂γ ≤ ∑ y, k i y z * dis cell y U V)
    (k2 : ∀ z, ∑ i with z ∈ ball i R, ∑ y, k i y z ≤ (1 - δ) * #{i | z ∈ ball i R})
    (k3 : ∀ z, ∑ i with z ∈ ball i R, ∑ j ∈ ball i (R + 2), φ i j z ≤ φ₀ * #{i | z ∈ ball i R}) :
    GradedContracts μ cell w (fun i : Site P => ball i R) (fun i => thick (ball i R)) (fun i => ball i (R + 2)) h δ
      φ₀ := by
  refine ⟨k, φ, k0, φ0, fun i U V hU hV hd => ?_, k2, k3⟩
  obtain ⟨γ, c, hγ⟩ := k1 i U V hU hV hd
  refine ⟨γ, c, fun z hz => ?_⟩
  have r1 : 0 ≤ ∑ y, k i y z * dis cell y U V := sum_nonneg fun y _ => mul_nonneg (k0 _ _ _) dis_nonneg
  have r2 : 0 ≤ ∑ j ∈ ball i (R + 2), φ i j z * (h j U + h j V) := sum_nonneg fun j _ =>
    mul_nonneg (φ0 _ _ _) (add_nonneg ((rough j).nonneg _) ((rough j).nonneg _))
  rcases lt_or_ge (∑ j ∈ ball i (R + 2), φ i j z * (h j U + h j V)) 1 with small | big
  · exact (hγ z hz small).trans (le_add_of_nonneg_right r2)
  · exact (integral_dis_le_one c z).trans (big.trans (le_add_of_nonneg_left r1))

/-- **The hypothesis of `ExcursionCondition` is graded**, with relative margin `δ / (2R + 1) ^ 4`. -/
theorem gradedContracts_of_pair {K δ : ℝ} (hK : 0 < K) (hδ : 0 ≤ δ) (rough : ∀ y, Rough (h y)) (hw : Measurable w)
    (s : ∀ i : Site P, Split cell w (ball i R) (thick (ball i R)))
    (pos : ∀ i U, 0 < w U → 0 < ∫ W, w (glue cell (ball i R) U W) ∂(Measure.pi fun _ : T => μ))
    (h1 : PairContracts μ cell w (fun i : Site P => ball i R) (fun i => ball i (R + 2)) h K δ) :
    GradedContracts μ cell w (fun i : Site P => ball i R) (fun i => thick (ball i R)) (fun i => ball i (R + 2)) h
      (δ / (2 * R + 1) ^ 4) ((2 * R + 5) ^ 4 / K) := by
  classical
  obtain ⟨k, k0, k1, k2⟩ := h1
  have i0 : 0 ≤ K⁻¹ := inv_nonneg.2 hK.le
  have H0 : ∀ j U V, 0 ≤ h j U + h j V := fun j U V => add_nonneg ((rough j).nonneg _) ((rough j).nonneg _)
  refine ⟨k, fun _ _ _ => K⁻¹, k0, fun _ _ _ => i0, fun i U V hU hV _ => ?_, fun z => ?_, fun z => ?_⟩
  · by_cases good : ∀ j ∈ ball i (R + 2), h j U ≤ K ∧ h j V ≤ K
    · obtain ⟨γ, c, hγ⟩ := k1 i U V hU hV good
      exact ⟨γ, c, fun z hz => (hγ z hz).trans (le_add_of_nonneg_right (sum_nonneg fun j _ =>
        mul_nonneg i0 (H0 j U V)))⟩
    · obtain ⟨γ, c⟩ := (s i).coupling_indep hU hV hw ((s i).Z_pos (pos i U hU)) ((s i).Z_pos (pos i V hV))
      refine ⟨γ, c, fun z _ => ?_⟩
      push Not at good
      obtain ⟨j, hj, bad⟩ := good
      have big : K ≤ h j U + h j V := by
        by_cases h1 : h j U ≤ K
        · linarith [bad h1, (rough j).nonneg U]
        · linarith [(rough j).nonneg V]
      refine (integral_dis_le_one c z).trans (le_trans ?_ (le_add_of_nonneg_left
        (sum_nonneg fun y _ => mul_nonneg (k0 _ _ _) dis_nonneg)))
      refine le_trans ?_ (single_le_sum (f := fun j => K⁻¹ * (h j U + h j V))
        (fun j _ => mul_nonneg i0 (H0 j U V)) hj)
      rw [inv_mul_eq_div, one_le_div hK]
      exact big
  · have N : (#{i | z ∈ ball i R} : ℝ) ≤ (2 * R + 1) ^ 4 := by
      refine le_trans ?_ (card_ball' z R _ rfl)
      exact_mod_cast card_le_card fun i hi => mem_ball_comm.1 (mem_filter.1 hi).2
    have : δ / (2 * R + 1) ^ 4 * (#{i | z ∈ ball i R} : ℝ) ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left N hδ
    linarith [k2 z]
  · have t : ∀ i : Site P, ∑ _j ∈ ball i (R + 2), K⁻¹ ≤ (2 * R + 5) ^ 4 / K := fun i => by
      rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (card_ball' i (R + 2) _ (by push_cast; ring)) i0
    refine (sum_le_sum fun i _ => t i).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, mul_comm]

end Level

/-- **The new threshold for `K / B`** in the old criterion. Of order `R ^ 12 / δ`; as `δ` there is an absolute margin, this is
`R ^ 8` over the relative margin. -/
def level (R : ℕ) (δ c₀ : ℝ) : ℝ := amplify R c₀ * (2 * R + 5) ^ 4 * (2 * R + 1) ^ 4 / δ

theorem level_pos (R : ℕ) {δ c₀ : ℝ} (hδ : 0 < δ) (h : c₀ < 1) : 0 < level R δ c₀ := by
  have := amplify_pos R h; unfold level; positivity

/-- The new threshold is lower than the old one. -/
theorem level_le_healing (R : ℕ) {δ c₀ : ℝ} (hδ : 0 < δ) (h : c₀ < 1) : level R δ c₀ ≤ healing R δ c₀ := by
  have u : 0 < 1 - c₀ := by linarith
  have q0 := Real.exp_pos (1 : ℝ)
  have R0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have g0 := gentle_pos h
  have p0 := power_pos R h
  have pg : power R c₀ ≤ gentle c₀ := by
    unfold power gentle
    refine div_le_div_of_nonneg_left u.le (by positivity) ?_
    have a1 : 1 ≤ (2 * R + 1 : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    have a2 : (3 : ℝ) ^ 4 ≤ (2 * R + 3 : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    have a3 : Real.exp 1 * 81 ≤ spread R := by
      unfold spread
      calc Real.exp 1 * 81 = 1 * Real.exp 1 * 3 ^ 4 := by ring
        _ ≤ _ := by gcongr
    linarith
  have wt : weights R c₀ ≤ tail R c₀ := by
    unfold weights tail
    refine pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ?_) 4
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_right pg (by positivity))
  have W0 := weights_pos R h
  have a4 : 1 ≤ (2 * R + 3 : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have e1 : level R δ c₀ = 24 * weights R c₀ * ((2 * R + 1) ^ 4 * (2 * R + 5) ^ 4) / ((1 - c₀) * δ) := by
    unfold level amplify; field_simp
  rw [e1]
  unfold healing
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
  calc 24 * weights R c₀ ≤ 96 * tail R c₀ := by linarith
    _ = 96 * 1 * tail R c₀ := by ring
    _ ≤ _ := by have := W0.le.trans wt; gcongr

/-- **OPEN.** `ExcursionCondition` with the lower threshold. -/
def LevelCondition (C : WilsonFamily g) (S : ∀ N p, Sectors C N p) : Prop :=
  ∃ (R : ℕ) (δ c₀ B K : ℝ), 0 < δ ∧ 0 ≤ c₀ ∧ c₀ < 1 ∧ 0 < B ∧ level R δ c₀ * B ≤ K ∧
    ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∀ j, ((S N p).sector j).Excursion R δ c₀ B K

theorem levelCondition_of_excursion {C : WilsonFamily g} {S : ∀ N p, Sectors C N p} (h : ExcursionCondition C S) :
    LevelCondition C S := by
  obtain ⟨R, δ, c₀, B, K, hδ, hc, hc1, hB, hK, h⟩ := h
  exact ⟨R, δ, c₀, B, K, hδ, hc, hc1, hB,
    (mul_le_mul_of_nonneg_right (level_le_healing R hδ hc1) hB.le).trans hK, h⟩

theorem gradedCondition_of_level {C : WilsonFamily g} {S : ∀ N p, Sectors C N p} (pos : BoxesPositive C S)
    (h : LevelCondition C S) : GradedCondition C S := by
  haveI := C.probability
  haveI := measurableEq_image g
  obtain ⟨R, δ, c₀, B, K, hδ, hc, hc1, hB, hK, h⟩ := h
  have K0 : 0 < K := lt_of_lt_of_le (mul_pos (level_pos R hδ hc1) hB) hK
  refine ⟨R, δ / (2 * R + 1) ^ 4, c₀, B, (2 * R + 5) ^ 4 / K, by positivity, hc, hc1, hB, by positivity, ?_, ?_⟩
  · have e1 : level R δ c₀ * B * δ = amplify R c₀ * B * (2 * R + 5) ^ 4 * (2 * R + 1) ^ 4 := by
      unfold level; field_simp
    have e2 := mul_le_mul_of_nonneg_right hK hδ.le
    rw [e1] at e2
    rw [← mul_div_assoc, div_le_div_iff₀ K0 (by positivity)]
    linarith
  · have hper : ∀ᶠ p : ℕ in atTop, 2 * R + 4 ≤ (C.period p : ℕ) :=
      C.periodStrict.tendsto_atTop.eventually_ge_atTop _
    filter_upwards [h, hper] with p hp hR
    refine hp.mono fun N hN j => ?_
    obtain ⟨r, rough, near, h1, h2⟩ := hN j
    exact ⟨r, rough, near, gradedContracts_of_pair K0 hδ.le rough ((S N p).sector j).weight.meas
      (fun i => ((S N p).sector j).splits i hR) (fun i U hU => pos N p j R i U hU) h1, h2⟩

/-- **Sanity: the graded criterion holds at strong coupling**, in the case of `excursionCondition_of_tiny`. -/
theorem gradedCondition_of_tiny (C : WilsonFamily g)
    (h : ∀ᶠ N : ℕ in atTop, ∀ p, |C.beta N p| * (3200 * (plaqs (C.denominator N) : ℝ)) ≤ 1) :
    GradedCondition C (whole C) :=
  gradedCondition_of_level (boxesPositive_whole C) (levelCondition_of_excursion (excursionCondition_of_tiny C h))

end YangMills.LocalBox

#print axioms YangMills.LocalBox.graded_torus
#print axioms YangMills.LocalBox.amplify_le
#print axioms YangMills.LocalBox.gapCondition_of_graded
#print axioms YangMills.LocalBox.localDecay_of_graded
#print axioms YangMills.LocalBox.localDecay_of_graded_whole
#print axioms YangMills.LocalBox.su2_massGapStrong_of_graded
#print axioms YangMills.LocalBox.gradedContracts_of_near
#print axioms YangMills.LocalBox.gradedContracts_of_budget
#print axioms YangMills.LocalBox.level_le_healing
#print axioms YangMills.LocalBox.gradedCondition_of_level
#print axioms YangMills.LocalBox.gradedCondition_of_tiny
