import MassGap.InfraredScales
import MassGap.UltraSlab
import MassGap.UltraClustering

/-! # Split and Start: from a tower of coarser fields to the clause `OneSlab`

**The mass gap is not proved.** A `Tower` is a list of laws on coarser and coarser fields of one torus, with the conditional laws that lead
from each level to the next finer one, and with two far apart slabs marked at each level. Level `0` is the coarsest.

* `Tower.Split`: at each level, for coarse fields outside a rare event, the two finer slabs are nearly independent given the **whole**
  coarse field, and each depends on its own coarse slab only. Short distance. **Open**;
* `Tower.Start`: the two slabs of the coarsest field are nearly independent. **Infrared, open**;
* `Tower.indep`: together they give near independence of the two finest slabs;
* `oneSlab_of_split_start`, `su2_massGapStrong_of_split_start`: towers on the torus `2 Q × (4 Q)³` give `OneSlab` and the strong SU(2) goal;
* `periodGap_of_split_start`, `su2_massGapStrong_of_split_start_cube`: towers on the hypercubic tori of the family itself. The published
  construction has only these. The errors then have to be exponentially small in the period.

The published block-spin construction is not used here. Which of its statements would supply `Split` is discussed in `SplitStart.md`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.SplitStart
open MeasureTheory ProbabilityTheory Filter Finset YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 BoxBridge
open YangMills.Transfer YangMills.Transfer.Slab YangMills.Ultra YangMills.UltraSlab YangMills.Infrared

/-! ## Towers -/

/-- Fields at `depth + 1` levels, level `0` the coarsest, with two slabs. Levels above `depth` play no role. -/
structure Tower where
  depth : ℕ
  /-- The fields of the whole torus. -/
  Field : ℕ → Type
  /-- The two slabs. -/
  Left : ℕ → Type
  Right : ℕ → Type
  [mField : ∀ j, MeasurableSpace (Field j)]
  [mLeft : ∀ j, MeasurableSpace (Left j)]
  [mRight : ∀ j, MeasurableSpace (Right j)]
  law : ∀ j, Measure (Field j)
  [prob : ∀ j, IsProbabilityMeasure (law j)]
  /-- The conditional law of the finer field. -/
  refine : ∀ j, Kernel (Field j) (Field (j + 1))
  [markov : ∀ j, IsMarkovKernel (refine j)]
  left : ∀ j, Field j → Left j
  right : ∀ j, Field j → Right j
  measurable_left : ∀ j, Measurable (left j)
  measurable_right : ∀ j, Measurable (right j)
  consistent : ∀ j < depth, law (j + 1) = refine j ∘ₘ law j

namespace Tower
variable (T : Tower)

instance (j : ℕ) : MeasurableSpace (T.Field j) := T.mField j
instance (j : ℕ) : MeasurableSpace (T.Left j) := T.mLeft j
instance (j : ℕ) : MeasurableSpace (T.Right j) := T.mRight j
instance (j : ℕ) : IsProbabilityMeasure (T.law j) := T.prob j
instance (j : ℕ) : IsMarkovKernel (T.refine j) := T.markov j

/-- The two slabs of a field. -/
def both (j : ℕ) (z : T.Field j) : T.Left j × T.Right j := (T.left j z, T.right j z)

theorem measurable_both (j : ℕ) : Measurable (T.both j) := (T.measurable_left j).prodMk (T.measurable_right j)

/-- The joint law of the two slabs. -/
def pair (j : ℕ) : Measure (T.Left j × T.Right j) := (T.law j).map (T.both j)

instance (j : ℕ) : IsProbabilityMeasure (T.pair j) := Measure.isProbabilityMeasure_map (T.measurable_both j).aemeasurable

/-- **Infrared, open.** The two slabs of the coarsest field are independent up to `η`. -/
def Start (η : ℝ) : Prop := Indep₂ (T.pair 0) η

/-- **Short distance, open.** At level `j`, for coarse fields in an event of probability at least `1 - q j`, the two finer slabs have, up to
`ε j`, the law of two separate refinements, each of which sees one coarse slab only. -/
def Split (ε q : ℕ → ℝ) : Prop :=
  ∀ j < T.depth, 0 ≤ ε j ∧ ∃ (p : Kernel (T.Left j) (T.Left (j + 1))) (p' : Kernel (T.Right j) (T.Right (j + 1))),
    IsMarkovKernel p ∧ IsMarkovKernel p' ∧ ∃ G : Set (T.Field j), MeasurableSet G ∧ (T.law j).real Gᶜ ≤ q j ∧
      ∀ z ∈ G, Near ((T.refine j z).map (T.both (j + 1))) ((p (T.left j z)).prod (p' (T.right j z))) (ε j)

/-- The error of all steps together. -/
def error (ε q : ℕ → ℝ) : ℝ := 3 * ∑ j ∈ range T.depth, (ε j + 2 * q j)

variable {T}

/-- One step for a law that is given as such. -/
theorem _root_.YangMills.Infrared.Indep₂.step_law {X X' Y Y' : Type*} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
    [MeasurableSpace Y'] {J : Measure (X × X')} [IsProbabilityMeasure J] {J' : Measure (Y × Y')} [IsProbabilityMeasure J'] {η ε : ℝ}
    (h : Indep₂ J η) (p : Kernel X Y) [IsMarkovKernel p] (p' : Kernel X' Y') [IsMarkovKernel p']
    (split : Near J' ((p ∥ₖ p') ∘ₘ J) ε) : Indep₂ J' (η + 3 * ε) := by
  have e : Kernel.const (X × X') J' ∘ₘ J = J' := by rw [Measure.const_comp, measure_univ, one_smul]
  have := h.step (Kernel.const (X × X') J') p p' (ε := ε) (by rwa [e])
  rwa [e] at this

/-- **Split carries near independence to the finest level.** -/
theorem indep {η : ℝ} {ε q : ℕ → ℝ} (start : T.Start η) (split : T.Split ε q) : Indep₂ (T.pair T.depth) (η + T.error ε q) := by
  have key : ∀ n ≤ T.depth, Indep₂ (T.pair n) (η + 3 * ∑ j ∈ range n, (ε j + 2 * q j)) := by
    intro n
    induction n with
    | zero => intro _; rw [range_zero, sum_empty, mul_zero, add_zero]; exact start
    | succ n ih =>
      intro hn
      obtain ⟨e0, p, p', hp, hp', G, mG, hq, near⟩ := split n (by omega)
      have fine : (Kernel.map (T.refine n) (T.both (n + 1))) ∘ₘ T.law n = T.pair (n + 1) := by
        rw [pair, T.consistent n (by omega), Measure.map_comp _ _ (T.measurable_both _)]
      have coarse : (Kernel.comap (p ∥ₖ p') (T.both n) (T.measurable_both n)) ∘ₘ T.law n = (p ∥ₖ p') ∘ₘ T.pair n := by
        rw [pair, ← Measure.deterministic_comp_eq_map (T.measurable_both n), Measure.comp_assoc, Kernel.comp_deterministic_eq_comap]
      haveI : IsMarkovKernel (Kernel.map (T.refine n) (T.both (n + 1))) := Kernel.IsMarkovKernel.map _ (T.measurable_both _)
      have s := near_of_typical (μ := T.law n) (κ := Kernel.map (T.refine n) (T.both (n + 1)))
        (κ' := Kernel.comap (p ∥ₖ p') (T.both n) (T.measurable_both n)) mG e0 (fun z hz => by
          rw [Kernel.map_apply _ (T.measurable_both _), Kernel.comap_apply, Kernel.parallelComp_apply]
          exact near z hz) hq
      rw [fine, coarse] at s
      rw [sum_range_succ, mul_add, ← add_assoc]
      exact (ih (by omega)).step_law p p' s
  exact key _ le_rfl

/-- The finest slabs contain two marked pieces with joint law `J`. -/
def Reads {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (T : Tower) (J : Measure (A × B)) : Prop :=
  ∃ (r : T.Left T.depth → A) (r' : T.Right T.depth → B), Measurable r ∧ Measurable r' ∧ (T.pair T.depth).map (Prod.map r r') = J

theorem Reads.indep {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {J : Measure (A × B)} (h : T.Reads J) {η : ℝ} {ε q : ℕ → ℝ}
    (start : T.Start η) (split : T.Split ε q) : Indep₂ J (η + T.error ε q) := by
  obtain ⟨r, r', mr, mr', rfl⟩ := h
  exact (Tower.indep start split).map mr mr'

end Tower

/-! ## Near independence in terms of means -/

/-- `Indep₂` for two functions on one probability space. -/
theorem indep₂_map_iff {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → A} {b : Ω → B} (ma : Measurable a) (mb : Measurable b) {η : ℝ} :
    Indep₂ (P.map fun ω => (a ω, b ω)) η ↔ ∀ F : A × B → ℝ, Measurable F → (∀ q, |F q| ≤ 1) →
      |∫ ω, F (a ω, b ω) ∂P - ∫ ω, (∫ ω', F (a ω, b ω') ∂P) ∂P| ≤ η := by
  have f1 : (P.map fun ω => (a ω, b ω)).fst = P.map a := by rw [Measure.fst, Measure.map_map measurable_fst (ma.prodMk mb)]; rfl
  have f2 : (P.map fun ω => (a ω, b ω)).snd = P.map b := by rw [Measure.snd, Measure.map_map measurable_snd (ma.prodMk mb)]; rfl
  haveI := Measure.isProbabilityMeasure_map (μ := P) ma.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := P) mb.aemeasurable
  unfold Indep₂ Near
  rw [f1, f2]
  refine forall_congr' fun F => forall_congr' fun mF => forall_congr' fun hF => ?_
  rw [integral_map (ma.prodMk mb).aemeasurable mF.aestronglyMeasurable, integral_prod _ (integrable_of_le mF hF),
    integral_map ma.aemeasurable (mF.stronglyMeasurable.integral_prod_right').aestronglyMeasurable]
  have e : ∀ ω, ∫ y, F (a ω, y) ∂(P.map b) = ∫ ω', F (a ω, b ω') ∂P := fun ω =>
    integral_map mb.aemeasurable (mF.comp measurable_prodMk_left).aestronglyMeasurable
  simp_rw [e]

/-! ## The torus of the box test -/

section Slab
variable {d : ℕ} (G : YangMillsMassGap.G5A.UGroup d) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)]

/-- The Wilson law on the torus with time length `2 (m + 1)` and cross-section `S`. -/
def boxLaw (β : ℝ) (m : ℕ) : Measure (Conf G S m) :=
  (haarConfigG G (Site := RTorus (m + (m + 2)) S)).withDensity fun U =>
    ENNReal.ofReal (boltz β U / ∫ V, boltz β V ∂(haarConfigG G (Site := RTorus (m + (m + 2)) S)))

/-- The joint law of its two slices at half the time length. -/
def slicesLaw (β : ℝ) (m : ℕ) : Measure (SConfigG G S × SConfigG G S) := (boxLaw G S β m).map fun U => (sliceA U, sliceB U)

variable {G S}

theorem integral_boltz_pos {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) : 0 < ∫ V : Conf G S m, boltz β V ∂(haarConfigG G (Site := RTorus (m + (m + 2)) S)) := by
  refine (integral_pos_iff_support_of_nonneg (f := fun V : Conf G S m => boltz β V) (fun V => (Real.exp_pos _).le) (integrable_boltz hβ)).2 ?_
  rw [show Function.support (fun V : Conf G S m => boltz β V) = Set.univ from Set.eq_univ_of_forall fun V => (Real.exp_pos _).ne']
  simp

theorem isProbability_boxLaw {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) : IsProbabilityMeasure (boxLaw G S β m) := by
  have Z := integral_boltz_pos (G := G) (S := S) hβ m
  refine ⟨?_⟩
  rw [boxLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
    ((integrable_boltz hβ).div_const _) (Eventually.of_forall fun U => div_nonneg (Real.exp_pos _).le Z.le), integral_div, div_self Z.ne']
  simp

theorem slabMean_eq {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (f : Conf G S m → ℝ) : slabMean β f = ∫ U, f U ∂(boxLaw G S β m) := by
  have Z := integral_boltz_pos (G := G) (S := S) hβ m
  rw [boxLaw, integral_withDensity_eq_integral_toReal_smul
    (((continuous_boltz β).measurable.div_const _).ennreal_ofReal) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), slabMean, ← integral_div]
  congr 1; funext U
  rw [ENNReal.toReal_ofReal (show 0 ≤ boltz β U / _ from div_nonneg (Real.exp_pos _).le Z.le), smul_eq_mul]
  ring

theorem measurable_sliceV {n : ℕ} [NeZero n] (t : ZMod n) : Measurable fun U : GaugeConfig G (RTorus n S) => sliceV U t := by
  unfold sliceV
  exact measurable_pi_lambda _ fun e => measurable_pi_apply _

/-- `SlabIndep` is near independence of the pair of slices. -/
theorem slabIndep_iff {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) {η : ℝ} : SlabIndep G S β m η ↔ Indep₂ (slicesLaw G S β m) η := by
  haveI := isProbability_boxLaw (G := G) (S := S) hβ m
  rw [slicesLaw, indep₂_map_iff (a := sliceA) (b := sliceB) (measurable_sliceV _) (measurable_sliceV _)]
  unfold SlabIndep
  simp_rw [slabMean_eq hβ]

end Slab

variable {g : GaugeGroup}

/-- The tower ends in the Wilson law of the torus `2 Q × (4 Q)³` of `OneSlab`, at the coupling of the family. -/
def EndsInBox (C : WilsonFamily g) (Q : ℕ+) (N p : ℕ) (T : Tower) : Prop :=
  T.Reads (slicesLaw (toUGroup g) (Sl (2 * (2 * (Q * C.denominator N)))) (C.beta N p) (((Q * C.denominator N : ℕ+) : ℕ) - 1))

/-- **Split and Start give `OneSlab`.** `Split` is asked for at all small spacings, `Start` at infinitely many only. -/
theorem oneSlab_of_split_start {C : WilsonFamily g} (reg : WilsonRegularity C) {Q : ℕ+} {T : ℕ → ℕ → Tower} {ε q : ℕ → ℕ → ℕ → ℝ} {η σ : ℝ}
    (ends : ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, EndsInBox C Q N p (T N p))
    (split : ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, (T N p).Split (ε N p) (q N p) ∧ (T N p).error (ε N p) (q N p) ≤ σ)
    (start : ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, (T N p).Start η) : OneSlab C Q (η + σ) := by
  filter_upwards [ends, split, start] with p h1 h2 h3
  refine (h3.and_eventually (h1.and (h2.and reg.eventually_beta_pos))).mono ?_
  rintro N ⟨st, e, ⟨sp, small⟩, hβ⟩
  exact (slabIndep_iff (hβ p).le _).2 ((e.indep st sp).mono (by linarith))

/-- **SU(2) from Split and Start** on the torus of the box test. Both are **open**. The published theorem is a hypothesis. -/
theorem su2_massGapStrong_of_split_start (published : UpstreamFullExistence)
    (openTowers : ∀ (B : Strong.Maxwell.Reference Sanity.SU2) (C : WilsonFamily Sanity.SU2), Strong.Realizes B C →
      ∃ (Q : ℕ+) (T : ℕ → ℕ → Tower) (ε q : ℕ → ℕ → ℕ → ℝ),
        (∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, EndsInBox C Q N p (T N p)) ∧
        (∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, (T N p).Split (ε N p) (q N p) ∧ (T N p).error (ε N p) (q N p) ≤ 0.007) ∧
        ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, (T N p).Start 0.007) : YangMillsMassGapStrongFor Sanity.SU2 :=
  su2_massGapStrong_of_oneSlab published fun B C hC => by
    obtain ⟨Q, T, ε, q, h1, h2, h3⟩ := openTowers B C hC
    refine ⟨Q, (oneSlab_of_split_start hC.upstream.construction.1 h1 h2 h3).mono fun p hp => hp.mono fun N h F mF hF => ?_⟩
    exact (h F mF hF).trans (by norm_num)

/-! ## The hypercubic tori of the family -/

/-- The joint law of the slices at times `0` and half the period on the torus of the family. -/
def cubeLaw (C : WilsonFamily g) (N p : ℕ) :
    Measure (SConfigG (toUGroup g) (Sl (C.period p * C.denominator N)) × SConfigG (toUGroup g) (Sl (C.period p * C.denominator N))) :=
  (wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar).map fun V =>
    (slice 0 V, slice (((C.period p : ℕ) / 2 * C.denominator N : ℕ) : ZMod (C.period p * C.denominator N : ℕ+).val) V)

/-- **Split and Start on the tori of the family** bound the thermal excess at the full period. Here the errors must be exponentially small in
the period, since no single size gives the gap from a hypercubic torus. -/
theorem periodGap_of_split_start {C : WilsonFamily g} (even : ∀ p, 2 ∣ (C.period p : ℕ)) {T : ℕ → ℕ → Tower} {ε q : ℕ → ℕ → ℕ → ℝ}
    {m : ℝ} (hm : 0 < m)
    (ends : ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, (T N p).Reads (cubeLaw C N p))
    (split : ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      (T N p).Split (ε N p) (q N p) ∧ (T N p).error (ε N p) (q N p) ≤ Real.exp (-(m * (C.period p : ℕ))) / 8)
    (start : ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, (T N p).Start (Real.exp (-(m * (C.period p : ℕ))) / 8)) :
    PhysicalPeriodGap C m := by
  haveI := C.probability; haveI := C.invariantHaar
  filter_upwards [ends, split, start] with p h1 h2 h3
  refine (h3.and_eventually (h1.and h2)).mono ?_
  rintro N ⟨st, e, sp, small⟩ hβ
  obtain ⟨s, hs⟩ := even p
  have s0 : 0 < s := by have := (C.period p).pos; omega
  have n0 := (C.denominator N).pos
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = s * C.denominator N := ⟨s * C.denominator N - 1, Nat.sub_add_cancel (Nat.mul_pos s0 n0)⟩
  have half : (C.period p : ℕ) / 2 = s := by omega
  have hl : (C.period p * C.denominator N : ℕ+).val = 2 * (k + 1) := by
    show ((C.period p * C.denominator N : ℕ+) : ℕ) = _
    rw [hk, PNat.mul_coe, hs, mul_assoc]
  set x := Real.exp (-(m * (C.period p : ℕ))) with hx
  have x0 : 0 < x := Real.exp_pos _
  have x1 : x ≤ 1 := Real.exp_le_one_iff.2 (by have : 0 ≤ m * (C.period p : ℕ) := by positivity
                                               linarith)
  haveI := YangMills.Sanity.wilsonLaw_isProbability (C.period p * C.denominator N) (C.beta N p) C.haar
  have ind : Indep₂ (cubeLaw C N p) (x / 4) := (e.indep st sp).mono (by linarith)
  unfold cubeLaw at ind
  rw [half, ← hk] at ind
  have t := partition_le_of_near_product (l := C.period p * C.denominator N) C.haar hβ hl (η := x / 4) (by linarith)
    ((indep₂_map_iff (measurable_slice 0) (measurable_slice _)).1 ind)
  have rx : Real.exp (-(m * C.mesh N)) ^ ((C.period p * C.denominator N : ℕ+) : ℕ) = x := by
    rw [← Real.exp_nat_mul, hx, PNat.mul_coe]
    congr 1
    rw [show C.mesh N = ((C.denominator N : ℕ) : ℝ)⁻¹ from rfl]
    have : ((C.denominator N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n0.ne'
    push_cast; field_simp
  rw [rx]
  have Z0 : 0 ≤ partitionFunction g C.haar (C.beta N p) (fun _ => C.period p * C.denominator N) :=
    (YangMills.partitionFunction_pos C.haar hβ _).le
  have w : 1 ≤ (1 + x) * (1 - x / 4) ^ 2 := by nlinarith [mul_nonneg x0.le (sub_nonneg.2 x1), mul_nonneg (mul_nonneg x0.le x0.le) x0.le]
  calc partitionFunction g C.haar (C.beta N p) (fun _ => C.period p * C.denominator N)
      ≤ (1 + x) * (1 - x / 4) ^ 2 * partitionFunction g C.haar (C.beta N p) (fun _ => C.period p * C.denominator N) :=
        le_mul_of_one_le_left Z0 w
    _ = (1 + x) * ((1 - x / 4) ^ 2 * partitionFunction g C.haar (C.beta N p) (fun _ => C.period p * C.denominator N)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left t (by linarith)

/-- **SU(2) from Split and Start on the published tori.** Both are **open**. `Start` is asked for at every large period, with an error that is
exponentially small in the period. -/
theorem su2_massGapStrong_of_split_start_cube (published : UpstreamFullExistence)
    (openTowers : ∀ (B : Strong.Maxwell.Reference Sanity.SU2) (C : WilsonFamily Sanity.SU2), Strong.Realizes B C →
      ∃ (m : ℝ) (T : ℕ → ℕ → Tower) (ε q : ℕ → ℕ → ℕ → ℝ), 0 < m ∧
        (∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, (T N p).Reads (cubeLaw C N p)) ∧
        (∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
          (T N p).Split (ε N p) (q N p) ∧ (T N p).error (ε N p) (q N p) ≤ Real.exp (-(m * (C.period p : ℕ))) / 8) ∧
        ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, (T N p).Start (Real.exp (-(m * (C.period p : ℕ))) / 8)) :
    YangMillsMassGapStrongFor Sanity.SU2 :=
  su2_massGapStrong_of_localDecay published fun B C hC => by
    obtain ⟨m, T, ε, q, hm, h1, h2, h3⟩ := openTowers B C hC
    exact ⟨m, hm, localDecay_of_periodGap hC.upstream hm (periodGap_of_split_start (even_period hC.upstream) hm h1 h2 h3)⟩

end YangMills.SplitStart

#print axioms YangMills.SplitStart.Tower.indep
#print axioms YangMills.SplitStart.oneSlab_of_split_start
#print axioms YangMills.SplitStart.su2_massGapStrong_of_split_start
#print axioms YangMills.SplitStart.periodGap_of_split_start
#print axioms YangMills.SplitStart.su2_massGapStrong_of_split_start_cube
