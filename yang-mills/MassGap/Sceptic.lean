import MassGap.Averaged

/-! # The box criteria test boundary conditions that are typical only cell by cell

**The mass gap is not proved or refuted here.** The roughness reads one cell and its neighbours, and it enters `GradedContracts` linearly. So a
criterion cannot use that a boundary condition is improbable *as a whole*. Take any law `ν` of pairs of boundary conditions whose
marginals near each single cell have density at most `A` with respect to the Gibbs measure (`Steers`). Its joint law may be as improbable as
`A ^ (number of cells)`. Then the box must contract on `ν`-average, up to an error proportional to `A`.

* `influence_le`: one pair of boundary conditions;
* `average_le`: a law of pairs. `steered_le`: all pairs that influence one cell;
* `amplify_ge`: `(1 - c₀) * amplify R c₀ ≥ 8 * 10 ^ 13 * (2 R + 3) ^ 4`;
* `not_averagedTight_of_layerOrder`, `not_gradedCondition_of_layerOrder`: if for every `R` such laws exist with density up to `A = 10 ^ 13`
  near each cell and with too much influence (`LayerOrder`, a **hypothesis**), the criteria are false.

`AveragedTight` is `AveragedCondition` with the bound `M ≤ B / (1 - c₀)` for the mean roughness, as `Heals` gives it when nothing is excluded.
Notes: `Sceptic.md`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Finset

section Abstract
variable {T X Q ι : Type*} [Fintype T] [Fintype Q] [Fintype ι] [DecidableEq Q] [DecidableEq ι] [MeasurableSpace X]
  {μ : Measure X} {cell : T → Q} {w : (T → X) → ℝ} {D : Finset Q} {z : Q} {c : ℝ} {U V : T → X}

/-- The two boundary conditions give the cell `z` laws that differ by at least `c`: some function of the cell `z`, with values in a set of
diameter `1`, has heat baths that far apart. -/
def Moves (μ : Measure X) (cell : T → Q) (w : (T → X) → ℝ) (D : Finset Q) (z : Q) (c : ℝ) (U V : T → X) : Prop :=
  ∃ f ∈ bounded T X, (∀ U V : T → X, (∀ e, cell e = z → U e = V e) → f U = f V) ∧ (∀ U V, ‖f U - f V‖ ≤ 1) ∧
    c ≤ ‖heat μ cell w D f U - heat μ cell w D f V‖

/-- Every coupling pays for the influence. -/
theorem influence_le [MeasurableEq X] {γ : Measure ((T → X) × (T → X))} (C : Coupling μ cell w D U V γ) (h : Moves μ cell w D z c U V) :
    c ≤ ∫ q, dis cell z q.1 q.2 ∂γ := by
  haveI := C.prob
  obtain ⟨f, hf, loc, one, hc⟩ := h
  obtain ⟨mf, F, hF⟩ := hf
  have i1 : Integrable (fun q : (T → X) × (T → X) => f q.1) γ :=
    Integrable.of_bound (mf.comp measurable_fst).aestronglyMeasurable F (Filter.Eventually.of_forall fun q => hF _)
  have i2 : Integrable (fun q : (T → X) × (T → X) => f q.2) γ :=
    Integrable.of_bound (mf.comp measurable_snd).aestronglyMeasurable F (Filter.Eventually.of_forall fun q => hF _)
  have i3 : Integrable (fun q : (T → X) × (T → X) => dis cell z q.1 q.2) γ :=
    Integrable.of_bound measurable_dis.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun q => by rw [Real.norm_of_nonneg dis_nonneg]; exact dis_le_one)
  refine hc.trans ?_
  rw [← C.left f ⟨mf, F, hF⟩, ← C.right f ⟨mf, F, hF⟩, ← integral_sub i1 i2]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (i1.sub i2).norm i3 fun q => ?_)
  show ‖f q.1 - f q.2‖ ≤ dis cell z q.1 q.2
  by_cases h : ∃ e, cell e = z ∧ q.1 e ≠ q.2 e
  · obtain ⟨e, rfl, he⟩ := h
    rw [dis_eq_one he]; exact one _ _
  · push Not at h
    rw [loc _ _ h, sub_self, norm_zero]; exact dis_nonneg

variable {Λ Λ' J : ι → Finset Q} {h : Q → (T → X) → ℝ} {G : Set (T → X)}

/-- **A law of pairs that differ in one cell only.** If the pairs move the cell `z` by at least `c`, and are in `G` with probability at least
`1/2`, then half of `c` is paid by `k` and by the mean roughness. -/
theorem average_le [MeasurableEq X] {k φ : ι → Q → Q → ℝ} (k0 : ∀ i y z, 0 ≤ k i y z) (φ0 : ∀ i j z, 0 ≤ φ i j z)
    (k1 : ∀ i U V, U ∈ G → V ∈ G → 0 < w U → 0 < w V → (∃ d, cell d ∈ Λ' i ∧ cell d ∉ Λ i ∧ U d ≠ V d) →
      ∃ γ, Coupling μ cell w (Λ i) U V γ ∧ ∀ z ∈ Λ i, ∫ q, dis cell z q.1 q.2 ∂γ ≤
        ∑ y, k i y z * dis cell y U V + ∑ j ∈ J i, φ i j z * (h j U + h j V))
    (rough : ∀ y, Rough (h y)) (hG : MeasurableSet G) (hw : ∀ U, 0 < w U) {i : ι} {y : Q} (hz : z ∈ Λ i) (hy : y ∈ Λ' i) (hy' : y ∉ Λ i)
    {ν : Measure ((T → X) × (T → X))} [IsProbabilityMeasure ν] {H : ℝ} (hc : 0 < c)
    (H1 : ∀ j ∈ J i, ∫ q, h j q.1 ∂ν ≤ H) (H2 : ∀ j ∈ J i, ∫ q, h j q.2 ∂ν ≤ H)
    (G1 : ν.real {q | q.1 ∉ G} ≤ 1 / 4) (G2 : ν.real {q | q.2 ∉ G} ≤ 1 / 4)
    (off : ∀ᵐ q ∂ν, ∀ e, cell e ≠ y → q.1 e = q.2 e) (mov : ∀ᵐ q ∂ν, Moves μ cell w (Λ i) z c q.1 q.2) :
    c / 2 ≤ k i y z + 2 * H * ∑ j ∈ J i, φ i j z := by
  classical
  have int : ∀ j, Integrable (fun q : (T → X) × (T → X) => h j q.1) ν ∧ Integrable (fun q : (T → X) × (T → X) => h j q.2) ν := fun j => by
    obtain ⟨F, hF⟩ := (rough j).bdd
    exact ⟨Integrable.of_bound ((rough j).meas.comp measurable_fst).aestronglyMeasurable F
        (Filter.Eventually.of_forall fun q => by rw [Real.norm_of_nonneg ((rough j).nonneg _)]; exact hF _),
      Integrable.of_bound ((rough j).meas.comp measurable_snd).aestronglyMeasurable F
        (Filter.Eventually.of_forall fun q => by rw [Real.norm_of_nonneg ((rough j).nonneg _)]; exact hF _)⟩
  let B1 : Set ((T → X) × (T → X)) := {q | q.1 ∉ G}
  let B2 : Set ((T → X) × (T → X)) := {q | q.2 ∉ G}
  have m1 : MeasurableSet B1 := (measurable_fst hG).compl
  have m2 : MeasurableSet B2 := (measurable_snd hG).compl
  -- the bound holds everywhere, if exceptions pay `c`
  have key : ∀ᵐ q ∂ν, c ≤ k i y z + ∑ j ∈ J i, φ i j z * (h j q.1 + h j q.2) + (B1.indicator (fun _ => c) q + B2.indicator (fun _ => c) q) := by
    filter_upwards [off, mov] with q hoff hmov
    have s0 : 0 ≤ ∑ j ∈ J i, φ i j z * (h j q.1 + h j q.2) := sum_nonneg fun j _ =>
      mul_nonneg (φ0 _ _ _) (add_nonneg ((rough j).nonneg _) ((rough j).nonneg _))
    have n1 : 0 ≤ B1.indicator (fun _ => c) q := Set.indicator_nonneg (fun _ _ => hc.le) _
    have n2 : 0 ≤ B2.indicator (fun _ => c) q := Set.indicator_nonneg (fun _ _ => hc.le) _
    by_cases g1 : q.1 ∈ G
    · by_cases g2 : q.2 ∈ G
      · have ne : ∃ d, cell d ∈ Λ' i ∧ cell d ∉ Λ i ∧ q.1 d ≠ q.2 d := by
          by_contra no
          have e : q.1 = q.2 := funext fun d => by
            by_cases hd : cell d = y
            · by_contra hne; exact no ⟨d, hd ▸ hy, hd ▸ hy', hne⟩
            · exact hoff d hd
          obtain ⟨f, -, -, -, hf⟩ := hmov
          rw [e, sub_self, norm_zero] at hf
          linarith
        obtain ⟨γ, C, hγ⟩ := k1 i q.1 q.2 g1 g2 (hw _) (hw _) ne
        have a := (influence_le C hmov).trans (hγ z hz)
        have b : ∑ x, k i x z * dis cell x q.1 q.2 ≤ k i y z := by
          rw [sum_eq_single y (fun x _ hx => by
            rw [dis_eq_zero (cell := cell) fun e he => hoff e (he ▸ hx), mul_zero]) fun hn => absurd (mem_univ _) hn]
          exact mul_le_of_le_one_right (k0 _ _ _) dis_le_one
        linarith
      · have : B2.indicator (fun _ => c) q = c := Set.indicator_of_mem (s := B2) g2 _
        have := k0 i y z
        linarith
    · have : B1.indicator (fun _ => c) q = c := Set.indicator_of_mem (s := B1) g1 _
      have := k0 i y z
      linarith
  have is : Integrable (fun q : (T → X) × (T → X) => ∑ j ∈ J i, φ i j z * (h j q.1 + h j q.2)) ν :=
    integrable_finsetSum _ fun j _ => ((int j).1.add (int j).2).const_mul _
  have ib1 : Integrable (B1.indicator fun _ => c) ν := (integrable_const c).indicator m1
  have ib2 : Integrable (B2.indicator fun _ => c) ν := (integrable_const c).indicator m2
  have t := integral_mono_ae (integrable_const c) (((integrable_const (k i y z)).add is).add (ib1.add ib2)) key
  have es : ∫ q : (T → X) × (T → X), ∑ j ∈ J i, φ i j z * (h j q.1 + h j q.2) ∂ν =
      ∑ j ∈ J i, φ i j z * (∫ q, h j q.1 ∂ν + ∫ q, h j q.2 ∂ν) := by
    rw [integral_finsetSum (J i) (f := fun j (q : (T → X) × (T → X)) => φ i j z * (h j q.1 + h j q.2))
      fun j _ => ((int j).1.add (int j).2).const_mul _]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    congr 1
    exact integral_add (int j).1 (int j).2
  have e1 : ∫ q, (((fun _ : (T → X) × (T → X) => k i y z) + fun q : (T → X) × (T → X) => ∑ j ∈ J i, φ i j z * (h j q.1 + h j q.2)) q +
      (B1.indicator (fun _ => c) + B2.indicator fun _ => c) q) ∂ν =
      k i y z + ∑ j ∈ J i, φ i j z * (∫ q, h j q.1 ∂ν + ∫ q, h j q.2 ∂ν) + (ν.real B1 * c + ν.real B2 * c) := by
    rw [integral_add ((integrable_const _).add is) (ib1.add ib2), integral_add' (integrable_const _) is, integral_add' ib1 ib2,
      integral_indicator_const _ m1, integral_indicator_const _ m2, es]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have e2 : ∫ _ : (T → X) × (T → X), c ∂ν = c := by simp
  have t' : c ≤ k i y z + ∑ j ∈ J i, φ i j z * (∫ q, h j q.1 ∂ν + ∫ q, h j q.2 ∂ν) + (ν.real B1 * c + ν.real B2 * c) := by
    rw [← e1]; exact e2.symm.trans_le t
  have s : ∑ j ∈ J i, φ i j z * (∫ q, h j q.1 ∂ν + ∫ q, h j q.2 ∂ν) ≤ 2 * H * ∑ j ∈ J i, φ i j z := by
    rw [mul_sum]
    exact sum_le_sum fun j hj => by
      have := mul_le_mul_of_nonneg_left (add_le_add (H1 j hj) (H2 j hj)) (φ0 i j z)
      linarith
  have b1 := mul_le_mul_of_nonneg_right G1 hc.le
  have b2 := mul_le_mul_of_nonneg_right G2 hc.le
  linarith

/-- **All pairs that influence one cell.** `S` lists pairs (block, outside cell), at most `m` for each block. -/
theorem steered_le [MeasurableEq X] {δ φ₀ H : ℝ} (C : ContractsOn μ cell w G Λ Λ' J h δ φ₀) (rough : ∀ y, Rough (h y)) (hG : MeasurableSet G)
    (hw : ∀ U, 0 < w U) (hc : 0 < c) (hH : 0 ≤ H) (S : Finset (ι × Q)) {m : ℕ} (hm : ∀ i, #{y | (i, y) ∈ S} ≤ m)
    (hS : ∀ q ∈ S, z ∈ Λ q.1 ∧ q.2 ∈ Λ' q.1 ∧ q.2 ∉ Λ q.1 ∧ ∃ ν : Measure ((T → X) × (T → X)), IsProbabilityMeasure ν ∧
      (∀ j ∈ J q.1, ∫ q, h j q.1 ∂ν ≤ H) ∧ (∀ j ∈ J q.1, ∫ q, h j q.2 ∂ν ≤ H) ∧
      ν.real {q | q.1 ∉ G} ≤ 1 / 4 ∧ ν.real {q | q.2 ∉ G} ≤ 1 / 4 ∧
      (∀ᵐ r ∂ν, ∀ e, cell e ≠ q.2 → r.1 e = r.2 e) ∧ ∀ᵐ r ∂ν, Moves μ cell w (Λ q.1) z c r.1 r.2) :
    c / 2 * #S ≤ ((1 - δ) + 2 * H * m * φ₀) * #{i | z ∈ Λ i} := by
  classical
  obtain ⟨k, φ, k0, φ0, k1, k2, k3⟩ := C
  have one : ∀ q ∈ S, c / 2 ≤ k q.1 q.2 z + 2 * H * ∑ j ∈ J q.1, φ q.1 j z := fun q hq => by
    obtain ⟨a, b, b', ν, pν, H1, H2, G1, G2, off, mov⟩ := hS q hq
    exact average_le k0 φ0 k1 rough hG hw a b b' hc H1 H2 G1 G2 off mov
  have s1 : ∑ q ∈ S, k q.1 q.2 z ≤ ∑ i with z ∈ Λ i, ∑ y, k i y z := by
    rw [← sum_product']
    exact sum_le_sum_of_subset_of_nonneg (fun q hq => mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (hS q hq).1⟩, mem_univ _⟩)
      fun q _ _ => k0 _ _ _
  have f0 : ∀ i, 0 ≤ ∑ j ∈ J i, φ i j z := fun i => sum_nonneg fun j _ => φ0 _ _ _
  have s2 : ∑ q ∈ S, ∑ j ∈ J q.1, φ q.1 j z ≤ m * ∑ i with z ∈ Λ i, ∑ j ∈ J i, φ i j z := by
    have e : S ⊆ (({i | z ∈ Λ i} : Finset ι).sigma (fun i => ({y | (i, y) ∈ S} : Finset Q))).map
        (Equiv.sigmaEquivProd ι Q).toEmbedding := fun q hq => mem_map.2 ⟨⟨q.1, q.2⟩, mem_sigma.2
      ⟨mem_filter.2 ⟨mem_univ _, (hS q hq).1⟩, mem_filter.2 ⟨mem_univ _, hq⟩⟩, rfl⟩
    refine (sum_le_sum_of_subset_of_nonneg e fun q _ _ => f0 _).trans ?_
    rw [sum_map, sum_sigma, mul_sum]
    refine sum_le_sum fun i _ => ?_
    show ∑ _y ∈ ({y | (i, y) ∈ S} : Finset Q), ∑ j ∈ J i, φ i j z ≤ _
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm i) (f0 i)
  have s3 : c / 2 * #S ≤ ∑ q ∈ S, (k q.1 q.2 z + 2 * H * ∑ j ∈ J q.1, φ q.1 j z) := by
    rw [mul_comm, ← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ one
  rw [sum_add_distrib, ← mul_sum] at s3
  have s4 := mul_le_mul_of_nonneg_left (s2.trans (mul_le_mul_of_nonneg_left (k3 z) (Nat.cast_nonneg m))) (show 0 ≤ 2 * H by linarith)
  linarith [k2 z]

end Abstract

/-- **The amplification is at least of order `10 ^ 13`**, for every `R` and `c₀`. -/
theorem amplify_ge (R : ℕ) {c₀ : ℝ} (hc : 0 ≤ c₀) (h : c₀ < 1) : 8 * 10 ^ 13 * (2 * R + 3 : ℝ) ^ 4 ≤ (1 - c₀) * amplify R c₀ := by
  have u : 0 < 1 - c₀ := by linarith
  have R0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have e1 : (1 - c₀) * amplify R c₀ = 24 * weights R c₀ := by unfold amplify; field_simp
  have e2 : 2 / (gentle c₀ * (8 * R + 12 : ℝ)⁻¹) = 512 * Real.exp 1 * (2 * R + 3) / (1 - c₀) := by
    unfold gentle; field_simp; ring
  have e3 : 1391 * (2 * R + 3 : ℝ) ≤ 2 + 2 / (gentle c₀ * (8 * R + 12 : ℝ)⁻¹) := by
    rw [e2]
    have ex := Real.exp_one_gt_d9
    have : 1391 * (2 * R + 3 : ℝ) ≤ 512 * Real.exp 1 * (2 * R + 3) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have := this.trans (le_div_self (by positivity) u (by linarith))
    linarith
  rw [e1]
  unfold weights
  have := pow_le_pow_left₀ (by positivity) e3 4
  rw [mul_pow] at this
  nlinarith [show (0 : ℝ) ≤ (2 * R + 3 : ℝ) ^ 4 by positivity]

end YangMills.LocalBox

namespace YangMills.Ultra
open MeasureTheory Filter Finset
open YangMills.Transfer YangMills.LocalBox

variable {g : GaugeGroup}

/-- There is a law of pairs of boundary conditions of the box `i` such that

* the two differ only in the cell `y`, and the law of the cell `z` inside changes by at least `c`;
* near each single cell the density with respect to the Gibbs measure is at most `10 ^ 13`;
* as a whole the density is at most `K`. -/
def Steers (C : WilsonFamily g) (N p R : ℕ) (K c : ℝ) (i y z : Site (C.period p)) : Prop :=
  ∃ ν : Measure (Configuration g (side C N p) × Configuration g (side C N p)), IsProbabilityMeasure ν ∧
    (∀ j ∈ ball i (R + 2), ∀ f : Configuration g (side C N p) → ℝ, Rough f →
      (∀ U V, (∀ e, linkCell (C.period p) (C.denominator N) e ∈ ball j 1 → U e = V e) → f U = f V) →
      ∫ q, f q.1 ∂ν ≤ 10 ^ 13 * ∫ U, f U ∂wilsonLaw g (side C N p) (C.beta N p) C.haar ∧
      ∫ q, f q.2 ∂ν ≤ 10 ^ 13 * ∫ U, f U ∂wilsonLaw g (side C N p) (C.beta N p) C.haar) ∧
    (∀ E : Set (Configuration g (side C N p)), MeasurableSet E →
      ν.real {q | q.1 ∈ E} ≤ K * (wilsonLaw g (side C N p) (C.beta N p) C.haar).real E ∧
      ν.real {q | q.2 ∈ E} ≤ K * (wilsonLaw g (side C N p) (C.beta N p) C.haar).real E) ∧
    (∀ᵐ q ∂ν, ∀ e, linkCell (C.period p) (C.denominator N) e ≠ y → q.1 e = q.2 e) ∧
    ∀ᵐ q ∂ν, Moves C.haar (linkCell (C.period p) (C.denominator N)) (wholeSector C N p).density (ball i R) z c q.1 q.2

/-- **A hypothesis, not proved.** For every size of the box, some cell `z` is influenced too much by outside cells, for boundary conditions
that are typical cell by cell up to the factor `10 ^ 13`. The global density `K` may depend on `R`, but not on the period or the spacing. -/
def LayerOrder (C : WilsonFamily g) : Prop :=
  ∀ R : ℕ, ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧ ∃ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∃ (z : Site (C.period p))
    (S : Finset (Site (C.period p) × Site (C.period p))), 3 * (#{i | z ∈ ball i R} : ℝ) ≤ c * #S ∧
      ∀ q ∈ S, z ∈ ball q.1 R ∧ q.2 ∈ thick (ball q.1 R) ∧ q.2 ∉ ball q.1 R ∧ Steers C N p R K c q.1 q.2 z

/-- `AveragedCondition` with the mean roughness bounded as `Heals` bounds it. **Open.** -/
def AveragedTight (C : WilsonFamily g) : Prop :=
  ∃ (R : ℕ) (δ c₀ B φ₀ θ : ℝ), 0 < δ ∧ 0 ≤ c₀ ∧ c₀ < 1 ∧ 0 < B ∧ 0 ≤ φ₀ ∧ 0 < θ ∧ amplify R c₀ * B * φ₀ ≤ δ ∧
    ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, AveragedOn C N p R δ c₀ B φ₀ (B / (1 - c₀)) (Real.exp (-(θ * (C.period p : ℕ))))

theorem averaged_of_tight {C : WilsonFamily g} (h : AveragedTight C) : AveragedCondition C := by
  obtain ⟨R, δ, c₀, B, φ₀, θ, hδ, hc, hc1, hB, hφ, hθ, small, h⟩ := h
  exact ⟨R, δ, c₀, B, φ₀, _, θ, hδ, hc, hc1, hB, hφ, div_nonneg hB.le (by linarith), hθ, small, h⟩

/-- **The averaged criterion is false if a layer orders** for boundary conditions that are typical cell by cell, up to the factor
`10 ^ 13`. `LayerOrder` is a **hypothesis**. -/
theorem not_averagedTight_of_layerOrder {C : WilsonFamily g} (h : LayerOrder C) : ¬ AveragedTight C := by
  classical
  haveI := C.probability
  haveI := measurableEq_image g
  rintro ⟨R, δ, c₀, B, φ₀, θ, hδ, hc, hc1, hB, hφ, hθ, small, crit⟩
  have u : 0 < 1 - c₀ := by linarith
  obtain ⟨K, c, hK, hc0, h⟩ := h R
  have hper : Tendsto (fun p => ((C.period p : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop
  have lim : Tendsto (fun p => K * Real.exp (-(θ * (C.period p : ℕ)))) atTop (nhds 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hper.const_mul_atTop hθ)).const_mul K
    rw [mul_zero] at this; exact this
  obtain ⟨p, h, crit, hq⟩ := (h.and_eventually (crit.and (lim.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)))).exists
  obtain ⟨N, ⟨r, G, rough, near, hG, hM, hGq, con, -⟩, z, S, big, hS⟩ := (crit.and_eventually h).exists
  set ν₀ := wilsonLaw g (side C N p) (C.beta N p) C.haar with hν₀
  set M := B / (1 - c₀) with hMdef
  have M0 : 0 < M := div_pos hB u
  have bad : K * ν₀.real Gᶜ ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hGq hK).trans hq
  have pos : ∀ U, 0 < (wholeSector C N p).density U := fun U => by
    show 0 < 1 * boltzmann (C.beta N p) U
    rw [one_mul]; exact Real.exp_pos _
  have card : ∀ i, #{y | (i, y) ∈ S} ≤ (2 * R + 3) ^ 4 := fun i => by
    have sub : ({y | (i, y) ∈ S} : Finset (Site (C.period p))) ⊆ ball i (R + 1) := fun y hy =>
      thick_ball i R (hS (i, y) (mem_filter.1 hy).2).2.1
    have := card_ball' i (R + 1) (2 * (R : ℝ) + 3) (by push_cast; ring)
    exact (card_le_card sub).trans (by exact_mod_cast this)
  have key := steered_le (z := z) (H := 10 ^ 13 * M) con rough hG pos hc0 (by positivity) S card fun q hq => by
    obtain ⟨a, b, b', ν, pν, loc, glob, off, mov⟩ := hS q hq
    refine ⟨a, b, b', ν, pν, fun j hj => ?_, fun j hj => ?_, (glob Gᶜ hG.compl).1.trans bad, (glob Gᶜ hG.compl).2.trans bad, off, mov⟩
    · exact ((loc j hj (r j) (rough j) (near j)).1).trans (mul_le_mul_of_nonneg_left (hM j) (by positivity))
    · exact ((loc j hj (r j) (rough j) (near j)).2).trans (mul_le_mul_of_nonneg_left (hM j) (by positivity))
  set n : ℝ := (#{i | z ∈ ball i R} : ℝ) with hn
  have n0 : 0 < n := by
    have : z ∈ ({i | z ∈ ball i R} : Finset (Site (C.period p))) := mem_filter.2 ⟨mem_univ _, mem_ball.2 fun a => by simp [cdist]⟩
    rw [hn]; exact_mod_cast card_pos.2 ⟨z, this⟩
  -- the error of the roughness is at most `δ / 4`
  have err : 2 * (10 ^ 13 * M) * ((2 * R + 3) ^ 4 : ℕ) * φ₀ ≤ δ / 4 := by
    have a := amplify_ge R hc hc1
    have b : amplify R c₀ * B * φ₀ = (1 - c₀) * amplify R c₀ * (M * φ₀) := by rw [hMdef]; field_simp
    rw [b] at small
    have d := (mul_le_mul_of_nonneg_right a (mul_nonneg M0.le hφ)).trans small
    push_cast
    linarith
  have : c / 2 * #S ≤ 1 * n := key.trans (mul_le_mul_of_nonneg_right (by linarith) n0.le)
  linarith

/-- The graded criterion gives the tight averaged one. The proof is that of `averaged_of_graded`. -/
theorem tight_of_graded {C : WilsonFamily g} (h : GradedCondition C (whole C)) : AveragedTight C := by
  haveI := C.probability
  haveI := measurableEq_image g
  obtain ⟨R, δ, c₀, B, φ₀, hδ, hc, hc1, hB, hφ, small, h⟩ := h
  refine ⟨R, δ, c₀, B, φ₀, 1, hδ, hc, hc1, hB, hφ, one_pos, small, ?_⟩
  filter_upwards [h, C.periodStrict.tendsto_atTop.eventually_ge_atTop (2 * R + 4)] with p hp hR
  refine hp.mono fun N hN => ?_
  obtain ⟨r, rough, near, h1, h2⟩ := hN ()
  have ne : ∀ y : Site (C.period p), (touching R y).Nonempty := fun y => ⟨y, mem_ball.2 fun a => by simp [cdist]⟩
  refine ⟨r, Set.univ, rough, near, MeasurableSet.univ, fun y => ?_, by simpa using (Real.exp_pos _).le, ?_, ?_⟩
  · rw [← meanR_whole]
    exact h2.mean_le (w := (wholeSector C N p).weight) (fun i => (wholeSector C N p).splits i hR) (fun i => subset_thick _) rough hc1 ne y
  · obtain ⟨k, φ, k0, φ0, k1, k2⟩ := h1
    exact ⟨k, φ, k0, φ0, fun i U V _ _ => k1 i U V, k2⟩
  · obtain ⟨c, c0, c1, c2, c3⟩ := h2
    exact ⟨c, c0, c1, c2, fun y U _ => c3 y U⟩

/-- **The graded criterion is false if a layer orders** for such boundary conditions. `LayerOrder` is a **hypothesis**. -/
theorem not_gradedCondition_of_layerOrder {C : WilsonFamily g} (h : LayerOrder C) : ¬ GradedCondition C (whole C) :=
  fun hg => not_averagedTight_of_layerOrder h (tight_of_graded hg)

end YangMills.Ultra

#print axioms YangMills.LocalBox.steered_le
#print axioms YangMills.LocalBox.amplify_ge
#print axioms YangMills.Ultra.not_averagedTight_of_layerOrder
#print axioms YangMills.Ultra.not_gradedCondition_of_layerOrder
