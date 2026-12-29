import MassGap.FiniteTorus
import MassGap.FiniteSize

/-! # The box test from contraction between typical boundaries, at one fixed physical size

**The mass gap is not proved.** `FiniteCriterion` is **open** at weak coupling.

The torus is that of the box test: time length `h` and cross-section `(2 h)³`. It has `2 s` cells in each direction, of side `D` in time and
`2 D` in space, in lattice steps. `s` is a fixed number, `cells R δ`. The side `D` is free, up to a fixed physical length `ℓ`.

* `boxIndep_of_joint`: two slices on this torus and joint observables of two time slabs of cells;
* `BlocksGood`: each block `i` has a set `G i` of configurations, with exceptional probability at most `q`, and contracts between any two of
  them. `G i` may be any event of the whole torus;
* `boxIndep_of_blocksGood`: then the two slices are independent up to `localError`;
* `seedAlongCouplings_of_finiteCriterion`, `su2_massGapStrong_of_finiteCriterion`: the seed of the box test, and the goal for SU(2);
* `blocksGood_of_cells`: one event for each cell;
* `boxIndep_of_graded`: the form with roughness and healing, from `joint_rare`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.Finite
open MeasureTheory Filter Finset YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 BoxBridge
open YangMills.Transfer YangMills.LocalBox YangMills.UltraSlab YangMills.Ultra

/-! ## The torus of the box test -/

section Box
variable (g : GaugeGroup) (s D : ℕ+)

/-- Configurations on the torus with time length `2 s D` and cross-section `(4 s D)³`. -/
abbrev BoxConf := Conf (toUGroup g) (Sl (2 * (2 * (s * D)))) (((s * D : ℕ+) : ℕ) - 1)

/-- The cells: `2 s` in each direction, of side `D` in time and `2 D` in space. The first slice is at the start of a cell. -/
def slabCell (e : Link (RTorus ((((s * D : ℕ+) : ℕ) - 1) + ((((s * D : ℕ+) : ℕ) - 1) + 2)) (Sl (2 * (2 * (s * D)))))) : Site (2 * s) :=
  boxCell (2 * s) D (2 * D) (((((s * D : ℕ+) : ℕ) - 1 : ℕ)) : ZMod _) e

variable {g s D}

theorem time_eq : (((s * D : ℕ+) : ℕ) - 1) + ((((s * D : ℕ+) : ℕ) - 1) + 2) = ((2 * s : ℕ+) : ℕ) * (D : ℕ) := by
  have h := (s * D).pos
  have e : ((s * D : ℕ+) : ℕ) = s * D := PNat.mul_coe _ _
  have e2 : ((2 * s : ℕ+) : ℕ) = 2 * s := PNat.mul_coe _ _
  rw [e2, mul_assoc, ← e]; omega

theorem space_eq (k : Fin 3) : Sl (2 * (2 * (s * D))) k = ((2 * s : ℕ+) : ℕ) * (2 * (D : ℕ)) := by
  show ((2 * (2 * (s * D)) : ℕ+) : ℕ) = _
  simp only [PNat.mul_coe]
  show 2 * (2 * ((s : ℕ) * D)) = 2 * (s : ℕ) * (2 * D)
  ring

/-- The Markov property. -/
def slabSplit {β : ℝ} (hβ : 0 ≤ β) (Y : Finset (Site (2 * s))) :
    Split (slabCell s D) (fun U : BoxConf g s D => boltz β U) Y (thick Y) := splitBox hβ time_eq space_eq _ Y

/-- The weight. -/
abbrev slabWeight (g : GaugeGroup) (s D : ℕ+) {β : ℝ} (hβ : 0 ≤ β) :=
  boxWeight (toUGroup g) (Sl (2 * (2 * (s * D)))) ((((s * D : ℕ+) : ℕ) - 1) + ((((s * D : ℕ+) : ℕ) - 1) + 2)) hβ

theorem slab_pos {β : ℝ} (hβ : 0 ≤ β) (R : ℕ) (i : Site (2 * s)) (U : BoxConf g s D) :
    0 < ∫ W, (slabWeight g s D hβ).toFun (glue (slabCell s D) (ball i R) U W) ∂(Measure.pi fun _ => haarG (toUGroup g)) :=
  integral_glue_pos (slabSplit hβ (ball i R)) (fun _ => Real.exp_pos _) U

theorem meanR_slab {β : ℝ} (hβ : 0 ≤ β) (f : BoxConf g s D → ℝ) : (slabWeight g s D hβ).meanR f = slabMean β f := by
  unfold Weight.meanR
  rw [slabMean_eq, Complex.ofReal_re]

theorem cdist_of_eq {P : ℕ+} {a b : ZMod P.val} (h : a = b) : cdist a b ≤ 0 := by rw [h]; simp [cdist]

theorem slabCell_time (e : Link (RTorus ((((s * D : ℕ+) : ℕ) - 1) + ((((s * D : ℕ+) : ℕ) - 1) + 2)) (Sl (2 * (2 * (s * D)))))) :
    slabCell s D e timeAxis = cell1 (2 * s) (D : ℕ) (e.site.1 - ((((s * D : ℕ+) : ℕ) - 1 : ℕ) : ZMod _)) := by
  unfold slabCell boxCell
  exact siteCell_time _ _

/-- **From joint observables of two time slabs of cells to two slices.** -/
theorem boxIndep_of_joint {β : ℝ} (hβ : 0 ≤ β) {η : ℝ}
    (h : ∀ H : BoxConf g s D → BoxConf g s D → ℂ, Joint H →
      (∀ U U' V, (∀ e, slabCell s D e ∈ timeSlab (2 * s) 0 0 → U e = U' e) → H U V = H U' V) →
      (∀ U V V', (∀ e, slabCell s D e ∈ timeSlab (2 * s) s 0 → V e = V' e) → H U V = H U V') →
      ‖((slabWeight g s D hβ).mean fun U => H U U) - (slabWeight g s D hβ).mean fun U => (slabWeight g s D hβ).mean (H U)‖ ≤ η) :
    BoxIndep g β (s * D) η := by
  intro F mF hF
  set m := ((s * D : ℕ+) : ℕ) - 1 with hm
  have hq := (s * D).pos
  have e : ((s * D : ℕ+) : ℕ) = s * D := PNat.mul_coe _ _
  have mA : Measurable (sliceA : BoxConf g s D → _) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have mB : Measurable (sliceB : BoxConf g s D → _) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  let H : BoxConf g s D → BoxConf g s D → ℂ := fun U V => ((F (sliceA U, sliceB V) : ℝ) : ℂ)
  have j : Joint H := ⟨Complex.measurable_ofReal.comp (mF.comp ((mA.comp measurable_fst).prodMk (mB.comp measurable_snd))), fun U V => by
    show ‖((F _ : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real]; exact hF _⟩
  have key := h H j (fun U U' V he => by
      show ((F (sliceA U, _) : ℝ) : ℂ) = ((F (sliceA U', _) : ℝ) : ℂ)
      rw [show sliceA U = sliceA U' from funext fun x => he _ (mem_timeSlab.2 (by
        rw [slabCell_time]
        show cdist (cell1 (2 * s) (D : ℕ) (((m : ℕ) : ZMod (m + (m + 2))) - ((m : ℕ) : ZMod (m + (m + 2))))) _ ≤ 0
        exact cdist_of_eq (by rw [sub_self]; unfold cell1; rw [ZMod.val_zero, Nat.zero_div])))])
    (fun U V V' he => by
      show ((F (_, sliceB V) : ℝ) : ℂ) = ((F (_, sliceB V') : ℝ) : ℂ)
      rw [show sliceB V = sliceB V' from funext fun x => he _ (mem_timeSlab.2 (by
        rw [slabCell_time]
        have e1 : (((m + (m + 1) : ℕ) : ZMod (m + (m + 2))) - ((m : ℕ) : ZMod (m + (m + 2)))) = ((m + 1 : ℕ) : ZMod (m + (m + 2))) := by
          push_cast; ring
        have e2 : cell1 (2 * s) (D : ℕ) (((m + (m + 1) : ℕ) : ZMod (m + (m + 2))) - ((m : ℕ) : ZMod (m + (m + 2)))) =
            ((s : ℕ) : ZMod ((2 * s : ℕ+) : ℕ)) := by
          rw [e1]
          unfold cell1
          rw [ZMod.val_natCast_of_lt (by omega), show m + 1 = s * D by omega, Nat.mul_div_cancel _ D.pos]
        show cdist (cell1 (2 * s) (D : ℕ) (((m + (m + 1) : ℕ) : ZMod (m + (m + 2))) - ((m : ℕ) : ZMod (m + (m + 2))))) _ ≤ 0
        exact cdist_of_eq e2))])
  have m1 : ((slabWeight g s D hβ).mean fun U => H U U) = (slabMean β (fun U : BoxConf g s D => F (sliceA U, sliceB U)) : ℂ) :=
    slabMean_eq hβ _
  have m2 : ∀ U, (slabWeight g s D hβ).mean (H U) = (slabMean β (fun V : BoxConf g s D => F (sliceA U, sliceB V)) : ℂ) :=
    fun U => slabMean_eq hβ _
  simp_rw [m2] at key
  rw [m1, slabMean_eq hβ, ← Complex.ofReal_sub, Complex.norm_real] at key
  exact key

/-! ## Contraction between typical boundaries -/

variable (g s D) in
/-- **Blocks contract between typical boundaries.** On the torus of the box test with `2 s` cells in each direction: for each block `i` of
radius `R` there is a set `G i` of configurations. Its complement has Gibbs probability at most `q`. The block contracts with margin `δ`
between any two boundaries in `G i`. -/
def BlocksGood (β : ℝ) (R : ℕ) (δ q : ℝ) : Prop :=
  ∃ G : Site (2 * s) → Set (BoxConf g s D), (∀ i, MeasurableSet (G i)) ∧
    (∀ i, slabMean β ((G i)ᶜ.indicator fun _ => 1) ≤ q) ∧
    ContractsAt (haarG (toUGroup g)) (slabCell s D) (fun U => boltz β U) G (fun i => ball i R) (fun i => thick (ball i R)) δ

/-- **Then the two slices are nearly independent.** The number of steps `k` is free. -/
theorem boxIndep_of_blocksGood {β : ℝ} (hβ : 0 ≤ β) {R : ℕ} {δ q : ℝ} (hδ : 0 ≤ δ) (hR : 2 * R + 1 ≤ 2 * (s : ℕ))
    (h : BlocksGood g s D β R δ q) (k : ℕ) : BoxIndep g β (s * D) (localError s R δ q k) := by
  obtain ⟨G, mG, hq, c⟩ := h
  have e2 : ((2 * s : ℕ+) : ℕ) = 2 * s := PNat.mul_coe _ _
  exact boxIndep_of_joint hβ fun H j hA hY => slabs_local (w := slabWeight g s D hβ) mG e2 (by rw [e2]; exact hR)
    (fun i => slabSplit hβ (ball i R)) (fun i U _ => slab_pos hβ R i U) hδ c (fun i => (meanR_slab hβ _).trans_le (hq i)) j hA hY k

/-- **One event for the whole torus** is the case where all `G i` are equal. -/
theorem blocksGood_of_global {β : ℝ} {R : ℕ} {δ q : ℝ} {G : Set (BoxConf g s D)} (mG : MeasurableSet G)
    (hq : slabMean β (Gᶜ.indicator fun _ => 1) ≤ q)
    (c : ContractsAt (haarG (toUGroup g)) (slabCell s D) (fun U : BoxConf g s D => boltz β U) (fun _ => G) (fun i => ball i R)
      (fun i => thick (ball i R)) δ) : BlocksGood g s D β R δ q := ⟨fun _ => G, fun _ => mG, fun _ => hq, c⟩

/-- **One event for each cell.** The union bound is over the cells that the block reads, not over the torus. -/
theorem blocksGood_of_cells {β : ℝ} (hβ : 0 ≤ β) {R : ℕ} {δ q : ℝ} (q0 : 0 ≤ q) {A : Site (2 * s) → Set (BoxConf g s D)}
    (mA : ∀ y, MeasurableSet (A y)) (hq : ∀ y, slabMean β ((A y)ᶜ.indicator fun _ => 1) ≤ q / (2 * R + 3) ^ 4)
    (c : ContractsAt (haarG (toUGroup g)) (slabCell s D) (fun U : BoxConf g s D => boltz β U)
      (fun i => ⋂ y ∈ thick (ball i R), A y) (fun i => ball i R) (fun i => thick (ball i R)) δ) : BlocksGood g s D β R δ q := by
  refine ⟨_, fun i => Finset.measurableSet_biInter _ fun y _ => mA y, fun i => ?_, c⟩
  set B := thick (ball i R) with hB
  set w := slabWeight g s D hβ with hw
  have r1 : ∀ y, Rough ((A y)ᶜ.indicator fun _ : BoxConf g s D => (1 : ℝ)) := fun y => rough_bad mA y 1 zero_le_one
  have mI : MeasurableSet (⋂ y ∈ B, A y) := Finset.measurableSet_biInter _ fun y _ => mA y
  have r2 : Rough ((⋂ y ∈ B, A y)ᶜ.indicator fun _ : BoxConf g s D => (1 : ℝ)) :=
    rough_bad (G := fun _ : Unit => ⋂ y ∈ B, A y) (fun _ => mI) () 1 zero_le_one
  obtain ⟨K, hK⟩ := r2.abs_le
  have b3 : ∀ U, |∑ y ∈ B, (A y)ᶜ.indicator (fun _ : BoxConf g s D => (1 : ℝ)) U| ≤ #B := fun U => by
    rw [abs_of_nonneg (sum_nonneg fun y _ => (r1 y).nonneg U)]
    refine (sum_le_sum fun y _ => Set.indicator_le_self' (fun _ _ => zero_le_one) U).trans (by simp)
  have union : ∀ U : BoxConf g s D, (⋂ y ∈ B, A y)ᶜ.indicator (fun _ => (1 : ℝ)) U ≤ ∑ y ∈ B, (A y)ᶜ.indicator (fun _ => (1 : ℝ)) U := fun U => by
    by_cases hU : U ∈ (⋂ y ∈ B, A y)ᶜ
    · rw [Set.indicator_of_mem hU]
      simp only [Set.mem_compl_iff, Set.mem_iInter, not_forall] at hU
      obtain ⟨y, hy, hUy⟩ := hU
      have := single_le_sum (f := fun y => (A y)ᶜ.indicator (fun _ : BoxConf g s D => (1 : ℝ)) U) (fun y _ => (r1 y).nonneg U) hy
      rwa [Set.indicator_of_mem (show U ∈ (A y)ᶜ from hUy)] at this
    · rw [Set.indicator_of_notMem hU]; exact sum_nonneg fun y _ => (r1 y).nonneg U
  rw [← meanR_slab hβ]
  refine (w.meanR_mono (w.intR r2.meas hK) (w.intR (Finset.measurable_sum _ fun y _ => (r1 y).meas) b3) fun U _ => union U).trans ?_
  rw [w.meanR_sum B r1]
  refine (sum_le_sum fun y _ => (meanR_slab hβ _).trans_le (hq y)).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ q0
  have := (card_le_card (thick_ball i R)).trans (card_ball i (R + 1))
  calc (#B : ℝ) ≤ ((2 * (R + 1) + 1) ^ 4 : ℕ) := by exact_mod_cast this
    _ = _ := by push_cast; ring

/-- **The graded form**, with roughness and healing, from `joint_rare`. Here one set `G` serves the whole torus. -/
theorem boxIndep_of_graded {β : ℝ} (hβ : 0 ≤ β) {R : ℕ} (hR : 2 * R + 3 ≤ 2 * (s : ℕ)) {G : Set (BoxConf g s D)} (mG : MeasurableSet G)
    {h : Site (2 * s) → BoxConf g s D → ℝ} (rough : ∀ y, Rough (h y)) (near : ReadsNear (slabCell s D) h) {B δ φ₀ c₀ M q : ℝ} (hδ : 0 < δ)
    (hc : 0 ≤ c₀) (hc1 : c₀ < 1) (hB : 0 < B) (hφ : 0 ≤ φ₀) (small : amplify R c₀ * B * φ₀ ≤ δ) (hM0 : 0 ≤ M)
    (hM : ∀ y, slabMean β (h y) ≤ M) (hq : slabMean β (Gᶜ.indicator fun _ => 1) ≤ q)
    (g1 : ContractsOn (haarG (toUGroup g)) (slabCell s D) (fun U => boltz β U) G (fun i => ball i R) (fun i => thick (ball i R))
      (fun i => ball i (R + 2)) h δ φ₀)
    (g2 : HealsOn (haarG (toUGroup g)) (slabCell s D) (fun U => boltz β U) G (fun i => ball i R) (touching R) (Reaches R) h B c₀) :
    BoxIndep g β (s * D) (averagedError (2 * (s : ℕ)) R δ c₀ (M / B) q s) := by
  have e2 : ((2 * s : ℕ+) : ℕ) = 2 * s := PNat.mul_coe _ _
  refine boxIndep_of_joint hβ fun H j hA hY => ?_
  have key := joint_rare (w := slabWeight g s D hβ) mG (by rw [e2]; exact hR) (fun i => slabSplit hβ (ball i R))
    (fun i U _ => slab_pos hβ R i U) rough near hδ hc hc1 hB hφ small hM0 (fun y => (meanR_slab hβ _).trans_le (hM y))
    ((meanR_slab hβ _).trans_le hq) g1 g2 j (a := 0) (t := s) (d := s) (by rw [e2]) (by omega) hA hY
  rwa [e2] at key

end Box

/-! ## The criterion -/

variable {g : GaugeGroup}

/-- `cells` as a positive number. -/
def cellsP (R : ℕ) (δ : ℝ) : ℕ+ := ⟨max 1 (cells R δ), lt_max_of_lt_left one_pos⟩

theorem cellsP_eq (R : ℕ) {δ : ℝ} (h0 : 0 < δ) : ((cellsP R δ : ℕ+) : ℕ) = cells R δ :=
  max_eq_right (by have := cells_large R h0; omega)

/-- **OPEN at weak coupling. Contraction between typical boundaries, at one fixed physical size.** `R` is the radius of the blocks in cells,
`δ` the margin and `ℓ` a physical length. All three are chosen before the period and the spacing.

For all large `p` and infinitely many `N`, at the coupling of the family, there is a cell side `D` of at most `ℓ` physical units, such that
on the torus of the box test with `2 cells R δ` cells in each direction, blocks of radius `R` contract with margin `δ` between any two
boundaries outside an event of probability `badBlock R δ`, a fixed number. The event may depend on the block and on the whole torus.

This torus is not one of the tori of the family. So nothing is asked about divisibility of the period. -/
def FiniteCriterion (C : WilsonFamily g) (R : ℕ) (δ : ℝ) (ℓ : ℕ+) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∃ D : ℕ+, (D : ℕ) ≤ ℓ * C.denominator N ∧
    BlocksGood g (cellsP R δ) D (C.beta N p) R δ (badBlock R δ)

/-- **The criterion gives the seed of the box test.** -/
theorem seedAlongCouplings_of_finiteCriterion {C : WilsonFamily g} (reg : WilsonRegularity C) {R : ℕ} {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1)
    {ℓ : ℕ+} (h : FiniteCriterion C R δ ℓ) : C.SeedAlongCouplings := by
  haveI := C.probability; haveI := C.invariantHaar
  have es := cellsP_eq R h0
  have big : 128 ≤ cells R δ := by
    have a := (cells_bounds R h0).1
    have c := boxTime_ge R h0
    have b : 5 ≤ boxSize R δ := by
      have R0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have l : 4 ≤ spreadRate R / (2 * (R : ℝ) + 1) ^ 4 / δ := by
        rw [le_div_iff₀ h0, le_div_iff₀ (by positivity)]
        have p1 : (2 * (R : ℝ) + 1) ^ 4 * 2 ≤ (4 * R + 3) ^ 4 := by
          calc (2 * (R : ℝ) + 1) ^ 4 * 2 ≤ (2 * (2 * R + 1)) ^ 4 := by nlinarith [show 0 ≤ (2 * (R : ℝ) + 1) ^ 4 by positivity]
            _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 4
        have e2 : 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have p0 : 0 ≤ (2 * (R : ℝ) + 1) ^ 4 := by positivity
        unfold spreadRate
        calc 4 * δ * (2 * (R : ℝ) + 1) ^ 4 ≤ (2 * (R : ℝ) + 1) ^ 4 * 2 * 2 := by nlinarith
          _ ≤ _ := mul_le_mul p1 e2 zero_le_two (by positivity)
      unfold boxSize; nlinarith
    have : ((128 : ℕ) : ℝ) ≤ cells R δ := by push_cast; nlinarith
    exact_mod_cast this
  refine ⟨2 * (cells R δ * (ℓ : ℕ)), h.mono fun p hp => (hp.and_eventually reg.eventually_beta_pos).mono ?_⟩
  rintro N ⟨⟨D, hD, good⟩, hβ⟩
  have ind := boxIndep_of_blocksGood (hβ p).le h0.le (by rw [es]; have := cells_large R h0; omega) good (steps R δ)
  have e2 : ((2 * (cellsP R δ * D) : ℕ+) : ℕ) = 2 * (cells R δ * D) := by rw [PNat.mul_coe, PNat.mul_coe, es]; rfl
  have err : localError (cellsP R δ) R δ (badBlock R δ) (steps R δ) ≤ 0.0142 := by rw [es]; exact localError_cells R h0 h1 le_rfl
  refine ⟨2 * (cellsP R δ * D), ?_, ?_, ?_⟩
  · rw [e2]; have := Nat.le_mul_of_pos_right (cells R δ) D.pos; omega
  · rw [boxTest_iff_defectAt]
    set η := localError (cellsP R δ) R δ (badBlock R δ) (steps R δ) with hη
    refine (defectAt_le_of_boxIndep C.haar (hβ p).le (by linarith) ind).trans ?_
    have u : 0.9858 ≤ 1 - η := by linarith
    have l := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - η) by apply one_div_pos.2; linarith)
    have k : 1 / (1 - η) ≤ 1 / 0.9858 := one_div_le_one_div_of_le (by norm_num) u
    have k' : (1 : ℝ) / 0.9858 ≤ 1.0145 := by norm_num
    linarith
  · rw [e2]
    have : ((2 * (cells R δ * D) : ℕ) : ℝ) ≤ ((2 * (cells R δ * (ℓ * C.denominator N)) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hD)
    refine this.trans (le_of_eq ?_)
    push_cast; ring

/-- The criterion gives one slab, at some fixed physical size. -/
theorem oneSlab_of_finiteCriterion {C : WilsonFamily g} (reg : WilsonRegularity C) {R : ℕ} {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1)
    {ℓ : ℕ+} (h : FiniteCriterion C R δ ℓ) : ∃ Q : ℕ+, OneSlab C Q 0.0142 :=
  oneSlab_of_seedAlongCouplings reg (seedAlongCouplings_of_finiteCriterion reg h0 h1 h) (by norm_num)

/-- **SU(2)** from the published theorem (not verified here) and the finite criterion in each published family. The criterion is **open**. -/
theorem su2_massGapStrong_of_finiteCriterion (published : UpstreamFullExistence)
    (openBlocks : ∀ (B : Strong.Maxwell.Reference Sanity.SU2) (C : WilsonFamily Sanity.SU2), Strong.Realizes B C →
      ∃ (R : ℕ) (δ : ℝ) (ℓ : ℕ+), 0 < δ ∧ δ ≤ 1 ∧ FiniteCriterion C R δ ℓ) : YangMillsMassGapStrongFor Sanity.SU2 :=
  su2_massGapStrong published fun B C hC => by
    obtain ⟨R, δ, ℓ, h0, h1, h⟩ := openBlocks B C hC
    exact seedAlongCouplings_of_finiteCriterion hC.upstream.construction.1 h0 h1 h

/-- **All connected simple groups**: the finite criterion for the simply connected ones, local decay for the others. Both are **open**. -/
theorem yangMillsMassGapStrong_of_finiteCriterion_or_localDecay (published : UpstreamFullExistence)
    (openBlocks : ∀ g : GaugeGroup, g.IsSimple → SimplyConnectedSpace g.image →
      ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
        ∃ (R : ℕ) (δ : ℝ) (ℓ : ℕ+), 0 < δ ∧ δ ≤ 1 ∧ FiniteCriterion C R δ ℓ)
    (openDecay : ∀ g : GaugeGroup, g.IsSimple → g.IsConnected → ¬ SimplyConnectedSpace g.image →
      ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
        ∃ m : ℝ, 0 < m ∧ C.LocalDecay m) : YangMillsMassGapStrong :=
  yangMillsMassGapStrong_of_seed_or_localDecay published (fun g hg hs B C hC => by
    obtain ⟨R, δ, ℓ, h0, h1, h⟩ := openBlocks g hg hs B C hC
    exact seedAlongCouplings_of_finiteCriterion hC.upstream.construction.1 h0 h1 h) openDecay

end YangMills.Finite

#print axioms YangMills.Finite.boxIndep_of_blocksGood
#print axioms YangMills.Finite.blocksGood_of_cells
#print axioms YangMills.Finite.boxIndep_of_graded
#print axioms YangMills.Finite.seedAlongCouplings_of_finiteCriterion
#print axioms YangMills.Finite.oneSlab_of_finiteCriterion
#print axioms YangMills.Finite.su2_massGapStrong_of_finiteCriterion
#print axioms YangMills.Finite.yangMillsMassGapStrong_of_finiteCriterion_or_localDecay
