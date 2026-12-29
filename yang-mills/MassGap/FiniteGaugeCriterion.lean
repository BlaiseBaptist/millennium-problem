import MassGap.FiniteGauge
import MassGap.FiniteGaugeSlab

/-! # The finite criterion up to gauge

**The mass gap is not proved.** `FiniteCriterionGauge` is **open** at weak coupling.

It is `FiniteCriterion` with one change. After the update of a block, one of the two configurations may be moved by a gauge transformation of the
whole torus, which may depend on both. Only the cells that still differ are counted, in the whole torus and not only in the block.
All numbers are those of `FiniteCriterion`: `cells`, `steps`, `badBlock`. The good sets are free and need not be gauge invariant.

* `BlocksGoodGauge`, `blocksGoodGauge_of_blocksGood`: it is weaker than `BlocksGood`;
* `boxIndep_of_blocksGoodGauge`: it still gives near independence of the two slices for **all** observables;
* `FiniteCriterionGauge`, `finiteCriterionGauge_of_finiteCriterion`;
* `seedAlongCouplings_of_finiteCriterionGauge`, `su2_massGapStrong_of_finiteCriterionGauge`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FiniteGauge
open MeasureTheory Filter Finset YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 BoxBridge
open YangMills.Transfer YangMills.LocalBox YangMills.UltraSlab YangMills.Ultra YangMills.Finite

/-! ## Gauge transformations as a symmetry of the Wilson weight -/

/-- The gauge group of a torus as a symmetry of the Wilson weight. `move` is `gaugeAction`. -/
def wilsonSym {d : ℕ} (G : UGroup d) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (n : ℕ) [NeZero n] (β : ℝ) :
    Sym (RTorus n S → G.carrier) (gaugeHaar G (RTorus n S)) (haarG G) (fun U : GaugeConfig G (RTorus n S) => boltz β U) where
  act g e x := g e.site * x * (g (Lattice4D.shift e.site e.dir))⁻¹
  act_mul g h e x := by simp only [Pi.mul_apply]; group
  inj g e x y h := mul_left_cancel (mul_right_cancel h)
  meas e := by
    have h1 : Measurable fun p : (RTorus n S → G.carrier) × G.carrier => p.1 e.site := (measurable_pi_apply _).comp measurable_fst
    have h3 : Measurable fun p : (RTorus n S → G.carrier) × G.carrier => p.1 (Lattice4D.shift e.site e.dir) :=
      (measurable_pi_apply _).comp measurable_fst
    exact (h1.mul measurable_snd).mul h3.inv
  pres g e := ⟨((continuous_const.mul continuous_id).mul continuous_const).measurable, haarSU2_map_mul_mul _ _⟩
  weight g U := boltz_gauge β g U
  right h := gaugeHaar_right h

section Box
variable (g : GaugeGroup) (s D : ℕ+)

/-- The gauge group of the torus of the box test. -/
def boxGauge {β : ℝ} (hβ : 0 ≤ β) : Sym (RTorus ((((s * D : ℕ+) : ℕ) - 1) + ((((s * D : ℕ+) : ℕ) - 1) + 2)) (Sl (2 * (2 * (s * D)))) → (toUGroup g).carrier)
    (gaugeHaar (toUGroup g) _) (haarG (toUGroup g)) (slabWeight g s D hβ).toFun := wilsonSym _ _ _ β

variable {g s D}

/-- An observable of two slices that is gauge invariant in the second one is gauge invariant as an observable of the torus. -/
theorem box_inv {F : SConfigG (toUGroup g) (Sl (2 * (2 * (s * D)))) × SConfigG (toUGroup g) (Sl (2 * (2 * (s * D)))) → ℝ}
    (inv : ∀ h k x y, F (sliceGauge h x, sliceGauge k y) = F (x, y)) (U : BoxConf g s D)
    (x : RTorus ((((s * D : ℕ+) : ℕ) - 1) + ((((s * D : ℕ+) : ℕ) - 1) + 2)) (Sl (2 * (2 * (s * D)))) → (toUGroup g).carrier) (V : BoxConf g s D) :
    F (sliceA U, sliceB (gaugeAction x V)) = F (sliceA U, sliceB V) := by
  have one : sliceGauge (1 : SSite (Sl (2 * (2 * (s * D)))) → (toUGroup g).carrier) (sliceA U) = sliceA U := by
    funext e; simp [sliceGauge]
  have h := inv 1 (fun y => x (site (((((s * D : ℕ+) : ℕ) - 1) + ((((s * D : ℕ+) : ℕ) - 1) + 1) : ℕ) : ZMod _) y)) (sliceA U) (sliceB V)
  rw [one] at h
  exact h

/-- **From joint observables of two time slabs of cells to two slices**, for gauge invariant observables. -/
theorem boxIndepInv_of_joint {β : ℝ} (hβ : 0 ≤ β) {η : ℝ}
    (h : ∀ H : BoxConf g s D → BoxConf g s D → ℂ, Joint H → (∀ U, (boxGauge g s D hβ).Inv (H U)) →
      (∀ U U' V, (∀ e, slabCell s D e ∈ timeSlab (2 * s) 0 0 → U e = U' e) → H U V = H U' V) →
      (∀ U V V', (∀ e, slabCell s D e ∈ timeSlab (2 * s) s 0 → V e = V' e) → H U V = H U V') →
      ‖((slabWeight g s D hβ).mean fun U => H U U) - (slabWeight g s D hβ).mean fun U => (slabWeight g s D hβ).mean (H U)‖ ≤ η) :
    BoxIndepInv g β (s * D) η := by
  intro F mF hF inv
  set m := ((s * D : ℕ+) : ℕ) - 1 with hm
  have hq := (s * D).pos
  have e : ((s * D : ℕ+) : ℕ) = s * D := PNat.mul_coe _ _
  have mA : Measurable (sliceA : BoxConf g s D → _) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have mB : Measurable (sliceB : BoxConf g s D → _) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  let H : BoxConf g s D → BoxConf g s D → ℂ := fun U V => ((F (sliceA U, sliceB V) : ℝ) : ℂ)
  have j : Joint H := ⟨Complex.measurable_ofReal.comp (mF.comp ((mA.comp measurable_fst).prodMk (mB.comp measurable_snd))), fun U V => by
    show ‖((F _ : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real]; exact hF _⟩
  have key := h H j (fun U x V => congrArg (fun r : ℝ => (r : ℂ)) (box_inv inv U x V)) (fun U U' V he => by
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

/-! ## Contraction up to gauge -/

variable (g s D) in
/-- **Blocks contract between typical boundaries, up to gauge.** As `BlocksGood`, with `ContractsUpTo`. -/
def BlocksGoodGauge {β : ℝ} (hβ : 0 ≤ β) (R : ℕ) (δ q : ℝ) : Prop :=
  ∃ G : Site (2 * s) → Set (BoxConf g s D), (∀ i, MeasurableSet (G i)) ∧
    (∀ i, slabMean β ((G i)ᶜ.indicator fun _ => 1) ≤ q) ∧ ContractsUpTo (boxGauge g s D hβ) (slabCell s D) G (fun i => ball i R) δ

/-- **It is weaker than `BlocksGood`**, with the same good sets and the same numbers. -/
theorem blocksGoodGauge_of_blocksGood {β : ℝ} (hβ : 0 ≤ β) {R : ℕ} {δ q : ℝ} (h : BlocksGood g s D β R δ q) : BlocksGoodGauge g s D hβ R δ q := by
  obtain ⟨G, mG, hq, c⟩ := h
  exact ⟨G, mG, hq, contractsUpTo_of_contractsAt (w := slabWeight g s D hβ) (boxGauge g s D hβ) (fun _ => Real.exp_pos _)
    (fun i => slabSplit hβ (ball i R)) (fun i U => (slabSplit hβ (ball i R)).Z_pos (slab_pos hβ R i U)) c⟩

/-- Gauge invariant observables of the two slices are nearly independent. -/
theorem boxIndepInv_of_blocksGoodGauge {β : ℝ} (hβ : 0 ≤ β) {R : ℕ} {δ q : ℝ} (hδ : 0 ≤ δ) (hR : 2 * R + 1 ≤ 2 * (s : ℕ))
    (h : BlocksGoodGauge g s D hβ R δ q) (k : ℕ) : BoxIndepInv g β (s * D) (localError s R δ q k) := by
  obtain ⟨G, mG, hq, c⟩ := h
  have e2 : ((2 * s : ℕ+) : ℕ) = 2 * s := PNat.mul_coe _ _
  exact boxIndepInv_of_joint hβ fun H j inv hA hY => slabs_invariant (w := slabWeight g s D hβ) (boxGauge g s D hβ) (fun _ => Real.exp_pos _) mG e2
    (by rw [e2]; exact hR) (fun i => slabSplit hβ (ball i R)) hδ c (fun i => (meanR_slab hβ _).trans_le (hq i)) j inv hA hY k

/-- **So all observables of the two slices are.** -/
theorem boxIndep_of_blocksGoodGauge {β : ℝ} (hβ : 0 ≤ β) {R : ℕ} {δ q : ℝ} (hδ : 0 ≤ δ) (hR : 2 * R + 1 ≤ 2 * (s : ℕ))
    (h : BlocksGoodGauge g s D hβ R δ q) (k : ℕ) : BoxIndep g β (s * D) (localError s R δ q k) :=
  (boxIndep_iff_inv hβ).2 (boxIndepInv_of_blocksGoodGauge hβ hδ hR h k)

end Box

/-- With the numbers of the criterion. -/
theorem boxIndep_of_criterion {g : GaugeGroup} {D : ℕ+} {β : ℝ} (hβ : 0 ≤ β) {R : ℕ} {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1)
    (good : BlocksGoodGauge g (cellsP R δ) D hβ R δ (badBlock R δ)) : BoxIndep g β (cellsP R δ * D) 0.0142 := fun F mF hF => by
  have es := cellsP_eq R h0
  refine (boxIndep_of_blocksGoodGauge hβ h0.le ?_ good (steps R δ) F mF hF).trans ?_
  · rw [es]; have := cells_large R h0; omega
  · rw [es]; exact localError_cells R h0 h1 le_rfl

/-! ## The criterion -/

variable {g : GaugeGroup}

/-- **OPEN at weak coupling. The finite criterion up to gauge.** The quantifiers and numbers are those of `FiniteCriterion`. -/
def FiniteCriterionGauge (C : WilsonFamily g) (R : ℕ) (δ : ℝ) (ℓ : ℕ+) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∃ D : ℕ+, (D : ℕ) ≤ ℓ * C.denominator N ∧
    ∃ hβ : 0 ≤ C.beta N p, BlocksGoodGauge g (cellsP R δ) D hβ R δ (badBlock R δ)

/-- **It is weaker than `FiniteCriterion`.** -/
theorem finiteCriterionGauge_of_finiteCriterion {C : WilsonFamily g} (reg : WilsonRegularity C) {R : ℕ} {δ : ℝ} {ℓ : ℕ+}
    (h : FiniteCriterion C R δ ℓ) : FiniteCriterionGauge C R δ ℓ :=
  h.mono fun p hp => (hp.and_eventually reg.eventually_beta_pos).mono fun _ ⟨⟨D, hD, good⟩, hβ⟩ =>
    ⟨D, hD, (hβ p).le, blocksGoodGauge_of_blocksGood _ good⟩

/-- **Nearly independent slices at one fixed physical size give the seed of the box test.** The numbers are those of `Finite.md`. -/
theorem seedAlongCouplings_of_boxIndep {C : WilsonFamily g} (reg : WilsonRegularity C) {R : ℕ} {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1)
    {ℓ : ℕ+} (h : ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∃ D : ℕ+, (D : ℕ) ≤ ℓ * C.denominator N ∧ BoxIndep g (C.beta N p) (cellsP R δ * D) 0.0142) : C.SeedAlongCouplings := by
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
  rintro N ⟨⟨D, hD, ind⟩, hβ⟩
  have e2 : ((2 * (cellsP R δ * D) : ℕ+) : ℕ) = 2 * (cells R δ * D) := by rw [PNat.mul_coe, PNat.mul_coe, es]; rfl
  refine ⟨2 * (cellsP R δ * D), ?_, ?_, ?_⟩
  · rw [e2]; have := Nat.le_mul_of_pos_right (cells R δ) D.pos; omega
  · rw [boxTest_iff_defectAt]
    refine (defectAt_le_of_boxIndep C.haar (hβ p).le (by norm_num) ind).trans ?_
    have l := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 - 0.0142) by norm_num)
    norm_num at l ⊢
    linarith
  · rw [e2]
    have : ((2 * (cells R δ * D) : ℕ) : ℝ) ≤ ((2 * (cells R δ * (ℓ * C.denominator N)) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hD)
    refine this.trans (le_of_eq ?_)
    push_cast; ring

/-- **The criterion up to gauge gives the seed of the box test.** -/
theorem seedAlongCouplings_of_finiteCriterionGauge {C : WilsonFamily g} (reg : WilsonRegularity C) {R : ℕ} {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1)
    {ℓ : ℕ+} (h : FiniteCriterionGauge C R δ ℓ) : C.SeedAlongCouplings :=
  seedAlongCouplings_of_boxIndep reg h0 h1 (h.mono fun _ hp => hp.mono fun _ ⟨D, hD, hβ, good⟩ => ⟨D, hD, boxIndep_of_criterion hβ h0 h1 good⟩)

/-- **SU(2)** from the published theorem (not verified here) and the finite criterion up to gauge in each published family. The criterion is
**open**. -/
theorem su2_massGapStrong_of_finiteCriterionGauge (published : UpstreamFullExistence)
    (openBlocks : ∀ (B : Strong.Maxwell.Reference Sanity.SU2) (C : WilsonFamily Sanity.SU2), Strong.Realizes B C →
      ∃ (R : ℕ) (δ : ℝ) (ℓ : ℕ+), 0 < δ ∧ δ ≤ 1 ∧ FiniteCriterionGauge C R δ ℓ) : YangMillsMassGapStrongFor Sanity.SU2 :=
  su2_massGapStrong published fun B C hC => by
    obtain ⟨R, δ, ℓ, h0, h1, h⟩ := openBlocks B C hC
    exact seedAlongCouplings_of_finiteCriterionGauge hC.upstream.construction.1 h0 h1 h

end YangMills.FiniteGauge

#print axioms YangMills.FiniteGauge.boxIndep_of_blocksGoodGauge
#print axioms YangMills.FiniteGauge.finiteCriterionGauge_of_finiteCriterion
#print axioms YangMills.FiniteGauge.seedAlongCouplings_of_finiteCriterionGauge
#print axioms YangMills.FiniteGauge.su2_massGapStrong_of_finiteCriterionGauge
