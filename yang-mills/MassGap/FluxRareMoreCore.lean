import MassGap.FluxRare
import MassGap.FluxBridgeStep

/-! # The core of `ClassBridge`: any measurable set that contains the good configurations

**The mass gap is not proved.** `ClassBridge` asks for a set `G` with `PowerRare`. Good configurations (`FluxBridge.Good`) have the same magnetic flux in all slices.

* `powerRare_of_good`: `PowerRare` for every measurable `G` that contains the good configurations, for the same radii as in `good_rare`;
* `powerRare_sameMag`: the case of `FluxBridge.SameMag`, the set of the configurations with one magnetic flux in all slices;
* `measurable_good`: the good configurations are a measurable set. So `G` may be this set itself;
* `good_rare_core`: both statements with one choice of radii. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxRare
open MeasureTheory Filter Finset Function
open YangMills.FluxBridge (Tame Nb Big Good badW)
open YangMills.FluxSeed (lineLength)
open YangMills.LocalBox (PowerRare offCore offCore_eq)
open YangMills.Transfer (side)
open scoped Topology

variable {g : GaugeGroup} {L : Axis → ℕ+}

theorem measurable_good (t : ℝ) (ρ₁ ρ₂ ρ₃ r ρ₅ : ℕ) : MeasurableSet {U : BoxConfiguration g L | Good t ρ₁ ρ₂ ρ₃ r ρ₅ U} := by
  have := measurable_big (g := g) (L := L) t fun S => Tame 1 ρ₁ (Nb 1 S) ∧ Tame 2 ρ₂ (Nb (ρ₁ + 2) S) ∧ Tame 2 ρ₃ (Nb (ρ₂ + 2) S) ∧
    Tame 1 r (Nb (ρ₂ + ρ₃ + 3) S) ∧ Tame 1 ρ₅ (Nb (r + ρ₂ + ρ₃ + 4) S)
  convert this using 3
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-- What `good_rare` says about given radii. -/
def Rare (C : WilsonFamily g) (t : ℝ) (ρ₁ ρ₂ ρ₃ ρ₅ : ℕ → ℕ) (p : ℕ) : Prop :=
  ∀ (K : ℕ) (η : ℝ), 0 < η → ∀ᶠ N in atTop, ∀ s : Axis → ℕ,
    (∀ i, (C.denominator N : ℕ) ≤ s i ∧ s i ≤ (C.period p : ℕ) / 2 * C.denominator N) →
    (∀ i, 2 * ρ₁ N + 2 < 2 * s i ∧ 2 * ρ₃ N + 2 < 2 * s i ∧ 2 * lineLength C N + 2 < 2 * s i ∧ 2 * ρ₅ N + 2 < 2 * s i) ∧
    badW C.haar (C.beta N p) t (ρ₁ N) (ρ₂ N) (ρ₃ N) (lineLength C N) (ρ₅ N) (fun i => Nat.toPNat' (2 * s i)) * ((C.denominator N : ℕ) : ℝ) ^ K ≤
      η * partitionFunction g C.haar (C.beta N p) (fun i => Nat.toPNat' (2 * s i))

/-- The radii are smaller than half the sides, as `FluxBridge.mem_class_iff` needs it. -/
def Fits (ρ₁ ρ₃ r ρ₅ : ℕ) (L : Axis → ℕ+) : Prop :=
  (∀ i, 2 * ρ₁ + 2 < (L i).val) ∧ (∀ i, 2 * ρ₃ + 2 < (L i).val) ∧ (∀ i, 2 * r + 2 < (L i).val) ∧ ∀ i, 2 * ρ₅ + 2 < (L i).val

/-- **`PowerRare` for every measurable set that contains the good configurations** of the cubic torus. -/
theorem powerRare_of_good {C : WilsonFamily g} (reg : WilsonRegularity C) (even : ∀ p, 2 ∣ (C.period p : ℕ)) {t : ℝ} {ρ₁ ρ₂ ρ₃ ρ₅ : ℕ → ℕ}
    (h : ∀ p, Rare C t ρ₁ ρ₂ ρ₃ ρ₅ p) {G : ∀ N p, Set (Configuration g (side C N p))} (hG : ∀ N p, MeasurableSet (G N p))
    (good : ∀ᶠ p in atTop, ∀ᶠ N in atTop, Fits (ρ₁ N) (ρ₃ N) (lineLength C N) (ρ₅ N) (fun _ => side C N p) → ∀ U : Configuration g (side C N p), Good (L := fun _ => side C N p) t (ρ₁ N) (ρ₂ N) (ρ₃ N) (lineLength C N) (ρ₅ N) U → U ∈ G N p) :
    PowerRare C G := by
  haveI := C.probability
  haveI := C.invariantHaar
  filter_upwards [good] with p good k
  have o0 : ∀ N, 0 ≤ offCore C N p (G N p) := fun N => by rw [offCore_eq C N p (hG N p)]; exact measureReal_nonneg
  -- the coupling is positive
  obtain ⟨M, pos⟩ := rare_lines reg one_pos 1 0
  rw [Metric.tendsto_atTop']
  intro η hη
  have ev := (((h p k (η / 2) (by positivity)).and good).and (pos p)).exists_forall_of_atTop
  obtain ⟨N₀, ev⟩ := ev
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := ev N hN.le
  have hβ : 0 ≤ C.beta N p := by linarith
  obtain ⟨m, hm⟩ := even p
  have m1 : 1 ≤ m := by have := (C.period p).pos; omega
  have cube : (fun _ : Axis => Nat.toPNat' (2 * ((C.period p : ℕ) / 2 * C.denominator N))) = fun _ => side C N p := by
    funext i
    apply PNat.coe_injective
    have e : 2 * ((C.period p : ℕ) / 2 * C.denominator N) = (C.period p : ℕ) * C.denominator N := by
      rw [hm, Nat.mul_div_cancel_left _ two_pos]; ring
    have e2 : ((side C N p : ℕ+) : ℕ) = (C.period p : ℕ) * C.denominator N := PNat.mul_coe _ _
    rw [e, e2, Nat.toPNat'_coe, if_pos (Nat.mul_pos (C.period p).pos (C.denominator N).pos)]
  have b' := (h1 (fun _ => (C.period p : ℕ) / 2 * C.denominator N) fun i => ⟨by
    rw [hm, Nat.mul_div_cancel_left _ two_pos]; exact Nat.le_mul_of_pos_left _ m1, le_rfl⟩)
  have sd : 2 * ((C.period p : ℕ) / 2 * C.denominator N) = (side C N p).val := by
    have e2 : ((side C N p : ℕ+) : ℕ) = (C.period p : ℕ) * C.denominator N := PNat.mul_coe _ _
    show _ = ((side C N p : ℕ+) : ℕ)
    rw [e2, hm, Nat.mul_div_cancel_left _ two_pos]; ring
  have fit : Fits (ρ₁ N) (ρ₃ N) (lineLength C N) (ρ₅ N) (fun _ => side C N p) := by
    have := b'.1
    simp only [sd] at this
    exact ⟨fun i => (this i).1, fun i => (this i).2.1, fun i => (this i).2.2.1, fun i => (this i).2.2.2⟩
  have b := b'.2
  rw [cube] at b
  have Z := partition_pos' C.haar hβ fun _ => side C N p
  haveI := isProbability_boxLaw C.haar hβ fun _ => side C N p
  unfold badW at b
  have mg := (measurable_good (g := g) (L := fun _ => side C N p) t (ρ₁ N) (ρ₂ N) (ρ₃ N) (lineLength C N) (ρ₅ N)).compl
  rw [show {U : BoxConfiguration g (fun _ => side C N p) | ¬ Good t (ρ₁ N) (ρ₂ N) (ρ₃ N) (lineLength C N) (ρ₅ N) U} =
    {U | Good t (ρ₁ N) (ρ₂ N) (ρ₃ N) (lineLength C N) (ρ₅ N) U}ᶜ from rfl, weight_eq C.haar hβ mg] at b
  have le : offCore C N p (G N p) ≤ (boxLaw C.haar (C.beta N p) fun _ => side C N p).real {U | Good t (ρ₁ N) (ρ₂ N) (ρ₃ N) (lineLength C N) (ρ₅ N) U}ᶜ := by
    rw [offCore_eq C N p (hG N p), ← boxLaw_const]
    exact measureReal_mono (Set.compl_subset_compl.2 fun U hU => h2 fit U hU) (measure_ne_top _ _)
  have main : ((C.denominator N : ℕ) : ℝ) ^ k * offCore C N p (G N p) ≤ η / 2 := by
    refine le_of_mul_le_mul_right ?_ Z
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le Z.le) (by positivity : 0 ≤ ((C.denominator N : ℕ) : ℝ) ^ k)).trans b)
    ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (o0 N))]
  linarith

/-- **One choice of radii for both uses**: the weight of the bad configurations on all tori, and `PowerRare` for each measurable set that contains the good ones. -/
theorem good_rare_core {C : WilsonFamily g} (reg : WilsonRegularity C) (even : ∀ p, 2 ∣ (C.period p : ℕ)) {t : ℝ} (ht : 0 < t) :
    ∃ ρ₁ ρ₂ ρ₃ ρ₅ : ℕ → ℕ, (∀ p, Rare C t ρ₁ ρ₂ ρ₃ ρ₅ p) ∧
      (∀ G : ∀ N p, Set (Configuration g (side C N p)), (∀ N p, MeasurableSet (G N p)) →
        (∀ᶠ p in atTop, ∀ᶠ N in atTop, Fits (ρ₁ N) (ρ₃ N) (lineLength C N) (ρ₅ N) (fun _ => side C N p) → ∀ U : Configuration g (side C N p), Good (L := fun _ => side C N p) t (ρ₁ N) (ρ₂ N) (ρ₃ N) (lineLength C N) (ρ₅ N) U → U ∈ G N p) →
          PowerRare C G) ∧
      PowerRare C fun N p => {U : Configuration g (side C N p) | Good (L := fun _ => side C N p) t (ρ₁ N) (ρ₂ N) (ρ₃ N) (lineLength C N) (ρ₅ N) U} := by
  obtain ⟨ρ₁, ρ₂, ρ₃, ρ₅, h⟩ := good_rare_uniform reg ht
  exact ⟨ρ₁, ρ₂, ρ₃, ρ₅, h, fun G hG good => powerRare_of_good reg even h hG good,
    powerRare_of_good reg even h (fun N p => measurable_good t _ _ _ _ _) (Eventually.of_forall fun p => Eventually.of_forall fun N _ U hU => hU)⟩

/-- **`PowerRare` for the configurations with one magnetic flux in all slices**, along any axis. The radii are those of the bound for the bad configurations on all tori. -/
theorem powerRare_sameMag (κ : YangMills.LocalBox.DoubleCover g) {C : WilsonFamily g} (reg : WilsonRegularity C) (even : ∀ p, 2 ∣ (C.period p : ℕ)) :
    ∃ ρ₁ ρ₂ ρ₃ ρ₅ : ℕ → ℕ, (∀ p, Rare C (FluxBridge.cut κ) ρ₁ ρ₂ ρ₃ ρ₅ p) ∧
      ∀ a : Axis, (∀ N p, MeasurableSet (FluxBridge.SameMag κ (ρ₂ N) a fun _ => side C N p)) ∧
        PowerRare C fun N p => FluxBridge.SameMag κ (ρ₂ N) a fun _ => side C N p := by
  obtain ⟨ρ₁, ρ₂, ρ₃, ρ₅, h, all, -⟩ := good_rare_core reg even (FluxBridge.cut_pos κ)
  refine ⟨ρ₁, ρ₂, ρ₃, ρ₅, h, fun a => ⟨fun N p => FluxBridge.measurableSet_sameMag κ _ a _, all _ (fun N p => FluxBridge.measurableSet_sameMag κ _ a _) ?_⟩⟩
  exact Eventually.of_forall fun p => Eventually.of_forall fun N f U hU =>
    FluxBridge.good_subset_sameMag κ (fun _ => side C N p) _ _ _ _ _ f.1 f.2.1 f.2.2.1 f.2.2.2 a hU

end YangMills.FluxRare

#print axioms YangMills.FluxRare.powerRare_of_good
#print axioms YangMills.FluxRare.good_rare_core
#print axioms YangMills.FluxRare.powerRare_sameMag
