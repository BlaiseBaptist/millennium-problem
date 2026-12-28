import MassGap.PairReferee

/-! # Ohta's two gaps in the published specification, checked against our goals

**The mass gap is not proved.** S. Ohta (arXiv 2612.40437) notes that the public clauses of the earlier release (our vendored
`Hierarchy.Properties`) do not say

1. that a correlation is linear, or even zero at zero, in an inserted field ("linear slots", "zero slots");
2. that the integral in `Reconstructed.boundary` converges. Lean's integral of a non-integrable function is `0`.

Here:

* `boundary_of_not_integrable`: gap 2 as a statement: without integrability the boundary clause holds with the limit `0`, whatever `F` is;
* `Strong.ContinuumLimit.linearSlots`, `.boundaryIntegrable`: the goal `YangMillsMassGapStrong` has neither gap;
* `Strong.realizesWith_iff_ohta`, `yangMillsMassGapStrong_iff_ohta`: adding both clauses to the goal changes nothing;
* `Hierarchy.PhaseContinuation.zeroSlots`, `.integrable`: the older goal `YangMillsMassGap` has zero slots at ordered times and integrable
  boundary terms, in every phase, by `ConstructionLaws`;
* `WilsonFamily.pairDecayAlong_of_zero`: `PairDecayAlong` alone holds for a family whose insertions are all zero, and
  `Strong.Realizes.not_zero`: such a family does not realize the published statement. So the clause must keep the hypothesis `Realizes`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills
open MeasureTheory Filter Set Function
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g}

/-! ## Gap 2 as a statement -/

/-- The boundary clause holds with the limit `0` for every `F` whose integrand is not integrable at small heights. -/
theorem boundary_of_not_integrable {n : ℕ} (F : (Fin n → ℂ) → (Fin n → Space) → ℂ) (height : Fin n → ℝ) (tests : Fin n → TestFunction)
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, ¬ Integrable fun x : Points n =>
      F (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) :
    Tendsto (fun r => ∫ x : Points n, F (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
      Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 0) :=
  tendsto_const_nhds.congr' (h.mono fun _ hr => (integral_undef hr).symm)

namespace Hierarchy

/-- Ohta's linear slots, for every reading and all separated points: at fixed dimensions the correlation is multilinear in the fields. -/
def LinearSlots (T : Hierarchy C) : Prop :=
  ∀ (s : Option T.Character) (n : ℕ) (d : Fin n → ℕ) (x : Points n), x ∈ WilsonFamily.separated n →
    ∃ form : MultilinearMap ℂ (fun i => T.Field (d i)) ℂ, ∀ v, T.correlation s (fun i => ⟨d i, v i⟩) x = form v

/-- The integrals in `Reconstructed.boundary` converge. -/
def BoundaryIntegrable (T : Hierarchy C) : Prop :=
  ∀ (n : ℕ) (v : Fin n → T.Tag) (height : Fin n → ℝ), StrictMono height → ∀ (r : ℝ), 0 < r → ∀ tests : Fin n → TestFunction,
    Integrable fun x : Points n => T.continuation v (complexShift r height x) (spatialPoints x) * tensorTest tests x

variable {T : Hierarchy C}

/-- A zero field gives a zero correlation. -/
theorem LinearSlots.zero (h : T.LinearSlots) (s : Option T.Character) {n : ℕ} (a : Fin n → T.Tag) (x : Points n)
    (hx : x ∈ WilsonFamily.separated n) (i : Fin n) (hi : (a i).2 = 0) : T.correlation s a x = 0 := by
  obtain ⟨form, hf⟩ := h s n (fun j => (a j).1) x hx
  exact (hf fun j => (a j).2).trans (form.map_coord_zero i hi)

theorem complexShift_mem {n : ℕ} {height : Fin n → ℝ} (h : StrictMono height) {r : ℝ} (hr : 0 < r) (x : Points n) :
    complexShift r height x ∈ orderedTube n := fun i j hij => by
  simpa [complexShift] using mul_lt_mul_of_pos_left (h hij) hr

/-! ## The older goal -/

/-- A field system reads a word with a zero label as zero. -/
theorem _root_.YangMills.FieldSystem.vacuumExpectation_zero {H : HilbertSpace} {L : FieldLabels} (F : FieldSystem H L) {n : ℕ}
    (v : Fin n → L.carrier) (f : Fin n → TestFunction) (i : Fin n) (hi : v i = 0) : F.vacuumExpectation v f = 0 := by
  have key : ∀ (n : ℕ) (v : Fin n → L.carrier) (f : Fin n → TestFunction) (i : Fin n), v i = 0 →
      F.vector (List.ofFn fun i => (v i, f i)) = 0 := by
    intro n
    induction n with
    | zero => exact fun _ _ i => i.elim0
    | succ n ih =>
      intro v f i hi
      rw [List.ofFn_succ]
      change F.field (v 0) (f 0) (F.vector (List.ofFn fun i : Fin n => (v i.succ, f i.succ))) = 0
      refine Fin.cases (fun h => ?_) (fun j h => ?_) i hi
      · rw [h, map_zero]; rfl
      · rw [ih (fun i => v i.succ) (fun i => f i.succ) j h, map_zero]
  unfold FieldSystem.vacuumExpectation
  rw [key n v f i hi]
  exact inner_zero_right _

section Older
variable {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels} {W : T.Continuation}

/-- **Zero slots in every phase**, at ordered times, from the laws of the older goal. -/
theorem PhaseContinuation.zeroSlots (P : T.PhaseContinuation χ A W) {n : ℕ} (a : Fin n → T.Tag) (i : Fin n) (hi : (a i).2 = 0)
    (x : Points n) (hx : StrictMono fun i => time (x i)) : T.correlation (some χ) a x = 0 := by
  rw [← P.euclidean a x hx]
  exact eq_zero_of_boundary_zero (P.continuous a) (P.holomorphic a) (fun height hh tests => by
    have := P.boundary a height hh tests
    rwa [A.fields.vacuumExpectation_zero _ tests i (by rw [hi, map_zero])] at this) x hx

/-- **The boundary integrals converge in every phase**, from the laws of the older goal. -/
theorem PhaseContinuation.integrable (P : T.PhaseContinuation χ A W) {n : ℕ} (v : Fin n → T.Tag) {height : Fin n → ℝ}
    (hh : StrictMono height) {r : ℝ} (hr : 0 < r) (tests : Fin n → TestFunction) :
    Integrable fun x : Points n => W v (complexShift r height x) (spatialPoints x) * tensorTest tests x := by
  obtain ⟨k, K, -, hK⟩ := P.growth v
  have e (x : Points n) : complexShift r height x = complexShift 1 (fun i => r * height i) x := by
    funext i; simp [complexShift]
  obtain ⟨δ, hδ, hg⟩ := gap_of_mem_tube (complexShift_mem hh hr (0 : Points n))
  refine (Spectrum.integrable_tensorTest tests).bdd_mul (c := K * (min δ 1)⁻¹ ^ k) ?_ (Eventually.of_forall fun x => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    refine (P.continuous v).comp_continuous (f := fun x : Points n => (complexShift r height x, spatialPoints x)) ?_
      fun x => ⟨complexShift_mem hh hr x, mem_univ _⟩
    have := continuous_time; have := continuous_spatial
    unfold complexShift spatialPoints
    fun_prop
  · rw [e]
    refine hK _ (min δ 1) ⟨lt_min hδ one_pos, min_le_right _ _⟩ (fun a b hab => (min_le_left _ _).trans ?_) x
    simpa [complexShift] using hg a b hab

end Older
end Hierarchy

/-! ## The goal -/

namespace Strong
variable {B : Maxwell.Reference g}

/-- **The goal has linear slots**: `TableLaws.multilinear`, read at fixed dimensions. -/
theorem ContinuumLimit.linearSlots {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}
    {S : Upstream.StressData T} (L : ContinuumLimit lattice values volumes T S) : T.LinearSlots := by
  intro s n d x hx
  obtain ⟨moment, h⟩ := L.fieldSpace.multilinear s n x hx
  exact ⟨moment.compLinearMap fun i => T.toLabel (d i), fun v => h _⟩

/-- **The boundary integrals of the goal converge**: `PhaseSource.integrable` at the selected phase. -/
theorem ContinuumLimit.boundaryIntegrable {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}
    {S : Upstream.StressData T} (L : ContinuumLimit lattice values volumes T S) : T.BoundaryIntegrable := by
  intro n v height hh r hr tests
  obtain ⟨P⟩ := L.vacuumSectors
  obtain ⟨f, hf, -⟩ := (P.source T.selected).tensor n (fun i => T.toLabel (v i).1 (v i).2) tests
  refine ((P.source T.selected).integrable n (fun i => T.toLabel (v i).1 (v i).2) height hh r hr f).congr
    (Eventually.of_forall fun x => ?_)
  simp only
  rw [P.selectedTube n v _ (Hierarchy.complexShift_mem hh hr x), hf]

/-- Adding both of Ohta's repairs to the requirement on the limits changes nothing. -/
theorem realizesWith_iff_ohta (P : Hierarchy C → Prop) :
    RealizesWith B C P ↔ RealizesWith B C fun T => P T ∧ T.LinearSlots ∧ T.BoundaryIntegrable := by
  refine ⟨?_, fun h => h.mono fun _ h => h.1⟩
  rintro ⟨tr, lattice, values, fixed, limits⟩
  refine ⟨tr, lattice, values, fixed, fun p hp => ?_⟩
  obtain ⟨q, hq, T, S, L, h⟩ := limits p hp
  exact ⟨q, hq, T, S, L, h, L.linearSlots, L.boundaryIntegrable⟩

end Strong

/-- **The goal with both repairs is the goal.** -/
theorem yangMillsMassGapStrong_iff_ohta : YangMillsMassGapStrong ↔ ∀ g : GaugeGroup, g.IsSimple → g.IsConnected →
    ∃ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g),
      Strong.RealizesWith B C fun T => T.theory.HasMassGap ∧ T.LinearSlots ∧ T.BoundaryIntegrable :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => exists_congr fun _ => exists_congr fun _ =>
    Strong.realizesWith_iff_ohta _

/-! ## The open pair clause needs a family that realizes the published statement -/

/-- All insertions are zero. -/
def WilsonFamily.ZeroInsertions (C : WilsonFamily g) : Prop := ∀ N p v x U, C.insertion N p v x U = 0

theorem WilsonFamily.ZeroInsertions.smear (h : C.ZeroInsertions) (N p : ℕ) {n : ℕ} (hn : n ≠ 0) (v : Fin n → C.Token)
    (t : WilsonFamily.SeparatedTest n) : C.smear N p v t = 0 := by
  have : NeZero n := ⟨hn⟩
  have h0 (x) : C.finiteMoment N p v x = 0 := by
    unfold WilsonFamily.finiteMoment
    exact (integral_congr_ae (Eventually.of_forall fun U => Finset.prod_eq_zero (Finset.mem_univ (0 : Fin n)) (h N p _ _ U))).trans (integral_zero _ _)
  simp [WilsonFamily.smear, h0]

/-- `PairDecayAlong` by itself holds for a family without content. -/
theorem WilsonFamily.pairDecayAlong_of_zero (h : C.ZeroInsertions) : C.PairDecayAlong := fun _ _ =>
  ⟨id, strictMono_id, 1, one_pos, fun star' _ n v f hf => ⟨0, fun s s' _ _ η hη =>
    Eventually.of_forall fun k => Frequently.of_forall fun N => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have e : pairTest f hf s = pairTest f hf s' := by
          ext z
          change pairFun f s z = pairFun f s' z
          unfold pairFun
          congr 2
          exact Subsingleton.elim _ _
        rw [e]; simpa using hη.le
      · rw [h.smear _ _ (by omega), h.smear _ _ (by omega)]; simpa using hη.le⟩⟩

/-- Such a family does not realize the published statement: the microscopic unit is not zero. -/
theorem Strong.Realizes.not_zero {B : Strong.Maxwell.Reference g} (h : Strong.Realizes B C) : ¬ C.ZeroInsertions := by
  obtain ⟨-, lattice, -⟩ := h
  intro h0
  obtain ⟨N, hN⟩ := lattice.raw.unitFinite.exists
  exact one_ne_zero ((hN 0 0 1).symm.trans (h0 N 0 _ 0 1))

end YangMills

#print axioms YangMills.boundary_of_not_integrable
#print axioms YangMills.Hierarchy.LinearSlots.zero
#print axioms YangMills.Hierarchy.PhaseContinuation.zeroSlots
#print axioms YangMills.Hierarchy.PhaseContinuation.integrable
#print axioms YangMills.Strong.realizesWith_iff_ohta
#print axioms YangMills.yangMillsMassGapStrong_iff_ohta
#print axioms YangMills.WilsonFamily.pairDecayAlong_of_zero
#print axioms YangMills.Strong.Realizes.not_zero
