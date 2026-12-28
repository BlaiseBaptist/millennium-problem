import MassGap.TransferPlan
import MassGap.Euclidean
import MassGap.TubeUniqueness

/-! # Functions on the ordered tube with given boundary values

`TubeFn F ℓ`: `F` is continuous and holomorphic on the ordered tube, bounded when the gaps
between successive imaginary times are bounded below, and has the boundary values `ℓ`. The
boundary values determine `F` on the whole tube (`TubeFn.unique`).

`Hierarchy.Sel T` collects what a `PhaseContinuation` gives. `Hierarchy.phaseAt` installs a phase
and its theory as the selected ones, so everything can be stated for the selected phase. -/

noncomputable section
namespace YangMills
open MeasureTheory Filter Set Complex Function
open scoped Topology InnerProductSpace SchwartzMap

namespace Hierarchy
variable {g : GaugeGroup} {C : WilsonFamily g}

/-- What a phase with a Wightman continuation provides. The names of the common fields are
those of `Reconstructed`. -/
structure Sel (T : Hierarchy C) : Prop where
  phase : T.PhaseContinuation T.selected T.theory T.continuation
  covers : Surjective fun a : T.Tag => T.toLabel a.1 a.2

/-- The hierarchy with the phase `χ`, its theory and its continuation as the selected ones. -/
def phaseAt (T : Hierarchy C) (χ : T.Character) {H : HilbertSpace} (A : WightmanTheory H T.labels)
    (W : T.Continuation) : Hierarchy C :=
  { T with H := H, theory := A, selected := χ, continuation := W }

theorem PhaseContinuation.sel {T : Hierarchy C} (R : T.Reconstructed) {χ : T.Character}
    {H : HilbertSpace} {A : WightmanTheory H T.labels} {W : T.Continuation}
    (h : T.PhaseContinuation χ A W) : (T.phaseAt χ A W).Sel where
  phase :=
    { axioms := h.axioms
      commonAdjoint := rfl
      continuous := h.continuous
      holomorphic := h.holomorphic
      euclidean := h.euclidean
      growth := h.growth
      boundary := h.boundary }
  covers := R.covers

variable {T : Hierarchy C}

theorem Sel.axioms (R : T.Sel) : T.theory.Axioms := R.phase.axioms

theorem Sel.analytic (R : T.Sel) {n : ℕ} (v : Fin n → T.Tag) (space : OPESpacePoints n) :
    DifferentiableOn ℂ (fun z => T.continuation v z space) (orderedTube n) :=
  R.phase.holomorphic v space

theorem Sel.boundary (R : T.Sel) {n : ℕ} (v : Fin n → T.Tag) (height : Fin n → ℝ)
    (h : StrictMono height) (tests : Fin n → YangMills.TestFunction) :
    Tendsto (fun r => ∫ x : Points n, T.continuation v (complexShift r height x) (spatialPoints x) *
      tensorTest tests x) (𝓝[>] 0)
      (𝓝 (T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests)) :=
  R.phase.boundary v height h tests

/-- **Growth gives a uniform bound**: the continuation is bounded where the gaps of the imaginary
times are bounded below, uniformly in all real times and positions. -/
theorem Sel.bounded (R : T.Sel) {n : ℕ} (v : Fin n → T.Tag) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (z : Fin n → ℂ) (s : Fin n → Space),
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ‖T.continuation v z s‖ ≤ B := by
  obtain ⟨k, K, hK, h⟩ := R.phase.growth v
  refine ⟨K * (min δ 1)⁻¹ ^ k, by positivity, fun z s hz => ?_⟩
  have := h (fun i => (z i).im) (min δ 1) ⟨by positivity, min_le_right _ _⟩
    (fun a b hab => (min_le_left _ _).trans (hz a b hab))
    (WithLp.toLp 2 fun i => Euclid.eventAt (z i).re (s i))
  convert this using 3
  · ext1 i
    simp only [complexShift, Euclid.time_eventAt, one_mul]
    exact (re_add_im _).symm
  · ext1 i
    simp only [spatialPoints, Euclid.spatial_eventAt]

/-- `PolynomialTube` follows from the growth clause of `PhaseContinuation`. -/
theorem Sel.polynomialTube (R : T.Sel) : T.PolynomialTube := fun n v => ⟨0, fun δ hδ => by
  obtain ⟨B, _, h⟩ := R.bounded v hδ
  exact ⟨B, fun z s hz => by simpa using h z s hz⟩⟩

end Hierarchy

namespace Spectrum
open Hierarchy Euclid

theorem continuous_tensorTest {n : ℕ} (f : Fin n → TestFunction) : Continuous (tensorTest f) := by
  unfold tensorTest
  exact continuous_finsetProd _ fun i _ => (f i).continuous.comp (by fun_prop)

theorem integrable_tensorTest {n : ℕ} (f : Fin n → TestFunction) : Integrable (tensorTest f) := by
  set D := Module.finrank ℝ (Points n) + 1
  refine ((integrable_weight n).const_mul (∏ i, decayNorm D (f i))).mono'
    (continuous_tensorTest f).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact tensor_decay D f x

/-- A function on the ordered tube with boundary values `ℓ`. -/
structure TubeFn {n : ℕ} (F : (Fin n → ℂ) → (Fin n → Space) → ℂ)
    (ℓ : (Fin n → TestFunction) → ℂ) : Prop where
  cont : ContinuousOn (uncurry F) (orderedTube n ×ˢ univ)
  hol (s : Fin n → Space) : DifferentiableOn ℂ (fun z => F z s) (orderedTube n)
  bdd (δ : ℝ) : 0 < δ → ∃ B : ℝ, ∀ (z : Fin n → ℂ) (s : Fin n → Space),
    (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ‖F z s‖ ≤ B
  bdry (h : Fin n → ℝ) : StrictMono h → ∀ f : Fin n → TestFunction,
    Tendsto (fun r => ∫ x : Points n, F (complexShift r h x) (spatialPoints x) * tensorTest f x)
      (𝓝[>] 0) (𝓝 (ℓ f))

variable {n : ℕ} {F G : (Fin n → ℂ) → (Fin n → Space) → ℂ} {ℓ ℓ' : (Fin n → TestFunction) → ℂ}

theorem continuous_shifted (ζ : Fin n → ℂ) :
    Continuous fun x : Points n => ((fun i => (time (x i) : ℂ) + ζ i), spatialPoints x) := by
  have := continuous_time; have := continuous_spatial
  unfold spatialPoints
  fun_prop

theorem shifted_mem {ζ : Fin n → ℂ} (hζ : ζ ∈ orderedTube n) (τ : Fin n → ℝ) :
    (fun i => (τ i : ℂ) + ζ i) ∈ orderedTube n := fun i j hij => by simpa using hζ hij

theorem TubeFn.continuous_slice (hF : TubeFn F ℓ) {ζ : Fin n → ℂ} (hζ : ζ ∈ orderedTube n) :
    Continuous fun x : Points n => F (fun i => (time (x i) : ℂ) + ζ i) (spatialPoints x) :=
  hF.cont.comp_continuous (continuous_shifted ζ) fun x =>
    ⟨shifted_mem hζ fun i => time (x i), mem_univ _⟩

theorem TubeFn.bound_slice (hF : TubeFn F ℓ) {ζ : Fin n → ℂ} (hζ : ζ ∈ orderedTube n) :
    ∃ B : ℝ, ∀ (τ : Fin n → ℝ) s, ‖F (fun i => (τ i : ℂ) + ζ i) s‖ ≤ B := by
  obtain ⟨δ, hδ, hg⟩ := gap_of_mem_tube hζ
  obtain ⟨B, hB⟩ := hF.bdd δ hδ
  exact ⟨B, fun τ s => hB _ _ fun i j hij => by simpa using hg i j hij⟩

theorem TubeFn.integrable_slice (hF : TubeFn F ℓ) {ζ : Fin n → ℂ} (hζ : ζ ∈ orderedTube n)
    (f : Fin n → TestFunction) :
    Integrable fun x : Points n =>
      F (fun i => (time (x i) : ℂ) + ζ i) (spatialPoints x) * tensorTest f x := by
  obtain ⟨B, hB⟩ := hF.bound_slice hζ
  exact (integrable_tensorTest f).bdd_mul (hF.continuous_slice hζ).aestronglyMeasurable
    (ae_of_all _ fun x => hB _ _)

theorem height_mem {h : Fin n → ℝ} (hh : StrictMono h) {r : ℝ} (hr : 0 < r) :
    (fun i => ((r * h i : ℝ) : ℂ) * I) ∈ orderedTube n := fun i j hij => by
  simpa using mul_lt_mul_of_pos_left (hh hij) hr

theorem TubeFn.add (hF : TubeFn F ℓ) (hG : TubeFn G ℓ') :
    TubeFn (fun z s => F z s + G z s) fun f => ℓ f + ℓ' f where
  cont := hF.cont.add hG.cont
  hol s := (hF.hol s).add (hG.hol s)
  bdd δ hδ := by
    obtain ⟨B, hB⟩ := hF.bdd δ hδ
    obtain ⟨B', hB'⟩ := hG.bdd δ hδ
    exact ⟨B + B', fun z s h => (norm_add_le _ _).trans (add_le_add (hB z s h) (hB' z s h))⟩
  bdry h hh f := by
    refine ((hF.bdry h hh f).add (hG.bdry h hh f)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    refine (integral_add (hF.integrable_slice (height_mem hh hr) f)
      (hG.integrable_slice (height_mem hh hr) f)).symm.trans ?_
    exact integral_congr_ae (ae_of_all _ fun x => (add_mul _ _ _).symm)

theorem TubeFn.smul (c : ℂ) (hF : TubeFn F ℓ) :
    TubeFn (fun z s => c * F z s) fun f => c * ℓ f where
  cont := continuousOn_const.mul hF.cont
  hol s := (hF.hol s).const_mul c
  bdd δ hδ := by
    obtain ⟨B, hB⟩ := hF.bdd δ hδ
    exact ⟨‖c‖ * B, fun z s h => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hB z s h) (norm_nonneg _))⟩
  bdry h hh f := by
    refine ((hF.bdry h hh f).const_mul c).congr fun r => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)

theorem TubeFn.zero : TubeFn (n := n) (fun _ _ => 0) fun _ => 0 where
  cont := continuousOn_const
  hol _ := differentiableOn_const _
  bdd _ _ := ⟨0, fun _ _ _ => by simp⟩
  bdry _ _ _ := by simp

/-- Real translations of the arguments translate the tests. -/
theorem TubeFn.translate (hF : TubeFn F ℓ) (y : Fin n → Spacetime) :
    TubeFn (fun z s => F (fun i => z i + (time (y i) : ℂ)) fun i => s i + spatial (y i))
      fun f => ℓ fun i => shift (y i) (f i) where
  cont := by
    refine hF.cont.comp (f := fun p : (Fin n → ℂ) × (Fin n → Space) =>
      ((fun i => p.1 i + (time (y i) : ℂ)), fun i => p.2 i + spatial (y i)))
      (by fun_prop) fun p hp => ⟨fun i j hij => ?_, mem_univ _⟩
    simpa using hp.1 hij
  hol s := (hF.hol _).comp (f := fun z : Fin n → ℂ => fun i => z i + (time (y i) : ℂ))
    (by fun_prop) fun z hz i j hij => by simpa using hz hij
  bdd δ hδ := by
    obtain ⟨B, hB⟩ := hF.bdd δ hδ
    exact ⟨B, fun z s h => hB _ _ fun i j hij => by simpa using h i j hij⟩
  bdry h hh f := by
    refine (hF.bdry h hh fun i => shift (y i) (f i)).congr fun r => ?_
    rw [← integral_add_right_eq_self _ (WithLp.toLp 2 y : Points n)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    refine congrArg₂ (· * ·) (congrArg₂ F ?_ ?_) ?_
    · ext1 i
      simp only [complexShift, PiLp.add_apply]
      rw [show time (x i + y i) = time (x i) + time (y i) from rfl]
      push_cast; ring
    · rfl
    · exact Finset.prod_congr rfl fun i _ => by simp

/-- **Boundary values determine the function on the tube.** -/
theorem TubeFn.unique (hF : TubeFn F ℓ) (hG : TubeFn G ℓ) {z : Fin n → ℂ}
    (hz : z ∈ orderedTube n) (s : Fin n → Space) : F z s = G z s := by
  let y : Fin n → Spacetime := fun i => timeVec (z i).re
  have h1 := (hF.add (hG.smul (-1))).translate y
  have h2 := eq_zero_of_boundary_zero h1.cont h1.hol
    (fun h hh f => by simpa using h1.bdry h hh f)
    (WithLp.toLp 2 fun i => eventAt (z i).im (s i)) (fun i j hij => by
      simpa only [time_eventAt] using hz hij)
  have e1 : (fun i => imaginaryTimes (WithLp.toLp 2 fun i => eventAt (z i).im (s i)) i +
      (time (y i) : ℂ)) = z := by
    ext1 i
    simp only [imaginaryTimes, time_eventAt, y, time_timeVec]
    rw [add_comm]; exact re_add_im _
  have e2 : (fun i => spatialPoints (WithLp.toLp 2 fun i => eventAt (z i).im (s i)) i +
      spatial (y i)) = s := by
    ext1 i
    simp only [spatialPoints, spatial_eventAt, y, spatial_timeVec, add_zero]
  simp only [e1, e2] at h2
  linear_combination h2

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

/-- The continuation of a word is a tube function. -/
theorem tubeFn_continuation (R : T.Sel) (v : Fin n → T.Tag) :
    TubeFn (T.continuation v)
      (T.theory.fields.vacuumExpectation fun i => T.toLabel (v i).1 (v i).2) where
  cont := R.phase.continuous v
  hol := R.analytic v
  bdd _ hδ := (R.bounded v hδ).imp fun _ h => h.2
  bdry := R.boundary v

end Spectrum
end YangMills

#print axioms YangMills.Spectrum.TubeFn.unique
#print axioms YangMills.Hierarchy.Sel.polynomialTube
