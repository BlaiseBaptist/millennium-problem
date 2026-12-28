import YangMills.Existence
import MassGap.Existence

/-! # (a) The published theorem implies `UpstreamExistence`

This file imports the PUBLISHED definitions (`YangMills.Existence`) and OURS (`MassGap.Existence`).
In this build our `Hierarchy`, `WilsonRegularity` and `JointExistence` are called `OurHierarchy`,
`OurWilsonRegularity` and `OurJointExistence`; nothing else in our files is changed.
`Hierarchy`, `Wilson.WilsonData` and so on without a prefix are the published ones.

`PublishedStatement` is the type of `YangMills.jointExistence`. `PlugIn.lean` checks that by
applying the results to the published theorem itself. -/

set_option autoImplicit false
noncomputable section
namespace YangMills

/-- The statement of the published theorem `YangMills.jointExistence`
(`Comparators/Existence/Challenge.lean`), in the published definitions. -/
def PublishedStatement : Prop := ∀ g : GaugeGroup, g.IsSimple →
  ∃ (free : Maxwell.Reference g) (run : Wilson.Construction g), run.Realizes free

namespace Translation
open Function Filter Set MeasureTheory
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g}

/-- The published hierarchy as one of ours: `centeredTrace` becomes a field. -/
def ours (T : Hierarchy C) : OurHierarchy C where
  H := T.H
  labels := T.labels
  theory := T.theory
  Field := T.Field
  toLabel := T.toLabel
  project := T.project
  Character := T.Character
  phaseMeasure := T.phaseMeasure
  selected := T.selected
  correlation := T.correlation
  continuation := T.continuation
  Channel := T.Channel
  actor := T.channelField
  coefficient := T.coefficient
  centeredTrace := T.centeredTrace

/-- The rest of the published hierarchy. -/
def stressData (T : Hierarchy C) : Upstream.StressData (ours T) where
  stress := T.stress
  unitAtFour := T.unitAtFour
  centered := rfl

def colorFrame (B : Maxwell.Reference g) : Upstream.ColorFrame g where
  m := B.m
  matrix := B.matrix
  colors := B.colors
  traceForm := B.traceForm

theorem regularity (R : WilsonRegularity C) : OurWilsonRegularity C where
  running := R.running
  continuous := R.continuous
  invariant := R.invariant
  localSupport := R.localSupport

theorem reconstructed {T : Hierarchy C} (R : T.Reconstructed) : (ours T).Reconstructed where
  axioms := R.axioms
  faithful := R.faithful
  injective := R.injective
  acts := R.acts
  covers := R.covers
  represents := R.represents
  normalized := R.normalized
  fullSupport := R.fullSupport
  permutation := R.permutation
  smooth := R.smooth
  characterContinuity := R.characterContinuity
  mixture := R.mixture
  analytic := R.analytic
  root := R.root
  boundary := R.boundary

theorem ope {T : Hierarchy C} (O : T.OperatorProductExpansion) :
    (ours T).OperatorProductExpansion where
  coefficients := O.coefficients
  remainder := O.remainder

/-- `Mode` and `Track` of the two projects are different types with the same fields. -/
def track (t : OurHierarchy.Track) : Hierarchy.Track where
  n := t.n
  modes i := ⟨(t.modes i).mass, (t.modes i).spatialOrder, (t.modes i).timeOrder,
    (t.modes i).numerator, (t.modes i).continuous, (t.modes i).homogeneous⟩

theorem wickProfile_eq (terms : List (ℂ × OurHierarchy.Track)) :
    OurHierarchy.wickProfile terms =
      Hierarchy.wickProfile (terms.map fun p => (p.1, track p.2)) := by
  funext r
  unfold OurHierarchy.wickProfile Hierarchy.wickProfile
  rw [List.map_map]
  rfl

theorem traceTest {T : Hierarchy C} (t : T.TraceTest) : (ours T).TraceTest where
  centered := t.centered
  amplitudePositive := t.amplitudePositive
  shortDistance := t.shortDistance
  excludes terms := by
    rw [wickProfile_eq]
    exact t.excludes _

def phaseSource {T : Hierarchy C} {i : T.Character} {H : HilbertSpace}
    {A : WightmanTheory H T.labels} (P : Reconstruction.PhaseSource T i H A) :
    Upstream.PhaseSource (ours T) (stressData T) i H A where
  axioms := P.axioms
  faithful := P.faithful
  translations := P.translations
  commonAdjoint := P.commonAdjoint
  unitOperator := P.unitOperator
  stressAdjoint := P.stressAdjoint
  traceAdjoint := P.traceAdjoint
  centeredAdjoint := P.centeredAdjoint
  wave := P.wave
  surface := P.surface
  continuous := P.continuous
  holomorphic := P.holomorphic
  euclidean := P.euclidean
  sliceGrowth := P.sliceGrowth
  integrable := P.integrable
  boundary := P.boundary
  tensor := P.tensor

def phases {T : Hierarchy C} (P : Reconstruction.Phases T) :
    Upstream.Phases (ours T) (stressData T) where
  phaseTheory := P.phaseTheory
  source i := phaseSource (P.source i)
  selectedTheory := P.selectedTheory
  selectedTube := P.selectedTube
  characterContinuity := P.characterContinuity

def latticeData {B : Maxwell.Reference g} (D : Wilson.WilsonData B C) :
    Upstream.LatticeData (colorFrame B) C where
  regular := regularity D.regular
  positive := D.positive
  running := D.running
  translate := D.translate
  conjugate := D.conjugate
  conjugate_involutive := D.conjugate_involutive
  starToken := D.starToken
  star_involutive := D.star_involutive
  reality := D.reality
  reflection := D.reflection

theorem trajectory {B : Maxwell.Reference g} (W : Wilson.WilsonTrajectory B C) :
    Upstream.Trajectory (colorFrame B) C where
  denominatorZero := W.denominatorZero
  divides := W.divides
  blockOdd := W.blockOdd
  blockLarge := W.blockLarge
  periodFour := W.periodFour
  gentle := W.gentle
  bare := W.bare

theorem continuumLimit {B : Maxwell.Reference g} {D : Wilson.WilsonData B C}
    {values : Wilson.PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}
    (L : Wilson.ContinuumLimit D values volumes T) :
    Upstream.ContinuumLimit (latticeData D) volumes (ours T) where
  smeared := L.smeared
  reconstruction := reconstructed L.reconstruction
  vacuumSectors := L.vacuumSectors.elim fun P => ⟨stressData T, ⟨phases P⟩⟩
  adjoints := ⟨L.adjoints.covers, L.adjoints.respects⟩
  ope := ope L.ope
  trace := traceTest L.trace

theorem realizes {B : Maxwell.Reference g} {run : Wilson.Construction g} (h : run.Realizes B) :
    Upstream.Realizes run.family := by
  obtain ⟨tr, D, _, _, limits⟩ := h
  exact ⟨colorFrame B, trajectory tr, latticeData D, fun p hp =>
    ⟨(run.refine p hp).indices, (run.refine p hp).increasing, ours (run.refine p hp).hierarchy,
      continuumLimit (limits p hp)⟩⟩

end Translation

/-- **(a)** The published statement implies `UpstreamExistence`. -/
theorem upstreamExistence_of_published (h : PublishedStatement) : UpstreamExistence := by
  intro g hg
  obtain ⟨_, run, hrun⟩ := h g hg
  exact ⟨run.family, Translation.realizes hrun⟩

end YangMills
