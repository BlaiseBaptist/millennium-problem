import Translation.Basic
import MassGap.GoalStrong

/-! # (b) The published theorem implies `UpstreamFullExistence`

Every clause of the published statement is carried over to the restatement in `GoalStrong*.lean`.
Most clauses are passed across unchanged, so Lean accepts the two texts as equal by unfolding
definitions. Three structures that the statement quantifies over are different types with the same
fields, and need a conversion: `FusionTree`, `FixedFields.Probe` and `StressWardLaws`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills
namespace Translation
open Function Filter Set MeasureTheory
open scoped Topology ContDiff BigOperators Classical Matrix.Norms.Frobenius

variable {g : GaugeGroup} {C : WilsonFamily g}

/-! ## The free reference -/

def coordinates (B : Maxwell.Coordinates g) : Strong.Maxwell.Coordinates g where
  m := B.m
  matrix := B.matrix
  colors := B.colors
  traceForm := B.traceForm
  shell := B.shell
  shell_iff := B.shell_iff
  rank := B.rank
  basis := B.basis
  rotate := B.rotate
  adjoint := B.adjoint

def reference (B : Maxwell.Reference g) : Strong.Maxwell.Reference g where
  toCoordinates := coordinates B.toCoordinates
  sector := B.sector
  sector_iff := B.sector_iff
  moment := B.moment
  wick := B.wick
  stress := B.stress
  stress_eval := B.stress_eval
  detected := B.detected

/-! ## The lattice data -/

def gradedTokens {conjugate starToken : C.Token → C.Token}
    (G : Wilson.GradedTokens C conjugate starToken) :
    Strong.GradedTokens C conjugate starToken where
  width := G.width
  token := G.token
  onto := G.onto
  linear := G.linear
  bar := G.bar
  os := G.os
  tokenBar := G.tokenBar
  tokenOS := G.tokenOS
  unit := G.unit
  unitFinite := G.unitFinite

def wilsonData {B : Maxwell.Reference g} (D : Wilson.WilsonData B C) :
    Strong.WilsonData (reference B) C where
  toLatticeData := latticeData D
  raw := gradedTokens D.raw

theorem adjointOn {B : Maxwell.Reference g} {D : Wilson.WilsonData B C} {T : Hierarchy C}
    (A : D.AdjointOn T) : Strong.AdjointOn (wilsonData D) (stressData T) where
  covers := A.covers
  respects := A.respects
  quotient := A.quotient
  unitProjects := A.unitProjects

theorem fixedPointReturns {F : Wilson.PeriodPointTable C} (R : Wilson.FixedPointReturns C F) :
    Strong.FixedPointReturns C F where
  regular := R.regular
  tested := R.tested
  fixedPeriod := R.fixedPeriod

theorem phaseLaw {B : Maxwell.Reference g} {D : Wilson.WilsonData B C} {T : Hierarchy C}
    (L : Wilson.ObservablePhases.Law D T) :
    Strong.ObservablePhases.Law (wilsonData D) (ours T) where
  separates := L.separates
  trains := L.trains

/-! ## The field space, the stress tensor and the phases -/

theorem tableLaws {T : Hierarchy C} (L : Reconstruction.TableLaws T) :
    Strong.TableLaws (stressData T) where
  filtration := L.filtration
  unitInGrade := L.unitInGrade
  multilinear := L.multilinear
  empty := L.empty
  unit := L.unit

theorem continuedStress {T : Hierarchy C} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    (S : Reconstruction.ContinuedStress T A) : Strong.ContinuedStress (stressData T) A where
  symmetric := S.symmetric
  tensor := S.tensor
  conserved := S.conserved
  implements := S.implements

def fullPhases {T : Hierarchy C} (P : Reconstruction.Phases T) :
    Strong.Phases (stressData T) where
  toPhases := phases P
  continuedStress i := continuedStress (P.continuedStress i)

def wardLaws {T : Hierarchy C} (W : T.StressWardLaws) :
    Strong.StressWardLaws (stressData T) where
  derivative := W.derivative
  derivativeInsertion := W.derivativeInsertion
  act := W.act
  identity := W.identity
  composition := W.composition
  continuous := W.continuous
  covariance := W.covariance
  generator := W.generator
  infinitesimal := W.infinitesimal
  symmetric := W.symmetric
  divergence := W.divergence
  tensor := W.tensor
  translation := W.translation
  rotation := W.rotation

theorem unitLaws {T : Hierarchy C} (t : T.TraceTest) : Strong.UnitLaws (stressData T) where
  linearInsertion := t.linearInsertion
  unitInsertion := t.unitInsertion
  unitOperator := t.unitOperator

theorem coefficientLaws {T : Hierarchy C} (L : T.CoefficientLaws) :
    Strong.CoefficientLaws (stressData T) where
  multilinear := L.multilinear
  sameInputs := L.sameInputs
  dual := L.dual
  otherDegree := L.otherDegree
  complete := L.complete
  deleteUnit := L.deleteUnit

/-! ## Fusion trees -/

/-- One of our trees as a published one. -/
def tree (t : Strong.FusionTree) : Hierarchy.FusionTree where
  leaves := t.leaves
  branches := t.branches
  parent := t.parent
  attachLeaf := t.attachLeaf
  rootFixed := t.rootFixed
  reachesRoot := t.reachesRoot

theorem testedDifference {X : Type} [MeasurableSpace X] {μ : Measure X}
    {q first second : X → ℂ} {bound : ℝ}
    (D : Hierarchy.TestedDifference μ q first second bound) :
    Strong.TestedDifference μ q first second bound where
  firstIntegrable := D.firstIntegrable
  secondIntegrable := D.secondIntegrable
  error := D.error

theorem powerTrees {T : Hierarchy C} (P : T.PowerTreeExpansion) :
    Strong.PowerTreeExpansion (ours T) where
  coefficients t a D w c M η ε hM hη hε X _ :=
    (P.coefficients (tree t) a D w c M η ε hM hη hε X).mono
      fun _ h s μ q hq x z hx hz hs =>
        ⟨(h s μ q hq x z hx hz hs).1, testedDifference (h s μ q hq x z hx hz hs).2⟩
  spectators t a _ _ b h M η ε δ hM hη hε hδ X _ :=
    (P.spectators (tree t) a b h M η ε δ hM hη hε hδ X).mono
      fun _ k s μ q hq x z y hx hz hy hs phase hp =>
        testedDifference (k s μ q hq x z y hx hz hy hs phase hp)

/-! ## The short-distance limit -/

variable {B : Maxwell.Reference g} {T : Hierarchy C}

def probe : FixedFields.Probe B ↪ Strong.FixedFields.Probe (reference B) where
  toFun p := ⟨p.n, p.spectators, p.point, p.separated⟩
  inj' := by
    rintro ⟨n, s, x, h⟩ ⟨n', s', x', h'⟩ e
    simp only [Strong.FixedFields.Probe.mk.injEq] at e
    obtain ⟨rfl, hs, hx⟩ := e
    obtain rfl := eq_of_heq hs
    obtain rfl := eq_of_heq hx
    rfl

theorem detects {radius : ℕ → ℝ} {frame : ℕ → ShortDistance.Frame B T}
    (D : ShortDistance.Detects B T radius frame) :
    Strong.ShortDistance.Detects (T := ours T) (reference B) radius frame := by
  intro d
  obtain ⟨probes, sep, read⟩ := D d
  refine ⟨probes.map probe, fun v w h => sep v w fun p hp => ?_, fun u v h => read u v fun p hp => ?_⟩
  · exact h (probe p) (Finset.mem_map_of_mem _ hp)
  · exact h (probe p) (Finset.mem_map_of_mem _ hp)

theorem fixedFieldLaws {radius : ℕ → ℝ} {frame : ℕ → ShortDistance.Frame B T}
    (F : ShortDistance.FixedFieldLaws B T radius frame) :
    Strong.ShortDistance.FixedFieldLaws (T := ours T) (reference B) (stressData T)
      radius frame where
  phaseBound := F.phaseBound
  phaseDerivatives := F.phaseDerivatives
  unit := F.unit
  stress := F.stress
  derivatives := F.derivatives.elim fun W h => ⟨wardLaws W, h⟩
  finiteReadings := detects F.finiteReadings
  limit := F.limit

theorem frameBounds {frame : ShortDistance.Frame B T} {J : ℝ → ShortDistance.Frame B T}
    (F : ShortDistance.FrameBounds B T frame J) :
    Strong.ShortDistance.FrameBounds (T := ours T) (reference B) frame J where
  forward := F.forward
  inverse := F.inverse

def shortCoordinates (X : ShortDistance.Coordinates B T) :
    Strong.ShortDistance.Coordinates (reference B) (ours T) where
  radius := X.radius
  positive := X.positive
  decreasing := X.decreasing
  tendsToZero := X.tendsToZero
  frame := X.frame

theorem maxwellLimit {X : ShortDistance.Coordinates B T}
    (M : ShortDistance.MaxwellLimit B T X) :
    Strong.ShortDistance.MaxwellLimit (reference B) (stressData T) (shortCoordinates X) where
  fixedFields := fixedFieldLaws M.fixedFields
  normalization := frameBounds M.normalization
  stress := M.stress
  mixed := M.mixed

/-! ## The statement -/

theorem fullContinuumLimit {D : Wilson.WilsonData B C} {values : Wilson.PeriodPointTable C}
    {volumes : ℕ → ℕ} (L : Wilson.ContinuumLimit D values volumes T) :
    Strong.ContinuumLimit (wilsonData D) values volumes (ours T) (stressData T) where
  smeared := L.smeared
  pointwise := L.pointwise
  reconstruction := reconstructed L.reconstruction
  fieldSpace := tableLaws L.fieldSpace
  vacuumSectors := L.vacuumSectors.map fullPhases
  adjoints := adjointOn L.adjoints
  phaseCorrelations := phaseLaw L.phaseCorrelations
  ope := ope L.ope
  coefficients := coefficientLaws L.coefficients
  fusionTrees := powerTrees L.fusionTrees
  ward := L.ward.map wardLaws
  trace := traceTest L.trace
  unit := unitLaws L.trace
  ultraviolet := L.ultraviolet.elim fun X M => ⟨shortCoordinates X, maxwellLimit M⟩

theorem fullRealizes {run : Wilson.Construction g} (h : run.Realizes B) :
    Strong.Realizes (reference B) run.family := by
  obtain ⟨tr, D, values, fixed, limits⟩ := h
  exact ⟨trajectory tr, wilsonData D, values, fixedPointReturns fixed, fun p hp =>
    ⟨(run.refine p hp).indices, (run.refine p hp).increasing, ours (run.refine p hp).hierarchy,
      stressData _, fullContinuumLimit (limits p hp), trivial⟩⟩

end Translation

/-- **(b)** The published statement implies `UpstreamFullExistence`. -/
theorem upstreamFullExistence_of_published (h : PublishedStatement) : UpstreamFullExistence := by
  intro g hg
  obtain ⟨B, run, hrun⟩ := h g hg
  exact ⟨Translation.reference B, run.family, Translation.fullRealizes hrun⟩

end YangMills
