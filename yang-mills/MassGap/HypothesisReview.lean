import MassGap.AssemblySU2

/-! # Review of the hypothesis `UpstreamExistence`: fidelity

`Published` below is the published specification, transcribed from
`yang-mills-group/OpenAI-YM-20261104` at `c1bb5a55`, `lean/YangMills/{CorrelationHierarchy,
LatticeFields, CutoffTrajectory, VacuumReconstruction, VolumeLimit, Existence}.lean`
(Apache-2.0; license text in `third_party/openai-ym`). Names and field order are kept, so it can
be compared with `diff`. Changes, all of which only drop conclusions:

* `Maxwell.Reference` is replaced by its color frame `Upstream.ColorFrame`;
* dropped fields: `Phases.continuedStress`, and in `ContinuumLimit` `pointwise`, `fieldSpace`,
  `phaseCorrelations`, `coefficients`, `fusionTrees`, `ward`, `ultraviolet`; in `Realizes` the
  point table and `FixedPointReturns`.

Definitions whose text is the same in our vendored files are shared, not repeated (gauge groups,
Wightman theories, Wilson families, `WilsonRegularity`, `Converges`, `orderedTube`, `Mode`, ...).

`upstreamExistence_of_published`: this statement implies `UpstreamExistence`. So the hypothesis
asks for nothing that the published statement does not assert, given that the transcription is
right. That is the only thing left to check by eye. The published proof was not checked. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.HypothesisReview
open Function Filter Set MeasureTheory TopologicalSpace
open scoped Topology BigOperators InnerProductSpace Distributions Classical NNReal ContDiff

namespace Published

structure Hierarchy {g : GaugeGroup} (C : WilsonFamily g) where
  H : HilbertSpace
  labels : FieldLabels
  theory : WightmanTheory H labels
  Field : ℕ → Type
  [fieldAdd (d : ℕ) : NormedAddCommGroup (Field d)]
  [fieldSpace (d : ℕ) : NormedSpace ℂ (Field d)]
  [fieldFinite (d : ℕ) : FiniteDimensional ℂ (Field d)]
  toLabel (d : ℕ) : Field d →ₗ[ℂ] labels.carrier
  project : C.Token → (Σ d, Field d)
  Character : Type
  [characterMetric : MetricSpace Character]
  [characterSets : MeasurableSpace Character]
  [characterBorel : BorelSpace Character]
  [characterCompact : CompactSpace Character]
  phaseMeasure : Measure Character
  selected : Character
  correlation {n : ℕ} : Option Character → (Fin n → Σ d, Field d) → Points n → ℂ
  continuation {n : ℕ} : (Fin n → Σ d, Field d) → (Fin n → ℂ) → (Fin n → Space) → ℂ
  Channel : ℕ → Type
  [finiteChannels (d : ℕ) : Fintype (Channel d)]
  channelField (d : ℕ) : Channel d → Field d
  coefficient {I : Type} [Fintype I] (a : I → Σ d, Field d) (j : ℕ) :
    Channel j → (I → Spacetime) → Spacetime → ℂ
  stress : Axis → Axis → Field 4
  unitAtFour : Field 4
attribute [instance] Hierarchy.fieldAdd Hierarchy.fieldSpace Hierarchy.fieldFinite
  Hierarchy.finiteChannels Hierarchy.characterMetric Hierarchy.characterSets
  Hierarchy.characterBorel Hierarchy.characterCompact

namespace Hierarchy
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- Complex times and spatial positions in a continued n-point function. -/
abbrev ComplexTimes (n : ℕ) := Fin n → ℂ
abbrev SpatialPoints (n : ℕ) := Fin n → Space

open YangMills.Hierarchy (Within Clear orderedTube complexShift imaginaryTimes spatialPoints
  tensorTest timePair Track wickProfile)

abbrev Tag := Σ d, T.Field d

/-- Enumerate the union of the insertion and spectator slots once, then read the hierarchy. -/
def grouped {I J : Type} [Fintype I] [Fintype J] (s : Option T.Character)
    (a : I → T.Tag) (x : I → Spacetime) (b : J → T.Tag) (y : J → Spacetime) : ℂ :=
  let slots := (Fintype.equivFin (I ⊕ J)).symm
  T.correlation s ((Sum.elim a b) ∘ slots) (WithLp.toLp 2 ((Sum.elim x y) ∘ slots))

def weight {I : Type} [Fintype I] (a : I → T.Tag) : ℝ := ∑ i, ((a i).1 : ℝ)

/-- Sum of the physical OPE through output dimension `h` with the original spectator
insertions left in place at their physical positions. Includes the unit channel. -/
def truncatedWithSpectators {I J : Type} [Fintype I] [Fintype J] (h : ℕ)
    (s : Option T.Character) (a : I → T.Tag) (x : I → Spacetime) (o : Spacetime)
    (b : J → T.Tag) (y : J → Spacetime) : ℂ :=
  ∑ j : Fin (h+1), ∑ i : T.Channel j.val, T.coefficient a j.val i x o *
    T.grouped s (fun _ : Unit => ⟨j.val, T.channelField j.val i⟩) (fun _ => o) b y

structure OperatorProductExpansion : Prop where
  coefficients {I : Type} [Fintype I] (a : I → T.Tag) (M η ε : ℝ) :
    0 ≤ M → 0 < η → 0 < ε → ∀ j (i : T.Channel j), ∀ᶠ r : ℝ in 𝓝[>] 0,
    ∀ x o, Within r M η x o → ‖T.coefficient a j i x o‖ ≤ r ^ ((j:ℝ) - T.weight a - ε)
  remainder {I J : Type} [Fintype I] [Fintype J] (a : I → T.Tag) (b : J → T.Tag)
      (M η c ε : ℝ) : 0 ≤ M → 0 < η → 0 < c → 0 < ε → ∀ D : ℕ,
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x o y, Within r M η x o → Clear o y c → ∀ s,
      ‖T.grouped s a x b y - T.truncatedWithSpectators D s a x o b y‖
        ≤ r ^ ((D:ℝ) + 1 - T.weight a - ε)

structure Reconstructed : Prop where
  axioms : T.theory.Axioms
  faithful : T.theory.fields.Faithful
  injective (d : ℕ) : Injective (T.toLabel d)
  acts : ∃ (a : T.Tag) (f : YangMills.TestFunction), T.theory.fields.field (T.toLabel a.1 a.2) f ≠ 0
  covers : Surjective (fun a : T.Tag => T.toLabel a.1 a.2)
  represents : Surjective T.project
  normalized : IsProbabilityMeasure T.phaseMeasure
  fullSupport : T.phaseMeasure.IsOpenPosMeasure
  permutation (s : Option T.Character) {n : ℕ} (a : Fin n → T.Tag)
      (x : Points n) (hx : x ∈ WilsonFamily.separated n) (π : Equiv.Perm (Fin n)) :
    T.correlation s (a ∘ π) (WithLp.toLp 2 (x.ofLp ∘ π)) = T.correlation s a x
  smooth (s : Option T.Character) {n : ℕ} (a : Fin n → T.Tag) :
    ContDiffOn ℝ ∞ (T.correlation s a) (WilsonFamily.separated n)
  characterContinuity {n : ℕ} (a : Fin n → T.Tag) (x : Points n)
      (h : x ∈ WilsonFamily.separated n) : Continuous (fun i => T.correlation (some i) a x)
  mixture {n : ℕ} (a : Fin n → T.Tag) (x : Points n) (h : x ∈ WilsonFamily.separated n) :
    (∫ i, T.correlation (some i) a x ∂T.phaseMeasure) = T.correlation none a x
  analytic {n : ℕ} (v : Fin n → T.Tag) (space : SpatialPoints n) :
    DifferentiableOn ℂ (fun z => T.continuation v z space) (orderedTube n)
  root {n : ℕ} (v : Fin n → T.Tag) (x : Points n) (h : StrictMono fun i => time (x i)) :
    T.continuation v (imaginaryTimes x) (spatialPoints x) = T.correlation (some T.selected) v x
  boundary {n : ℕ} (v : Fin n → T.Tag) (height : Fin n → ℝ) (h : StrictMono height)
      (tests : Fin n → YangMills.TestFunction) :
    Tendsto (fun r => ∫ x : Points n, T.continuation v (complexShift r height x) (spatialPoints x) *
      tensorTest tests x) (𝓝[>] 0)
      (𝓝 (T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests))

/-- The Euclidean contraction of the Ward-normalized tensor in the grade-four field space. -/
def stressTrace : T.Field 4 := ∑ μ, T.stress μ μ

/-- Center in the selected vacuum. Both the one-point function and the field are
evaluated in the same hierarchy as the anomaly two-point test below. -/
def centeredTrace : T.Field 4 :=
  T.stressTrace -
    T.correlation (some T.selected) (fun _ : Fin 1 => ⟨4, T.stressTrace⟩) 0 • T.unitAtFour

def traceTwo (r : ℝ) := T.correlation (some T.selected) (fun _ : Fin 2 => ⟨4,T.centeredTrace⟩) (timePair r)

structure TraceTest : Prop where
  /-- At fixed spectators the grade-four insertion is complex linear, so the tensor
  contraction and the vacuum subtraction are also read linearly in correlations. -/
  linearInsertion (s : Option T.Character) {n : ℕ} (x : Points (n+1))
      (_ : x ∈ WilsonFamily.separated (n+1)) (v : Fin n → T.Tag) :
    ∃ L : T.Field 4 →ₗ[ℂ] ℂ, ∀ a, L a = T.correlation s (Fin.cons ⟨4, a⟩ v) x
  /-- Inserting the identity deletes its slot on every separated Wilson or phase correlator. -/
  unitInsertion (s : Option T.Character) {n : ℕ} (x : Points (n+1))
      (hx : x ∈ WilsonFamily.separated (n+1)) (v : Fin n → T.Tag) :
    T.correlation s (Fin.cons ⟨4, T.unitAtFour⟩ v) x =
      T.correlation s v (WithLp.toLp 2 fun i : Fin n => x i.succ)
  /-- The selected Wightman field for this same unit acts as the identity on the common domain. -/
  unitOperator (f : YangMills.TestFunction) :
    T.theory.fields.field (T.toLabel 4 T.unitAtFour) f = (∫ x, f x) • LinearMap.id (R := ℂ)
  centered (f : YangMills.TestFunction) :
    inner ℂ T.theory.fields.vacuum.1
      (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0
  amplitudePositive : 0 < 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4
  shortDistance : Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r)
    (𝓝[>] 0) (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ))
  excludes (terms : List (ℂ × Track)) : ¬ T.traceTwo =ᶠ[𝓝[>] 0] wickProfile terms

end Hierarchy

/-- Pure Yang--Mills one-loop beta coefficient for the same normalized matrix
trace used by `wilsonEnergy`. The basis of the public color space is orthonormal. -/
def wilsonOneLoop {g : GaugeGroup} (B : Upstream.ColorFrame g) : ℝ :=
  let E (i : Fin B.m) := B.matrix (EuclideanSpace.single i 1)
  let bracket (i j : Fin B.m) := E i * E j - E j * E i
  let casimir := (∑ i : Fin B.m, ∑ j : Fin B.m, -((bracket i j * bracket i j).trace).re) /
    (((g.n + 1 : ℕ) : ℝ) * (B.m : ℝ))
  11 * casimir / (48 * Real.pi ^ 2)

section
variable {g : GaugeGroup}

/-- The finite raw coefficient space is fixed separately for each engineering cap. -/
abbrev RawSpace (width : ℕ) := Fin width → ℂ

/-- A common presentation of the microscopic insertions, including the finite-volume
unit. Its coordinate maps are chosen before the requested volume sequences. -/
structure GradedTokens {g : GaugeGroup} (C : WilsonFamily g)
    (conjugate starToken : C.Token → C.Token) where
  width : ℕ → ℕ
  token : (Σ d : ℕ, RawSpace (width d)) → C.Token
  onto : Function.Surjective token
  linear (N p d : ℕ) (x : Site (C.period p * C.denominator N))
      (U : Configuration g (C.period p * C.denominator N)) :
    IsLinearMap ℂ (fun v : RawSpace (width d) => C.insertion N p (token ⟨d,v⟩) x U)
  bar (d : ℕ) : RawSpace (width d) →ₛₗ[starRingEnd ℂ] RawSpace (width d)
  os (d : ℕ) : RawSpace (width d) →ₛₗ[starRingEnd ℂ] RawSpace (width d)
  tokenBar (d : ℕ) (v : RawSpace (width d)) : token ⟨d,bar d v⟩ = conjugate (token ⟨d,v⟩)
  tokenOS (d : ℕ) (v : RawSpace (width d)) : token ⟨d,os d v⟩ = starToken (token ⟨d,v⟩)
  unit : RawSpace (width 4)
  unitFinite : ∀ᶠ N : ℕ in atTop, ∀ p x U, C.insertion N p (token ⟨4,unit⟩) x U = 1

/-- Finite-volume insertions, their adjoints and the logarithmic running of the bare Wilson parameter. -/
structure WilsonData {g : GaugeGroup} (B : Upstream.ColorFrame g) (C : WilsonFamily g) where
  regular : WilsonRegularity C
  positive : 0 < wilsonOneLoop B
  running (ε : ℝ) : 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ p,
    |C.beta N p / Real.log ((C.mesh N)⁻¹) - 2 * wilsonOneLoop B| < ε
  translate (N p : ℕ) (v : C.Token) (x b : Site (C.period p * C.denominator N))
      (U : Configuration g (C.period p * C.denominator N)) :
    C.insertion N p v (x + b) U = C.insertion N p v x (fun e => U (e.1 + b, e.2))
  conjugate : C.Token → C.Token
  conjugate_involutive : Function.Involutive conjugate
  starToken : C.Token → C.Token
  star_involutive : Function.Involutive starToken
  reality (v : C.Token) : ∀ᶠ N : ℕ in atTop, ∀ p x U,
    C.insertion N p (conjugate v) x U = star (C.insertion N p v x U)
  reflection (v : C.Token) : ∀ᶠ N : ℕ in atTop, ∀ p x U,
    C.insertion N p (starToken v) (timeMirror x) U =
      star (C.insertion N p v x (timeMirrorLinks U))
  raw : GradedTokens C conjugate starToken

end
namespace WilsonData

variable {g : GaugeGroup} {B : Upstream.ColorFrame g} {C : WilsonFamily g}
def physicalLabel (T : Hierarchy C) (v : C.Token) : T.labels.carrier :=
  T.toLabel (T.project v).1 (T.project v).2

/-- Every physical field at each grade comes from a microscopic token. Its
OS adjoint includes both time reflection on tensor indices and conjugation. -/
structure AdjointOn (D : WilsonData B C) (T : Hierarchy C) : Prop where
  covers : Function.Surjective T.project
  respects (v : C.Token) :
    physicalLabel T (D.starToken v) = T.theory.adjointLabel (physicalLabel T v)
  quotient (d : ℕ) : ∃ π : RawSpace (D.raw.width d) →ₗ[ℂ] T.Field d,
    ∀ v, T.project (D.raw.token ⟨d,v⟩) = ⟨d,π v⟩
  unitProjects : T.project (D.raw.token ⟨4,D.raw.unit⟩) = ⟨4,T.unitAtFour⟩

end WilsonData

section
variable {g : GaugeGroup}

/-- Ratio of consecutive inverse lattice spacings. -/
def wilsonBlock (C : WilsonFamily g) (m : ℕ) : ℕ :=
  (C.denominator (m + 1)).val / (C.denominator m).val

/-- Relative logarithmic advance of the cutoff at grade `m`. -/
def wilsonLogStep (C : WilsonFamily g) (m : ℕ) : ℝ :=
  Real.log (wilsonBlock C m : ℝ) / Real.log ((C.denominator m).val : ℝ)

/-- The one-loop center of the finite bare interval, in Wilson action units. -/
def wilsonBareCenter (B : Upstream.ColorFrame g) (C : WilsonFamily g)
    (reference : ℝ) (N : ℕ) : ℝ :=
  reference + (2 * wilsonOneLoop B) * Real.log ((C.denominator N).val : ℝ)

/-- One calendar and one reference inverse coupling for all admitted cutoffs
and periods. The intervals constrain the actual parameter of `wilsonLaw`. -/
structure WilsonTrajectory (B : Upstream.ColorFrame g) (C : WilsonFamily g) : Prop where
  denominatorZero : (C.denominator 0).val = 1
  divides (m : ℕ) : (C.denominator m).val ∣ (C.denominator (m + 1)).val
  blockOdd (m : ℕ) : Odd (wilsonBlock C m)
  blockLarge (m : ℕ) : 3 ≤ wilsonBlock C m
  periodFour (p : ℕ) : 4 ∣ (C.period p).val
  gentle : Tendsto (wilsonLogStep C) atTop (𝓝 0)
  bare : ∃ reference : ℝ, 0 < reference ∧ (∀ p, C.beta 0 p = reference) ∧
    ∀ N p, C.beta N p ∈ Set.Icc (wilsonBareCenter B C reference N / 2)
      (2 * wilsonBareCenter B C reference N)

variable {C : WilsonFamily g}

abbrev JointTest (n : ℕ) := SchwartzMap (Points n) ℂ

/-- With time last, the native Minkowski stress is −ζₐζᵦ times the Euclidean
Ward tensor, where ζ is −i on time and 1 on each spatial axis. -/
def wickAxis (a : Axis) : ℂ := if a = timeAxis then -Complex.I else 1

def minkowskiStress (T : Hierarchy C) (a b : Axis) : T.labels.carrier :=
  T.toLabel 4 ((-wickAxis a * wickAxis b) • T.stress a b)

/-- One character's tube and joint tempered boundary, both multilinear on the
physical field labels. Tensor tests identify the boundary with the positive Hilbert
space vacuum functional of the same Wightman theory. -/
structure PhaseSource (T : Hierarchy C) (i : T.Character)
    (H : HilbertSpace) (A : WightmanTheory H T.labels) where
  axioms : A.Axioms
  faithful : A.fields.Faithful
  translations (x : Spacetime) (v : T.labels.carrier) :
    A.poincare.onLabels (A.poincare.pureTranslation x) v = v
  commonAdjoint : A.adjointLabel = T.theory.adjointLabel
  unitOperator (f : TestFunction) :
    A.fields.field (T.toLabel 4 T.unitAtFour) f =
      (∫ x, f x) • LinearMap.id (R := ℂ)
  stressAdjoint (a b : Axis) :
    A.adjointLabel (minkowskiStress T a b) = minkowskiStress T a b
  traceAdjoint : A.adjointLabel (T.toLabel 4 T.stressTrace) = T.toLabel 4 T.stressTrace
  centeredAdjoint : A.adjointLabel (T.toLabel 4 T.centeredTrace) = T.toLabel 4 T.centeredTrace
  wave (n : ℕ) : Hierarchy.ComplexTimes n → Hierarchy.SpatialPoints n →
    MultilinearMap ℂ (fun _ : Fin n => T.labels.carrier) ℂ
  surface (n : ℕ) : MultilinearMap ℂ (fun _ : Fin n => T.labels.carrier)
    (JointTest n →L[ℂ] ℂ)
  continuous (n : ℕ) (v : Fin n → T.labels.carrier) :
    ContinuousOn (fun p : Hierarchy.ComplexTimes n × Hierarchy.SpatialPoints n =>
      wave n p.1 p.2 v) (Hierarchy.orderedTube n ×ˢ univ)
  holomorphic (n : ℕ) (v : Fin n → T.labels.carrier) (space : Hierarchy.SpatialPoints n) :
    DifferentiableOn ℂ (fun z => wave n z space v) (Hierarchy.orderedTube n)
  euclidean (n : ℕ) (v : Fin n → T.Tag) (x : Points n)
      (ordered : StrictMono fun k => time (x k)) :
    wave n (Hierarchy.imaginaryTimes x) (Hierarchy.spatialPoints x)
      (fun k => T.toLabel (v k).1 (v k).2) = T.correlation (some i) v x
  sliceGrowth (n : ℕ) (v : Fin n → T.labels.carrier) :
    ∃ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ (height : Fin n → ℝ) (gap : ℝ),
      gap ∈ Ioc 0 1 → (∀ a b : Fin n, a < b → gap ≤ height b - height a) →
      ∀ x : Points n,
        ‖wave n (Hierarchy.complexShift 1 height x) (Hierarchy.spatialPoints x) v‖ ≤
          K * gap⁻¹ ^ m
  integrable (n : ℕ) (v : Fin n → T.labels.carrier) (height : Fin n → ℝ)
      (ordered : StrictMono height) (r : ℝ) (positive : 0 < r) (f : JointTest n) :
    Integrable (fun x : Points n =>
      wave n (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) v * f x)
  boundary (n : ℕ) (v : Fin n → T.labels.carrier) (height : Fin n → ℝ)
      (ordered : StrictMono height) (f : JointTest n) :
    Tendsto (fun r : ℝ => ∫ x : Points n,
      wave n (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) v * f x)
      (𝓝[>] 0) (𝓝 (surface n v f))
  tensor (n : ℕ) (v : Fin n → T.labels.carrier) (tests : Fin n → TestFunction) :
    ∃ f : JointTest n, (∀ x, f x = Hierarchy.tensorTest tests x) ∧
      surface n v f = A.fields.vacuumExpectation v tests

/-- Wightman reconstruction in every phase, with the selected theory and its continuation identified on the same hierarchy. -/
structure Phases (T : Hierarchy C) where
  phaseTheory : T.Character → Σ H : HilbertSpace, WightmanTheory H T.labels
  source (i : T.Character) : PhaseSource T i (phaseTheory i).1 (phaseTheory i).2
  selectedTheory : phaseTheory T.selected = ⟨T.H, T.theory⟩
  selectedTube (n : ℕ) (v : Fin n → T.Tag) (z : Hierarchy.ComplexTimes n)
      (ordered : z ∈ Hierarchy.orderedTube n) (space : Hierarchy.SpatialPoints n) :
    (source T.selected).wave n z space (fun i => T.toLabel (v i).1 (v i).2) =
      T.continuation v z space
  characterContinuity (n : ℕ) (v : Fin n → T.labels.carrier) (f : JointTest n) :
    Continuous (fun i => (source i).surface n v f)

end

structure VolumeChoice {g : GaugeGroup} (family : WilsonFamily g) where
  indices : ℕ → ℕ
  increasing : StrictMono indices
  hierarchy : Hierarchy family

structure Construction (g : GaugeGroup) where
  family : WilsonFamily g
  refine : (p : ℕ → ℕ) → StrictMono p → VolumeChoice family

/-- `Wilson.ContinuumLimit`, `Existence.lean:20`, without the fields listed at the top. -/
structure ContinuumLimit {g : GaugeGroup} {B : Upstream.ColorFrame g} {C : WilsonFamily g}
    (lattice : WilsonData B C) (volumes : ℕ → ℕ) (T : Hierarchy C) : Prop where
  smeared : C.Converges volumes (fun v => T.correlation none (T.project ∘ v))
  reconstruction : T.Reconstructed
  vacuumSectors : Nonempty (Phases T)
  adjoints : lattice.AdjointOn T
  ope : T.OperatorProductExpansion
  trace : T.TraceTest

/-- `Construction.Realizes`, `Existence.lean:41`, without the point table. -/
def Construction.Realizes {g : GaugeGroup} (run : Construction g) (B : Upstream.ColorFrame g) :
    Prop :=
  WilsonTrajectory B run.family ∧
  ∃ lattice : WilsonData B run.family, ∀ (p : ℕ → ℕ) (increasing : StrictMono p),
    let limit := run.refine p increasing
    ContinuumLimit lattice (p ∘ limit.indices) limit.hierarchy

/-- The statement of `YangMills.jointExistence`, `Comparators/Existence/Challenge.lean:5`. -/
def JointExistence : Prop := ∀ g : GaugeGroup, g.IsSimple →
  ∃ (free : Upstream.ColorFrame g) (run : Construction g), run.Realizes free

end Published

/-! ## The published statement implies the hypothesis -/

variable {g : GaugeGroup} {C : WilsonFamily g}

/-- The published hierarchy in our definitions: `centeredTrace` becomes a field. -/
def ours (T : Published.Hierarchy C) : YangMills.Hierarchy C where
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

def stressData (T : Published.Hierarchy C) : Upstream.StressData (ours T) where
  stress := T.stress
  unitAtFour := T.unitAtFour
  centered := rfl

theorem reconstructed {T : Published.Hierarchy C} (R : T.Reconstructed) :
    (ours T).Reconstructed where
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

theorem ope {T : Published.Hierarchy C} (O : T.OperatorProductExpansion) :
    (ours T).OperatorProductExpansion where
  coefficients := O.coefficients
  remainder := O.remainder

theorem traceTest {T : Published.Hierarchy C} (t : T.TraceTest) : (ours T).TraceTest where
  centered := t.centered
  amplitudePositive := t.amplitudePositive
  shortDistance := t.shortDistance
  excludes := t.excludes

def phaseSource {T : Published.Hierarchy C} {i : T.Character} {H : HilbertSpace}
    {A : WightmanTheory H T.labels} (P : Published.PhaseSource T i H A) :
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

def phases {T : Published.Hierarchy C} (P : Published.Phases T) :
    Upstream.Phases (ours T) (stressData T) where
  phaseTheory := P.phaseTheory
  source i := phaseSource (P.source i)
  selectedTheory := P.selectedTheory
  selectedTube := P.selectedTube
  characterContinuity := P.characterContinuity

def latticeData {B : Upstream.ColorFrame g} (D : Published.WilsonData B C) :
    Upstream.LatticeData B C where
  regular := D.regular
  positive := D.positive
  running := D.running
  translate := D.translate
  conjugate := D.conjugate
  conjugate_involutive := D.conjugate_involutive
  starToken := D.starToken
  star_involutive := D.star_involutive
  reality := D.reality
  reflection := D.reflection

theorem trajectory {B : Upstream.ColorFrame g} (W : Published.WilsonTrajectory B C) :
    Upstream.Trajectory B C where
  denominatorZero := W.denominatorZero
  divides := W.divides
  blockOdd := W.blockOdd
  blockLarge := W.blockLarge
  periodFour := W.periodFour
  gentle := W.gentle
  bare := W.bare

theorem continuumLimit {B : Upstream.ColorFrame g} {D : Published.WilsonData B C}
    {volumes : ℕ → ℕ} {T : Published.Hierarchy C} (L : Published.ContinuumLimit D volumes T) :
    Upstream.ContinuumLimit (latticeData D) volumes (ours T) where
  smeared := L.smeared
  reconstruction := reconstructed L.reconstruction
  vacuumSectors := L.vacuumSectors.elim fun P => ⟨stressData T, ⟨phases P⟩⟩
  adjoints := ⟨L.adjoints.covers, L.adjoints.respects⟩
  ope := ope L.ope
  trace := traceTest L.trace

theorem realizes_of_published {B : Upstream.ColorFrame g} {run : Published.Construction g}
    (h : run.Realizes B) : Upstream.Realizes run.family := by
  obtain ⟨tr, D, limits⟩ := h
  exact ⟨B, trajectory tr, latticeData D, fun p hp =>
    ⟨(run.refine p hp).indices, (run.refine p hp).increasing, ours (run.refine p hp).hierarchy,
      continuumLimit (limits p hp)⟩⟩

/-- **Fidelity.** The hypothesis follows from the published statement. -/
theorem upstreamExistence_of_published (h : Published.JointExistence) : UpstreamExistence := by
  intro g hg
  obtain ⟨_, run, hrun⟩ := h g hg
  exact ⟨run.family, realizes_of_published hrun⟩

/-- `su2_massGap` with the seed asked only of families that satisfy the transcribed published
statement. In `su2_massGap` it is asked of every family with `Realizes`; that class is at least
as large (`realizes_of_published`), so the seed hypothesis here is no stronger. -/
theorem su2_massGap_of_published (published : Published.JointExistence)
    (openSeed : ∀ (B : Upstream.ColorFrame Sanity.SU2) (run : Published.Construction Sanity.SU2),
      run.Realizes B → run.family.SeedAlongCouplings) : YangMillsMassGapFor Sanity.SU2 := by
  obtain ⟨B, run, h⟩ := published Sanity.SU2 Sanity.SU2_isSimple
  exact su2_massGap_of_family (realizes_of_published h) (openSeed B run h)

end YangMills.HypothesisReview
