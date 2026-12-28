import MassGap.GoalStrongFree

/-! # Proposed stronger goal, part 2: the clauses that `Existence.lean` left out

A PROPOSAL. Nothing here is part of the approved goal (`Goal.lean`).

`Existence.lean` restates part of `YangMills.jointExistence` of
`yang-mills-group/OpenAI-YM-20261104` at `c1bb5a5566b2bad9d593980d470439f815895317`
(Apache-2.0) and lists what it leaves out. This file restates what was left out. Only
definitions are copied; no upstream proof is used, and that repository was not built.

## How the text differs from upstream

Upstream's `Hierarchy` has the fields `stress` and `unitAtFour` and defines `centeredTrace`
from them; ours (vendored `ChallengeSpec.lean`, from the earlier release) has `centeredTrace`
as a field. As in `Existence.lean`, an upstream hierarchy is here a pair of our `T : Hierarchy C`
and `S : Upstream.StressData T`; `S.centered` is upstream's definition of `centeredTrace` as an
equation. So throughout:

* `T.stress`, `T.unitAtFour` are written `S.stress`, `S.unitAtFour`;
* `T.stressTrace` is written `stressTrace S`;
* `T.channelField` is written `T.actor` (the earlier name of the same field);
* `Hierarchy.ComplexTimes n`, `Hierarchy.SpatialPoints n` are written `Fin n → ℂ`,
  `Fin n → Space`; `YangMills.separated` is written `WilsonFamily.separated`;
* `WilsonData`, `AdjointOn` and `Phases` extend the partial structures of `Existence.lean`
  by the missing fields instead of repeating the fields already there.

Source files and what is taken from each:

| Upstream file (`lean/YangMills/`) | Here |
|---|---|
| `StressTensor.lean` | `Ward.*`, `shellCorrelation`, `translationFlux`, `rotationFlux`, `StressWardLaws` |
| `CorrelationHierarchy.lean` | `truncated`; `UnitLaws` = the three fields of `TraceTest` that we lack |
| `VacuumReconstruction.lean` | `TableLaws`, `lorentzMatrix`, `affineVelocity`, `ContinuedStress`, `Phases.continuedStress` |
| `OPECoefficientLaws.lean` | `singletonCoordinate`, `CoefficientLaws` (the two theorems there are not copied) |
| `PhysicalOPE/Tree.lean`, `PhysicalOPE/PowerTrees.lean` | `FusionTree.*`, `TestedDifference`, `PowerTreeExpansion` |
| `FieldMeasurements.lean` | `FixedFields.*` |
| `ShortDistance.lean` | `ShortDistance.*` |
| `LatticeFields.lean` | `RawSpace`, `GradedTokens`, `WilsonData.raw`, `AdjointOn.quotient`, `.unitProjects` |
| `FiniteVolume.lean` | `periodPatch`, `PeriodPointTable`, `periodValue`, `nodePosition`, `FixedPointReturns` |
| `Phases.lean` | `ObservablePhases.*` |

Not copied, because the final statement `Construction.Realizes` does not mention them:
`ScalingLimits.lean`, `LatticeSections.lean`, `MaxwellReference.lean`, `MatrixGauge.lean`, and
the separate theorem `perturbativeMatching` with its files. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Strong
open Function Filter Set MeasureTheory
open scoped Topology ContDiff BigOperators Classical Matrix.Norms.Frobenius

variable {g : GaugeGroup} {C : WilsonFamily g}

/-! ## The stress tensor and its Ward identities (`StressTensor.lean`) -/

namespace Ward
abbrev Rotation := ↥(Matrix.unitaryGroup Axis ℝ)
abbrev Generator := {A : Matrix Axis Axis ℝ // star A = -A}

/-- The ordinary orthogonal one-parameter subgroup with generator `A`. -/
def rotation (A : Generator) (t : ℝ) : Rotation :=
  ⟨NormedSpace.exp (t • A.val), by
    letI : NormedAlgebra ℚ (Matrix Axis Axis ℝ) := .restrictScalars ℚ ℝ _
    apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    change star (t • A.val) = -(t • A.val)
    rw [star_smul, star_trivial, A.property, smul_neg]⟩

def rotated {n : ℕ} (R : Rotation) (x : Points n) : Points n :=
  WithLp.toLp 2 fun i => Matrix.toEuclideanLin R.val (x i)

def prepend {n : ℕ} (y : Spacetime) (x : Points n) : Points (n + 1) :=
  WithLp.toLp 2 (Fin.cons y x.ofLp)

/-- A compact smooth cutoff locally equal to one at the first insertion;
all the other points lie outside its closed support. -/
def Window {n : ℕ} (x : Points (n + 1)) (χ : Spacetime → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ χ =ᶠ[𝓝 (x 0)] (fun _ => 1) ∧
  ∀ i : Fin n, x i.succ ∉ tsupport χ

def firstDerivative {n : ℕ} (a : Axis) (f : Points (n + 1) → ℂ) (x : Points (n + 1)) : ℂ :=
  fderiv ℝ f x (PiLp.single 2 0 (EuclideanSpace.single a 1))
end Ward

section Stress
variable {T : Hierarchy C} (S : Upstream.StressData T)

/-- Upstream `Hierarchy.stressTrace`: the Euclidean contraction of the Ward-normalized tensor. -/
def stressTrace : T.Field 4 := ∑ μ, S.stress μ μ

/-- The stress tensor is inserted at the integration variable `y`. -/
def shellCorrelation (s : Option T.Character) {n d : ℕ} (x : Points (n + 1))
    (v : T.Field d) (q : Fin n → T.Tag) (a b : Axis) (y : Spacetime) : ℂ :=
  T.correlation s (Fin.cons ⟨4, S.stress a b⟩ (Fin.cons ⟨d, v⟩ q)) (Ward.prepend y x)

def translationFlux (s : Option T.Character) {n d : ℕ} (x : Points (n + 1))
    (v : T.Field d) (q : Fin n → T.Tag) (χ : Spacetime → ℝ) (b : Axis) : ℂ :=
  - ∑ a : Axis, ∫ y : Spacetime,
    ((Maxwell.partialD a χ y : ℝ) : ℂ) * shellCorrelation S s x v q a b y

def rotationFlux (s : Option T.Character) {n d : ℕ} (x : Points (n + 1))
    (v : T.Field d) (q : Fin n → T.Tag) (χ : Spacetime → ℝ) (A : Ward.Generator) : ℂ :=
  - ∑ a : Axis, ∑ b : Axis, ∫ y : Spacetime,
    ((Maxwell.partialD a χ y * Matrix.toEuclideanLin A.val (y - x 0) b : ℝ) : ℂ) *
      shellCorrelation S s x v q a b y

/-- One action on local fields implements ordinary rotations of separated configurations.
The tensor whose flux gives the Ward identities is also the tensor used in the UV test. -/
structure StressWardLaws where
  derivative (d : ℕ) (a : Axis) : T.Field d →ₗ[ℂ] T.Field (d + 1)
  derivativeInsertion (s : Option T.Character) (d : ℕ) (a : Axis) (v : T.Field d)
      {n : ℕ} (x : Points (n + 1)) (hx : x ∈ WilsonFamily.separated (n + 1))
      (q : Fin n → T.Tag) :
    T.correlation s (Fin.cons ⟨d + 1, derivative d a v⟩ q) x =
      Ward.firstDerivative a (T.correlation s (Fin.cons ⟨d, v⟩ q)) x
  act (d : ℕ) : Ward.Rotation → (T.Field d ≃ₗ[ℂ] T.Field d)
  identity (d : ℕ) (v : T.Field d) : act d 1 v = v
  composition (d : ℕ) (R R' : Ward.Rotation) (v : T.Field d) :
    act d (R * R') v = act d R (act d R' v)
  continuous (d : ℕ) (v : T.Field d) : Continuous (fun R => act d R v)
  covariance (s : Option T.Character) (n : ℕ) (v : Fin n → T.Tag)
      (x : Points n) (hx : x ∈ WilsonFamily.separated n) (R : Ward.Rotation) :
    T.correlation s (fun i => ⟨(v i).1, act (v i).1 R (v i).2⟩) (Ward.rotated R x) =
      T.correlation s v x
  generator (d : ℕ) (A : Ward.Generator) : T.Field d →ₗ[ℂ] T.Field d
  infinitesimal (d : ℕ) (A : Ward.Generator) (v : T.Field d) :
    HasDerivAt (fun t => act d (Ward.rotation A t) v) (generator d A v) (0 : ℝ)
  symmetric (a b : Axis) : S.stress a b = S.stress b a
  divergence (b : Axis) : ∑ a : Axis, derivative 4 a (S.stress a b) = 0
  tensor (R : Ward.Rotation) (a b : Axis) :
    act 4 R (S.stress a b) =
      ∑ i : Axis, ∑ j : Axis, ((R.val i a * R.val j b : ℝ) : ℂ) • S.stress i j
  translation (s : Option T.Character) {n d : ℕ} (x : Points (n + 1))
      (hx : x ∈ WilsonFamily.separated (n + 1)) (v : T.Field d) (q : Fin n → T.Tag)
      (χ : Spacetime → ℝ) (window : Ward.Window x χ) (b : Axis) :
    translationFlux S s x v q χ b =
      Ward.firstDerivative b (T.correlation s (Fin.cons ⟨d, v⟩ q)) x
  rotation (s : Option T.Character) {n d : ℕ} (x : Points (n + 1))
      (hx : x ∈ WilsonFamily.separated (n + 1)) (v : T.Field d) (q : Fin n → T.Tag)
      (χ : Spacetime → ℝ) (window : Ward.Window x χ) (A : Ward.Generator) :
    rotationFlux S s x v q χ A = T.correlation s (Fin.cons ⟨d, generator d A v⟩ q) x

/-- The three fields of upstream's `TraceTest` (`CorrelationHierarchy.lean:178`) that the
vendored `TraceTest` lacks. They make the grade-four slot linear and `unitAtFour` the identity,
so that the vacuum subtraction in `centeredTrace` means what it says. -/
structure UnitLaws : Prop where
  /-- At fixed spectators the grade-four insertion is complex linear, so the tensor
  contraction and the vacuum subtraction are also read linearly in correlations. -/
  linearInsertion (s : Option T.Character) {n : ℕ} (x : Points (n+1))
      (_ : x ∈ WilsonFamily.separated (n+1)) (v : Fin n → T.Tag) :
    ∃ L : T.Field 4 →ₗ[ℂ] ℂ, ∀ a, L a = T.correlation s (Fin.cons ⟨4, a⟩ v) x
  /-- Inserting the identity deletes its slot on every separated Wilson or phase correlator. -/
  unitInsertion (s : Option T.Character) {n : ℕ} (x : Points (n+1))
      (hx : x ∈ WilsonFamily.separated (n+1)) (v : Fin n → T.Tag) :
    T.correlation s (Fin.cons ⟨4, S.unitAtFour⟩ v) x =
      T.correlation s v (WithLp.toLp 2 fun i : Fin n => x i.succ)
  /-- The selected Wightman field for this same unit acts as the identity on the common domain. -/
  unitOperator (f : YangMills.TestFunction) :
    T.theory.fields.field (T.toLabel 4 S.unitAtFour) f = (∫ x, f x) • LinearMap.id (R := ℂ)

end Stress

/-- Upstream `Hierarchy.truncatedWithSpectators`: the sum that `OperatorProductExpansion.remainder`
(vendored text) writes out in full. -/
def truncated (T : Hierarchy C) {I J : Type} [Fintype I] [Fintype J] (h : ℕ)
    (s : Option T.Character) (a : I → T.Tag) (x : I → Spacetime) (o : Spacetime)
    (b : J → T.Tag) (y : J → Spacetime) : ℂ :=
  ∑ j : Fin (h+1), ∑ i : T.Channel j.val, T.coefficient a j.val i x o *
    T.grouped s (fun _ : Unit => ⟨j.val, T.actor j.val i⟩) (fun _ => o) b y

/-! ## The filtered field space and the stress tensor in each phase
(`VacuumReconstruction.lean`) -/

section Reconstruction
variable {T : Hierarchy C} (S : Upstream.StressData T)

/-- The finite grades present a single filtered space of physical labels. Each
separated moment, in the Wilson mixture and at each character, is multilinear
on that space. In particular its value is independent of the presenting grades. -/
structure TableLaws : Prop where
  filtration : Monotone (fun d => LinearMap.range (T.toLabel d))
  unitInGrade (d : ℕ) : T.toLabel 4 S.unitAtFour ∈ LinearMap.range (T.toLabel d)
  multilinear (s : Option T.Character) (n : ℕ) (x : Points n)
      (separated : x ∈ WilsonFamily.separated n) :
    ∃ moment : MultilinearMap ℂ (fun _ : Fin n => T.labels.carrier) ℂ,
      ∀ v : Fin n → T.Tag, T.correlation s v x =
        moment (fun i => T.toLabel (v i).1 (v i).2)
  empty (s : Option T.Character) (v : Fin 0 → T.Tag) (x : Points 0) :
    T.correlation s v x = 1
  unit (s : Option T.Character) {n : ℕ} (v : Fin (n+1) → T.Tag)
      (x : Points (n+1)) (separated : x ∈ WilsonFamily.separated (n+1))
      (k : Fin (n+1)) (hk : T.toLabel (v k).1 (v k).2 = T.toLabel 4 S.unitAtFour) :
    T.correlation s v x = T.correlation s (v ∘ k.succAbove)
      (WithLp.toLp 2 (x.ofLp ∘ k.succAbove))

def lorentzMatrix (p : ProperLorentz) : Matrix Axis Axis ℝ :=
  fun a b => p.val.val (EuclideanSpace.single b 1) a

def affineVelocity (t : Spacetime) (V : Matrix Axis Axis ℝ) (x : Spacetime) (a : Axis) : ℝ :=
  t a + ∑ j, V a j * x j

/-- The continued grade-four stress implements the infinitesimal action of the
phase's Poincaré representation on its common field domain at finite cutoff.
(`Upstream.minkowskiStress` is upstream's `minkowskiStress`: with time last, the native
Minkowski stress is −ζₐζᵦ times the Euclidean Ward tensor.) -/
structure ContinuedStress {H : HilbertSpace} (A : WightmanTheory H T.labels) : Prop where
  symmetric (a b : Axis) :
    A.fields.field (Upstream.minkowskiStress S a b) =
      A.fields.field (Upstream.minkowskiStress S b a)
  tensor (p : A.poincare.Symmetry) (a b : Axis) :
    A.poincare.onLabels p (Upstream.minkowskiStress S a b) =
      ∑ i, ∑ j, (((lorentzMatrix (A.poincare.coordinates p).1 i a *
        lorentzMatrix (A.poincare.coordinates p).1 j b : ℝ) : ℂ)) •
          Upstream.minkowskiStress S i j
  conserved (b : Axis) (m : TestFunction) :
    ∃ dm : Axis → TestFunction,
      (∀ a x, dm a x = -Maxwell.partialD a (fun y => m y) x) ∧
      ∑ a, ((if a = timeAxis then 1 else -1 : ℝ) : ℂ) •
        A.fields.field (Upstream.minkowskiStress S a b) (dm a) = 0
  implements (d : ℕ) (B : T.Field d) (γ : ℝ → ProperLorentz) (h0 : (γ 0).val = 1)
      (V : Matrix Axis Axis ℝ) (hV : HasDerivAt (fun τ => lorentzMatrix (γ τ)) V 0)
      (t : Spacetime) :
    ∃ W : ℝ → T.Field d, ∃ Wdot : T.Field d,
      (∀ τ, T.toLabel d (W τ) =
        A.poincare.onLabels (A.poincare.coordinates.symm (γ τ, 0)) (T.toLabel d B)) ∧
      HasDerivAt W Wdot 0 ∧
      ∀ (X : Set Spacetime), IsCompact X →
      ∀ (f : SchwartzMap ℝ ℂ), HasCompactSupport ⇑f →
        (∀ τ, ((f τ).re : ℂ) = f τ) → (∫ τ, f τ) = 1 →
      ∀ (c : SchwartzMap Space ℂ), HasCompactSupport ⇑c →
        (∃ o : Space, ∃ R : ℝ, 0 < R ∧ EqOn ⇑c (fun _ => 1) (Metric.ball o R) ∧
          ∀ x : Spacetime, time x ∈ tsupport f → spatial x ∉ Metric.ball o R →
            ∀ z ∈ X, x - z ∈ spacelike) →
        ∀ (m : TestFunction), tsupport m ⊆ X →
        ∃ J D : Axis → TestFunction,
          (∀ a x, J a x = (affineVelocity t V x a : ℂ) * (c (spatial x) * f (time x))) ∧
          (∀ a x, D a x = -Maxwell.partialD a (fun y => (affineVelocity t V y a : ℂ) * m y) x) ∧
          let charge := ∑ b, A.fields.field (Upstream.minkowskiStress S timeAxis b) (J b)
          let field := A.fields.field (T.toLabel d B) m
          Complex.I • (charge.comp field - field.comp charge) =
            A.fields.field (T.toLabel d Wdot) m +
              ∑ a, A.fields.field (T.toLabel d B) (D a)

/-- Upstream `Reconstruction.Phases` in full: `Upstream.Phases` and the field it leaves out. -/
structure Phases extends Upstream.Phases T S where
  continuedStress (i : T.Character) : ContinuedStress S (phaseTheory i).2

end Reconstruction

/-! ## Laws of the OPE coefficients (`OPECoefficientLaws.lean`) -/

section Coefficients
variable {T : Hierarchy C} (S : Upstream.StressData T)

/-- The one-field OPE at its own center reads the coordinates of that field. -/
def singletonCoordinate (T : Hierarchy C) (a : T.Tag) (w : ℕ) (channel : T.Channel w) : ℂ :=
  T.coefficient (fun _ : Unit => a) w channel (fun _ => 0) 0

/-- Channels have dual coordinates on the physical fields. Inserting the unit
in any shrinking, eventually distinct configuration preserves the coefficients,
including when a pair approaches much faster than the diameter. -/
structure CoefficientLaws : Prop where
  multilinear {I : Type} [Fintype I] (d : I → ℕ) (w : ℕ) (c : T.Channel w)
      (x : I → Spacetime) (o : Spacetime) :
    ∃ form : MultilinearMap ℂ (fun i => T.Field (d i)) ℂ,
      ∀ v, T.coefficient (fun i => ⟨d i, v i⟩) w c x o = form v
  sameInputs {I J : Type} [Fintype I] [Fintype J] (slots : J ≃ I)
      (a : I → T.Tag) (b : J → T.Tag) (x : I → Spacetime) (o shift : Spacetime)
      (same : ∀ j, T.toLabel (b j).1 (b j).2 = T.toLabel (a (slots j)).1 (a (slots j)).2)
      (w : ℕ) (c : T.Channel w) :
    T.coefficient b w c (fun j => x (slots j) + shift) (o + shift) = T.coefficient a w c x o
  dual (w : ℕ) (i j : T.Channel w) :
    singletonCoordinate T ⟨w, T.actor w i⟩ w j = if i = j then 1 else 0
  otherDegree (d w : ℕ) (different : w ≠ d) (i : T.Channel d) (j : T.Channel w) :
    singletonCoordinate T ⟨d, T.actor d i⟩ w j = 0
  complete (h : ℕ) (v : T.Field h) :
    (∑ d : Fin (h + 1), ∑ c : T.Channel d.val,
      singletonCoordinate T ⟨h, v⟩ d.val c • T.toLabel d.val (T.actor d.val c)) = T.toLabel h v
  deleteUnit {I A : Type} [Fintype I] (f : Filter A) (a : I → T.Tag)
      (x : A → (Unit ⊕ I) → Spacetime) (o : A → Spacetime)
      (shrinks : Tendsto (fun t i => x t i - o t) f (𝓝 0))
      (distinct : ∀ᶠ t in f, Injective (x t)) (w : ℕ) (c : T.Channel w) :
    ∀ᶠ t in f, T.coefficient (Sum.elim (fun _ => ⟨4, S.unitAtFour⟩) a) w c (x t) (o t) =
      T.coefficient a w c (x t ∘ Sum.inr) (o t)

end Coefficients

/-! ## Fusion on finite trees (`PhysicalOPE/Tree.lean`, `PhysicalOPE/PowerTrees.lean`) -/

/-- A finite rooted tree with labelled leaves. Vertex 0 is the root, the other
internal vertices are numbered by `Fin branches`. -/
structure FusionTree where
  leaves : ℕ
  branches : ℕ
  parent : Fin (branches+1) → Fin (branches+1)
  attachLeaf : Fin leaves → Fin (branches+1)
  rootFixed : parent 0 = 0
  reachesRoot (v) : ∃ n : ℕ, parent^[n] v = 0

namespace FusionTree
variable (t : FusionTree)

abbrev Vertex := Fin (t.branches+1)
abbrev Child (v : t.Vertex) := {u : Fin t.leaves ⊕ Fin t.branches //
  Sum.elim t.attachLeaf (fun i : Fin t.branches => t.parent i.succ) u = v}

noncomputable instance childFinite (v : t.Vertex) : Fintype (t.Child v) :=
  Fintype.ofFinite _

def ratio (s : t.Vertex → ℝ) (i : Fin t.branches) : ℝ := s i.succ / s (t.parent i.succ)

def positions {v : t.Vertex} (x : Fin t.leaves → Spacetime) (z : t.Vertex → Spacetime)
    (u : t.Child v) : Spacetime :=
  Sum.elim x (fun i : Fin t.branches => z i.succ) u.val

section
variable (T : Hierarchy C)

def leafWeight (a : Fin t.leaves → T.Tag) (v : t.Vertex) : ℝ :=
  ∑ i : Fin t.leaves, if ∃ n : ℕ, t.parent^[n] (t.attachLeaf i) = v then ((a i).1 : ℝ) else 0

def cutoffGain (D : Fin t.branches → ℕ) (s : t.Vertex → ℝ) : ℝ :=
  ∑ i : Fin t.branches, (t.ratio s i)^(D i + 1)

abbrev Selection (D : Fin t.branches → ℕ) :=
  (v : Fin t.branches) → Σ j : Fin (D v + 1), T.Channel j.val

def vertexChannel {D : Fin t.branches → ℕ} (u : t.Selection T D)
    (w : ℕ) (c : T.Channel w) : t.Vertex → Σ j, T.Channel j :=
  Fin.cases ⟨w, c⟩ fun i => ⟨(u i).1.val, (u i).2⟩

def childField {D : Fin t.branches → ℕ} (a : Fin t.leaves → T.Tag)
    (u : t.Selection T D) {v : t.Vertex} (p : t.Child v) : T.Tag :=
  Sum.elim a (fun i : Fin t.branches => ⟨(u i).1.val, T.actor _ (u i).2⟩) p.val

/-- Finite contraction of the actual coefficient at each vertex. Truncating a
child changes neither its center nor the locations of the other inputs. -/
def iterated (a : Fin t.leaves → T.Tag) (x : Fin t.leaves → Spacetime)
    (z : t.Vertex → Spacetime) (D : Fin t.branches → ℕ) (w : ℕ) (c : T.Channel w) : ℂ :=
  ∑ u : t.Selection T D, ∏ v : t.Vertex,
    let channel := t.vertexChannel T u w c v
    T.coefficient (t.childField T a u (v := v)) channel.1 channel.2 (t.positions x z) (z v)
end

abbrev Node := Fin t.leaves ⊕ t.Vertex

def location (x : Fin t.leaves → Spacetime) (z : t.Vertex → Spacetime) : t.Node → Spacetime :=
  Sum.elim x z

def below (u : t.Node) (v : t.Vertex) : Prop :=
  ∃ n : ℕ, t.parent^[n] (Sum.elim t.attachLeaf id u) = v

def inChild {v : t.Vertex} (p : t.Child v) (u : t.Node) : Prop :=
  Sum.elim (fun i => u = .inl i) (fun j : Fin t.branches => t.below u j.succ) p.val

/-- Each subtree fits in its parent's ball. Distinct child subtrees are separated
at the parent scale, including their leaf positions and internal centers. -/
def separatedAt (r M η : ℝ) (s : t.Vertex → ℝ) (x : Fin t.leaves → Spacetime)
    (z : t.Vertex → Spacetime) : Prop :=
  s 0 = r ∧ (∀ v, 0 < s v) ∧ (∀ i : Fin t.branches, s i.succ ≤ s (t.parent i.succ)) ∧
  ∀ v, (∀ u, t.below u v → ‖t.location x z u - z v‖ ≤ M * s v) ∧
    ∀ p q : t.Child v, p ≠ q → ∀ u w, t.inChild p u → t.inChild q w →
      η * s v ≤ ‖t.location x z u - t.location x z w‖

def clearOf {J : Type} (x : Fin t.leaves → Spacetime) (z : t.Vertex → Spacetime)
    (y : J → Spacetime) (δ : ℝ) : Prop :=
  (∀ u j, δ ≤ ‖t.location x z u - y j‖) ∧ ∀ i j : J, i ≠ j → δ ≤ ‖y i - y j‖

/-- The engineering power and the loss at the root and at every child/parent ratio. -/
def powerBound (T : Hierarchy C) (out ε : ℝ) (a : Fin t.leaves → T.Tag) (s : t.Vertex → ℝ) : ℝ :=
  s 0 ^ (out - T.weight a - ε) *
    ∏ i : Fin t.branches, t.ratio s i ^ (-t.leafWeight T a i.succ - ε)

end FusionTree

/-- Test two functions against every integrable complex weight, with a uniform bound
on the error. Point masses recover the pointwise estimates. -/
structure TestedDifference {X : Type} [MeasurableSpace X] (μ : Measure X)
    (q first second : X → ℂ) (bound : ℝ) : Prop where
  firstIntegrable : Integrable (fun i => q i * first i) μ
  secondIntegrable : Integrable (fun i => q i * second i) μ
  error : ‖(∫ i, q i * first i ∂μ) - ∫ i, q i * second i ∂μ‖ ≤ (∫ i, ‖q i‖ ∂μ) * bound

/-- All internal cutoffs are fixed before the outer radius tends to zero. Positions,
centers and spectator fields are read from the selected continuum hierarchy. -/
structure PowerTreeExpansion (T : Hierarchy C) : Prop where
  coefficients (t : FusionTree) (a : Fin t.leaves → T.Tag) (D : Fin t.branches → ℕ)
      (w : ℕ) (c : T.Channel w) (M η ε : ℝ) (hM : 0 ≤ M) (hη : 0 < η) (hε : 0 < ε)
      (X : Type) [MeasurableSpace X] :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (s : t.Vertex → ℝ) (μ : Measure X) (q : X → ℂ),
      Integrable q μ → ∀ (x : X → Fin t.leaves → Spacetime) (z : X → t.Vertex → Spacetime),
      AEMeasurable x μ → AEMeasurable z μ →
      (∀ᵐ i ∂μ, q i ≠ 0 → t.separatedAt r M η s (x i) (z i)) →
      let flat := fun i => T.coefficient a w c (x i) (z i 0)
      let nested := fun i => t.iterated T a (x i) (z i) D w c
      let bound := t.powerBound T w ε a s
      ‖∫ i, q i * flat i ∂μ‖ ≤ (∫ i, ‖q i‖ ∂μ) * bound ∧
        TestedDifference μ q flat nested (bound * t.cutoffGain D s)
  spectators (t : FusionTree) (a : Fin t.leaves → T.Tag) {J : Type} [Fintype J]
      (b : J → T.Tag) (h : ℕ) (M η ε δ : ℝ) (hM : 0 ≤ M) (hη : 0 < η)
      (hε : 0 < ε) (hδ : 0 < δ) (X : Type) [MeasurableSpace X] :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (s : t.Vertex → ℝ) (μ : Measure X) (q : X → ℂ),
      Integrable q μ → ∀ (x : X → Fin t.leaves → Spacetime) (z : X → t.Vertex → Spacetime)
      (y : X → J → Spacetime), AEMeasurable x μ → AEMeasurable z μ → AEMeasurable y μ →
      (∀ᵐ i ∂μ, q i ≠ 0 → t.separatedAt r M η s (x i) (z i) ∧ t.clearOf (x i) (z i) (y i) δ) →
      ∀ phase : Option (X → T.Character), (∀ χ ∈ phase, AEMeasurable χ μ) →
        TestedDifference μ q (fun i => T.grouped (phase.map (· i)) a (x i) b (y i))
          (fun i => truncated T h (phase.map (· i)) a (x i) (z i 0) b (y i))
          (t.powerBound T ((h : ℝ) + 1) ε a s)

/-! ## Free fields against physical fields (`FieldMeasurements.lean`) -/

namespace FixedFields
variable (B : Maxwell.Reference g) (T : Hierarchy C)

/-- Each free derivative is determined by differentiating the independently
specified Wick moments with arbitrary separated spectators. -/
def WickDerivative {d : ℕ} (j : Axis) (v : B.sector d) (w : B.sector (d+1)) : Prop :=
  ∀ (n : ℕ) (q : Fin n → Σ e, B.sector e) (x : Points (n+1)), x ∈ WilsonFamily.separated _ →
    B.moment x (Fin.cons w.val (fun i => (q i).2.val)) =
      Ward.firstDerivative j (fun y => B.moment y (Fin.cons v.val (fun i => (q i).2.val))) x

/-- All sufficiently small positive radii, including those between the Maxwell
scales. Fields and their engineering degrees are fixed before taking the limit. -/
def PhaseBound : Prop :=
  ∀ (n : ℕ) (a : Fin n → T.Tag) (K : Set (Points n)), IsCompact K →
    K ⊆ WilsonFamily.separated n →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x ∈ K, ∀ s t : Option T.Character,
      ‖r ^ (∑ i, (a i).1) • (T.correlation s a (r • x) - T.correlation t a (r • x))‖ ≤ 2 * r ^ (1-δ)

structure Probe where
  n : ℕ
  spectators : Fin n → Σ e, B.sector e
  point : Points (n+1)
  separated : point ∈ WilsonFamily.separated (n+1)

/-- Leading one-insertion measurements using a finite family of free probes
per degree suffice to identify a prescribed physical column. -/
def Separates (d : ℕ) (probes : Finset (Probe B)) : Prop :=
  ∀ v w : B.sector d, (∀ p ∈ probes, B.moment p.point (Fin.cons v.val (fun i => (p.spectators i).2.val)) =
    B.moment p.point (Fin.cons w.val (fun i => (p.spectators i).2.val))) → v = w

end FixedFields

/-! ## The short-distance limit (`ShortDistance.lean`) -/

namespace ShortDistance
open FixedFields
variable (B : Maxwell.Reference g) {T : Hierarchy C} (S : Upstream.StressData T)

/-- Coordinates for the free and physical fields through each engineering dimension. -/
abbrev Frame (B : Maxwell.Reference g) (T : Hierarchy C) :=
  (d : ℕ) → B.sector d ≃ₗ[ℂ] T.Field d

structure Coordinates (B : Maxwell.Reference g) (T : Hierarchy C) where
  radius : ℕ → ℝ
  positive (k : ℕ) : 0 < radius k
  decreasing : StrictAnti radius
  tendsToZero : Tendsto radius atTop (𝓝 0)
  frame : ℝ → Frame B T

/-- The same frame as a function of the sampling index. -/
abbrev Coordinates.sample {B : Maxwell.Reference g} {T : Hierarchy C} (X : Coordinates B T)
    (k : ℕ) := X.frame (X.radius k)

/-- Compare a sequence of physical fields to a free field in one fixed norm. -/
def Aligned (frame : ℕ → Frame B T) (d : ℕ) (u : ℕ → T.Field d) (v : B.sector d) : Prop :=
  Tendsto (fun k => frame 0 d ((frame k d).symm (u k))) atTop (𝓝 (frame 0 d v))

def engineering (T : Hierarchy C) (radius : ℕ → ℝ) (d : ℕ) (a : T.Field d) (k : ℕ) : T.Field d :=
  ((radius k ^ d : ℝ) : ℂ) • a

def Detects (radius : ℕ → ℝ) (frame : ℕ → Frame B T) : Prop :=
  ∀ d : ℕ, ∃ probes : Finset (Probe B), Separates B d probes ∧ ∀ (u : ℕ → T.Field d) (v : B.sector d),
    (∀ p ∈ probes, Tendsto (fun k => T.correlation none
      (Fin.cons (α := fun _ : Fin (p.n+1) => T.Tag) ⟨d,u k⟩
        (fun i => ⟨(p.spectators i).1,frame k _ (p.spectators i).2⟩)) (radius k • p.point))
      atTop (𝓝 (B.moment p.point (Fin.cons v.val (fun i => (p.spectators i).2.val))))) →
    Aligned B frame d u v

/-- Phase control, operator identification and convergence of aligned insertions at the sampling radii. -/
structure FixedFieldLaws (radius : ℕ → ℝ) (frame : ℕ → Frame B T) : Prop where
  phaseBound : PhaseBound T
  phaseDerivatives (n j : ℕ) (a : Fin n → T.Tag) (r : ℕ → ℝ) (hr : ∀ k, 0 < r k)
      (shrinks : Tendsto r atTop (𝓝 0)) (K : Set (Points n)) (compact : IsCompact K)
      (separated : K ⊆ WilsonFamily.separated n) (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ K, ∀ s t : Option T.Character,
      ‖iteratedFDeriv ℝ j ((fun z => r k ^ (∑ i, (a i).1) • T.correlation s a (r k • z)) -
        (fun z => r k ^ (∑ i, (a i).1) • T.correlation t a (r k • z))) x‖ ≤ ε
  unit : ∃ (u : T.Field 0) (v : B.sector 0), T.toLabel 0 u = T.toLabel 4 S.unitAtFour ∧
    v.val = 1 ∧ Aligned B frame 0 (engineering T radius 0 u) v
  stress (i j : Axis) : Aligned B frame 4 (engineering T radius 4 (S.stress i j)) (B.stress i j)
  derivatives : ∃ W : StressWardLaws S, ∀ (d : ℕ) (j : Axis) (a : T.Field d) (v : B.sector d),
    Aligned B frame d (engineering T radius d a) v →
    ∃ w : B.sector (d+1), WickDerivative B j v w ∧
      Aligned B frame (d+1) (engineering T radius (d+1) (W.derivative d j a)) w
  finiteReadings : Detects B radius frame
  limit (n : ℕ) (d : Fin n → ℕ) (u : ℕ → (i : Fin n) → T.Field (d i)) (v : (i : Fin n) → B.sector (d i)) :
    (∀ i, Aligned B frame (d i) (fun k => u k i) (v i)) →
    ∀ (K : Set (Points n)), IsCompact K → K ⊆ WilsonFamily.separated n → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, ∀ x ∈ K, ∀ s : Option T.Character,
        ‖T.correlation s (fun i => ⟨d i,u k i⟩) (radius k • x) - B.moment x (fun i => (v i).val)‖ ≤ ε

/-- A row ignores lower degrees if it vanishes on any representative of a
physical field already present at a lower cutoff. -/
def KillsBelow (T : Hierarchy C) {d : ℕ} (e : ℕ) (φ : T.Field d →L[ℂ] ℂ) : Prop :=
  ∀ k < e, ∀ (u : T.Field k) (v : T.Field d), T.toLabel d v = T.toLabel k u → φ v = 0

/-- Bounds in fixed coordinates, uniform on the unit ball at each cutoff.
The forward exponent uses the first physical degree seen by the row. The
inverse exponent applies to the whole space through degree d. -/
structure FrameBounds (reference : Frame B T) (J : ℝ → Frame B T) : Prop where
  forward (d e : ℕ) (degree : e ≤ d) (φ : T.Field d →L[ℂ] ℂ) (lower : KillsBelow T e φ)
      (δ : ℝ) (pos : 0 < δ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ u : T.Field d,
        ‖φ (J r d ((reference d).symm u))‖ ≤ A * r ^ ((e : ℝ) - δ) * ‖u‖
  inverse (d : ℕ) (δ : ℝ) (pos : 0 < δ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ u : T.Field d,
      ‖reference d ((J r d).symm u)‖ ≤ A * r ^ (-(d : ℝ) - δ) * ‖u‖

/-- The component in a marked slot is the same physical Ward field at every radius.
Only its engineering factor and the arguments of the correlation vary. -/
def MixedMomentBound (r : ℝ) (frame : Frame B T) {n : ℕ} (j : ℕ)
    (fields : Fin n → Σ d, B.sector d) (marked : Fin n → Bool)
    (components : Fin n → Axis × Axis) (K : Set (Points n)) (ε : ℝ)
    (phase : Option T.Character) : Prop :=
  let physical (i : Fin n) : T.Tag :=
    if marked i then
      ⟨4, ((r ^ 4 : ℝ) : ℂ) • S.stress (components i).1 (components i).2⟩
    else
      ⟨(fields i).1, frame _ (fields i).2⟩
  let wick (i : Fin n) : B.toCoordinates.Pol :=
    if marked i then (B.stress (components i).1 (components i).2).val else (fields i).2.val
  ∀ x ∈ K,
    ‖iteratedFDeriv ℝ j (fun z => T.correlation phase physical (r • z)) x -
      iteratedFDeriv ℝ j (fun z => B.moment z wick) x‖ ≤ ε

/-- The ultraviolet behavior of a single hierarchy in every vacuum sector. -/
structure MaxwellLimit (X : Coordinates B T) : Prop where
  fixedFields : FixedFieldLaws B S X.radius X.sample
  normalization : FrameBounds B (X.frame (X.radius 0)) X.frame
  stress (a b : Axis) :
    Tendsto (fun r : ℝ => X.frame (X.radius 0) 4 ((X.frame r 4).symm (((r ^ 4 : ℝ) : ℂ) • S.stress a b)))
      (𝓝[>] 0) (𝓝 (X.frame (X.radius 0) 4 (B.stress a b)))
  mixed (n j : ℕ) (fields : Fin n → Σ d, B.sector d) (marked : Fin n → Bool)
      (components : Fin n → Axis × Axis) (K : Set (Points n)) (compact : IsCompact K)
      (separated : K ⊆ WilsonFamily.separated n) (ε : ℝ) (positive : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ s : Option T.Character,
      MixedMomentBound B S r (X.frame r) j fields marked components K ε s

end ShortDistance

/-! ## The lattice data (`LatticeFields.lean`) -/

/-- The finite raw coefficient space is fixed separately for each engineering cap. -/
abbrev RawSpace (width : ℕ) := Fin width → ℂ

/-- A common presentation of the microscopic insertions, including the finite-volume
unit. Its coordinate maps are chosen before the requested volume sequences. -/
structure GradedTokens (C : WilsonFamily g) (conjugate starToken : C.Token → C.Token) where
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

/-- Upstream `WilsonData` in full: `Upstream.LatticeData` for the color frame of the reference,
and the field `raw` that it leaves out. `Upstream.oneLoop B.frame` unfolds to upstream's
`wilsonOneLoop B`. -/
structure WilsonData (B : Maxwell.Reference g) (C : WilsonFamily g) extends
    Upstream.LatticeData B.frame C where
  raw : GradedTokens C conjugate starToken

/-- Upstream `WilsonData.AdjointOn` in full: `Upstream.AdjointOn` and the two fields it leaves
out. Every physical field at each grade comes from a microscopic token. -/
structure AdjointOn {B : Maxwell.Reference g} (D : WilsonData B C) {T : Hierarchy C}
    (S : Upstream.StressData T) : Prop extends Upstream.AdjointOn D.toLatticeData T where
  quotient (d : ℕ) : ∃ π : RawSpace (D.raw.width d) →ₗ[ℂ] T.Field d,
    ∀ v, T.project (D.raw.token ⟨d,v⟩) = ⟨d,π v⟩
  unitProjects : T.project (D.raw.token ⟨4,D.raw.unit⟩) = ⟨4,S.unitAtFour⟩

/-! ## Point values at a fixed physical period (`FiniteVolume.lean`) -/

/-- Joint configurations strictly inside the displayed period. -/
def periodPatch (C : WilsonFamily g) (m n : ℕ) : Set (Points n) :=
  {z | z ∈ WilsonFamily.separated n ∧ ∀ i a,
    -((C.period m).val / (2 : ℝ)) < z i a ∧ z i a < (C.period m).val / (2 : ℝ)}

abbrev PeriodPointTable (C : WilsonFamily g) :=
  (m : ℕ) → {n : ℕ} → (Fin n → C.Token) → periodPatch C m n → ℂ

/-- Extension by zero is only a convention for integrating suitable tests. -/
def periodValue {C : WilsonFamily g} (F : PeriodPointTable C) (m : ℕ) {n : ℕ}
    (v : Fin n → C.Token) (z : Points n) : ℂ := by
  classical
  exact if hz : z ∈ periodPatch C m n then F m v ⟨z, hz⟩ else 0

def nodePosition (C : WilsonFamily g) (N m : ℕ) {n : ℕ}
    (x : Fin n → Site (C.period m * C.denominator N)) : Points n :=
  WithLp.toLp 2 fun i => C.place N m (x i)

structure FixedPointReturns (C : WilsonFamily g) (F : PeriodPointTable C) : Prop where
  regular (m n : ℕ) (v : Fin n → C.Token) : Continuous (F m v)
  tested (m n : ℕ) (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n)
      (suitable : C.suitable m t) :
    Tendsto (fun N => C.smear N m v t) atTop (𝓝 (∫ z, t z * periodValue F m v z))
  fixedPeriod (m n : ℕ) (v : Fin n → C.Token) (K : Set (Points n))
      (compact : IsCompact K) (inside : K ⊆ periodPatch C m n) (ε : ℝ) (positive : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ z ∈ K, ∀ x : Fin n → Site (C.period m * C.denominator N),
        dist (nodePosition C N m x) z < δ →
        dist (C.finiteMoment N m v x) (periodValue F m v z) < ε

/-! ## The phases are read off the lattice limit (`Phases.lean`) -/

namespace ObservablePhases
variable {B : Maxwell.Reference g}

abbrev Word (C : WilsonFamily g) := List (Spacetime × C.Token)

/-- Every finite list of pairwise distinct insertion sites, including the empty list. -/
abbrev SeparatedWord (C : WilsonFamily g) := {w : Word C // (w.map Prod.fst).Nodup}

/-- Read the microscopic tokens in the public hierarchy. -/
def read (T : Hierarchy C) (s : Option T.Character) (w : Word C) : ℂ :=
  T.correlation s (fun i : Fin w.length => T.project (w.get i).2)
    (WithLp.toLp 2 (fun i : Fin w.length => (w.get i).1))

def signature (T : Hierarchy C) (χ : T.Character) (w : SeparatedWord C) : ℂ :=
  read T (some χ) w.val

/-- The OS adjoint reverses the word and reflects both the sites and the tokens. -/
def reflected (D : WilsonData B C) (w : Word C) : Word C :=
  w.reverse.map fun p =>
    (WithLp.toLp 2 (fun a => if a = timeAxis then -p.1 a else p.1 a), D.starToken p.2)

/-- At gap n shift every site of cluster j by j*n in the positive Euclidean time
direction; take its genuine OS adjoint first if requested. -/
def train (D : WilsonData B C) {k : ℕ} (w : Fin k → SeparatedWord C)
    (adjoint : Fin k → Bool) (n : ℕ) : Word C :=
  (List.ofFn fun j : Fin k =>
    let v := if adjoint j then reflected D (w j).val else (w j).val
    let shift : Spacetime := EuclideanSpace.single timeAxis ((j.val : ℝ) * (n : ℝ))
    v.map fun p => (p.1 + shift, p.2)).flatten

/-- The measured characters of this Wilson hierarchy. The unselected reading of
one translated whole word fixes every joint moment of the phase readings and
their conjugates. The mesh and volume limits precede this separation limit. -/
structure Law (D : WilsonData B C) (T : Hierarchy C) : Prop where
  separates : Function.Injective (signature T)
  trains (k : ℕ) (w : Fin k → SeparatedWord C) (adjoint : Fin k → Bool) :
    Tendsto (fun n : ℕ => read T none (train D w adjoint n)) atTop
      (𝓝 (∫ χ, ∏ j, if adjoint j then star (signature T χ (w j))
                     else signature T χ (w j) ∂T.phaseMeasure))

end ObservablePhases

end YangMills.Strong
