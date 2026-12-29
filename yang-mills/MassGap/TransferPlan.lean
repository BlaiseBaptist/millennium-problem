import MassGap.Reduction

/-! # The architecture of `BoxTransfer`

`BoxTransfer` is split into the interfaces below. Each is a `Prop` about the objects of
`ChallengeSpec.lean` and `BoxTest.lean`. **None of the `Prop`s N, O, P, M, R, L is proved
here.** What is proved:

* `physicalGap_of_box`, `clusteringLimit`: the parts of the chain that need no new input (the
  physical units of O, and all of Q);
* `boxTransferWithLaws_of_pieces`: N, O, P, M, R, L imply `BoxTransferWithLaws`, which is
  `BoxTransfer` for constructions satisfying the named extra hypotheses `ConstructionLaws`;
* `boxTransfer_of_pieces`: they imply `BoxTransfer` itself if also `LawsFromProperties`;
* `not_lawsFromProperties`: but `LawsFromProperties` is **false** as soon as one passing box
  has a continuum limit. `Properties` does not constrain the unselected phases enough;
* `gap_of_sector_of_boxTransfer`: `BoxTransfer` as stated would force a gap in every Wightman
  theory that has the short-distance data of the limit, however unrelated to the lattice;
* `exists_noncovariant_insertions`: `WilsonRegularity` and `Properties` do not give
  translation covariance of the insertions, which P needs.

So the usable target is `BoxTransferWithLaws`, together with a construction input that also
supplies the laws (`existenceAndMassGap_of_plan`). `TransferPlan.md` compares this with the
bridge of JoseClaudioSJr.

Sources: `timeMirror`, `timeMirrorLinks`, `TokenLaws` and `PhaseContinuation` restate
definitions of `yang-mills-group/OpenAI-YM-20261104` at `c1bb5a55` (Apache-2.0). The block maps
and the smoothness proofs for `pairTest` are adapted from `bridge/SeedBridge/HB114Psi.lean` of
`JoseClaudioSJr/yang-mills-mass-gap-lean` at `2c29c746` (MIT). -/

noncomputable section
namespace YangMills
open MeasureTheory Filter Set Function TopologicalSpace
open scoped Topology InnerProductSpace ContDiff

/-! ## Reflected pairs of words and tests -/

/-- Euclidean time reflection. -/
def mirror (x : Spacetime) : Spacetime :=
  WithLp.toLp 2 fun a => if a = timeAxis then -x a else x a

def leftBlock {n : ℕ} (z : Points (n + n)) : Points n :=
  WithLp.toLp 2 fun i => z (Fin.castAdd n i)

def rightBlock {n : ℕ} (z : Points (n + n)) : Points n :=
  WithLp.toLp 2 fun i => z (Fin.natAdd n i)

/-- Reverse the order of the points and reflect each in time. -/
def reflectBlock {n : ℕ} (y : Points n) : Points n :=
  WithLp.toLp 2 fun i => mirror (y (Fin.rev i))

/-- Move every point back in time by `s`. -/
def shiftBlock {n : ℕ} (s : ℝ) (y : Points n) : Points n :=
  WithLp.toLp 2 fun i => y i - EuclideanSpace.single timeAxis s

def joinBlocks {n : ℕ} (u v : Points n) : Points (n + n) :=
  WithLp.toLp 2 (Fin.append u.ofLp v.ofLp)

/-- `(Θf ⊗ τ_s f)(z)`: the test paired with its own reflection at time distance `s`. -/
def pairFun {n : ℕ} (f : Points n → ℂ) (s : ℝ) (z : Points (n + n)) : ℂ :=
  star (f (reflectBlock (leftBlock z))) * f (shiftBlock s (rightBlock z))

/-- The support has strictly positive, strictly increasing times. -/
def PosTime {n : ℕ} (f : WilsonFamily.SeparatedTest n) : Prop :=
  ∀ x ∈ tsupport f, (∀ i, 0 < time (x i)) ∧ StrictMono fun i => time (x i)

/-- The word `(⋆vₙ, …, ⋆v₁, v₁, …, vₙ)`. -/
def pairTokens {α : Type} {n : ℕ} (star : α → α) (v : Fin n → α) : Fin (n + n) → α :=
  Fin.append (fun i => star (v (Fin.rev i))) v

theorem time_mirror (x : Spacetime) : time (mirror x) = -time x := by simp [time, mirror]

theorem mirror_mirror (x : Spacetime) : mirror (mirror x) = x := by
  ext a; by_cases h : a = timeAxis <;> simp [mirror, h]

theorem contDiff_mirror : ContDiff ℝ ∞ mirror := by
  unfold mirror
  rw [contDiff_piLp]
  intro a
  by_cases h : a = timeAxis
  · simp only [h, if_true]; fun_prop
  · simp only [h, if_false]; fun_prop

theorem reflectBlock_reflectBlock {n : ℕ} (y : Points n) :
    reflectBlock (reflectBlock y) = y := by
  ext i : 2
  simp [reflectBlock, mirror_mirror]

theorem contDiff_block {m n : ℕ} (e : Fin n → Fin m) :
    ContDiff ℝ ∞ fun z : Points m => (WithLp.toLp 2 fun i => z (e i) : Points n) := by
  rw [contDiff_piLp]
  intro i
  exact contDiff_piLp_apply (p := 2) (E := fun _ : Fin m => Spacetime) (i := e i)

theorem contDiff_reflectBlock {n : ℕ} : ContDiff ℝ ∞ (reflectBlock (n := n)) := by
  unfold reflectBlock
  rw [contDiff_piLp]
  intro i
  exact contDiff_mirror.comp
    (contDiff_piLp_apply (p := 2) (E := fun _ : Fin n => Spacetime) (i := Fin.rev i))

theorem contDiff_shiftBlock {n : ℕ} (s : ℝ) : ContDiff ℝ ∞ (shiftBlock (n := n) s) := by
  unfold shiftBlock
  rw [contDiff_piLp]
  intro i
  exact (contDiff_piLp_apply (p := 2) (E := fun _ : Fin n => Spacetime) (i := i)).sub
    contDiff_const

theorem continuous_joinBlocks {n : ℕ} :
    Continuous fun q : Points n × Points n => joinBlocks q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [Fin.append_left]
    exact (PiLp.continuous_apply 2 _ i).comp continuous_fst
  · simp only [Fin.append_right]
    exact (PiLp.continuous_apply 2 _ j).comp continuous_snd

theorem joinBlocks_blocks {n : ℕ} (z : Points (n + n)) :
    joinBlocks (leftBlock z) (rightBlock z) = z := by
  unfold joinBlocks leftBlock rightBlock
  simp only [Fin.append_castAdd_natAdd]

/-- The compact set carrying `pairFun f s`. -/
theorem support_pairFun {n : ℕ} (f : Points n → ℂ) (s : ℝ) :
    support (pairFun f s) ⊆ (fun q : Points n × Points n =>
      joinBlocks (reflectBlock q.1) (shiftBlock (-s) q.2)) '' (tsupport f ×ˢ tsupport f) := by
  intro z hz
  have h1 : f (reflectBlock (leftBlock z)) ≠ 0 := fun h => hz (by simp [pairFun, h])
  have h2 : f (shiftBlock s (rightBlock z)) ≠ 0 := fun h => hz (by simp [pairFun, h])
  refine ⟨(reflectBlock (leftBlock z), shiftBlock s (rightBlock z)),
    ⟨subset_tsupport _ h1, subset_tsupport _ h2⟩, ?_⟩
  have h3 : shiftBlock (-s) (shiftBlock s (rightBlock z)) = rightBlock z := by
    ext i a
    by_cases h : a = timeAxis <;> simp [shiftBlock, h]
  simp only [reflectBlock_reflectBlock, h3, joinBlocks_blocks]

theorem isCompact_pairSet {n : ℕ} (f : WilsonFamily.SeparatedTest n) (s : ℝ) :
    IsCompact ((fun q : Points n × Points n =>
      joinBlocks (reflectBlock q.1) (shiftBlock (-s) q.2)) '' (tsupport f ×ˢ tsupport f)) :=
  (f.hasCompactSupport.isCompact.prod f.hasCompactSupport.isCompact).image
    (continuous_joinBlocks.comp ((contDiff_reflectBlock.continuous.comp continuous_fst).prodMk
      ((contDiff_shiftBlock (-s)).continuous.comp continuous_snd)))

theorem pairSet_separated {n : ℕ} {u v : Points n} {s : ℝ} (hs : 0 ≤ s)
    (hu : (∀ i, 0 < time (u i)) ∧ StrictMono fun i => time (u i))
    (hv : (∀ i, 0 < time (v i)) ∧ StrictMono fun i => time (v i)) :
    joinBlocks (reflectBlock u) (shiftBlock (-s) v) ∈ WilsonFamily.separated (n + n) := by
  have hl : ∀ i, time (reflectBlock u i) = -time (u (Fin.rev i)) := fun i => time_mirror _
  have hr : ∀ i, time (shiftBlock (-s) v i) = time (v i) + s := fun i => by
    simp [time, shiftBlock]
  have hinj : Injective (Fin.append (reflectBlock u).ofLp (shiftBlock (-s) v).ofLp) := by
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro h <;>
      simp only [Fin.append_left, Fin.append_right] at h <;> have h' := congrArg time h
    · rw [hl, hl, neg_inj] at h'
      rw [Fin.rev_injective (hu.2.injective h')]
    · rw [hl, hr] at h'
      linarith [hu.1 (Fin.rev i), hv.1 j]
    · rw [hl, hr] at h'
      linarith [hu.1 (Fin.rev j), hv.1 i]
    · rw [hr, hr, add_left_inj] at h'
      rw [hv.2.injective h']
  exact hinj

/-- `pairFun f s` as a test on separated configurations. -/
def pairTest {n : ℕ} (f : WilsonFamily.SeparatedTest n) (hf : PosTime f) (s : ℕ) :
    WilsonFamily.SeparatedTest (n + n) where
  toFun := pairFun f s
  contDiff' := by
    have h1 : ContDiff ℝ ∞ (f : Points n → ℂ) := f.contDiff
    have h2 := (h1.comp contDiff_reflectBlock).comp (contDiff_block (Fin.castAdd n))
    have h3 := (h1.comp (contDiff_shiftBlock (s : ℝ))).comp (contDiff_block (Fin.natAdd n))
    exact (Complex.conjCLE.contDiff.comp h2).mul h3
  hasCompactSupport' :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_pairSet f s) (support_pairFun f s)
  tsupport_subset' := by
    refine (closure_minimal (support_pairFun f s) (isCompact_pairSet f s).isClosed).trans ?_
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact pairSet_separated (Nat.cast_nonneg s) (hf u hu) (hf v hv)

/-! ## Interfaces N and O: the lattice transfer spectrum -/

/-- Eigenvalues of a transfer matrix, seen only through partition functions. By the trace
identity they are determined by `partitionFunction` as a multiset, so statements about "some
`TransferSpectrum`" are statements about partition functions. -/
structure TransferSpectrum (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (w : ℕ+) where
  ι : Type
  eig : ι → ℝ
  top : ι
  nonneg : ∀ i, 0 ≤ eig i
  le_top : ∀ i, eig i ≤ eig top
  top_pos : 0 < eig top
  trace : ∀ n : ℕ+, 2 ≤ (n : ℕ) → HasSum (fun i => eig i ^ (n : ℕ))
    (partitionFunction g haar β (slab n w))

/-- **Interface N** (agent N). The periodic partition function is a trace of powers of one
positive compact operator depending only on the coupling and the transverse box. Uses: the
Wilson action in temporal slices, Haar invariance, positivity of `exp (β Re tr)` as a kernel
(this is where `0 ≤ β` enters), Hilbert–Schmidt operators. No continuum input. -/
def SpectralRepresentation : Prop :=
  ∀ (g : GaugeGroup) (haar : Measure g.image), IsProbabilityMeasure haar → haar.IsHaarMeasure →
    ∀ β : ℝ, 0 ≤ β → ∀ w : ℕ+, Nonempty (TransferSpectrum g haar β w)

/-- The torus of transverse side `w` has transfer ratio at most `r`, and the thermal excess of
the partition function is at most `r ^ t` for time lengths `t ≥ 3w/4`. The second clause is not
a consequence of the first: a ratio does not count eigenvalues. -/
def LatticeGap (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (w : ℕ+) (r : ℝ) : Prop :=
  ∃ S : TransferSpectrum g haar β w, (∀ i, i ≠ S.top → S.eig i ≤ r * S.eig S.top) ∧
    ∀ t : ℕ+, 3 * (w : ℕ) ≤ 4 * (t : ℕ) →
      partitionFunction g haar β (slab t w) ≤ (1 + r ^ (t : ℕ)) * S.eig S.top ^ (t : ℕ)

/-- **Interface O** (agent O). One passing box of side `n` gives a gap `c / n` on every torus
of side at least `K n`, with constants independent of the group, the coupling and the box.
Uses: N, the equality of the four directional defects (axis symmetry of `boxEnergy`), the
purity bootstrap (threshold `0.058`, `n ≥ 256`) and the doubling argument in the volume. No
continuum input. -/
def BoxToLatticeGap : Prop := SpectralRepresentation →
  ∃ c : ℝ, 0 < c ∧ ∃ K n₀ : ℕ, ∀ (g : GaugeGroup) (haar : Measure g.image),
    IsProbabilityMeasure haar → haar.IsHaarMeasure → ∀ β : ℝ, 0 < β → ∀ n : ℕ+, n₀ ≤ (n : ℕ) →
      BoxTest g haar β n → ∀ w : ℕ+, K * (n : ℕ) ≤ (w : ℕ) →
        LatticeGap g haar β w (Real.exp (-(c / (n : ℕ))))

/-- The bare couplings are eventually positive, uniformly in the period. The other bridge takes
this from its trajectory hypothesis; here `WilsonRegularity.running` suffices. -/
theorem WilsonRegularity.eventually_beta_pos {g : GaugeGroup} {C : WilsonFamily g}
    (reg : WilsonRegularity C) : ∀ᶠ N : ℕ in atTop, ∀ p, 0 < C.beta N p := by
  obtain ⟨slope, hs, h⟩ := reg.running
  filter_upwards [h slope hs] with N hN p
  have h1 : 0 < C.beta N p / Real.log (C.mesh N)⁻¹ := by linarith [(abs_lt.mp (hN p)).1]
  have h2 : 0 ≤ Real.log (C.mesh N)⁻¹ := by
    rw [WilsonFamily.mesh, inv_inv]
    exact Real.log_nonneg (by exact_mod_cast (C.denominator N).pos)
  rcases h2.lt_or_eq with h3 | h3
  · simpa using (div_pos_iff_of_pos_right h3).mp h1
  · rw [← h3, div_zero] at h1; exact absurd h1 (lt_irrefl _)

/-- The lattice gap in physical units on the tori of the construction. Note the quantifiers:
at each large period, for **infinitely many** spacings. -/
def PhysicalGap {g : GaugeGroup} (C : WilsonFamily g) (m : ℝ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, LatticeGap g C.haar (C.beta N p)
    (C.period p * C.denominator N) (Real.exp (-(m * C.mesh N)))

/-- N and O and a passing box give a gap in physical units. Proved. -/
theorem physicalGap_of_box (N : SpectralRepresentation) (O : BoxToLatticeGap) {g : GaugeGroup}
    {C : WilsonFamily g} (reg : WilsonRegularity C) (pass : C.BoxPasses) :
    ∃ m : ℝ, 0 < m ∧ PhysicalGap C m := by
  obtain ⟨c, hc, K, n₀, hO⟩ := O N
  obtain ⟨R, hR⟩ := pass
  have hR0 : (0 : ℝ) < (R : ℕ) := by exact_mod_cast R.pos
  refine ⟨c / (R : ℕ), div_pos hc hR0, ?_⟩
  have hper : ∀ᶠ p : ℕ in atTop, K * (R : ℕ) ≤ (C.period p : ℕ) :=
    C.periodStrict.tendsto_atTop.eventually_ge_atTop _
  have hden : ∀ᶠ N : ℕ in atTop, n₀ ≤ (C.denominator N : ℕ) :=
    C.denominatorStrict.tendsto_atTop.eventually_ge_atTop _
  filter_upwards [hR, hper] with p hp hKp
  refine (hp.and_eventually (hden.and reg.eventually_beta_pos)).mono ?_
  rintro N ⟨hbox, hn, hβ⟩
  have h := hO g C.haar C.probability C.invariantHaar (C.beta N p) (hβ p) (R * C.denominator N)
    (by rw [PNat.mul_coe]; exact hn.trans (Nat.le_mul_of_pos_left _ R.pos)) hbox
    (C.period p * C.denominator N)
    (by rw [PNat.mul_coe, PNat.mul_coe, ← mul_assoc]; exact Nat.mul_le_mul_right _ hKp)
  have e : c / ((R * C.denominator N : ℕ+) : ℕ) = c / (R : ℕ) * C.mesh N := by
    rw [WilsonFamily.mesh, PNat.mul_coe]
    push_cast
    rw [div_mul_eq_div_div, div_eq_mul_inv (c / _)]
  rwa [e] at h

/-! ## Extra hypotheses on the construction

None of these follows from `WilsonRegularity` and `Properties`; see the last two sections.
All are part of, or follow from, the later upstream contract `Construction.Realizes`. -/

def timeMirror {l : ℕ+} (x : Site l) : Site l := fun i => if i = timeAxis then -x i else x i

/-- Pullback of positively oriented links by the time mirror. -/
def timeMirrorLinks {g : GaugeGroup} {l : ℕ+} (U : Configuration g l) : Configuration g l :=
  fun e => if e.2 = timeAxis then (U (timeMirror e.1 - Pi.single e.2 1, e.2))⁻¹
    else U (timeMirror e.1, e.2)

/-- EXTRA HYPOTHESIS on the insertions. They are translates of one observable, and `star`
is their reflection-positivity adjoint. Upstream: `WilsonData.translate`, `.reflection`. -/
structure TokenLaws {g : GaugeGroup} (C : WilsonFamily g) (star' : C.Token → C.Token) :
    Prop where
  translate (v : C.Token) : ∀ᶠ N : ℕ in atTop, ∀ p (x b : Site (C.period p * C.denominator N)) U,
    C.insertion N p v (x + b) U = C.insertion N p v x fun e => U (e.1 + b, e.2)
  reflection (v : C.Token) : ∀ᶠ N : ℕ in atTop, ∀ p (x : Site (C.period p * C.denominator N)) U,
    C.insertion N p (star' v) (timeMirror x) U = star (C.insertion N p v x (timeMirrorLinks U))

namespace Hierarchy
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- Candidate analytic continuations, one for each finite word of fields. -/
abbrev Continuation := {n : ℕ} → (Fin n → T.Tag) → (Fin n → ℂ) → (Fin n → Space) → ℂ

/-- EXTRA HYPOTHESIS on one phase `χ`: its Euclidean correlations continue to a function `W`
on the ordered tube, jointly continuous and of moderate growth, whose boundary values are the
vacuum expectations of the Wightman theory `A`. Upstream: `Reconstruction.PhaseSource`. For the
selected phase `Reconstructed` has the clauses `holomorphic`, `euclidean` and `boundary`, but
not `continuous` or `growth`; without them the integrals in `boundary` could be the junk value
`0`. For the other phases it has nothing. -/
structure PhaseContinuation (χ : T.Character) {H : HilbertSpace} (A : WightmanTheory H T.labels)
    (W : T.Continuation) : Prop where
  axioms : A.Axioms
  commonAdjoint : A.adjointLabel = T.theory.adjointLabel
  continuous {n : ℕ} (v : Fin n → T.Tag) :
    ContinuousOn (fun p : (Fin n → ℂ) × (Fin n → Space) => W v p.1 p.2) (orderedTube n ×ˢ univ)
  holomorphic {n : ℕ} (v : Fin n → T.Tag) (space : Fin n → Space) :
    DifferentiableOn ℂ (fun z => W v z space) (orderedTube n)
  euclidean {n : ℕ} (v : Fin n → T.Tag) (x : Points n) (h : StrictMono fun i => time (x i)) :
    W v (imaginaryTimes x) (spatialPoints x) = T.correlation (some χ) v x
  growth {n : ℕ} (v : Fin n → T.Tag) : ∃ (k : ℕ) (K : ℝ), 0 ≤ K ∧
    ∀ (height : Fin n → ℝ) (gap : ℝ), gap ∈ Ioc 0 1 →
      (∀ a b : Fin n, a < b → gap ≤ height b - height a) → ∀ x : Points n,
        ‖W v (complexShift 1 height x) (spatialPoints x)‖ ≤ K * gap⁻¹ ^ k
  boundary {n : ℕ} (v : Fin n → T.Tag) (height : Fin n → ℝ) (h : StrictMono height)
      (tests : Fin n → YangMills.TestFunction) :
    Tendsto (fun r => ∫ x : Points n, W v (complexShift r height x) (spatialPoints x) *
      tensorTest tests x) (𝓝[>] 0)
      (𝓝 (A.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests))

/-- Bounds on separated compacts, uniform in the phase. -/
def UniformPhases : Prop := ∀ (n : ℕ) (a : Fin n → T.Tag) (K : Set (Points n)), IsCompact K →
  K ⊆ WilsonFamily.separated n → ∃ B : ℝ, ∀ χ, ∀ x ∈ K, ‖T.correlation (some χ) a x‖ ≤ B

/-- THE NAMED EXTRA HYPOTHESES of the transfer. `adjoint` is upstream's `AdjointOn.respects`;
`phases` and `selected` come from `Reconstruction.Phases`; `uniform` is not an upstream field,
but should follow from `Phases` by Banach–Steinhaus. -/
structure ConstructionLaws (T : Hierarchy C) where
  star : C.Token → C.Token
  tokens : TokenLaws C star
  adjoint (v : C.Token) : T.toLabel (T.project (star v)).1 (T.project (star v)).2 =
    T.theory.adjointLabel (T.toLabel (T.project v).1 (T.project v).2)
  phases (χ : T.Character) : ∃ (H : HilbertSpace) (A : WightmanTheory H T.labels)
    (W : T.Continuation), T.PhaseContinuation χ A W
  selected : T.PhaseContinuation T.selected T.theory T.continuation
  uniform : T.UniformPhases

/-! ## Interfaces P and Q: clustering of the unselected correlations -/

/-- `∫ (Θf ⊗ τ_s f) · S(⋆v reversed, v)` in the reading `χ` (`none` is the lattice limit). -/
def paired (star' : C.Token → C.Token) (χ : Option T.Character) {n : ℕ} (v : Fin n → C.Token)
    (f : WilsonFamily.SeparatedTest n) (s : ℕ) : ℂ :=
  ∫ z, pairFun f s z * T.correlation χ (T.project ∘ pairTokens star' v) z

/-- `∫ f · S(v)` in the reading `χ`. -/
def single (χ : Option T.Character) {n : ℕ} (v : Fin n → C.Token)
    (f : WilsonFamily.SeparatedTest n) : ℂ :=
  ∫ x, f x * T.correlation χ (T.project ∘ v) x

/-- Exponential clustering of the lattice limit between a word and its own reflection. -/
def Clusters (star' : C.Token → C.Token) (m : ℝ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n), PosTime f →
    ∀ s : ℕ, 1 ≤ s → ‖T.paired star' none v f s - star (T.single none v f) * T.single none v f‖ ≤
      Real.exp (-(m * ((s : ℝ) - 1))) * ‖T.paired star' none v f 1‖

end Hierarchy

/-- **Interface P** (agent P). On a torus with a transfer gap, a smeared word and its reflection
decorrelate at the rate of the gap, up to a thermal error that vanishes as the period grows.
The gap is an assumption at each `(N, k)`, so P does not know about boxes. Uses: insertions as
operators in the transfer formalism (`WilsonRegularity`), `TokenLaws` to write the reflected
word as an adjoint and a time shift as a power of the transfer matrix, and `Converges` to bound
the four-block moment controlling the thermal error. Only smears of tokens occur: a bound by
sup norms of insertions would be useless, as these may diverge with `N`. -/
def GapToClustering : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (star' : C.Token → C.Token) (order : ℕ → ℕ)
    (S : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ), WilsonRegularity C → TokenLaws C star' →
    StrictMono order → C.Converges order S → ∀ m : ℝ, 0 < m →
    ∀ (n : ℕ) (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n) (hf : PosTime f)
      (s : ℕ), 1 ≤ s → ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      LatticeGap g C.haar (C.beta N (order k)) (C.period (order k) * C.denominator N)
        (Real.exp (-(m * C.mesh N))) →
      ‖C.smear N (order k) (pairTokens star' v) (pairTest f hf s) -
          star (C.smear N (order k) v f) * C.smear N (order k) v f‖ ≤
        Real.exp (-(m * ((s : ℝ) - 1))) *
          ‖C.smear N (order k) (pairTokens star' v) (pairTest f hf 1)‖ + η

/-- Limits of a two-parameter array, first in `N` and then in `k`, inherit a closed relation
that holds for large `k` and infinitely many `N`. This is why `∃ᶠ N` in `BoxPasses` is enough:
`Converges` gives the mesh limit along **all** `N`. -/
theorem mem_of_iterated_limit {X : Type*} [TopologicalSpace X] {a : ℕ → ℕ → X} {row : ℕ → X}
    {x : X} {F : Set X} (hF : IsClosed F)
    (h1 : ∀ᶠ k in atTop, Tendsto (a k) atTop (𝓝 (row k))) (h2 : Tendsto row atTop (𝓝 x))
    (h : ∀ᶠ k in atTop, ∃ᶠ N in atTop, a k N ∈ F) : x ∈ F := by
  refine hF.mem_of_tendsto h2 ?_
  filter_upwards [h1, h] with k hk hf
  exact hF.mem_of_frequently_of_tendsto hf hk

theorem WilsonFamily.Converges.iterated {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    {S : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ} (h : C.Converges order S) {n : ℕ}
    (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n) : ∃ row : ℕ → ℂ,
    (∀ᶠ k in atTop, Tendsto (fun N => C.smear N (order k) v t) atTop (𝓝 (row k))) ∧
      Tendsto row atTop (𝓝 (∫ x, t x * S v x)) := by
  obtain ⟨hs, row, h1, h2⟩ := h n v t
  exact ⟨fun k => row (order k), hs.mono fun k hk => h1 _ hk, h2⟩

/-- **Interface Q, proved.** Clustering passes through the mesh limit and then the volume
limit, along any strictly increasing sequence of periods. -/
theorem clusteringLimit (P : GapToClustering) {g : GaugeGroup} {C : WilsonFamily g}
    {star' : C.Token → C.Token} (reg : WilsonRegularity C) (tok : TokenLaws C star') {m : ℝ}
    (hm : 0 < m) (gap : PhysicalGap C m) {order : ℕ → ℕ} (ho : StrictMono order)
    (T : Hierarchy C) (conv : C.Converges order fun v => T.correlation none (T.project ∘ v)) :
    T.Clusters star' m := by
  intro n v f hf s hs
  obtain ⟨r1, a1, b1⟩ := conv.iterated (pairTokens star' v) (pairTest f hf s)
  obtain ⟨r2, a2, b2⟩ := conv.iterated v f
  obtain ⟨r3, a3, b3⟩ := conv.iterated (pairTokens star' v) (pairTest f hf 1)
  refine le_of_forall_pos_le_add fun η hη => ?_
  let F : Set (ℂ × ℂ × ℂ) := {q | ‖q.1 - star q.2.1 * q.2.1‖ ≤
      Real.exp (-(m * ((s : ℝ) - 1))) * ‖q.2.2‖ + η}
  have hF : IsClosed F := isClosed_le (by fun_prop) (by fun_prop)
  refine mem_of_iterated_limit (F := F) hF
    (x := (T.paired star' none v f s, T.single none v f, T.paired star' none v f 1))
    (a := fun k N => (C.smear N (order k) (pairTokens star' v) (pairTest f hf s),
      C.smear N (order k) v f, C.smear N (order k) (pairTokens star' v) (pairTest f hf 1)))
    (row := fun k => (r1 k, r2 k, r3 k)) ?_ (b1.prodMk_nhds (b2.prodMk_nhds b3)) ?_
  · filter_upwards [a1, a2, a3] with k h1 h2 h3
    exact h1.prodMk_nhds (h2.prodMk_nhds h3)
  · filter_upwards [P g C star' order _ reg tok ho conv m hm n v f hf s hs η hη,
      ho.tendsto_atTop.eventually gap] with k h1 h2
    exact (h2.and_eventually h1).mono fun N h => h.2 h.1

/-! ## Interfaces M, R and L: from Euclidean correlations to the spectrum -/

namespace Hierarchy
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- `ψ` is the state created by the word `v` smeared with `f` at positive Euclidean times in
the phase `χ`: its heat function is the paired correlation, its vacuum overlap the single one. -/
def Creates (star' : C.Token → C.Token) (χ : T.Character) {H : HilbertSpace}
    (A : WightmanTheory H T.labels) {n : ℕ} (v : Fin n → C.Token)
    (f : WilsonFamily.SeparatedTest n) (ψ : H.carrier) : Prop :=
  (∀ s : ℕ, 1 ≤ s → T.paired star' (some χ) v f s =
    ((∫ p, Real.exp (-((s : ℝ) * time p)) ∂A.energyMomentum.diagonal ψ : ℝ) : ℂ)) ∧
  inner ℂ A.fields.vacuum.1 ψ = T.single (some χ) v f

/-- States created by words at positive Euclidean times. -/
def created (star' : C.Token → C.Token) (χ : T.Character) {H : HilbertSpace}
    (A : WightmanTheory H T.labels) : Set H.carrier :=
  {ψ | ∃ (n : ℕ) (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n),
    PosTime f ∧ T.Creates star' χ A v f ψ}

/-- Every word creates a state, and these states are total. -/
structure HamiltonianForm (star' : C.Token → C.Token) (χ : T.Character) {H : HilbertSpace}
    (A : WightmanTheory H T.labels) : Prop where
  creates {n : ℕ} (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n) :
    PosTime f → ∃ ψ, T.Creates star' χ A v f ψ
  total : Dense (Submodule.span ℂ (T.created star' χ A) : Set H.carrier)

/-- The truncated paired correlation in the phase `χ`. -/
def connected (star' : C.Token → C.Token) (χ : T.Character) {n : ℕ} (v : Fin n → C.Token)
    (f : WilsonFamily.SeparatedTest n) (s : ℕ) : ℝ :=
  (T.paired star' (some χ) v f s).re - ‖T.single (some χ) v f‖ ^ 2

end Hierarchy

/-- **Interface M** (agent M). In a phase with a Wightman continuation, smeared Euclidean
correlations are matrix elements of `exp (-s H)`, and the states so created are total. Uses:
uniqueness of tube boundary values, the spectrum condition, the adjoint axiom with the token
adjoint, cyclicity of the vacuum. It is a statement about one phase, with no gap and no lattice
input. Applied to the selected phase and, through R, to all the others. -/
def EuclideanToHamiltonian : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C) (star' : C.Token → C.Token),
    T.Reconstructed → (∀ v : C.Token, T.toLabel (T.project (star' v)).1 (T.project (star' v)).2 =
      T.theory.adjointLabel (T.toLabel (T.project v).1 (T.project v).2)) →
    ∀ (χ : T.Character) (H : HilbertSpace) (A : WightmanTheory H T.labels) (W : T.Continuation),
      T.PhaseContinuation χ A W → T.HamiltonianForm star' χ A

/-- **Interface R** (agent R). Clustering of the mixture gives decay in the selected phase.
Uses: the mixture identity (Fubini needs `UniformPhases`); positivity of the truncated
correlation in **every** phase, from its Hamiltonian form, so that no cancellation between
phases is possible; hence the rate in almost every phase; then continuity in the phase and full
support of the phase measure. The conclusion is about correlations, not about the spectrum. -/
def MixtureToSelected : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C) (star' : C.Token → C.Token),
    T.Reconstructed → T.UniformPhases →
    (∀ χ : T.Character, ∃ (H : HilbertSpace) (A : WightmanTheory H T.labels),
      A.Axioms ∧ T.HamiltonianForm star' χ A) →
    ∀ m : ℝ, 0 < m → T.Clusters star' m →
      ∀ (n : ℕ) (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n), PosTime f →
        ∀ s : ℕ, 1 ≤ s → T.connected star' T.selected v f s ≤
          Real.exp (-(m * ((s : ℝ) - 1))) * T.connected star' T.selected v f 1

/-- **Interface L** (agent L). In a theory satisfying W0–W3, if the truncated heat functions of
a total set of states decay at rate `m` along integer times, the energy has no spectrum in
`(0, m)`. Uses: the spectral measure, positivity, uniqueness and invariance of the vacuum.
Purely Hilbert-space; no lattice and no Euclidean correlation. -/
def DecayToGap : Prop :=
  ∀ (H : HilbertSpace) (L : FieldLabels) (A : WightmanTheory H L), A.Axioms →
    ∀ m : ℝ, 0 < m → ∀ S : Set H.carrier, Dense (Submodule.span ℂ S : Set H.carrier) →
      (∀ ψ ∈ S, ∃ K : ℝ, ∀ s : ℕ, 1 ≤ s →
        (∫ p, Real.exp (-((s : ℝ) * time p)) ∂A.energyMomentum.diagonal ψ) -
          ‖inner ℂ A.fields.vacuum.1 ψ‖ ^ 2 ≤ K * Real.exp (-(m * s))) →
      A.EnergyGap m

/-! ## The glue -/

/-- All the interfaces that remain to be proved. -/
structure TransferPieces : Prop where
  spectral : SpectralRepresentation
  box : BoxToLatticeGap
  clustering : GapToClustering
  hamiltonian : EuclideanToHamiltonian
  phases : MixtureToSelected
  decay : DecayToGap

/-- `BoxTransfer` for constructions with the named extra hypotheses. -/
def BoxTransferWithLaws : Prop := ∀ (g : GaugeGroup) (C : WilsonFamily g), g.IsSimple →
  WilsonRegularity C → C.BoxPasses → ∀ (order : ℕ → ℕ) (T : Hierarchy C), StrictMono order →
    T.Properties order → Nonempty T.ConstructionLaws → ∃ Δ : ℝ, 0 < Δ ∧ T.theory.EnergyGap Δ

/-- A gap `m` that depends only on `C`, not on the refinement or the limit. -/
theorem uniformGap_of_pieces (I : TransferPieces) {g : GaugeGroup} {C : WilsonFamily g}
    (reg : WilsonRegularity C) (pass : C.BoxPasses) : ∃ m : ℝ, 0 < m ∧
    ∀ (order : ℕ → ℕ) (T : Hierarchy C), StrictMono order → T.Properties order →
      Nonempty T.ConstructionLaws → T.theory.EnergyGap m := by
  obtain ⟨m, hm, gap⟩ := physicalGap_of_box I.spectral I.box reg pass
  refine ⟨m, hm, ?_⟩
  rintro order T ho props ⟨laws⟩
  have rec' := props.reconstruction
  have clus := clusteringLimit I.clustering reg laws.tokens hm gap ho T props.wilson
  have forms : ∀ χ, ∃ (H : HilbertSpace) (A : WightmanTheory H T.labels),
      A.Axioms ∧ T.HamiltonianForm laws.star χ A := fun χ => by
    obtain ⟨H, A, W, h⟩ := laws.phases χ
    exact ⟨H, A, h.axioms, I.hamiltonian g C T laws.star rec' laws.adjoint χ H A W h⟩
  have sel := I.hamiltonian g C T laws.star rec' laws.adjoint _ _ _ _ laws.selected
  refine I.decay _ _ T.theory rec'.axioms m hm _ sel.total ?_
  rintro ψ ⟨n, v, f, hf, h1, h2⟩
  refine ⟨Real.exp m * T.connected laws.star T.selected v f 1, fun s hs => ?_⟩
  have h := I.phases g C T laws.star rec' laws.uniform forms m hm clus n v f hf s hs
  have e : Real.exp (-(m * ((s : ℝ) - 1))) = Real.exp m * Real.exp (-(m * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2]
  have h3 : T.connected laws.star T.selected v f s =
      (∫ p, Real.exp (-((s : ℝ) * time p)) ∂T.theory.energyMomentum.diagonal ψ) -
        ‖T.single (some T.selected) v f‖ ^ 2 := by
    rw [Hierarchy.connected, h1 s hs, Complex.ofReal_re]
  rw [← h3]
  calc _ ≤ _ := h
    _ = _ := by rw [e]; ring

/-- **The glue theorem.** The interfaces imply the transfer under the named hypotheses. -/
theorem boxTransferWithLaws_of_pieces (I : TransferPieces) : BoxTransferWithLaws := by
  intro g C _ reg pass order T ho props laws
  obtain ⟨m, hm, h⟩ := uniformGap_of_pieces I reg pass
  exact ⟨m, hm, h order T ho props laws⟩

/-- The missing step to `BoxTransfer` as stated. **Not plausible**: see
`not_lawsFromProperties`. -/
def LawsFromProperties : Prop := ∀ (g : GaugeGroup) (C : WilsonFamily g), g.IsSimple →
  WilsonRegularity C → C.BoxPasses → ∀ (order : ℕ → ℕ) (T : Hierarchy C), StrictMono order →
    T.Properties order → Nonempty T.ConstructionLaws

/-- The interfaces and `LawsFromProperties` imply `BoxTransfer`. -/
theorem boxTransfer_of_pieces (I : TransferPieces) (laws : LawsFromProperties) :
    BoxTransfer := fun g C hg reg pass order T ho props =>
  boxTransferWithLaws_of_pieces I g C hg reg pass order T ho props
    (laws g C hg reg pass order T ho props)

/-- INPUT 1 strengthened: the construction also satisfies the extra hypotheses. The published
proof should supply them, but its public statement does not say so. -/
def ConstructionPassingBoxWithLaws : Prop := ∀ g : GaugeGroup, g.IsSimple →
  ∃ C : WilsonFamily g, WilsonRegularity C ∧ C.BoxPasses ∧ ∀ p : ℕ → ℕ, StrictMono p →
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧
      Nonempty T.ConstructionLaws

/-- The repaired reduction: the goal, unchanged, from the strengthened input 1, the interfaces
and input 3. -/
theorem existenceAndMassGap_of_plan (box : ConstructionPassingBoxWithLaws) (I : TransferPieces)
    (excited : ExcitedState) : ExistenceAndMassGap := by
  intro g hg
  obtain ⟨C, reg, pass, orders⟩ := box g hg
  refine ⟨C, reg, fun p hp => ?_⟩
  obtain ⟨q, hq, T, props, laws⟩ := orders p hp
  have ho : StrictMono (p ∘ q) := hp.comp hq
  obtain ⟨ψ, hψ⟩ := excited g C hg reg _ T ho props
  exact ⟨q, hq, T, props, boxTransferWithLaws_of_pieces I g C hg reg pass _ T ho props laws,
    WightmanTheory.bddAbove_energyGap props.reconstruction.axioms.w0 hψ⟩

/-! ## `Properties` does not tie the selected phase to the lattice

`Reconstructed.mixture` averages the phases with no positivity, so any theory with the right
short-distance data can be declared the selected phase, and another phase can compensate. -/

/-- Three phases: a prescribed one, the zero one, and the remainder. -/
inductive Sector | main | zero | rest
  deriving DecidableEq, Fintype

namespace Sector

def pos : Sector → ℝ | main => 0 | zero => 1 | rest => 2

theorem pos_injective : Injective pos := by
  intro a b; cases a <;> cases b <;> simp [pos]

instance : MetricSpace Sector := MetricSpace.induced pos pos_injective inferInstance
instance : MeasurableSpace Sector := ⊤
instance : DiscreteMeasurableSpace Sector := ⟨fun _ => trivial⟩
instance : BorelSpace Sector := by
  constructor
  rw [borel_eq_top_of_discrete]; rfl

/-- The uniform probability measure. -/
def law : Measure Sector :=
  (3 : ENNReal)⁻¹ • (Measure.dirac main + Measure.dirac zero + Measure.dirac rest)

theorem integral_law (f : Sector → ℂ) : ∫ χ, f χ ∂law = (3 : ℂ)⁻¹ * (f main + f zero + f rest) := by
  have h : ∀ a, Integrable f (Measure.dirac a) := fun a => .of_finite
  rw [law, integral_smul_measure, integral_add_measure ((h _).add_measure (h _)) (h _),
    integral_add_measure (h _) (h _), integral_dirac, integral_dirac, integral_dirac]
  simp
  ring

instance : IsProbabilityMeasure law := by
  constructor
  simp only [law, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [show (1 : ENNReal) + 1 + 1 = 3 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

instance : law.IsOpenPosMeasure := by
  constructor
  rintro U - ⟨a, ha⟩ h
  simp only [law, Measure.smul_apply, Measure.add_apply, smul_eq_mul, mul_eq_zero,
    ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or, add_eq_zero] at h
  cases a
  · simp [ha] at h
  · simp [ha] at h
  · simp [ha] at h

end Sector

namespace Hierarchy
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- One reading of the correlations, for all finite words. -/
abbrev Reading := {n : ℕ} → (Fin n → T.Tag) → Points n → ℂ

/-- `grouped` for an arbitrary reading. -/
def groupedBy (S : T.Reading) {I J : Type} [Fintype I] [Fintype J]
    (a : I → T.Tag) (x : I → Spacetime) (b : J → T.Tag) (y : J → Spacetime) : ℂ :=
  let slots := (Fintype.equivFin (I ⊕ J)).symm
  S ((Sum.elim a b) ∘ slots) (WithLp.toLp 2 ((Sum.elim x y) ∘ slots))

/-- Everything `Properties` asks of the **selected** phase, for a theory `A` and a reading `S`
that need have nothing to do with the lattice `C`: only the field labels, the OPE coefficients
and the trace field are shared with `T`. -/
structure SelectedSector {H : HilbertSpace} (A : WightmanTheory H T.labels) (S : T.Reading)
    (W : T.Continuation) : Prop where
  axioms : A.Axioms
  faithful : A.fields.Faithful
  acts : ∃ (a : T.Tag) (f : YangMills.TestFunction), A.fields.field (T.toLabel a.1 a.2) f ≠ 0
  permutation {n : ℕ} (a : Fin n → T.Tag) (x : Points n) (hx : x ∈ WilsonFamily.separated n)
    (π : Equiv.Perm (Fin n)) : S (a ∘ π) (WithLp.toLp 2 (x.ofLp ∘ π)) = S a x
  smooth {n : ℕ} (a : Fin n → T.Tag) : ContDiffOn ℝ ∞ (S a) (WilsonFamily.separated n)
  analytic {n : ℕ} (v : Fin n → T.Tag) (space : OPESpacePoints n) :
    DifferentiableOn ℂ (fun z => W v z space) (orderedTube n)
  root {n : ℕ} (v : Fin n → T.Tag) (x : Points n) (h : StrictMono fun i => time (x i)) :
    W v (imaginaryTimes x) (spatialPoints x) = S v x
  boundary {n : ℕ} (v : Fin n → T.Tag) (height : Fin n → ℝ) (h : StrictMono height)
      (tests : Fin n → YangMills.TestFunction) :
    Tendsto (fun r => ∫ x : Points n, W v (complexShift r height x) (spatialPoints x) *
      tensorTest tests x) (𝓝[>] 0)
      (𝓝 (A.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests))
  remainder {I J : Type} [Fintype I] [Fintype J] (a : I → T.Tag) (b : J → T.Tag)
      (M η c ε : ℝ) : 0 ≤ M → 0 < η → 0 < c → 0 < ε → ∀ D : ℕ,
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x o y, Within r M η x o → Clear o y c →
      ‖T.groupedBy S a x b y -
        ∑ j : Fin (D+1), ∑ i : T.Channel j.val, T.coefficient a j.val i x o *
          T.groupedBy S (fun _ : Unit => ⟨j.val, T.actor j.val i⟩) (fun _ => o) b y‖
        ≤ r ^ ((D:ℝ) + 1 - T.weight a - ε)
  centered (f : YangMills.TestFunction) : inner ℂ A.fields.vacuum.1
      (A.fields.field (T.toLabel 4 T.centeredTrace) f A.fields.vacuum).1 = 0
  shortDistance : Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) •
      S (fun _ : Fin 2 => ⟨4, T.centeredTrace⟩) (timePair r)) (𝓝[>] 0)
    (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ))
  excludes (terms : List (ℂ × Track)) :
    ¬ (fun r => S (fun _ : Fin 2 => ⟨4, T.centeredTrace⟩) (timePair r)) =ᶠ[𝓝[>] 0]
      wickProfile terms

/-- The selected phase of `T` itself is such a sector. -/
theorem Properties.selectedSector {T : Hierarchy C} {order : ℕ → ℕ} (h : T.Properties order) :
    T.SelectedSector T.theory (T.correlation (some T.selected)) T.continuation where
  axioms := h.reconstruction.axioms
  faithful := h.reconstruction.faithful
  acts := h.reconstruction.acts
  permutation a x hx π := h.reconstruction.permutation _ a x hx π
  smooth a := h.reconstruction.smooth _ a
  analytic := h.reconstruction.analytic
  root := h.reconstruction.root
  boundary := h.reconstruction.boundary
  remainder a b M η c ε h1 h2 h3 h4 D := by
    filter_upwards [h.ope.remainder a b M η c ε h1 h2 h3 h4 D] with r hr x o y hx hy
    exact hr x o y hx hy _
  centered := h.nonfree.centered
  shortDistance := h.nonfree.shortDistance
  excludes := h.nonfree.excludes

/-- Replace the phases of `T`: the selected one becomes `S`, one is identically zero, and the
last restores the mixture. The unselected correlations are unchanged. -/
def splice {H : HilbertSpace} (A : WightmanTheory H T.labels) (S : T.Reading)
    (W : T.Continuation) : Hierarchy C where
  H := H
  labels := T.labels
  theory := A
  Field := T.Field
  toLabel := T.toLabel
  project := T.project
  Character := Sector
  phaseMeasure := Sector.law
  selected := .main
  correlation s a x := match s with
    | none => T.correlation none a x
    | some .main => S a x
    | some .zero => 0
    | some .rest => 3 * T.correlation none a x - S a x
  continuation := W
  Channel := T.Channel
  actor := T.actor
  coefficient := T.coefficient
  centeredTrace := T.centeredTrace

/-- **`Properties` survives the replacement**, for the same construction and volumes. -/
theorem splice_properties {T : Hierarchy C} {order : ℕ → ℕ} (h : T.Properties order)
    {H : HilbertSpace} {A : WightmanTheory H T.labels} {S : T.Reading} {W : T.Continuation}
    (hS : T.SelectedSector A S W) : (T.splice A S W).Properties order where
  wilson := h.wilson
  reconstruction :=
    { axioms := hS.axioms
      faithful := hS.faithful
      injective := h.reconstruction.injective
      acts := hS.acts
      covers := h.reconstruction.covers
      represents := h.reconstruction.represents
      normalized := inferInstanceAs (IsProbabilityMeasure Sector.law)
      fullSupport := inferInstanceAs (Sector.law.IsOpenPosMeasure)
      permutation := by
        intro s n a x hx π
        have h1 := h.reconstruction.permutation none a x hx π
        have h2 := hS.permutation a x hx π
        rcases s with _ | (_ | _ | _)
        · exact h1
        · exact h2
        · rfl
        · exact congrArg₂ (fun u v : ℂ => 3 * u - v) h1 h2
      smooth := by
        intro s n a
        rcases s with _ | (_ | _ | _)
        · exact h.reconstruction.smooth none a
        · exact hS.smooth a
        · exact contDiffOn_const
        · exact (contDiffOn_const.mul (h.reconstruction.smooth none a)).sub (hS.smooth a)
      characterContinuity := fun a x _ => by
        haveI : DiscreteTopology Sector := inferInstance
        exact continuous_of_discreteTopology (α := Sector)
      mixture := by
        intro n a x _
        refine (Sector.integral_law _).trans ?_
        show (3 : ℂ)⁻¹ * (S a x + 0 + (3 * T.correlation none a x - S a x)) = _
        ring_nf
        rfl
      analytic := hS.analytic
      root := hS.root
      boundary := hS.boundary }
  ope :=
    { coefficients := h.ope.coefficients
      remainder := by
        intro I J _ _ a b M η c ε hM hη hc hε D
        have small : ∀ᶠ r : ℝ in 𝓝[>] 0, 4 * r ^ (ε / 2) ≤ 1 := by
          have t : Tendsto (fun r : ℝ => 4 * r ^ (ε / 2)) (𝓝[>] 0) (𝓝 (4 * 0 ^ (ε / 2))) :=
            ((Real.continuousAt_rpow_const 0 (ε / 2) (Or.inr (by positivity))).tendsto.mono_left
              nhdsWithin_le_nhds).const_mul 4
          rw [Real.zero_rpow (by positivity), mul_zero] at t
          exact (t.eventually_lt_const one_pos).mono fun _ h => h.le
        filter_upwards [h.ope.remainder a b M η c (ε / 2) hM hη hc (by positivity) D,
          hS.remainder a b M η c (ε / 2) hM hη hc (by positivity) D, small,
          self_mem_nhdsWithin] with r h1 h2 h3 hr x o y hx hy s
        have hr : 0 < r := hr
        have k1 := h1 x o y hx hy none
        have k2 := h2 x o y hx hy
        set e := (D : ℝ) + 1 - T.weight a with he
        have hp : 0 ≤ r ^ (e - ε / 2) := (Real.rpow_pos_of_pos hr _).le
        have key : 4 * r ^ (e - ε / 2) ≤ r ^ (e - ε) := by
          have : r ^ (e - ε / 2) = r ^ (e - ε) * r ^ (ε / 2) := by
            rw [← Real.rpow_add hr]; congr 1; ring
          rw [this]
          nlinarith [Real.rpow_pos_of_pos hr (e - ε)]
        change ‖_‖ ≤ r ^ (e - ε)
        rcases s with _ | (_ | _ | _)
        · exact k1.trans (by linarith)
        · exact k2.trans (by linarith)
        · refine le_trans (le_of_eq ?_) (Real.rpow_pos_of_pos hr (e - ε)).le
          rw [norm_eq_zero]
          show (0 : ℂ) - ∑ j : Fin (D+1), ∑ i : T.Channel j.val,
            T.coefficient a j.val i x o * 0 = 0
          simp
        · refine le_trans (le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans
            (add_le_add ((norm_mul_le (3 : ℂ) _).trans
              (mul_le_mul_of_nonneg_left k1 (norm_nonneg _))) k2))) ?_
          · congr 1
            show (3 * T.grouped none a x b y - T.groupedBy S a x b y) -
              ∑ j : Fin (D+1), ∑ i : T.Channel j.val, T.coefficient a j.val i x o *
                (3 * T.grouped none (fun _ : Unit => ⟨j.val, T.actor j.val i⟩) (fun _ => o) b y -
                  T.groupedBy S (fun _ : Unit => ⟨j.val, T.actor j.val i⟩) (fun _ => o) b y) = _
            simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm (3 : ℂ)]
            ring
          · have : ‖(3 : ℂ)‖ = 3 := by norm_num
            rw [this]; linarith }
  nonfree :=
    { centered := hS.centered
      amplitudePositive := h.nonfree.amplitudePositive
      shortDistance := hS.shortDistance
      excludes := hS.excludes }

end Hierarchy

/-- **What `BoxTransfer` as stated asserts.** If a construction passes the box test and has one
limit `T`, then *every* Wightman theory sharing the field labels, OPE coefficients and
short-distance trace asymptotics of `T` has a gap, whether or not its correlations have
anything to do with the lattice. So a proof of `BoxTransfer` must get the gap from the shared
short-distance data, or show that the hypotheses are contradictory. This does not refute
`BoxTransfer`: no gapless sector of this kind is known here. -/
theorem gap_of_sector_of_boxTransfer (transfer : BoxTransfer) {g : GaugeGroup}
    {C : WilsonFamily g} (hg : g.IsSimple) (reg : WilsonRegularity C) (pass : C.BoxPasses)
    {order : ℕ → ℕ} (ho : StrictMono order) {T : Hierarchy C} (h : T.Properties order)
    {H : HilbertSpace} {A : WightmanTheory H T.labels} {S : T.Reading} {W : T.Continuation}
    (hS : T.SelectedSector A S W) : ∃ Δ : ℝ, 0 < Δ ∧ A.EnergyGap Δ :=
  transfer g C hg reg pass order (T.splice A S W) ho (Hierarchy.splice_properties h hS)

/-- A phase with a Wightman continuation has normalized correlations. -/
theorem Hierarchy.PhaseContinuation.empty_ne_zero {g : GaugeGroup} {C : WilsonFamily g}
    {T : Hierarchy C} {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {W : T.Continuation} (h : T.PhaseContinuation χ A W) :
    T.correlation (some χ) (Fin.elim0 : Fin 0 → T.Tag) 0 ≠ 0 := by
  intro h0
  have hW : ∀ (z : Fin 0 → ℂ) (y : Fin 0 → Space), W (Fin.elim0 : Fin 0 → T.Tag) z y = 0 := by
    intro z y
    rw [← h0, ← h.euclidean _ _ fun i => i.elim0]
    congr 1 <;> exact Subsingleton.elim _ _
  have hb := h.boundary (Fin.elim0 : Fin 0 → T.Tag) Fin.elim0 (fun i => i.elim0) Fin.elim0
  simp only [hW, zero_mul, integral_zero] at hb
  have hv := tendsto_nhds_unique hb tendsto_const_nhds
  have hn := h.axioms.w1.domain.normalizedVacuum
  have : (inner ℂ A.fields.vacuum.1 A.fields.vacuum.1 : ℂ) = 0 := by
    simpa [FieldSystem.vacuumExpectation, FieldSystem.vector] using hv
  rw [inner_self_eq_zero] at this
  rw [this, norm_zero] at hn
  exact zero_ne_one hn

/-- For every limit there is another, on the same construction and volumes and with the same
selected theory, that violates `ConstructionLaws`. -/
theorem exists_properties_without_laws {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    {T : Hierarchy C} (h : T.Properties order) :
    (T.splice T.theory (T.correlation (some T.selected)) T.continuation).Properties order ∧
      IsEmpty (T.splice T.theory (T.correlation (some T.selected))
        T.continuation).ConstructionLaws := by
  refine ⟨Hierarchy.splice_properties h h.selectedSector, ⟨fun laws => ?_⟩⟩
  obtain ⟨H, A, W, hp⟩ := laws.phases Sector.zero
  exact hp.empty_ne_zero rfl

/-- **`LawsFromProperties` is false once input 1 holds** for one simple group. So the extra
hypotheses cannot be recovered from the published statement. -/
theorem not_lawsFromProperties (box : ConstructionPassingBox) {g : GaugeGroup}
    (hg : g.IsSimple) : ¬ LawsFromProperties := by
  intro laws
  obtain ⟨C, reg, pass, orders⟩ := box g hg
  obtain ⟨q, hq, T, props⟩ := orders id strictMono_id
  obtain ⟨h1, h2⟩ := exists_properties_without_laws props
  exact not_nonempty_iff.mpr h2 (laws g C hg reg pass _ _ (strictMono_id.comp hq) h1)

/-! ## `Properties` does not give translation covariance of the insertions

A test that is `suitable` for a period vanishes near the edge of the box, so an insertion can
be changed at the edge site without changing any limit. -/

/-- The site of the periodic box farthest from the origin. -/
def edge (l : ℕ+) : Site l := fun _ => (((l : ℕ) / 2 : ℕ) : ZMod l.val)

theorem edge_valMinAbs (l : ℕ+) (i : Axis) : ZMod.valMinAbs (edge l i) = ((l : ℕ) / 2 : ℕ) :=
  ZMod.valMinAbs_natCast_of_le_half le_rfl

theorem edge_ne_zero {l : ℕ+} (h : 2 ≤ (l : ℕ)) : edge l ≠ 0 := by
  intro h0
  have h1 := edge_valMinAbs l timeAxis
  rw [h0, Pi.zero_apply, ZMod.valMinAbs_zero] at h1
  omega

namespace WilsonFamily
variable {g : GaugeGroup} (C : WilsonFamily g)

open Classical in
/-- The same construction, with `1` added to every insertion at the edge site. -/
def perturb : WilsonFamily g where
  period := C.period
  denominator := C.denominator
  periodStrict := C.periodStrict
  denominatorStrict := C.denominatorStrict
  beta := C.beta
  haar := C.haar
  probability := C.probability
  invariantHaar := C.invariantHaar
  Token := C.Token
  insertion N p v x U := C.insertion N p v x U + if x = edge _ then 1 else 0

theorem tendsto_mesh : Tendsto C.mesh atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop)

theorem place_edge (N p : ℕ) : ((C.period p : ℕ) : ℝ) / 2 - C.mesh N / 2 ≤
    C.place N p (edge _) timeAxis := by
  have hD : (0 : ℝ) < (C.denominator N : ℕ) := by exact_mod_cast (C.denominator N).pos
  have hm : 0 < C.mesh N := inv_pos.mpr hD
  have h1 : C.place N p (edge _) timeAxis =
      C.mesh N * (((C.period p * C.denominator N : ℕ+) : ℕ) / 2 : ℕ) := by
    simp only [place, edge_valMinAbs]
    norm_cast
  have h2 : (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) ≤
      2 * ((((C.period p * C.denominator N : ℕ+) : ℕ) / 2 : ℕ) : ℝ) + 1 := by
    have : ((C.period p * C.denominator N : ℕ+) : ℕ) ≤
      2 * (((C.period p * C.denominator N : ℕ+) : ℕ) / 2) + 1 := by omega
    exact_mod_cast this
  have h3 : C.mesh N * (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) = (C.period p : ℕ) := by
    rw [PNat.mul_coe, mesh]; push_cast; field_simp
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left h2 hm.le]

/-- Suitable tests do not see the edge site at small spacing. -/
theorem eventually_smear_perturb (p : ℕ) {n : ℕ} (v : Fin n → C.Token) (t : SeparatedTest n)
    (ht : C.suitable p t) : ∀ᶠ N in atTop, C.perturb.smear N p v t = C.smear N p v t := by
  have hK : IsCompact (tsupport t) := t.hasCompactSupport
  have far : ∀ i : Fin n, ∀ᶠ N in atTop, ∀ z ∈ tsupport t,
      z i timeAxis < ((C.period p : ℕ) : ℝ) / 2 - C.mesh N / 2 := by
    intro i
    rcases (tsupport t).eq_empty_or_nonempty with h0 | hne
    · exact .of_forall fun N z hz => by rw [h0] at hz; exact hz.elim
    have hc : Continuous fun z : Points n => z i timeAxis := by fun_prop
    obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne hc.continuousOn
    have h1 := (ht hz₀ i timeAxis).2
    filter_upwards [C.tendsto_mesh.eventually_lt_const
      (show (0 : ℝ) < 2 * (((C.period p : ℕ) : ℝ) / 2 - z₀ i timeAxis) by linarith)]
      with N hN z hz
    have := hmax hz
    simp only [mem_setOf_eq] at this
    linarith
  filter_upwards [eventually_all.mpr far] with N hN
  unfold smear
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : ∃ i, x i = edge _
  · obtain ⟨i, hi⟩ := hx
    have : t (WithLp.toLp 2 fun i => C.place N p (x i)) = 0 := by
      by_contra h
      have h1 := hN i _ (subset_tsupport _ h)
      have h2 : ((C.period p : ℕ) : ℝ) / 2 - C.mesh N / 2 ≤ C.place N p (x i) timeAxis :=
        (C.place_edge N p).trans_eq (congrArg (fun y => C.place N p y timeAxis) hi.symm)
      exact absurd h1 (not_lt.mpr h2)
    show t (WithLp.toLp 2 fun i => C.place N p (x i)) * _ = _
    rw [this, zero_mul, zero_mul]
  · push Not at hx
    refine congrArg₂ (· * ·) rfl (integral_congr_ae (.of_forall fun U => ?_))
    refine Finset.prod_congr rfl fun i _ => ?_
    show C.insertion N p (v i) (x i) U + (if x i = edge _ then 1 else 0) = _
    rw [if_neg (hx i), add_zero]

variable {C}

theorem Converges.perturb {order : ℕ → ℕ} {S : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ}
    (h : C.Converges order S) : C.perturb.Converges order S := by
  intro n v t
  obtain ⟨h1, row, h2, h3⟩ := h n v t
  exact ⟨h1, row, fun p hp => (h2 p hp).congr'
    ((C.eventually_smear_perturb p v t hp).mono fun _ h => h.symm), h3⟩

theorem _root_.YangMills.WilsonRegularity.perturb (h : WilsonRegularity C) :
    WilsonRegularity C.perturb where
  running := h.running
  continuous N p v x := (h.continuous N p v x).add continuous_const
  invariant N p v x t U := congrArg (· + _) (h.invariant N p v x t U)
  localSupport v := by
    obtain ⟨st, hst⟩ := h.localSupport v
    exact ⟨st, fun N p x U V hUV => congrArg (· + _) (hst N p x U V hUV)⟩

/-- The perturbed insertions are not translates of one observable, if the original ones are. -/
theorem not_tokenLaws_perturb {s₁ s₂ : C.Token → C.Token} (h : TokenLaws C s₁) (v : C.Token) :
    ¬ TokenLaws C.perturb s₂ := by
  intro h'
  obtain ⟨N, h1, h2⟩ := ((h.translate v).and (h'.translate v)).exists
  have hl : 2 ≤ ((C.period 1 * C.denominator N : ℕ+) : ℕ) := by
    have a := C.periodStrict Nat.zero_lt_one
    have b := (C.period 0).pos
    have c := (C.denominator N).pos
    rw [PNat.mul_coe]
    have : 2 ≤ (C.period 1 : ℕ) := by
      have : (C.period 0 : ℕ) < (C.period 1 : ℕ) := a
      omega
    nlinarith
  let b : Site (C.period 1 * C.denominator N) := edge _
  have e1 := h1 1 0 b 1
  have e2 : C.insertion N 1 v (0 + b) 1 + (if 0 + b = edge _ then 1 else 0) =
    C.insertion N 1 v 0 (fun e => (1 : Configuration g _) (e.1 + b, e.2)) +
      (if (0 : Site (C.period 1 * C.denominator N)) = edge _ then 1 else 0) := h2 1 0 b 1
  rw [e1, zero_add, if_pos rfl, if_neg (edge_ne_zero hl).symm, add_zero] at e2
  simp at e2

end WilsonFamily

/-- The same hierarchy, read as one for the perturbed construction. -/
def Hierarchy.perturb {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) :
    Hierarchy C.perturb where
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
  actor := T.actor
  coefficient := T.coefficient
  centeredTrace := T.centeredTrace

theorem Hierarchy.Properties.perturb {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {order : ℕ → ℕ} (h : T.Properties order) : T.perturb.Properties order where
  wilson := h.wilson.perturb
  reconstruction :=
    { axioms := h.reconstruction.axioms
      faithful := h.reconstruction.faithful
      injective := h.reconstruction.injective
      acts := h.reconstruction.acts
      covers := h.reconstruction.covers
      represents := h.reconstruction.represents
      normalized := h.reconstruction.normalized
      fullSupport := h.reconstruction.fullSupport
      permutation := h.reconstruction.permutation
      smooth := h.reconstruction.smooth
      characterContinuity := h.reconstruction.characterContinuity
      mixture := h.reconstruction.mixture
      analytic := h.reconstruction.analytic
      root := h.reconstruction.root
      boundary := h.reconstruction.boundary }
  ope := { coefficients := h.ope.coefficients, remainder := h.ope.remainder }
  nonfree :=
    { centered := h.nonfree.centered
      amplitudePositive := h.nonfree.amplitudePositive
      shortDistance := h.nonfree.shortDistance
      excludes := h.nonfree.excludes }

/-- **`WilsonRegularity` and `Properties` do not give `TokenLaws`**: any construction with a
limit can be changed, keeping the couplings, the box test, every property and the limiting
theory, into one whose insertions are not translation covariant. -/
theorem exists_noncovariant_insertions {g : GaugeGroup} {C : WilsonFamily g}
    (reg : WilsonRegularity C) {order : ℕ → ℕ} {T : Hierarchy C} (h : T.Properties order) :
    ∃ (C' : WilsonFamily g) (T' : Hierarchy C'), WilsonRegularity C' ∧ T'.Properties order ∧
      (C.BoxPasses → C'.BoxPasses) ∧
      (∀ Δ, T'.theory.EnergyGap Δ ↔ T.theory.EnergyGap Δ) ∧ ∀ star', ¬ TokenLaws C' star' := by
  by_cases hC : ∃ s, TokenLaws C s
  · obtain ⟨s, hs⟩ := hC
    obtain ⟨v, -⟩ := h.reconstruction.represents ⟨0, 0⟩
    exact ⟨C.perturb, T.perturb, reg.perturb, h.perturb, id, fun _ => Iff.rfl,
      fun _ => WilsonFamily.not_tokenLaws_perturb hs v⟩
  · exact ⟨C, T, reg, h, id, fun _ => Iff.rfl, fun s hs => hC ⟨s, hs⟩⟩

end YangMills

#print axioms YangMills.physicalGap_of_box
#print axioms YangMills.clusteringLimit
#print axioms YangMills.uniformGap_of_pieces
#print axioms YangMills.boxTransferWithLaws_of_pieces
#print axioms YangMills.boxTransfer_of_pieces
#print axioms YangMills.existenceAndMassGap_of_plan
#print axioms YangMills.Hierarchy.splice_properties
#print axioms YangMills.gap_of_sector_of_boxTransfer
#print axioms YangMills.not_lawsFromProperties
#print axioms YangMills.exists_noncovariant_insertions
