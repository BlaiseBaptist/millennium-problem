import MassGap.Goal
import MassGap.LatticeGapWilson

/-! # The existence input, from the published existence proof

`UpstreamExistence` states, in our definitions, the part we need of the theorem
`YangMills.jointExistence` of `yang-mills-group/OpenAI-YM-20261104` at commit `c1bb5a55`. It is
a **hypothesis** here: that proof (about 10,000 modules) is not a dependency and was not built.

Proved here:

* `Hierarchy.uniformPhases`: the bound uniform in the phase, which upstream does not state,
  follows from `Reconstructed` and `OperatorProductExpansion`, so from `Properties` alone;
* `constructionInput_of_upstream`: `UpstreamExistence` gives the whole construction input
  except the box test;
* `passingConstruction_of_realizes`: with the box test it gives `PassingConstruction`;
* `physicalGap_of_scalingSeed`, `boxPasses_of_scalingSeed`, `exists_uncalibrated`: what the
  couplings must satisfy for a seed at fixed couplings to be of use, and that upstream's
  clauses about the couplings do not give it.

## How the hypothesis differs from the upstream text

Gauge groups, Wightman theories, Wilson families, `WilsonRegularity`, `Converges` and
`Reconstructed` have the same text upstream as in our vendored files, up to names (compared
with `diff`). The other structures below are copied. Differences:

* Upstream's `Hierarchy` has `stress` and `unitAtFour`, and defines `centeredTrace` from them;
  ours has `centeredTrace` as a field. `StressData` adds the two fields and that equation.
  Upstream's `channelField` is our `actor`.
* Of upstream's `Maxwell.Reference` only the color frame is kept (`ColorFrame`).
* Left out, which only makes the hypothesis weaker: `FixedPointReturns`; in `WilsonData` the
  field `raw`; in `AdjointOn` the fields `quotient` and `unitProjects`; in `Phases` the field
  `continuedStress`; in `TraceTest` the fields `linearInsertion`, `unitInsertion` and
  `unitOperator`; in `ContinuumLimit` the fields `pointwise`, `fieldSpace`,
  `phaseCorrelations`, `coefficients`, `fusionTrees`, `ward` and `ultraviolet`.

Source: files `YangMills/{Existence, CutoffTrajectory, LatticeFields, VacuumReconstruction,
CorrelationHierarchy, FreeFields}.lean` there, Apache-2.0, modified as described; license text
in `third_party/openai-ym`. The proofs in this file are ours. -/

noncomputable section
namespace YangMills
open MeasureTheory Filter Set Function
open scoped Topology ContDiff

/-! ## Bounds uniform in the phase -/

namespace Hierarchy
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

theorem Reconstructed.reindex (R : T.Reconstructed) (s : Option T.Character) {m n : ℕ}
    (e : Fin m ≃ Fin n) (a : Fin n → T.Tag) (x : Points n) (hx : x ∈ WilsonFamily.separated n) :
    T.correlation s (a ∘ e) (WithLp.toLp 2 (x.ofLp ∘ e)) = T.correlation s a x := by
  obtain rfl : m = n := by simpa using Fintype.card_congr e
  exact R.permutation s a x hx e

/-- Slot `k` and the other slots. -/
def splitSlot {n : ℕ} (k : Fin n) : Unit ⊕ {i : Fin n // i ≠ k} ≃ Fin n :=
  Equiv.ofBijective (Sum.elim (fun _ => k) Subtype.val) <| by
    constructor
    · rintro (⟨⟩ | ⟨i, hi⟩) (⟨⟩ | ⟨j, hj⟩) h
      · rfl
      · exact absurd h.symm hj
      · exact absurd h hi
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro i
      by_cases h : i = k
      · exact ⟨Sum.inl (), h.symm⟩
      · exact ⟨Sum.inr ⟨i, h⟩, rfl⟩

/-- Reading one slot against the others is the correlation itself. -/
theorem Reconstructed.grouped_slot (R : T.Reconstructed) (s : Option T.Character) {n : ℕ}
    (k : Fin n) (a : Fin n → T.Tag) (x : Points n) (hx : x ∈ WilsonFamily.separated n) :
    T.grouped s (fun _ : Unit => a k) (fun _ => x k) (fun j : {i : Fin n // i ≠ k} => a j)
      (fun j => x j) = T.correlation s a x := by
  have ha : Sum.elim (fun _ : Unit => a k) (fun j : {i : Fin n // i ≠ k} => a j) =
      a ∘ splitSlot k := by
    funext u; rcases u with ⟨⟩ | u <;> rfl
  have hy : Sum.elim (fun _ : Unit => x k) (fun j : {i : Fin n // i ≠ k} => x j) =
      x.ofLp ∘ splitSlot k := by
    funext u; rcases u with ⟨⟩ | u <;> rfl
  unfold grouped
  rw [ha, hy]
  exact R.reindex s ((Fintype.equivFin _).symm.trans (splitSlot k)) a x hx

/-- Moving one point a short way: the correlation at `x` is bounded by those at `x'`, with
constants independent of the phase and of the points. -/
theorem OperatorProductExpansion.move (O : T.OperatorProductExpansion) (R : T.Reconstructed)
    {n : ℕ} (k : Fin n) (a : Fin n → T.Tag) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : Option T.Character) (x x' : Points n),
      x ∈ WilsonFamily.separated n → x' ∈ WilsonFamily.separated n →
      (∀ i, i ≠ k → x i = x' i) → ‖x k - x' k‖ ≤ r → (∀ i j, i ≠ j → c ≤ ‖x' i - x' j‖) →
      ‖T.correlation s a x‖ ≤ B * (1 + ∑ i : T.Channel 0,
        ‖T.correlation s (update a k ⟨0, T.actor 0 i⟩) x'‖) := by
  have h1 := O.remainder (fun _ : Unit => a k) (fun j : {i : Fin n // i ≠ k} => a j) 1 1 c 1
    zero_le_one one_pos hc one_pos 0
  have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i : T.Channel 0, ∀ x o, Within r 1 1 x o →
      ‖T.coefficient (fun _ : Unit => a k) 0 i x o‖ ≤
        r ^ (((0 : ℕ) : ℝ) - T.weight (fun _ : Unit => a k) - 1) :=
    eventually_all.2 fun i => O.coefficients (fun _ : Unit => a k) 1 1 1 zero_le_one one_pos
      one_pos 0 i
  filter_upwards [h1, h2, self_mem_nhdsWithin] with r h1 h2 hr
  have hr0 : (0 : ℝ) < r := hr
  set p := r ^ ((((0 : ℕ) : ℝ)) + 1 - T.weight (fun _ : Unit => a k) - 1)
  set q := r ^ (((0 : ℕ) : ℝ) - T.weight (fun _ : Unit => a k) - 1)
  have hp : 0 ≤ p := Real.rpow_nonneg hr0.le _
  have hq : 0 ≤ q := Real.rpow_nonneg hr0.le _
  refine ⟨max p q, hp.trans (le_max_left _ _), ?_⟩
  intro s x x' hx hx' hoff hnear hsep
  have hw : Within r 1 1 (fun _ : Unit => x k) (x' k) :=
    ⟨fun _ => by simpa using hnear, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  have hcl : Clear (x' k) (fun j : {i : Fin n // i ≠ k} => x' j) c :=
    ⟨fun j => hsep _ _ j.2.symm, fun i j hij => hsep _ _ fun h => hij (Subtype.ext h)⟩
  have key := h1 _ _ _ hw hcl s
  have e1 : T.grouped s (fun _ : Unit => a k) (fun _ => x k)
      (fun j : {i : Fin n // i ≠ k} => a j) (fun j => x' j) = T.correlation s a x := by
    rw [← R.grouped_slot s k a x hx]
    congr 1
    funext j
    exact (hoff j j.2).symm
  have e2 (i : T.Channel 0) : T.grouped s (fun _ : Unit => (⟨0, T.actor 0 i⟩ : T.Tag))
      (fun _ => x' k) (fun j : {i : Fin n // i ≠ k} => a j) (fun j => x' j) =
        T.correlation s (update a k ⟨0, T.actor 0 i⟩) x' := by
    rw [← R.grouped_slot s k (update a k ⟨0, T.actor 0 i⟩) x' hx']
    congr 1
    · funext _; simp
    · funext j; simp [j.2]
  rw [e1] at key
  have hsum : ‖∑ j : Fin (0 + 1), ∑ i : T.Channel j.val,
      T.coefficient (fun _ : Unit => a k) j.val i (fun _ => x k) (x' k) *
        T.grouped s (fun _ : Unit => (⟨j.val, T.actor j.val i⟩ : T.Tag)) (fun _ => x' k)
          (fun j : {i : Fin n // i ≠ k} => a j) (fun j => x' j)‖ ≤
      q * ∑ i : T.Channel 0, ‖T.correlation s (update a k ⟨0, T.actor 0 i⟩) x'‖ := by
    rw [Fin.sum_univ_one, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_mul (h2 i _ _ hw) (le_of_eq (congrArg norm (e2 i))) (norm_nonneg _) hq
  set S := ∑ i : T.Channel 0, ‖T.correlation s (update a k ⟨0, T.actor 0 i⟩) x'‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have := norm_le_norm_add_norm_sub' (T.correlation s a x) (∑ j : Fin (0 + 1),
    ∑ i : T.Channel j.val, T.coefficient (fun _ : Unit => a k) j.val i (fun _ => x k) (x' k) *
        T.grouped s (fun _ : Unit => (⟨j.val, T.actor j.val i⟩ : T.Tag)) (fun _ => x' k)
          (fun j : {i : Fin n // i ≠ k} => a j) (fun j => x' j))
  nlinarith [mul_le_mul_of_nonneg_right (le_max_right p q) hS, le_max_left p q]

/-- Near a separated configuration all phases are bounded together. The points are moved one at
a time; at the configuration itself the bound is continuity on the compact set of phases. -/
theorem exists_bound_near (R : T.Reconstructed) (O : T.OperatorProductExpansion) {n : ℕ}
    {x₀ : Points n} (h₀ : x₀ ∈ WilsonFamily.separated n) (k : ℕ) : ∀ a : Fin n → T.Tag,
    ∃ B : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (χ : T.Character) (x : Points n),
      (∀ i, ‖x i - x₀ i‖ ≤ r) → (∀ i : Fin n, k ≤ i.val → x i = x₀ i) →
        ‖T.correlation (some χ) a x‖ ≤ B := by
  induction k with
  | zero =>
    intro a
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
      (R.characterContinuity a x₀ h₀).continuousOn
    refine ⟨B, Eventually.of_forall fun r χ x _ hx => ?_⟩
    obtain rfl : x = x₀ := PiLp.ext fun i => hx i (Nat.zero_le _)
    exact hB χ (mem_univ _)
  | succ k ih =>
    intro a
    by_cases hk : k < n
    swap
    · obtain ⟨B, hB⟩ := ih a
      exact ⟨B, hB.mono fun r h χ x hx _ => h χ x hx fun i hi => absurd i.2 (by omega)⟩
    obtain ⟨c, hc, hsep⟩ : ∃ c : ℝ, 0 < c ∧ ∀ i j, i ≠ j → c ≤ ‖x₀ i - x₀ j‖ := by
      have h : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → c ≤ ‖x₀ i - x₀ j‖ := by
        refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
        by_cases hij : i = j
        · exact Eventually.of_forall fun _ h => absurd hij h
        · have : 0 < ‖x₀ i - x₀ j‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hij (h₀ h))
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds this)] with c hc _ using le_of_lt hc
      obtain ⟨c, hc', hc⟩ := (h.and self_mem_nhdsWithin).exists
      exact ⟨c, hc, hc'⟩
    let κ : Fin n := ⟨k, hk⟩
    choose B hB using fun i : T.Channel 0 => ih (update a κ ⟨0, T.actor 0 i⟩)
    obtain ⟨r₁, ⟨B₁, hB₁, move⟩, hr₁⟩ :=
      ((O.move R κ a (half_pos hc)).and self_mem_nhdsWithin).exists
    refine ⟨B₁ * (1 + ∑ i, B i), ?_⟩
    have small : ∀ᶠ r : ℝ in 𝓝[>] 0, r < min r₁ (c / 4) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hr₁ (by positivity)))
    filter_upwards [eventually_all.2 hB, small, self_mem_nhdsWithin] with r hr hsmall hr0 χ x hx hfix
    have hrc : r < c / 4 := hsmall.trans_le (min_le_right _ _)
    let x' : Points n := WithLp.toLp 2 (update x.ofLp κ (x₀ κ))
    have hself : x' κ = x₀ κ := by simp [x']
    have hoff (i) (hi : i ≠ κ) : x' i = x i := by simp [x', hi]
    have hx' (i) : ‖x' i - x₀ i‖ ≤ r := by
      by_cases hi : i = κ
      · rw [hi, hself, sub_self, norm_zero]; exact le_of_lt hr0
      · rw [hoff i hi]; exact hx i
    have far (y : Points n) (hy : ∀ i, ‖y i - x₀ i‖ ≤ r) (i j) (hij : i ≠ j) :
        c / 2 ≤ ‖y i - y j‖ := by
      have h1 := hsep i j hij
      have h2 : x₀ i - x₀ j = (y i - y j) - (y i - x₀ i) + (y j - x₀ j) := by abel
      have h3 := norm_add_le ((y i - y j) - (y i - x₀ i)) (y j - x₀ j)
      have h4 := norm_sub_le (y i - y j) (y i - x₀ i)
      rw [← h2] at h3
      linarith [hy i, hy j]
    have sep (y : Points n) (hy : ∀ i, ‖y i - x₀ i‖ ≤ r) : y ∈ WilsonFamily.separated n := by
      intro i j h
      by_contra hij
      have h1 := far y hy i j hij
      have h2 : y i = y j := h
      rw [h2, sub_self, norm_zero] at h1
      linarith
    refine (move (some χ) x x' (sep x hx) (sep x' hx') (fun i hi => (hoff i hi).symm) ?_
      (far x' hx')).trans ?_
    · rw [hself]; exact (hx κ).trans (hsmall.trans_le (min_le_left _ _)).le
    · refine mul_le_mul_of_nonneg_left (add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _) hB₁
      refine hr i χ x' hx' fun j hj => ?_
      by_cases h : j = κ
      · rw [h, hself]
      · rw [hoff j h]
        exact hfix j (Nat.lt_of_le_of_ne hj fun e => h (Fin.ext e.symm))

/-- **The phases are bounded together on compact sets of separated points.** Upstream does not
state this. No Banach–Steinhaus argument is needed: the operator product expansion has an error
uniform in the phase and in the position of the other fields. -/
theorem uniformPhases (R : T.Reconstructed) (O : T.OperatorProductExpansion) :
    T.UniformPhases := by
  intro n a K hK hsep
  refine hK.induction_on (p := fun S => ∃ B : ℝ, ∀ χ, ∀ x ∈ S, ‖T.correlation (some χ) a x‖ ≤ B)
    ⟨0, by simp⟩ (fun S S' h ⟨B, hB⟩ => ⟨B, fun χ x hx => hB χ x (h hx)⟩) ?_ fun x₀ hx₀ => ?_
  · rintro S S' ⟨B, hB⟩ ⟨B', hB'⟩
    refine ⟨max B B', fun χ x hx => ?_⟩
    rcases hx with hx | hx
    · exact (hB χ x hx).trans (le_max_left _ _)
    · exact (hB' χ x hx).trans (le_max_right _ _)
  · obtain ⟨B, hB⟩ := exists_bound_near R O (hsep hx₀) n a
    obtain ⟨r, hr, hr0⟩ := (hB.and self_mem_nhdsWithin).exists
    refine ⟨_, nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hr0), B, fun χ x hx => ?_⟩
    refine hr χ x (fun i => ?_) fun i hi => absurd i.2 (by omega)
    exact (PiLp.norm_apply_le (x - x₀) i).trans (mem_ball_iff_norm.1 hx).le

end Hierarchy

/-! ## The upstream statement -/

namespace Upstream
variable {g : GaugeGroup}

/-- The color frame of upstream's `Maxwell.Coordinates` (`FreeFields.lean:30`). -/
structure ColorFrame (g : GaugeGroup) where
  m : ℕ
  matrix : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ
  colors : LinearMap.range matrix = g.lieAlgebra
  traceForm (c e : EuclideanSpace ℝ (Fin m)) : -(matrix c * matrix e).trace.re =
    ((g.n + 1 : ℕ) : ℝ) * inner ℝ c e

/-- Upstream `wilsonOneLoop` (`LatticeFields.lean:13`). -/
def oneLoop (B : ColorFrame g) : ℝ :=
  let E (i : Fin B.m) := B.matrix (EuclideanSpace.single i 1)
  let bracket (i j : Fin B.m) := E i * E j - E j * E i
  let casimir := (∑ i : Fin B.m, ∑ j : Fin B.m, -((bracket i j * bracket i j).trace).re) /
    (((g.n + 1 : ℕ) : ℝ) * (B.m : ℝ))
  11 * casimir / (48 * Real.pi ^ 2)

def block (C : WilsonFamily g) (m : ℕ) : ℕ :=
  (C.denominator (m + 1)).val / (C.denominator m).val

def logStep (C : WilsonFamily g) (m : ℕ) : ℝ :=
  Real.log (block C m : ℝ) / Real.log ((C.denominator m).val : ℝ)

def bareCenter (B : ColorFrame g) (C : WilsonFamily g) (reference : ℝ) (N : ℕ) : ℝ :=
  reference + (2 * oneLoop B) * Real.log ((C.denominator N).val : ℝ)

/-- Upstream `WilsonTrajectory` (`CutoffTrajectory.lean:30`): all that is said about the
couplings, besides `LatticeData.running`. -/
structure Trajectory (B : ColorFrame g) (C : WilsonFamily g) : Prop where
  denominatorZero : (C.denominator 0).val = 1
  divides (m : ℕ) : (C.denominator m).val ∣ (C.denominator (m + 1)).val
  blockOdd (m : ℕ) : Odd (block C m)
  blockLarge (m : ℕ) : 3 ≤ block C m
  periodFour (p : ℕ) : 4 ∣ (C.period p).val
  gentle : Tendsto (logStep C) atTop (𝓝 0)
  bare : ∃ reference : ℝ, 0 < reference ∧ (∀ p, C.beta 0 p = reference) ∧
    ∀ N p, C.beta N p ∈ Set.Icc (bareCenter B C reference N / 2)
      (2 * bareCenter B C reference N)

/-- Upstream `WilsonData` (`LatticeFields.lean:50`) without `raw`. -/
structure LatticeData (B : ColorFrame g) (C : WilsonFamily g) where
  regular : WilsonRegularity C
  positive : 0 < oneLoop B
  running (ε : ℝ) : 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ p,
    |C.beta N p / Real.log ((C.mesh N)⁻¹) - 2 * oneLoop B| < ε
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

variable {C : WilsonFamily g}

/-- The two fields that upstream's `Hierarchy` has and ours does not, with upstream's definition
of `centeredTrace` (`CorrelationHierarchy.lean:150`) as an equation. -/
structure StressData (T : Hierarchy C) where
  stress : Axis → Axis → T.Field 4
  unitAtFour : T.Field 4
  centered : T.centeredTrace = (∑ μ, stress μ μ) -
    T.correlation (some T.selected) (fun _ : Fin 1 => ⟨4, ∑ μ, stress μ μ⟩) 0 • unitAtFour

def wickAxis (a : Axis) : ℂ := if a = timeAxis then -Complex.I else 1

def minkowskiStress {T : Hierarchy C} (S : StressData T) (a b : Axis) : T.labels.carrier :=
  T.toLabel 4 ((-wickAxis a * wickAxis b) • S.stress a b)

/-- Upstream `WilsonData.AdjointOn` (`LatticeFields.lean:77`), first two fields. -/
structure AdjointOn {B : ColorFrame g} (D : LatticeData B C) (T : Hierarchy C) : Prop where
  covers : Function.Surjective T.project
  respects (v : C.Token) :
    T.toLabel (T.project (D.starToken v)).1 (T.project (D.starToken v)).2 =
      T.theory.adjointLabel (T.toLabel (T.project v).1 (T.project v).2)

abbrev JointTest (n : ℕ) := SchwartzMap (Points n) ℂ

/-- Upstream `Reconstruction.PhaseSource` (`VacuumReconstruction.lean:92`), all fields. -/
structure PhaseSource (T : Hierarchy C) (S : StressData T) (i : T.Character)
    (H : HilbertSpace) (A : WightmanTheory H T.labels) where
  axioms : A.Axioms
  faithful : A.fields.Faithful
  translations (x : Spacetime) (v : T.labels.carrier) :
    A.poincare.onLabels (A.poincare.pureTranslation x) v = v
  commonAdjoint : A.adjointLabel = T.theory.adjointLabel
  unitOperator (f : TestFunction) :
    A.fields.field (T.toLabel 4 S.unitAtFour) f = (∫ x, f x) • LinearMap.id (R := ℂ)
  stressAdjoint (a b : Axis) : A.adjointLabel (minkowskiStress S a b) = minkowskiStress S a b
  traceAdjoint : A.adjointLabel (T.toLabel 4 (∑ μ, S.stress μ μ)) =
    T.toLabel 4 (∑ μ, S.stress μ μ)
  centeredAdjoint : A.adjointLabel (T.toLabel 4 T.centeredTrace) = T.toLabel 4 T.centeredTrace
  wave (n : ℕ) : (Fin n → ℂ) → (Fin n → Space) →
    MultilinearMap ℂ (fun _ : Fin n => T.labels.carrier) ℂ
  surface (n : ℕ) : MultilinearMap ℂ (fun _ : Fin n => T.labels.carrier) (JointTest n →L[ℂ] ℂ)
  continuous (n : ℕ) (v : Fin n → T.labels.carrier) :
    ContinuousOn (fun p : (Fin n → ℂ) × (Fin n → Space) => wave n p.1 p.2 v)
      (Hierarchy.orderedTube n ×ˢ univ)
  holomorphic (n : ℕ) (v : Fin n → T.labels.carrier) (space : Fin n → Space) :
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

/-- Upstream `Reconstruction.Phases` (`VacuumReconstruction.lean:139`) without
`continuedStress`. -/
structure Phases (T : Hierarchy C) (S : StressData T) where
  phaseTheory : T.Character → Σ H : HilbertSpace, WightmanTheory H T.labels
  source (i : T.Character) : PhaseSource T S i (phaseTheory i).1 (phaseTheory i).2
  selectedTheory : phaseTheory T.selected = ⟨T.H, T.theory⟩
  selectedTube (n : ℕ) (v : Fin n → T.Tag) (z : Fin n → ℂ)
      (ordered : z ∈ Hierarchy.orderedTube n) (space : Fin n → Space) :
    (source T.selected).wave n z space (fun i => T.toLabel (v i).1 (v i).2) =
      T.continuation v z space
  characterContinuity (n : ℕ) (v : Fin n → T.labels.carrier) (f : JointTest n) :
    Continuous (fun i => (source i).surface n v f)

/-- The fields of upstream's `ContinuumLimit` (`Existence.lean:20`) that we use. -/
structure ContinuumLimit {B : ColorFrame g} (lattice : LatticeData B C) (volumes : ℕ → ℕ)
    (T : Hierarchy C) : Prop where
  smeared : C.Converges volumes (fun v => T.correlation none (T.project ∘ v))
  reconstruction : T.Reconstructed
  vacuumSectors : ∃ S : StressData T, Nonempty (Phases T S)
  adjoints : AdjointOn lattice T
  ope : T.OperatorProductExpansion
  trace : T.TraceTest

/-- Upstream `Construction.Realizes` (`Existence.lean:41`) for the family `C`. The trajectory,
the insertions and the couplings are fixed before the sequence of volumes. -/
def Realizes (C : WilsonFamily g) : Prop :=
  ∃ B : ColorFrame g, Trajectory B C ∧ ∃ lattice : LatticeData B C, ∀ p : ℕ → ℕ, StrictMono p →
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ T : Hierarchy C, ContinuumLimit lattice (p ∘ q) T

end Upstream

/-- **Upstream's final theorem** `YangMills.jointExistence`, in our definitions and restricted to
the fields listed at the top of this file. A hypothesis, not proved here. -/
def UpstreamExistence : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g, Upstream.Realizes C

/-! ## The laws -/

namespace Upstream
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

theorem LatticeData.tokenLaws {B : ColorFrame g} (D : LatticeData B C) :
    TokenLaws C D.starToken where
  translate v := Eventually.of_forall fun N p x b U => D.translate N p v x b U
  reflection v := D.reflection v

theorem PhaseSource.phaseContinuation {S : StressData T} {χ : T.Character} {H : HilbertSpace}
    {A : WightmanTheory H T.labels} (P : PhaseSource T S χ H A) :
    T.PhaseContinuation χ A
      (fun {n} v z y => P.wave n z y fun i => T.toLabel (v i).1 (v i).2) where
  axioms := P.axioms
  commonAdjoint := P.commonAdjoint
  continuous v := P.continuous _ _
  holomorphic v space := P.holomorphic _ _ space
  euclidean v x h := P.euclidean _ v x h
  growth v := P.sliceGrowth _ _
  boundary {n} v height h tests := by
    obtain ⟨f, hf, hs⟩ := P.tensor n (fun i => T.toLabel (v i).1 (v i).2) tests
    have := P.boundary n (fun i => T.toLabel (v i).1 (v i).2) height h f
    rw [hs] at this
    simpa only [hf] using this

/-- `PhaseContinuation` sees the continuation only on the ordered tube. -/
theorem phaseContinuation_congr {χ : T.Character} {H : HilbertSpace}
    {A : WightmanTheory H T.labels} {W W' : T.Continuation} (h : T.PhaseContinuation χ A W)
    (e : ∀ {n : ℕ} (v : Fin n → T.Tag), ∀ z ∈ Hierarchy.orderedTube n, ∀ y, W v z y = W' v z y) :
    T.PhaseContinuation χ A W' where
  axioms := h.axioms
  commonAdjoint := h.commonAdjoint
  continuous v := (h.continuous v).congr fun p hp => (e v p.1 hp.1 p.2).symm
  holomorphic v space := (h.holomorphic v space).congr fun z hz => (e v z hz space).symm
  euclidean v x hx := by
    rw [← h.euclidean v x hx]
    refine (e v _ ?_ _).symm
    intro i j hij
    simpa [Hierarchy.imaginaryTimes] using hx hij
  growth v := by
    obtain ⟨k, K, hK, hb⟩ := h.growth v
    refine ⟨k, K, hK, fun height gap hgap hh x => ?_⟩
    rw [← e v _ ?_ _]
    · exact hb height gap hgap hh x
    · intro i j hij
      have := hh i j hij
      simp [Hierarchy.complexShift]
      linarith [hgap.1]
  boundary v height hh tests := by
    refine (h.boundary v height hh tests).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hz : Hierarchy.complexShift r height x ∈ Hierarchy.orderedTube _ := by
      intro i j hij
      simpa [Hierarchy.complexShift] using mul_lt_mul_of_pos_left (hh hij) hr
    show W v _ _ * _ = W' v _ _ * _
    rw [e v _ hz]

theorem Phases.selected {S : StressData T} (P : Phases T S) :
    T.PhaseContinuation T.selected T.theory T.continuation := by
  have h1 := phaseContinuation_congr (P.source T.selected).phaseContinuation
    (W' := T.continuation) fun v z hz y => P.selectedTube _ v z hz y
  have key : ∀ q : Σ H : HilbertSpace, WightmanTheory H T.labels,
      T.PhaseContinuation T.selected q.2 T.continuation → q = ⟨T.H, T.theory⟩ →
        T.PhaseContinuation T.selected T.theory T.continuation := by
    rintro q h rfl; exact h
  exact key _ h1 P.selectedTheory

theorem ContinuumLimit.properties {B : ColorFrame g} {D : LatticeData B C} {order : ℕ → ℕ}
    (L : ContinuumLimit D order T) : T.Properties order :=
  ⟨L.smeared, L.reconstruction, L.ope, L.trace⟩

theorem ContinuumLimit.constructionLaws {B : ColorFrame g} {D : LatticeData B C}
    {order : ℕ → ℕ} (L : ContinuumLimit D order T) : Nonempty T.ConstructionLaws := by
  obtain ⟨S, ⟨P⟩⟩ := L.vacuumSectors
  exact ⟨{
    star := D.starToken
    tokens := D.tokenLaws
    adjoint := L.adjoints.respects
    phases := fun χ => ⟨_, _, _, (P.source χ).phaseContinuation⟩
    selected := P.selected
    uniform := Hierarchy.uniformPhases L.reconstruction L.ope }⟩

theorem Realizes.construction (h : Realizes C) : WilsonRegularity C ∧ ∀ p : ℕ → ℕ,
    StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧
      Nonempty T.ConstructionLaws := by
  obtain ⟨B, _, D, limits⟩ := h
  refine ⟨D.regular, fun p hp => ?_⟩
  obtain ⟨q, hq, T, L⟩ := limits p hp
  exact ⟨q, hq, T, L.properties, L.constructionLaws⟩

end Upstream

/-! ## The construction input -/

/-- The construction input without the box test. -/
def ConstructionInput : Prop := ∀ g : GaugeGroup, g.IsSimple → g.IsConnected →
  ∃ C : WilsonFamily g, WilsonRegularity C ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ,
    StrictMono q ∧ ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ Nonempty T.ConstructionLaws

/-- **Headline.** The published theorem gives everything except the box test. -/
theorem constructionInput_of_upstream (h : UpstreamExistence) : ConstructionInput := by
  intro g hg _
  obtain ⟨C, hC⟩ := h g hg
  exact ⟨C, hC.construction⟩

/-- **Headline.** If the box test holds at the couplings of a realized family, the group has a
passing construction. -/
theorem passingConstruction_of_realizes {g : GaugeGroup} {C : WilsonFamily g}
    (h : Upstream.Realizes C) (box : C.BoxPasses) : PassingConstruction g :=
  ⟨C, h.construction.1, box, h.construction.2⟩

/-! ## The couplings

`Realizes` gives `beta`; it cannot be chosen. It says that `beta 0 p` is one number, that
`beta N p` lies within a factor two of `reference + slope * log (denominator N)`, and that
`beta N p / log (denominator N)` tends to `slope`, uniformly in `p`. This fixes the lattice
length only up to a factor `exp (o (beta))`, which does not bound the physical size of a box
found at coupling `beta N p`. -/

/-- A seed at every large coupling, at most `K` times the length `ℓ β` in lattice units. For
`SU(2)` and `ℓ = twoLoopLength` this is `SU2ScalingSeed` of the main project, up to the
translation of its partition functions, which is not proved here. -/
def ScalingSeed (g : GaugeGroup) (haar : Measure g.image) (ℓ : ℝ → ℝ) : Prop :=
  ∃ K β₀ : ℝ, 0 < K ∧ ∀ β, β₀ ≤ β → ∃ L : ℕ+, 256 ≤ (L : ℕ) ∧ BoxTest g haar β L ∧
    (L : ℝ) ≤ K * ℓ β

/-- **The extra fact about the couplings.** The length `ℓ` at the bare coupling is at most a
fixed physical size, at infinitely many spacings for each large period. One-sided. -/
def WilsonFamily.Calibrated {g : GaugeGroup} (C : WilsonFamily g) (ℓ : ℝ → ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ℓ (C.beta N p) ≤ A * C.denominator N

/-- A passing box passes at all sizes at least `M` times larger, at the same coupling. A pure
lattice statement, needed because the box test wants one physical size. -/
def BoxPropagates (g : GaugeGroup) (haar : Measure g.image) : Prop :=
  ∃ M : ℕ+, ∀ β : ℝ, 0 < β → ∀ n : ℕ+, 256 ≤ (n : ℕ) → BoxTest g haar β n →
    ∀ m : ℕ+, (M * n : ℕ) ≤ m → BoxTest g haar β m

/-- The couplings tend to infinity, uniformly in the period. -/
theorem WilsonRegularity.tendsto_beta {g : GaugeGroup} {C : WilsonFamily g}
    (reg : WilsonRegularity C) (b : ℝ) : ∀ᶠ N : ℕ in atTop, ∀ p, b ≤ C.beta N p := by
  obtain ⟨slope, hs, h⟩ := reg.running
  have hlog : Tendsto (fun N => Real.log (C.mesh N)⁻¹) atTop atTop := by
    simp only [WilsonFamily.mesh, inv_inv]
    exact Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop)
  filter_upwards [h (slope / 2) (half_pos hs), hlog.eventually_gt_atTop 0,
    hlog.eventually_ge_atTop (2 * b / slope)] with N hN h0 hb p
  have h1 : slope / 2 < C.beta N p / Real.log (C.mesh N)⁻¹ := by
    linarith [(abs_lt.mp (hN p)).1]
  rw [lt_div_iff₀ h0] at h1
  rw [div_le_iff₀ hs] at hb
  linarith

/-- **Headline.** A seed at all large couplings gives the box test for the couplings of the
construction, if they are calibrated and boxes propagate. -/
theorem boxPasses_of_scalingSeed {g : GaugeGroup} {C : WilsonFamily g} {ℓ : ℝ → ℝ}
    (reg : WilsonRegularity C) (seed : ScalingSeed g C.haar ℓ) (cal : C.Calibrated ℓ)
    (prop : BoxPropagates g C.haar) : C.BoxPasses := by
  obtain ⟨K, β₀, hK, seed⟩ := seed
  obtain ⟨A, hA, cal⟩ := cal
  obtain ⟨M, prop⟩ := prop
  obtain ⟨R, hR⟩ := exists_nat_ge ((M : ℕ) * (K * A))
  refine ⟨R.succPNat, cal.mono fun p hp => ?_⟩
  refine (hp.and_eventually (reg.tendsto_beta (max β₀ 1))).mono ?_
  rintro N ⟨hN, hβ⟩
  obtain ⟨L, h256, hL, hLK⟩ := seed _ ((le_max_left _ _).trans (hβ p))
  refine prop _ (one_pos.trans_le ((le_max_right _ _).trans (hβ p))) L h256 hL _ ?_
  have hd : (0 : ℝ) < (C.denominator N : ℕ) := by exact_mod_cast (C.denominator N).pos
  have h1 : ((M : ℕ) : ℝ) * (L : ℕ) ≤ (M : ℕ) * (K * (A * (C.denominator N : ℕ))) :=
    mul_le_mul_of_nonneg_left (hLK.trans (mul_le_mul_of_nonneg_left hN hK.le)) (Nat.cast_nonneg _)
  have h2 : ((M : ℕ) : ℝ) * (K * (A * (C.denominator N : ℕ))) ≤
      (R + 1 : ℝ) * (C.denominator N : ℕ) := by
    nlinarith
  rw [PNat.mul_coe, Nat.succPNat_coe]
  exact_mod_cast h1.trans h2

theorem LatticeGap.mono {g : GaugeGroup} {haar : Measure g.image} {β : ℝ} {w : ℕ+} {r r' : ℝ}
    (h : LatticeGap g haar β w r) (h0 : 0 ≤ r) (hr : r ≤ r') : LatticeGap g haar β w r' := by
  obtain ⟨S, h1, h2⟩ := h
  refine ⟨S, fun i hi => (h1 i hi).trans (mul_le_mul_of_nonneg_right hr S.top_pos.le),
    fun t ht => (h2 t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (add_le_add_right (pow_le_pow_left₀ h0 hr _) _)
    (pow_nonneg S.top_pos.le _)

/-- One passing box of side `n ≥ 256` gives a lattice gap on every torus of side at least `2 n`.
This is `boxToLatticeGap` of `TransferGlue.lean` with its constants visible; same proof. -/
theorem latticeGap_of_boxTest {g : GaugeGroup} {haar : Measure g.image}
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {β : ℝ} (hβ : 0 ≤ β) {n : ℕ+}
    (hn : 256 ≤ (n : ℕ)) (hbox : BoxTest g haar β n) {w : ℕ+} (hw : 2 * (n : ℕ) ≤ w) :
    LatticeGap g haar β w (Real.exp (-(1 / 100 / ((n : ℕ) : ℝ)))) := by
  have hZ := (wilsonTransferFacts g haar hβ).transferFacts
  have hbox' := (boxTest_iff g haar β n).1 hbox
  obtain ⟨ι, μ, j, h⟩ := hZ.exists_spectrum (b := w) (c := w) (d := w) (by omega) (by omega)
    (by omega)
  have hn0 : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  refine ⟨⟨ι, μ, j, h.nonneg, h.le_top, h.top_pos, fun t ht => ?_⟩, fun i hi => ?_, fun t ht => ?_⟩
  · have := h.hasSum t ht
    simp only [boxZ_slab] at this
    exact this
  · exact (div_le_iff₀ h.top_pos).1 (Lattice.gap_of_box hZ hn hbox' hw h i hi)
  · have h1 := (Lattice.trace_tail_of_box hZ hn hbox' (s := w) (S := t) hw (by omega) (by omega)
      h).1
    rw [boxZ_slab] at h1
    have h2 : Real.exp (-(1 / 100 / ((n : ℕ) : ℝ))) ^ (t : ℕ) =
        Real.exp (-(((t : ℕ) : ℝ) / (100 * (n : ℕ)))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    show _ ≤ (1 + _) * μ j ^ (t : ℕ)
    rw [h2, ← div_le_iff₀ (pow_pos h.top_pos _)]
    linarith

/-- **Headline.** Without `BoxPasses` and `BoxPropagates`: a seed at all large couplings and
calibration give the lattice gap in physical units, which is all that
`uniformGap_of_pieces` takes from the box test. So calibration is the only extra fact. -/
theorem physicalGap_of_scalingSeed {g : GaugeGroup} {C : WilsonFamily g} {ℓ : ℝ → ℝ}
    (reg : WilsonRegularity C) (seed : ScalingSeed g C.haar ℓ) (cal : C.Calibrated ℓ) :
    ∃ m : ℝ, 0 < m ∧ PhysicalGap C m := by
  haveI := C.probability
  haveI := C.invariantHaar
  obtain ⟨K, β₀, hK, seed⟩ := seed
  obtain ⟨A, hA, cal⟩ := cal
  refine ⟨1 / 100 / (K * A), by positivity, ?_⟩
  have hper : ∀ᶠ p : ℕ in atTop, 2 * (K * A) ≤ (C.period p : ℕ) :=
    (tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop).eventually_ge_atTop _
  filter_upwards [cal, hper] with p hp hkp
  refine (hp.and_eventually (reg.tendsto_beta (max β₀ 0))).mono ?_
  rintro N ⟨hN, hβ⟩
  obtain ⟨L, h256, hL, hLK⟩ := seed _ ((le_max_left _ _).trans (hβ p))
  have hd : (0 : ℝ) < (C.denominator N : ℕ) := by exact_mod_cast (C.denominator N).pos
  have hL0 : (0 : ℝ) < (L : ℕ) := by exact_mod_cast L.pos
  have hLd : ((L : ℕ) : ℝ) ≤ K * A * (C.denominator N : ℕ) := by
    rw [mul_assoc]; exact hLK.trans (mul_le_mul_of_nonneg_left hN hK.le)
  refine (latticeGap_of_boxTest ((le_max_right _ _).trans (hβ p)) h256 hL ?_).mono
    (Real.exp_pos _).le (Real.exp_le_exp.2 (neg_le_neg ?_))
  · have : (2 : ℝ) * (L : ℕ) ≤ (C.period p : ℕ) * (C.denominator N : ℕ) :=
      (mul_le_mul_of_nonneg_left hLd zero_le_two).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hkp hd.le)
    rw [PNat.mul_coe]; exact_mod_cast this
  · rw [WilsonFamily.mesh, ← div_eq_mul_inv, div_div (1 / 100 : ℝ)]
    exact div_le_div_of_nonneg_left (by norm_num) hL0 hLd

/-- The form of the two-loop length, `s` being the slope of the coupling. For `SU(2)`,
`s = 11 / (3 π²)` and `κ = 51 / 121`, up to a constant factor. -/
def runningLength (s κ β : ℝ) : ℝ := β ^ (-κ) * Real.exp (β / s)

/-- **Calibration does not follow from what upstream states about the couplings.** Changing only
`beta`, all clauses of `Trajectory` and `LatticeData` can hold without it. (The continuum limit
at the new couplings is not claimed, so this does not show that `Realizes` fails to give it.) -/
theorem exists_uncalibrated {g : GaugeGroup} {C : WilsonFamily g} {B : Upstream.ColorFrame g}
    (tr : Upstream.Trajectory B C) (D : Upstream.LatticeData B C) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ b : ℕ → ℕ → ℝ, Upstream.Trajectory B { C with beta := b } ∧
      Nonempty (Upstream.LatticeData B { C with beta := b }) ∧
      ¬ WilsonFamily.Calibrated { C with beta := b } (runningLength (2 * Upstream.oneLoop B) κ) := by
  set s := 2 * Upstream.oneLoop B with hsdef
  have hs : 0 < s := by have := D.positive; positivity
  let X : ℕ → ℝ := fun N => Real.log ((C.denominator N).val : ℝ)
  have hX0 (N) : 0 ≤ X N := Real.log_nonneg (by exact_mod_cast (C.denominator N).pos)
  have hX : Tendsto X atTop atTop := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop)
  have hY : Tendsto (fun N => √(X N)) atTop atTop := Real.tendsto_sqrt_atTop.comp hX
  let ρ : ℝ := 1 / (4 * s)
  have hρ : 0 < ρ := by positivity
  let b : ℕ → ℕ → ℝ := fun N _ => ρ + s * X N + √(X N)
  have hrun (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ p : ℕ,
      |b N p / Real.log (C.mesh N)⁻¹ - s| < ε := by
    have hlim : Tendsto (fun N => ρ * (X N)⁻¹ + (√(X N))⁻¹) atTop (𝓝 0) := by
      simpa using (hX.inv_tendsto_atTop.const_mul ρ).add hY.inv_tendsto_atTop
    filter_upwards [(tendsto_order.1 hlim).2 ε hε, hX.eventually_gt_atTop 0] with N hN h0 p
    have e : Real.log (C.mesh N)⁻¹ = X N := by simp only [WilsonFamily.mesh, inv_inv]; rfl
    have hy : 0 < √(X N) := Real.sqrt_pos.2 h0
    have e2 : b N p / X N - s = ρ * (X N)⁻¹ + (√(X N))⁻¹ := by
      have h3 : √(X N) / X N = (√(X N))⁻¹ := by
        rw [div_eq_iff h0.ne', inv_mul_eq_div, eq_div_iff hy.ne', Real.mul_self_sqrt h0.le]
      show (ρ + s * X N + √(X N)) / X N - s = _
      rw [add_div, add_div, h3, mul_div_cancel_right₀ _ h0.ne', div_eq_mul_inv]
      ring
    rw [e, e2, abs_of_nonneg (by positivity)]
    exact hN
  refine ⟨b, ?_, ⟨?_⟩, ?_⟩
  · exact {
      denominatorZero := tr.denominatorZero
      divides := tr.divides
      blockOdd := tr.blockOdd
      blockLarge := tr.blockLarge
      periodFour := tr.periodFour
      gentle := tr.gentle
      bare := by
        refine ⟨ρ, hρ, fun p => ?_, fun N p => ?_⟩
        · have : X 0 = 0 := by simp only [X, tr.denominatorZero, Nat.cast_one, Real.log_one]
          show ρ + s * X 0 + √(X 0) = ρ
          rw [this]; simp
        · have hc : Upstream.bareCenter B { C with beta := b } ρ N = ρ + s * X N := rfl
          have h1 := Real.sq_sqrt (hX0 N)
          have h2 := Real.sqrt_nonneg (X N)
          have h3 : √(X N) ≤ ρ + s * X N := by
            have : 0 ≤ s * (√(X N) - 1 / (2 * s)) ^ 2 := by positivity
            have e : s * (√(X N) - 1 / (2 * s)) ^ 2 = s * √(X N) ^ 2 - √(X N) + ρ := by
              simp only [ρ]; field_simp; ring
            rw [e, h1] at this
            linarith
          have h4 := mul_nonneg hs.le (hX0 N)
          rw [hc]
          constructor
          · show _ ≤ ρ + s * X N + √(X N); linarith
          · show ρ + s * X N + √(X N) ≤ _; linarith }
  · exact {
      regular := ⟨⟨s, hs, hrun⟩, D.regular.continuous, D.regular.invariant, D.regular.localSupport⟩
      positive := D.positive
      running := hrun
      translate := D.translate
      conjugate := D.conjugate
      conjugate_involutive := D.conjugate_involutive
      starToken := D.starToken
      star_involutive := D.star_involutive
      reality := D.reality
      reflection := D.reflection }
  · rintro ⟨A, hA, h⟩
    obtain ⟨p, hp⟩ := h.exists
    refine hp ?_
    let c : ℝ := ρ + s + 1
    have hc : 0 < c := by positivity
    have hexp := (tendsto_exp_mul_div_rpow_atTop (2 * κ) s⁻¹ (inv_pos.2 hs)).comp hY
    filter_upwards [hexp.eventually_gt_atTop (A * c ^ κ), hY.eventually_ge_atTop 1] with N hN h1
    simp only [comp_apply] at hN
    set y := √(X N) with hy
    have hy0 : 0 < y := one_pos.trans_le h1
    have hyX : y ^ 2 = X N := Real.sq_sqrt (hX0 N)
    have hb : b N p ≤ c * y ^ 2 := by
      show ρ + s * X N + y ≤ _
      rw [← hyX]; simp only [c]
      have h2 : y ≤ y ^ 2 := by nlinarith
      have h3 : ρ ≤ ρ * y ^ 2 := le_mul_of_one_le_right hρ.le (h1.trans h2)
      linarith
    have hb0 : 0 < b N p := by
      have := mul_nonneg hs.le (hX0 N)
      show 0 < ρ + s * X N + y
      linarith
    have hpow : b N p ^ κ ≤ c ^ κ * y ^ (2 * κ) := by
      refine (Real.rpow_le_rpow hb0.le hb hκ).trans (le_of_eq ?_)
      rw [Real.mul_rpow hc.le (by positivity), Real.rpow_mul hy0.le]
      norm_cast
    have hd : ((C.denominator N).val : ℝ) = Real.exp (X N) :=
      (Real.exp_log (by exact_mod_cast (C.denominator N).pos)).symm
    show ¬ (runningLength s κ (b N p) ≤ A * ((C.denominator N).val : ℝ))
    rw [not_le, hd, runningLength, Real.rpow_neg hb0.le, inv_mul_eq_div,
      lt_div_iff₀ (Real.rpow_pos_of_pos hb0 _)]
    have hyk : 0 < y ^ (2 * κ) := Real.rpow_pos_of_pos hy0 _
    rw [lt_div_iff₀ hyk] at hN
    have e : Real.exp (X N) * Real.exp (s⁻¹ * y) ≤ Real.exp (b N p / s) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      show _ ≤ (ρ + s * X N + y) / s
      rw [add_div, add_div, mul_div_cancel_left₀ _ hs.ne', inv_mul_eq_div]
      have : 0 < ρ / s := by positivity
      linarith
    calc A * Real.exp (X N) * b N p ^ κ
        ≤ A * Real.exp (X N) * (c ^ κ * y ^ (2 * κ)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = Real.exp (X N) * (A * c ^ κ * y ^ (2 * κ)) := by ring
      _ < Real.exp (X N) * Real.exp (s⁻¹ * y) :=
          mul_lt_mul_of_pos_left hN (Real.exp_pos _)
      _ ≤ _ := e

end YangMills

#print axioms YangMills.Hierarchy.uniformPhases
#print axioms YangMills.constructionInput_of_upstream
#print axioms YangMills.passingConstruction_of_realizes
#print axioms YangMills.boxPasses_of_scalingSeed
#print axioms YangMills.exists_uncalibrated
#print axioms YangMills.physicalGap_of_scalingSeed
