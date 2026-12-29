import MassGap.Reduction
import MassGap.TubeUniqueness

/-! The excited state (`ExcitedState` in `Reduction.lean`), under one extra clause.

If every vector is a multiple of the vacuum, a smeared field with zero vacuum expectation
is the zero operator, so `centeredTrace = 0`. The step from there to a vanishing two-point
correlation needs a clause that `Hierarchy.Properties` does not contain. Either of these
two is enough:

* `ContinuousContinuation`: the continuation of the trace two-point function is jointly
  continuous in times and space. Then zero boundary values force zero correlation
  (`TubeUniqueness.lean`).
* `ZeroInsertion`: the selected two-point correlation of two zero dimension-4 insertions
  is zero. This is a special case of the linear-insertion clause of a later specification.

Why this argument needs a clause: `Reconstructed.analytic` fixes the space points.
`Reconstructed.smooth` controls the dependence on space only at imaginary times, and that
does not bound the continuation at other times. For example `exp ((z ^ 2 - 1) / ρ ^ 2)`,
set to `0` at `ρ = 0`, is smooth in `(t, ρ)` at `z = t * I`, but is unbounded near `ρ = 0`
for real `z > 1`. `Reconstructed.boundary` uses Lean's integral, which is `0` for a
non-integrable function, so a zero limit there carries no information unless the integrand
is known to be locally integrable. This explains the gap; it is not a counterexample.
`ExcitedState` itself is neither proved nor refuted here.

Steps 1 and 3 are adapted from `bridge/EX02/Excited.lean` in
`JoseClaudioSJr/yang-mills-mass-gap-lean` (MIT), which treats a later specification
with linear insertion. -/

set_option autoImplicit false
noncomputable section
namespace YangMills
open Filter Set MeasureTheory Function
open scoped Topology InnerProductSpace

namespace Hierarchy
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- The pair of centered-trace insertions used by `traceTwo`. -/
def tracePair : Fin 2 → T.Tag := fun _ => ⟨4, T.centeredTrace⟩

/-- MISSING CLAUSE, form A. The continuation of the trace two-point function is jointly
continuous on the ordered tube times space. -/
def ContinuousContinuation : Prop :=
  ContinuousOn (uncurry (T.continuation T.tracePair)) (orderedTube 2 ×ˢ univ)

/-- MISSING CLAUSE, form B. Two zero insertions of dimension 4 have zero selected
correlation at separated points. -/
def ZeroInsertion : Prop :=
  ∀ x ∈ WilsonFamily.separated 2,
    T.correlation (some T.selected) (fun _ : Fin 2 => (⟨4, 0⟩ : T.Tag)) x = 0

variable {T}

theorem time_timePair_zero (r : ℝ) : time ((timePair r).ofLp 0) = -(r / 2) := by
  simp [timePair, time, timeAxis, Fin.snoc, Fin.append, Fin.addCases]

theorem time_timePair_one (r : ℝ) : time ((timePair r).ofLp 1) = r / 2 := by
  simp [timePair, time, timeAxis, Fin.snoc, Fin.append, Fin.addCases]

theorem timePair_ordered {r : ℝ} (hr : 0 < r) :
    StrictMono fun i => time ((timePair r).ofLp i) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  show time ((timePair r).ofLp 0) < time ((timePair r).ofLp 1)
  rw [time_timePair_zero, time_timePair_one]
  linarith

theorem timePair_separated {r : ℝ} (hr : 0 < r) :
    timePair r ∈ WilsonFamily.separated 2 := by
  intro i j hij
  exact (timePair_ordered hr).injective (congrArg time hij)

/-- The trace correlation cannot vanish at all positive separations. -/
theorem TraceTest.not_traceTwo_eq_zero (hT : T.TraceTest) :
    ¬ ∀ r : ℝ, 0 < r → T.traceTwo r = 0 := by
  intro zero
  have ev : (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r) =ᶠ[𝓝[>] 0]
      fun _ => (0 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [zero r hr, smul_zero]
  have eq := tendsto_nhds_unique (hT.shortDistance.congr' ev) tendsto_const_nhds
  exact hT.amplitudePositive.ne' (by exact_mod_cast eq)

/-- With a zero centered trace, all vacuum expectations of the trace pair vanish. -/
theorem vacuumExpectation_tracePair (h0 : T.centeredTrace = 0)
    (tests : Fin 2 → YangMills.TestFunction) :
    T.theory.fields.vacuumExpectation
      (fun i => T.toLabel (T.tracePair i).1 (T.tracePair i).2) tests = 0 := by
  have hl : T.toLabel 4 T.centeredTrace = 0 := by rw [h0]; exact map_zero _
  have hf : T.theory.fields.field 0 = 0 := map_zero _
  have key : T.theory.fields.vector (List.ofFn fun i =>
      (T.toLabel (T.tracePair i).1 (T.tracePair i).2, tests i)) = 0 := by
    rw [List.ofFn_succ]
    show T.theory.fields.field (T.toLabel 4 T.centeredTrace) _ _ = 0
    rw [hl, hf]; rfl
  unfold FieldSystem.vacuumExpectation
  rw [key]
  exact inner_zero_right _

/-- Step 1, form A: joint continuity of the continuation makes the trace nonzero. -/
theorem centeredTrace_ne_zero_of_continuous (hR : T.Reconstructed) (hT : T.TraceTest)
    (hc : T.ContinuousContinuation) : T.centeredTrace ≠ 0 := by
  intro h0
  refine hT.not_traceTwo_eq_zero fun r hr => ?_
  have ord := timePair_ordered hr
  have vanish := eq_zero_of_boundary_zero hc (hR.analytic T.tracePair)
    (fun height hh tests => by
      have := hR.boundary T.tracePair height hh tests
      rwa [vacuumExpectation_tracePair h0] at this) (timePair r) ord
  rw [hR.root T.tracePair (timePair r) ord] at vanish
  exact vanish

/-- Step 1, form B. -/
theorem centeredTrace_ne_zero_of_zeroInsertion (hT : T.TraceTest) (hz : T.ZeroInsertion) :
    T.centeredTrace ≠ 0 := by
  intro h0
  refine hT.not_traceTwo_eq_zero fun r hr => ?_
  have := hz _ (timePair_separated hr)
  rwa [← h0] at this

/-- Steps 2 and 3, using only `Properties`: a nonzero centered trace gives a state outside
the vacuum line. -/
theorem exists_excited_of_centeredTrace_ne_zero (hR : T.Reconstructed) (hT : T.TraceTest)
    (hne : T.centeredTrace ≠ 0) :
    ∃ ψ : T.H.carrier, ∀ c : ℂ, c • T.theory.fields.vacuum.1 ≠ ψ := by
  by_contra hcon
  push Not at hcon
  set F := T.theory.fields
  have hΩ : ⟪F.vacuum.1, F.vacuum.1⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hR.axioms.w1.domain.normalizedVacuum]; simp
  have hlabel : T.toLabel 4 T.centeredTrace ≠ 0 := fun h =>
    hne (hR.injective 4 (h.trans (map_zero _).symm))
  obtain ⟨f, hf⟩ := hR.faithful _ hlabel
  have hvac : F.field (T.toLabel 4 T.centeredTrace) f F.vacuum = 0 := by
    apply Subtype.ext
    obtain ⟨c, hc⟩ := hcon (F.field (T.toLabel 4 T.centeredTrace) f F.vacuum).1
    have h := hT.centered f
    rw [← hc, inner_smul_right, hΩ, mul_one] at h
    rw [← hc, h, zero_smul]; rfl
  refine hf (LinearMap.ext fun d => ?_)
  obtain ⟨c, hc⟩ := hcon d.1
  have hd : d = c • F.vacuum := Subtype.ext hc.symm
  rw [hd, map_smul, hvac, smul_zero]; rfl

/-- **Excited state, form A.** -/
theorem exists_excited_of_continuous (hR : T.Reconstructed) (hT : T.TraceTest)
    (hc : T.ContinuousContinuation) :
    ∃ ψ : T.H.carrier, ∀ c : ℂ, c • T.theory.fields.vacuum.1 ≠ ψ :=
  exists_excited_of_centeredTrace_ne_zero hR hT (centeredTrace_ne_zero_of_continuous hR hT hc)

/-- **Excited state, form B.** -/
theorem exists_excited_of_zeroInsertion (hR : T.Reconstructed) (hT : T.TraceTest)
    (hz : T.ZeroInsertion) :
    ∃ ψ : T.H.carrier, ∀ c : ℂ, c • T.theory.fields.vacuum.1 ≠ ψ :=
  exists_excited_of_centeredTrace_ne_zero hR hT (centeredTrace_ne_zero_of_zeroInsertion hT hz)

end Hierarchy

/-- `ExcitedState` follows if every hierarchy with `Properties` has the missing clause,
in either form. The hypothesis is not known to follow from `Properties`. -/
theorem excitedState_of_clause
    (clause : ∀ (g : GaugeGroup) (C : WilsonFamily g), g.IsSimple → WilsonRegularity C →
      ∀ (order : ℕ → ℕ) (T : Hierarchy C), StrictMono order → T.Properties order →
        T.ContinuousContinuation ∨ T.ZeroInsertion) : ExcitedState := by
  intro g C hg reg order T ho props
  rcases clause g C hg reg order T ho props with h | h
  · exact Hierarchy.exists_excited_of_continuous props.reconstruction props.nonfree h
  · exact Hierarchy.exists_excited_of_zeroInsertion props.reconstruction props.nonfree h

/-- Input 1 with the missing clause added to what the construction must supply. -/
def ConstructionPassingBoxWithClause : Prop := ∀ g : GaugeGroup, g.IsSimple →
  ∃ C : WilsonFamily g, WilsonRegularity C ∧ C.BoxPasses ∧ ∀ p : ℕ → ℕ, StrictMono p →
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧
      (T.ContinuousContinuation ∨ T.ZeroInsertion)

/-- The target from two inputs: `ExcitedState` is no longer needed once the construction
supplies the missing clause. -/
theorem existenceAndMassGap_of_two_inputs (box : ConstructionPassingBoxWithClause)
    (transfer : BoxTransfer) : ExistenceAndMassGap := by
  intro g hg
  obtain ⟨C, reg, pass, orders⟩ := box g hg
  refine ⟨C, reg, fun p hp => ?_⟩
  obtain ⟨q, hq, T, props, clause⟩ := orders p hp
  have hψ : ∃ ψ : T.H.carrier, ∀ c : ℂ, c • T.theory.fields.vacuum.1 ≠ ψ := by
    rcases clause with h | h
    · exact Hierarchy.exists_excited_of_continuous props.reconstruction props.nonfree h
    · exact Hierarchy.exists_excited_of_zeroInsertion props.reconstruction props.nonfree h
  obtain ⟨ψ, hψ⟩ := hψ
  exact ⟨q, hq, T, props, transfer g C hg reg pass _ T (hp.comp hq) props,
    WightmanTheory.bddAbove_energyGap props.reconstruction.axioms.w0 hψ⟩

end YangMills

#print axioms YangMills.Hierarchy.eq_zero_of_boundary_zero
#print axioms YangMills.Hierarchy.exists_excited_of_continuous
#print axioms YangMills.Hierarchy.exists_excited_of_zeroInsertion
#print axioms YangMills.excitedState_of_clause
#print axioms YangMills.existenceAndMassGap_of_two_inputs
