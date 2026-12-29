> **Adopted.** Blaise approved this goal on 2026-12-28, after the published statement was proved to
> imply `UpstreamFullExistence` (`translation/`). The coupling's possible drift with the volume is left as
> it is, because removing it would go beyond the published theorem.

# Proposal: a stronger goal, `YangMillsMassGapStrong` (2026-12-28)

A proposal for Blaise to accept or reject. The approved goal is still `YangMillsMassGap`
(`Goal.lean`). No existing file was changed. The mass gap is not proved, and neither goal is.

`YangMillsMassGapStrong` (`GoalStrong.lean:104`) is the whole final statement of the later
upstream theorem `YangMills.jointExistence`
(`yang-mills-group/OpenAI-YM-20261104`, commit `c1bb5a5566b2bad9d593980d470439f815895317`,
Apache-2.0), restated in our definitions, for connected groups, with `HasMassGap` of the
selected theory added to each continuum limit. Upstream was read, not built or run.

## A. Does the later specification fix the findings of `Review.md`?

Upstream line numbers are in `lean/YangMills/` at that commit. "Lean" marks what is proved in
`GoalStrongSanity.lean`; the rest is an informal reading.

| # | Finding | Verdict | Deciding clause |
|---|---|---|---|
| 1 | Field content may be incomplete | **Fixed in substance** | `ShortDistance.lean:13,20,104` |
| 2 | Trace field not tied to Tr F² | **Fixed, as the trace of the stress tensor**; no lattice formula | `CorrelationHierarchy.lean:146,150`, `StressTensor.lean:83` |
| 3 | Any slope; drifting coupling | **Slope fixed (Lean). Drift in the volume not fixed (Lean)** | `LatticeFields.lean:53`, `CutoffTrajectory.lean:37` |
| 4 | No stress tensor | **Fixed** | `Existence.lean:35`, `VacuumReconstruction.lean:141` |
| 5 | Trace normalization has no content | **Fixed (Lean for the scale)**; OPE coefficients still not prescribed | `StressTensor.lean:83` |

### 1. Field content

```
abbrev Frame := (d : ℕ) → B.sector d ≃ₗ[ℂ] T.Field d            -- ShortDistance.lean:13
  frame : ℝ → Frame B T                                          -- :20
  mixed ... : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ s : Option T.Character,
      MixedMomentBound B T r (S.frame r) j fields marked components K ε s   -- :104
  sector_iff (d p) : p ∈ sector d ↔ toCoordinates.Admissible d p  -- FreeFields.lean:101
  covers : Surjective (fun a : T.Tag => T.toLabel a.1 a.2)        -- CorrelationHierarchy.lean:122
```

`B.sector d` is the space of polynomials of weight at most `d` in the on-shell jets of the free
curvature (Bianchi identity and free field equation imposed in `OnShell`), invariant under the
adjoint action. For every radius the fields of dimension at most `d` are linearly isomorphic to
it, and under that isomorphism every correlation, in every phase, with all derivatives, tends
to the free Wick moment. `detected` (`FreeFields.lean:108`) says no reference field has all
moments zero, so the comparison cannot be met by padding. `covers` says there are no other
labels. This is the stronger of the two fixes that `Review.md` proposed, in asymptotic form.

- Lean: `ContinuumLimit.finrank_field` (`GoalStrongSanity.lean:58`), `finrank (T.Field d) =
  finrank (B.sector d)`; `ContinuumLimit.one_lt_finrank_four` (`:289`), at least two fields at
  dimension four for a simple group, so the count is not vacuous.
- The example of the review (for SU(3), drop the fields odd under charge conjugation) fails the
  count: the reference contains the odd polynomials. Informal.
- What is not fixed: the correspondence is through short-distance behaviour only. The lattice
  insertions are not prescribed as transcriptions of the polynomials, and the frame is chosen
  by the prover at each radius. `FrameBounds` (`:100`) limits how it may vary.

### 2. The trace field

```
def stressTrace : T.Field 4 := ∑ μ, T.stress μ μ                 -- CorrelationHierarchy.lean:146
def centeredTrace : T.Field 4 := T.stressTrace -
    T.correlation (some T.selected) (fun _ : Fin 1 => ⟨4, T.stressTrace⟩) 0 • T.unitAtFour   -- :150
  translation ... : T.translationFlux s x v q χ b =
      Ward.firstDerivative b (T.correlation s (Fin.cons ⟨d, v⟩ q)) x        -- StressTensor.lean:83
  stress (a b : Axis) : Tendsto (fun r => S.frame (S.radius 0) 4 ((S.frame r 4).symm
      (((r ^ 4 : ℝ) : ℂ) • T.stress a b))) (𝓝[>] 0) (𝓝 (S.frame (S.radius 0) 4 (B.stress a b)))
                                                                  -- ShortDistance.lean:101
  traceAdjoint : A.adjointLabel (T.toLabel 4 T.stressTrace) = T.toLabel 4 T.stressTrace
                                                                  -- VacuumReconstruction.lean:104
```

`centeredTrace` is no longer a free choice. It is the vacuum-subtracted trace of a tensor that
is symmetric, conserved, a tensor under rotations, generates translations and rotations of every
correlation in every phase, is self-adjoint, and at short distance is the Maxwell stress tensor
`-(F_al F_bl - ¼ δ_ab F²)` (`stress_eval`, `FreeFields.lean:106`). It is a scalar because of
`StressWardLaws.tensor`. By the count in finding 1 the only fields of dimension at most four are
the unit and quadratic invariants, so such a tensor is unique up to `δ_ab` times the unit,
which the centering removes (informal).

This ties the field to the stress tensor, which is the object the trace anomaly is about, and
not to a plaquette formula as the review suggested. The operator identity
`Θ = (β(g)/2g) Tr F²` is not stated; its consequence for the two-point function is
(`TraceTest.shortDistance`). The constant `3 dim G / π⁴` agrees with that identity and one-loop
running (checked by hand).

### 3. The couplings

```
  running (ε : ℝ) : 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ p,
    |C.beta N p / Real.log ((C.mesh N)⁻¹) - 2 * wilsonOneLoop B| < ε       -- LatticeFields.lean:53
  bare : ∃ reference : ℝ, 0 < reference ∧ (∀ p, C.beta 0 p = reference) ∧
    ∀ N p, C.beta N p ∈ Set.Icc (wilsonBareCenter B C reference N / 2)
      (2 * wilsonBareCenter B C reference N)                               -- CutoffTrajectory.lean:37
  beta : ℕ → ℕ → ℝ                                                         -- WilsonLattice.lean:40
```

- Slope: fixed at `2 * wilsonOneLoop B = 11 C (n+1) / (24 π²)`, which for `SU(N)` is
  `11 N² / (12 π²)`, the value the review asked for. Lean: `WilsonData.slope_eq` (`:71`).
- Drift: `beta` still depends on the volume index `p`. Lean: `drift_passes` (`:97`), the
  one-loop line plus any drift `0 ≤ d N p ≤ ρ` with `d 0 p = 0` satisfies every clause about
  the couplings. Like `exists_uncalibrated`, this does not construct a limit at those couplings.

### 4. Stress tensor

`ward : Nonempty T.StressWardLaws` (`Existence.lean:35`): symmetric, conserved, translation and
rotation Ward identities. `continuedStress (i : T.Character) : ContinuedStress T (phaseTheory i).2`
(`VacuumReconstruction.lean:141`): in each phase's Wightman theory it is conserved and its
charges implement the Poincaré generators (`implements`, `:65`).

### 5. Normalization

The translation Ward identity is not homogeneous in the stress tensor. Lean:
`stress_scale_unique` (`:170`), if `stress` and `c • stress` both satisfy it and some
correlation is not constant in its first point, then `c = 1`. So the constant in
`shortDistance` has content. Still true: `amplitudePositive` is automatic, `excludes` follows
from `shortDistance`, and the OPE coefficients are bounded and given algebraic laws
(`CoefficientLaws`, `PowerTreeExpansion`) but not prescribed; upstream prescribes them only in
the separate theorem `perturbativeMatching`, which is not carried here.

## B. The files

| File | Content |
|---|---|
| `GoalStrongFree.lean` | The free reference theory (`FreeFields.lean`), copied |
| `GoalStrongLaws.lean` | Every clause of the upstream statement that `Existence.lean` had left out |
| `GoalStrong.lean` | `ContinuumLimit`, `RealizesWith`, `UpstreamFullExistence`, `YangMillsMassGapStrong`, the implication and the reduction |
| `GoalStrongSanity.lean` | The checks |

Provenance and the list of changes are at the top of each file. An upstream hierarchy is a pair
of our `Hierarchy` and `Upstream.StressData`, as already in `Existence.lean`, because our
vendored `Hierarchy` is from the earlier release and has `centeredTrace` as a field. A script
compared every line of the upstream structures with the copies after the stated renamings; the
only differences are declaration headers and bound variable names.

Licence: Apache-2.0, same text as `third_party/openai-ym/LICENSE`. Upstream's `NOTICE` at this
commit differs from `third_party/openai-ym/NOTICE`; apart from its first two lines, its entries
concern files under `lean/YM/`, none of which is copied. If the proposal is adopted, add that `NOTICE` to
`third_party`.

Left out, with reasons:

- Nothing of `Construction.Realizes`.
- `perturbativeMatching`: a separate theorem about one fixed family. Not read in full.
- Upstream's construction of the reference (`maxwellReference`) and its lemmas
  (`orthogonalSection`, `channelField_ne_zero`, `twoUnits`, `AllRadii`): not part of the statement.
- The restriction to connected groups is ours (`Goal.lean`); upstream states all simple groups.

## C. What is proved

All in Lean, axioms `propext`, `Classical.choice`, `Quot.sound` only; `mod-audit.py` passes on
the four modules (471 declarations).

| Claim | Where |
|---|---|
| Strong goal implies the approved goal | `YangMillsMassGapStrong.weaken`, `GoalStrong.lean:168` |
| Full upstream statement implies the partial one of `Existence.lean` | `UpstreamFullExistence.partial`, `:162` |
| Reduction carries over | `yangMillsMassGapStrong_of_inputs`, `:226` |
| The same, with upstream's theorem as a separate input | `yangMillsMassGapStrong_of_upstream`, `:236` |
| Strengthened inputs imply the approved inputs | `StrongSimplyConnectedInput.weaken` `:200`, `StrongOtherGroupsInput.weaken` `:204` |
| Trivial theory fails (`TraceTest`) | `trivial_not_strong`, `GoalStrongSanity.lean:35` |
| Trivial theory fails a second clause (field count) | `trivial_not_ultraviolet`, `:303` |
| Decoupled theory fails | `decoupled_not_strong`, `:45` |

**Where the reduction changes.** `BoxTransferWithLaws` is used unchanged, so the transfer tracks
are unaffected. The two existence inputs cannot be used as they are: they say nothing about the
added clauses, for the same family and hierarchy. They are replaced by
`StrongSimplyConnectedInput` (upstream's full statement for a family, and the box test for that
family) and `StrongOtherGroupsInput` (the strong goal for groups such as `SO(3)`). I could not
show that the approved inputs fail to give the strong goal, since no model of either is known.

**Limits of the two failure results.** They are about the two specific hierarchies of
`ReviewTrivial.lean` and `Sanity.lean`. They do not show that the strong goal has no other
degenerate solution.

## D. What still differs from Jaffe and Witten

1. The coupling may drift with the volume by a bounded amount (finding 3, second half).
2. Only the selected phase needs a gap (review finding 7). Unchanged.
3. The fields correspond to the invariant polynomials through short-distance behaviour, not
   through a prescribed lattice transcription; `Θ = (β/2g) Tr F²` is not an identity in the
   statement.
4. OPE coefficients are not prescribed.
5. The goal asks far more than the source: a Wilson lattice limit with one trajectory, pointwise
   convergence at fixed volume, a Wightman theory in every phase with phases read off the lattice
   limit, fusion on all finite trees, uniformity in the phase. Review finding 6 applies with more
   force. If one technical clause were false for real Yang-Mills, the goal would be unprovable.
   The only evidence against that is upstream's claim of a proof, which was not checked here.
6. Groups: connected closed subgroups of `U(n)` with simple Lie algebra. Same as now.

## Recommendation

Adopt it as the goal, on one condition, and keep `YangMillsMassGap` as a corollary.

For: it closes findings 1, 2, 4 and 5 and half of 3; it costs the transfer work nothing; and the
construction input already planned for simply connected groups is the upstream theorem, which
gives the full statement at no extra cost.

The condition: the restatement is 800 lines copied by hand into a different `Hierarchy`. Before
it becomes the headline, prove in upstream's own project that their `jointExistence` implies
`UpstreamFullExistence` (a translation of structures, no mathematics). That checks the copy
against a statement that has a claimed proof, and it is needed anyway to use their theorem.

Separately, decide whether to close the remaining half of finding 3 by asking for
`beta : ℕ → ℝ`. That would go beyond upstream, so their theorem would no longer supply the
construction input as it stands.

If adopted, the owner needs to import the four modules from `MassGap.lean`, add the headline
theorems to `Audit.lean`, and update `README.md`; I did not touch those files.
