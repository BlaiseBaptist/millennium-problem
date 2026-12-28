# Track UV: which short-distance clauses follow from the published proof

**The mass gap is not proved.** Labels: **[Lean]**, **[paper]** (argued, not formalized), **[source]** (file:line in the published
Lean source, path from `repo/lean/YM/`, commit c1bb5a55, read but not run), **[guess]**.

## Verdict

1. **For one sector, the graded gap clause alone gives `LocalDecay` [Lean].** `localDecay_of_graded_only` needs no `HalfDefect`, no
   `SmoothInBoxes` and no `SlabGrowth`. So for SU(2) one open clause is left beside the published theorem: `GradedCondition`
   (`su2_massGapStrong_of_graded_only`). That clause is open. See section 6.
2. The weaker `GapCondition` (relaxation in mean square) does not do this. It needs a second clause, for example `HalfDefect` [Lean].
   Whether a fixed-period bound can replace `HalfDefect` there is not decided. A version with a small enough constant works
   [paper sketch], section 6.
3. None of the four clauses below follows from the published statement. I found no result in the published source that gives one.
4. `SlabGrowth` for `κ < 1/4` is not proved.

| clause | follows from the source? | still needed? |
|---|---|---|
| `SlabGrowth` | no | no, if `GradedCondition` or `HalfDefect` holds [Lean] |
| `SmoothInBoxes` | no | no for one sector, if `GradedCondition` or `HalfDefect` holds [Lean] |
| `CoreSmooth` | no | yes, for several sectors (SO(3)) |
| `Heals` | no | yes, inside the graded gap clause |
| `HalfDefect` | no | only with `GapCondition`; not with `GradedCondition` [Lean] |

## 1. The theorem with `HalfDefect`

`defectAt h = 2 log Z(h × (2h)³) - log Z((2h)⁴)`, at one bare coupling.

`HalfDefect C ε`: for all large `p`, then all large `N`, if `2h` is the lattice side, then `defectAt h ≤ ε P` at coupling `beta N p`.
Here `P` is the period.

| Lean name (`YangMills.Ultra`) | content |
|---|---|
| `weight_le_of_mixing` | abstract step: decay of slice observables bounds each lower eigenvalue |
| `eigen_le` | the same for the transfer operator |
| `latticeGap_of_decay` | one torus: decay and defect give `LatticeGap` |
| `sliceDecay_of_relaxing` | `Relaxing R δ` gives decay of slice observables at half the period |
| `physicalGap_of_halfDefect` | gap clause, `HalfDefect C ε`, `6 ε < boxRate R δ` give `PhysicalGap C ((boxRate R δ - 6 ε)/6)` |
| `localDecay_of_halfDefect` | `LocalDecay` for one sector of a published family |
| `halfDefect_of_cubes` | `16 log Z((P/2)⁴) - log Z(P⁴) ≤ ε P` is enough |
| `su2_massGapStrong_of_graded_defect` | strong SU(2) goal from the published theorem, `GradedCondition` and `HalfDefect` for all `ε > 0` |

Files: `UltraCore.lean`, `UltraSlice.lean`, `Ultra.lean`. Axioms: `propext`, `Classical.choice`, `Quot.sound`. The last theorem takes
the published theorem and both open clauses as hypotheses.

### Proof with constants [Lean]

Let `l = 2h` be the side, `ψ_i` the eigenfunctions of the transfer operator, `μ_i` the eigenvalues and `w_i = μ_i^h`.

1. `Z = ∑ w_i²`. A slice has density `k = ∑ w_i² |ψ_i|²`, up to the factor `1/Z`.
2. The gap clause gives decay between slices at distance `P/2`, with factor `η = 2 (e^δ + P⁴) e^(-λP/2)`, `λ = boxRate R δ`.
3. Test with `f = conj(ψ_p) ψ_q / k`. Put `γ_q = ∫ |ψ_p|² |ψ_q|² / k`. Then `w_p w_q γ_q² ≤ δ_pq/Z + η γ_q`, and `∑_q w_q² γ_q = 1`.
4. If `p` is not the top state then `w_p² ≤ Z/2`. So `μ_p^h ≤ 4 η ∑ w_i` for `η ≤ 1/16`.
5. `∑ w_i / w_0 ≤ e^D` with `D = defectAt h`. So `(μ_p/μ_0)^h ≤ 4 η e^D`.
6. With `D ≤ ε P` and `6 ε < λ`, the factor `P⁴` is absorbed for large `P`. This gives the gap and the thermal bound with rate `(λ - 6ε)/6`.

The slice observables in step 3 depend on the state. The published theorem says nothing about them. The gap clause does, because it
speaks about all observables.

## 2. What each clause needs beyond the published statement

The published statement is about correlations of words at separated points, on hypercubic tori, with the limits in the fixed order.

| need | `SlabGrowth` | `SmoothInBoxes`, `CoreSmooth` | `Heals` | `HalfDefect` |
|---|---|---|---|---|
| fine links given outside a set of physical size | yes, in mean square | yes, in mean square | yes, for every configuration | no |
| uniform in the period | up to `e^(εP)` | yes | yes | up to `εP` |
| tori with different sides | no | no | no | no, by `halfDefect_of_cubes` |
| points that coincide | yes | yes | no | no |
| partition functions of two tori at one coupling | no | no | no | yes |

Coinciding points enter because the mean square of `E[W | outside]` is a correlation of two copies of `W` with the same outside.
The published statement also ties the coupling and the insertion to the period. So a torus of period `P/2` at coupling `beta N p` need
not belong to the family.

## 3. What the source contains [source]

I searched about 37,000 files by pattern and read the hits. The names are odd, so I may have missed something.

**Geometry.** Only hypercubic tori: `Lattice/Site.lean:19`, `Lattice/Scale.lean:60`. I found no torus with different sides. "Slab" in
`Next/STATIONARY` is a strip in momentum, not in time.

**Bounds for all fields.**
- `Rep.Lawful`, `RG/History.lean:172`, bounds the exponent and the activities for every field at each level.
- `Vac/Shelter.lean`: `exponent_hi` (:108) holds for all fields. `exponent_lo` (:101) holds for small fields only. `denominator` (:114)
  bounds the integral from below.
- The cost is per site: `treasury`, `Vac/Treasury.lean:28`. At unit scale it gives `O(P⁴)`, not `εP`.

**Given coarse field.** A step fixes the block-averaged field, not fine links: `RG/Block.lean:72`, `RG/Push.lean:37`. Bounds for
every held coarse field exist for cropped local factors: `Integration/WilsonOriginalMicroscopicEntranceHeldCrop.lean:29-45`.

**Given fine links.** This exists, and it is the closest match. It does not suffice.
- `Integration/WilsonHeldExteriorLaw.lean:177-223` and `registered_links` below it: the links in any set are held, within one block
  step, and the coarse field is held too. It covers all boundary data. It gives an exact averaging identity and a bound whose constant
  may depend on `N`, the period and the step.
- `Integration/WilsonHeldRefillMoment.lean:56`, `held_comparison`: changing the local action by oscillation `a` changes the redrawn mean
  by at most `(e^a - 1) E[|f| | coarse]`. The coarse field is arbitrary. The held links are averaged, and only the first absolute
  moment enters.
- `Integration/WilsonPhysicalRegisteredForestConditional.lean:24`: a formula for held outside links, on the event that nearby plaquettes
  are small.
- `Integration/WilsonLocalHeldRough.lean:15`: the rough event costs its own conditional mean. No smallness is claimed there.

A clause here holds fine links around a region of fixed physical size. That region spans every step, and no coarse field is held.
Passing from one to the other needs a new argument.

**Warnings in the source itself.**
- `WilsonCoeffUV/Emit/NoiseLaw.lean:7`: "NOT a remainder theorem for any fine conditional measure".
- `Contact/Gaps.lean:78`: "Only a separated bound, *no* constraint at coincidences".
- `UVExtension/Oasis/Fruition.lean:15` and `UVExtension/Upland/Plinth.lean:28` leave the vacuum scalar, and so the raw partition
  function, out of the ultraviolet claims.

**Partition functions.** `RG/History.lean:233` is an exact identity for `Z`. `FullVolume/Scalar.lean:97` gives a lower bound, uniform
in `N`, after the scalar is removed, at one period. I found no comparison of two periods. `Winding.md` and `UVAlong.md` agree.

**Reflection estimates.** Chessboard bounds exist on the torus: `Cells/Chess.lean:8`, `Contact/Nested.lean:4`, `Next/PHASE/Roots.lean:6`.

## 4. Attempts at `SlabGrowth` with `κ < 1/4` [paper]

The test case is the model of independent rings. It has decay and bounded word correlations, but `SlabGrowth` fails below `1/4`.

| attempt | what comes out | blocked by the rings? | property that would exclude them |
|---|---|---|---|
| reflection positivity | `E|E[W | outside]|² = ⟨W θW⟩` at half the period, so `κ = 1/4` only | yes, below `1/4` | none visible |
| transfer kernel and Hölder | mean square on `P` = mean of `|A|² ρ` on a torus of time length `2s`; `E ρ² = Z(2P-2s) Z(2s) / Z(P)²` | yes, `E ρ²` diverges | bounded ratio of partition functions |
| truncation | needs moment `2 + η` of `A = E[W | outside]` on the short torus | yes | that moment bound |
| chessboard | moments on the short torus from a cube of period `P/k` | yes | same coupling and insertion at both periods, and bounded thermal excess |
| gap clause as extra hypothesis | with `HalfDefect` it gives the transfer gap, so `SlabGrowth` is not used | yes, `HalfDefect` fails | `HalfDefect` |

For the second attempt a bounded ratio is not enough. It also needs a fourth moment of `A`, which is not a torus correlation.

**Why `HalfDefect` excludes the rings.** Take `M` rings, each with `Z(t) = 1 + e^(-mt)`. The defect is
`M [2 log(1 + e^(-mP/2)) - log(1 + e^(-mP))]`. The bracket is positive and `M` is about `P³/a³`. At fixed `P` this has no bound as
`a → 0`. The rings have too many particle species. In words, `HalfDefect` says that the number of light species stays finite.

## 5. Checks of the new clause

- Massive free field: the defect tends to 0. The clause should hold [paper].
- Free photon, as compact U(1): the gap clause fails. A gas of photons gives a bounded defect, but the compact zero modes add about
  `(3/2) log β`. So the defect is bounded only at bounded `β`. If `β → ∞` with `N` at fixed `p`, it is unbounded and the clause fails
  [paper, `RefereeDefect.md` section 1]. An earlier version of this file said "bounded" without that condition.
- Conformal theory: the defect tends to a positive constant, so `HalfDefect` holds, and the gap clause fails [paper, `RefereeDefect.md`].
  So `HalfDefect` has no infrared content. It never gives a gap alone.
- SO(3): the gap clause for the whole measure fails because of flux sectors. This route needs one sector.
- SU(2): I expect the clause to be true [guess]. No simulation was run.

## 6. Growth in the period

**Question.** Does the growth in `P` of `HalfDefect` follow from the gap clause and a bound at one fixed period?

### With the graded clause: no second clause is needed [Lean]

| step | Lean name | file |
|---|---|---|
| The graded coupling brings iterated heat baths close to the mean at every allowed configuration. So the slices at times `0` and `P/2` are independent up to `η` in total variation | `joint_mixing`, `two_slices_of_graded` | `UltraJoint`, `UltraGraded` |
| The joint density is `K(x,y)² / Z`, `K` the kernel of `T^(P/2)`. Closeness to the product of the marginals gives `(1-η)² Z ≤ ‖T‖^P` | `trace_le_of_near_product`, `partition_le_of_near_product` | `UltraAffinity`, `UltraThermal` |
| This bound at time length `P` gives the gap of `T` and the clustering of words. `LatticeGap` asks for it at all lengths above `3P/4`; that is not needed | `localDecay_of_periodGap` | `UltraClustering` |
| Conclusion | `physicalPeriodGap_of_graded`, `localDecay_of_graded_only`, `su2_massGapStrong_of_graded_only` | `UltraGraded` |

`η = jointError` is a polynomial in `P` times `e^(-λP/2)`, `λ = boxRate R (healRate δ c₀)`. The rate of the gap is `λ/4`.
Short-distance singular parts never appear: no ratio of partition functions of two tori is formed.
This does not bound `HalfDefect` itself, which speaks about time length `P/2`. It shows that the clause is not needed.

Tests [paper]:
- Massive free field: the thermal excess tends to 0. It meets the graded clause with an unbounded roughness (`FreeField.md`), as expected.
- Free photon: the gap clause fails, so nothing is claimed.
- Independent rings: they satisfy `GapCondition`, since the largest correlation of a product is that of one factor. But there are about
  `P³/a³` rings, so the total variation distance of the slice pair from the product tends to 1 as `a → 0`. So they fail the graded clause.
  This is why mean square relaxation does not suffice for the first step.

### With `GapCondition` only [paper sketch]

Fixed-period clause, at coupling `beta N p`, `p` large, then `N` large. Let `F(t; w) = log Z(t × w³) - t log ‖T_w‖` be the thermal excess.
`Fixed(L₀, U)`: `F ≤ U` on all tori with sides between `L₀` and `2L₀`, for one fixed physical `L₀`.

- **Enough:** `U ≤ c λ L₀` with `c` a small absolute constant and `L₀` large depending on `R` and `δ`. Doubling a side multiplies the excess by at most
  a constant, and the gap clause then gives `F(2t) ≤ 4 η e^(2F(t))`. So the excess becomes small and stays small. The constant must
  not grow with the period and must be uniform in the spacing. The sketch also assumes block relaxation on tori of other sizes at the same coupling.
- **Not decided:** an arbitrary constant `U` at one fixed `L₀`. The crude growth may beat `λ L₀`. I have neither a proof nor a counterexample.
- **Too strong:** a defect at most `0.058` at one size. That is the box test, and it already gives the gap
  (`YangMills/TrackA/Purity.lean` in the main project).
- The rings fail `Fixed`, as they must. The free photon meets it for bounded `β` only, and fails the gap clause.

Relation to other clauses. `UVAt R U` (`UVAlong.lean`) is the same kind of bound for one shape of torus. `UVAlong` allows any `U` and any
bounded size, so by the above it is not known to suffice with `GapCondition`. `YangMills/TrackBH/Ladder.lean` takes its descent as a
hypothesis, so it does not help. The bound at one fixed `P` is the subject of track UB. `step_local` is not a route to it: that work
was stopped. The step data are chosen by `Classical.choice` separately on each torus, so nothing ties the choices on two tori together
(`LocalityStep.md`, `LocalityCopy.md:45-47`).

### What is left

`GradedCondition C (whole C)` for SU(2). It is a statement about one block with given boundary links, uniform in the spacing. It includes `Heals`.

## 7. The box test as one number on one torus

**These clauses restate the known form of the gap. They are not weaker than it.** They need no boundary links and no large period.

### Domination: exact [Lean, `UltraSlabDom.lean`]

Take the hypercubic torus of side `2h` and the joint law `J` of its slices at times `0` and `h`. `Dominated h B`: `J ≤ B (p × p')` for some
probability laws `p`, `p'` on slices.

- `dominated_iff`: for `h ≥ 3` and `B > 0`, `Dominated h B` holds exactly if `defectAt h ≤ log B`. The identity is from track UB
  (`UltraFixed.md` section 1). The direction to the defect needs no lower bound on `h`.
- Proof of the bound: cut the slice space into cells where the kernel `K` of `T^h` is nearly constant. This gives `∫ K(x,x) ≤ √(B Z(2h))`, and
  `∫ K(x,x) = Z(h)`. It is attained because `K(x,y)² ≤ K(x,x) K(y,y)`.
- `seedAlongCouplings_iff_dominated`: `SeedAlongCouplings` holds exactly if `DominatedAlong C Q e^0.058` holds for some fixed physical `Q`. So it
  is also equivalent to `BoxPasses`.
- `su2_massGapStrong_of_dominated`, `yangMillsMassGapStrong_of_dominated_or_localDecay`: the strong goal.

### Near independence: up to constants [Lean, `UltraSlabCore.lean`, `UltraSlab.lean`]

`OneSlab C Q η`: on the torus `2Q × (4Q)³` the two slices at distance `Q` are independent up to `η`, tested on `|F| ≤ 1`. So `η` is
twice the usual total variation distance.

- `defectAt_le_of_boxIndep`: the defect is at most `4 log(1/(1-η))`. So `η ≤ 0.0142` is enough.
- `boxIndep_of_defectAt`: a defect at most `δ²/2` with `δ ≤ 1` gives `η ≤ 11 δ`. At the threshold `0.058` itself this says nothing.
- `seedAlongCouplings_iff_oneSlab`: the equivalence still holds, for every `η` in `(0, 0.0142]`, because a passed box has a tiny defect at a bounded
  multiple of its size (`cubeDefect_decay`). `Q` depends on `η`.

### Does the graded criterion at one large period give this? [paper]

- **Not as it stands.** On the hypercubic torus of side `P` it gives `Tr T^P ≤ (1 + small) ‖T‖^P`. The box test needs the trace at time length `P/2` on the
  same cross-section. Many light species can be invisible at `P` and count at `P/2`. Closeness in total variation does not give domination.
- **Yes for a changed clause:** the graded criterion asked on the torus `h × (2h)³` itself, at one size where the error is below `0.0142`. `joint_mixing`
  allows any map from links to cells. Cells half as long in time as in space turn this torus into a hypercube of cells. The Markov
  property of the weight must be proved again for these cells. This is not written.
- For all large periods the graded criterion gives `LocalDecay` directly (section 6), for any simple group: `massGapStrongFor_of_graded_only`. For groups
  that are not simply connected I expect the criterion for the whole torus to fail, because of flux sectors.

## 8. `Heals` and `CoreSmooth`

`Heals` asks for a bound at every boundary configuration of a block of fixed physical size. It also depends on the chosen roughness.
`RefereeExcursion.md` shows that one natural choice fails [paper, for the free field]. The source bounds in section 3 hold for every
coarse field, not for every set of fine links around a physical block. So `Heals` stays part of the gap clause.

`CoreSmooth` is `SmoothInBoxes` for several sectors. The new route does not cover it. A version of `HalfDefect` in each sector is
the natural replacement [guess].

## 9. Limits

- `./check.sh`, a full `lake build` and `leanchecker` were not run on the five new files. Each was checked alone with `lake env lean`.
- I wrote their `.olean` and `.ilean` files into `.lake/build`.
- `UltraClustering.lean` repeats proofs of `TransferSpectral`, `TransferMoment` and `TransferClustering` with a weaker hypothesis. The old
  files could be derived from it later.
- Sections 4 and 5, and the parts of section 6 marked [paper], are paper arguments without a numerical check.

## To add elsewhere

- `MassGap.lean`: `import MassGap.UltraGraded` (it imports the other `Ultra` files).
- `Audit.lean`: `YangMills.Ultra.physicalGap_of_halfDefect`, `localDecay_of_halfDefect`, `halfDefect_of_cubes`,
  `su2_massGapStrong_of_graded_defect`, `partition_le_of_near_product`, `localDecay_of_periodGap`, `localDecay_of_graded_only`,
  `su2_massGapStrong_of_graded_only`; and `YangMills.LocalBox.joint_mixing`.
- `MassGap.lean`: `import MassGap.UltraSlab`, `import MassGap.UltraSlabDom`. `Audit.lean`, in `YangMills.UltraSlab`: `dominated_iff`,
  `seedAlongCouplings_iff_dominated`, `su2_massGapStrong_of_dominated`, `yangMillsMassGapStrong_of_dominated_or_localDecay`,
  `massGapStrongFor_of_graded_only`, `defectAt_le_of_boxIndep`, `boxIndep_of_defectAt`, `seedAlongCouplings_iff_oneSlab`.
