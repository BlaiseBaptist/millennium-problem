# Track UV: which short-distance clauses follow from the published proof

**The mass gap is not proved.** Labels: **[Lean]**, **[paper]** (argued, not formalized), **[source]** (file:line in the published
Lean source, path from `repo/lean/YM/`, commit c1bb5a55, read but not run), **[guess]**.

## Verdict

1. None of the four clauses follows from the published statement. I found no result in the published source that gives one.
2. `SlabGrowth` and `SmoothInBoxes` can be avoided for one sector [Lean]. The gap clause and one new clause, `HalfDefect`, give
   `PhysicalGap` and `LocalDecay`. `HalfDefect` speaks about two partition functions. It has no words, no given boundary links and no
   coinciding points.
3. `HalfDefect` is open. So two clauses are left, not one. At fixed period it is ultraviolet; its growth in the period is not.
4. `SlabGrowth` for `κ < 1/4` is not proved.

| clause | follows from the source? | still needed? |
|---|---|---|
| `SlabGrowth` | no | no, if `HalfDefect` holds [Lean] |
| `SmoothInBoxes` | no | no for one sector, if `HalfDefect` holds [Lean] |
| `CoreSmooth` | no | yes, for several sectors (SO(3)) |
| `Heals` | no | yes, inside the graded gap clause |
| `HalfDefect` (new) | no | yes |

## 1. The theorem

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
- Free photon: the defect stays bounded and the gap clause fails [paper]. So `HalfDefect` alone does not contain the gap.
- SO(3): the gap clause for the whole measure fails because of flux sectors. This route needs one sector.
- SU(2): I expect the clause to be true [guess]. No simulation was run.

## 6. The smallest useful new estimate

For SU(2), for each `ε > 0`, at large `P` and then small spacing, at one bare coupling:

`16 log Z((P/2)⁴) - log Z(P⁴) ≤ ε P`.

It splits into two parts.

1. **Fixed `P`, uniform in `a`.** This is ultraviolet. The bulk terms must cancel between the two tori. The route is `step_local` with
   `cost_local`, as in `LocalityStep.md` and `Winding.md`. `step_local` is not finished.
2. **Growth in `P`.** The source gives `O(P⁴)` at unit scale. The bound `εP` needs more. The gap clause may supply it, by comparing local
   ratios of partition functions on the two tori [guess]. If so, one long-distance clause would be left, plus part 1.

Part 2 should be tried first. It decides whether `HalfDefect` is a separate clause or a consequence of the gap clause and part 1.

## 7. `Heals` and `CoreSmooth`

`Heals` asks for a bound at every boundary configuration of a block of fixed physical size. It also depends on the chosen roughness.
`RefereeExcursion.md` shows that one natural choice fails [paper, for the free field]. The source bounds in section 3 hold for every
coarse field, not for every set of fine links around a physical block. So `Heals` stays part of the gap clause.

`CoreSmooth` is `SmoothInBoxes` for several sectors. The new route does not cover it. A version of `HalfDefect` in each sector is
the natural replacement [guess].

## 8. Limits

- `./check.sh`, a full `lake build` and `leanchecker` were not run on these files. Each file was checked alone with `lake env lean`.
- I wrote `.olean` and `.ilean` files for `UltraCore` and `UltraSlice` into `.lake/build`.
- Sections 4 and 5 are paper arguments without a numerical check.

## To add elsewhere

- `MassGap.lean`: `import MassGap.Ultra`.
- `Audit.lean`: `YangMills.Ultra.physicalGap_of_halfDefect`, `localDecay_of_halfDefect`, `halfDefect_of_cubes`,
  `su2_massGapStrong_of_graded_defect`.
