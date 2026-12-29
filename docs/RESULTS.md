# What is proved, what is conditional, what is open

As of 2026-12-28. **The mass gap is not proved**, neither on the lattice at all couplings nor in the
continuum. The goal is now `YangMillsMassGapStrong` (`MassGap/GoalStrong.lean:105`): every property of the
published existence theorem, and a mass gap in the selected phase. It implies the former goal
`YangMillsMassGap` (`GoalStrong.lean:169`).

Paths `Track…` and `Target.lean` are under `YangMills/`. Paths `MassGap/…` and `translation/…` are under
[`yang-mills/`](../yang-mills), where `MassGap/Main.lean:10` still
has a deliberate `sorry` for the goal. Coupling: `β = 4/g²`, action `β Σ_p (1 - ½ Re tr U_p)`. "Strong
coupling" is small `β`; the continuum limit is `β → ∞`.

The **defect** is `D(β,L) = 2 log Z(L × (2L)³) - log Z((2L)⁴)`. A **seed** is `D(β,L) ≤ 0.058` at one
`L ≥ 256` (`Target.lean:30`).

- **T2**: a seed at every `β ≥ 0` for SU(2) (`Target.lean:38`).
- **T3**: for large `β`, a seed at a length bounded in physical units (`Target.lean:47`).

T3 does not give T2.

## 1. Proved with no hypothesis

"No hypothesis" means Lean reports only `propext`, `Classical.choice` and `Quot.sound`.

**The main lattice result**
- For SU(2) and `0 ≤ β ≤ 16/25`, one `m > 0` is a gap of the transfer operator on every periodic slice
  `(ℤ/n)³`: `TrackMM/SeedM.lean:64`. Earlier ranges: `β ≤ 11/20` (`TrackBK/Seed.lean:90`), `β ≤ 9/20` (`TrackSD/Seed.lean:91`), `β ≤ 2/5` (`TrackSC/Seed.lean:91`), `β < 1/3`
  (`TrackBJ/Match.lean:209`). All definitions in the statement are written from Mathlib in `TrackBJ/Defs.lean`. No value of `m` is given, and no infinite-volume or continuum limit is taken.
- **The decimation step inequality at weak coupling, on boxes up to a power of `β`.** For SU(2) in four dimensions, scale factor 2 or 3 and
  every `L₀ ≥ 8` there is `c > 0` such that for all large `β` and all `n, m ≤ c log β` the defect of `f_n` on the box `b^(m+1) L₀` is strictly
  below that of `f_(n+1)` on `b^m L₀` (`TrackVW/Main.lean:612`, `:605`). This is the untuned step. The boxes are far below the correlation length, so it says nothing about confinement.
- **An earlier, weaker form, for boundedly many steps.** For SU(2) in four dimensions, scale factor 2 or 3,
  every `L₀ ≥ 8` and every `K`: for all large `β` and all `n, m ≤ K`, the defect of `f_n` on the box `b^(m+1) L₀` is strictly
  below that of `f_(n+1)` on `b^m L₀` (`TrackWC/Main.lean:115`, `:121`). The bound may also grow with `β`, extremely slowly: `K = ⌊log log β / 500⌋`,
  for even `L₀ ≥ 8` (`TrackWC/Growth.lean`). T3 needs `n, m` up to order `β`, so this does not reach the correlation length and
  says nothing about confinement.
- The seed behind it: `TrackMM/SeedM.lean:47`. Earlier: `TrackBK/Seed.lean:73`, `TrackSD/Seed.lean:74`, `TrackSC/Seed.lean:72`, `TrackCA/Seed.lean:51`.
- A seed for every gauge group when `β < artanh(1/12) ≈ 0.0835`: `TrackC/StrongCoupling.lean:69`.
- Its partition function is the usual SU(2) one: `TrackBJ/Match.lean:83`.

**The seed and the gap, every gauge group, `β ≥ 0`** (equivalences; neither side is proved in general)
- A seed exists iff there is one gap on all slices and `SubUV`, a sublinear bound on the hypercube
  defect: `TrackCV/Seed.lean:177`. T3 iff `ScalingGap` and `ScalingUV`: `:284`.
- A seed exists iff there is one gap on all slices and `VacAdd`, no finite-size part in the vacuum energy
  per volume: `TrackGU/Main.lean:211`. T3 iff `ScalingGap`, `ScalingVac` and `UVOne`: `:389`.
  Whether the gap implies `VacAdd` is not decided.

**Limits on possible proofs**
- At fixed `L ≥ 2` the SU(2) defect tends to infinity with `β`, so `L` must grow: `TrackE/SU2.lean:129`.
- ℤ₂ has no seed at any `L` for `β ≥ 1`: `TrackBF/Seed.lean:244`. So T2 is false for general groups
  (`TrackBF/Control.lean:26`), and a proof must use a property that ℤ₂ lacks.
- The structural facts collected in `WilsonLike` do not imply T2, nor T3 from T2: `TrackJ/Main.lean:20`, `:31`.
- Curvature route: for `β ≥ 27/2` no Poincaré constant serves all tori and all frozen links:
  `TrackPF/Conditional.lean:351`. The extension to the plain heat flow is a paper argument.
- Vortex route: at a fixed box a twist separates SU(2) from abelian groups with `-1`:
  `TrackFA/Separation.lean:253`. The bounds have an error `C L⁴ (1 + log β)` (`:237`, `:242`), **not uniform
  in the volume**, so they say nothing about the seed. That no uniform bound follows is a paper judgement.

**Other**
- Large plaquettes are exponentially rare for `β ≥ 1` on even tori: `TrackBI/LargeField.lean:120`.
- `D ≤ C L³ + 36 L² log β` for SU(2), `β ≥ 1`: `TrackBI/Defect.lean:135`. Far from what T3 needs.
- In the hierarchical (decimation) model, not the real theory, SU(2) reaches strong coupling in a number of
  steps linear in `β`, and U(1) does not: `TrackBE/Linear.lean:104`, `TrackBE/Slow.lean:242`.
- There `SharpFlow A ε L₀` holds for every `A > 4`, `ε > 0` and box `L₀`: `TrackSF/Flow.lean:136`. That 4 is
  optimal is a paper computation with numerics.

**Continuum side**
- The step from a passing lattice box to a continuum gap, `BoxTransferWithLaws`:
  `MassGap/AssemblyAll.lean:17`. The passing box is its hypothesis, and it is open. It also
  assumes a continuum limit with the published laws.
- Euclidean correlations are matrix elements of `exp(-sH)`: `MassGap/SpectrumM.lean:293`.
- The box test there is `D ≤ 0.058` here: `MassGap/AssemblySU2.lean:45`.
- The published statement implies our restatements of it: `translation/Translation/Basic.lean:182`,
  `Full.lean:254`. **We rebuilt the published proof and Lean's kernel accepts it**: same statement as published, three standard axioms,
  all 9,997 modules it imports from the publication replayed with `leanchecker`. An independent checker, `nanoda`, also accepts it with its Mathlib part (184,936
  declarations), after a change in the order of its comparisons (`translation/independent/README.md`). It gives existence, not a
  gap. Details: `translation/README.md`.

## 2. Conditional

Each line is a proved implication. The hypotheses are not proved. "Published" is the existence theorem of
OpenAI-YM-20261104, restated in our definitions.

### Strong goal for SU(2)

| Conclusion | Hypotheses | Where |
|---|---|---|
| Strong goal for SU(2) | published; `SeedAlongCouplings` | `MassGap/StrongAssembly.lean:102` |
| Strong goal, every group | `PublishedWithPowers`; **open:** for each family `TwistSeed` (box test averaged over the twists by some subgroup of the centre) or `ClassNeutralSeed` (some finite cover) | `MassGap/LocalClauseMain.lean`, `yangMillsMassGapStrong_of_twist_or_neutral` |
| Strong goal for SU(2) | published family; **open:** `TwoSeed`: the box test for the periodic partition function or for the normalized sum over all centre twists. `PowerInsertions` is not needed | `MassGap/LocalClauseMain.lean`, `SU2_massGapStrong_of_two` |
| Strong goal for SU(2) | published; `TunedStepAlong k₀ k₁ M δ L₀` for each published family, with `M > 0`, `δ ≤ 0.058`, `L₀ ≥ 2` | `MassGap/TunedAlong.lean:529` |
| Strong goal for SU(2) | published; `TunedLossAlong` (the tuned inequality with a bounded total loss) for each published family, with `M > 0`, `δ ≤ 0.058`, `L₀ ≥ 2` | `MassGap/StepLossTuned.lean:101` |
| Strong goal for SU(2) | published; `StepLoss b δ L₀ A J` with `b, L₀ ≥ 2`, `δ ≤ 0.058`, any `J`, `A > 3/(1 - b⁻²)`; `CarriesUpTo σ 0.05` for each published family, with `A log b < (1+σ) c₀` | `MassGap/StepLoss.lean:156` |
| Strong goal for SU(2) | published; `OneStep δ L₀ A` with `A > 4`, `δ ≤ 0.058`, `L₀ ≥ 2`; `CarriesUpTo σ 0.05` for each published family, with `A log 2 < (1+σ) c₀` | `MassGap/DecimationStrong.lean:16` |
| Strong goal for SU(2) | published; `GradedCondition`, and `SlabGrowth κ ε` for one `κ < 1/4` and every `ε > 0`, for each published family, one sector. The weakest form of the box route (An earlier form; superseded by `FiniteCriterion`.) | `MassGap/BoxRoute.lean`, `su2_massGapStrong_of_graded_slabs` |
| Strong goal for SU(2) | published; `GradedCondition` (weaker than `ExcursionCondition`) and `SmoothInBoxes` for each published family, one sector (An earlier form; superseded by `FiniteCriterion`.) | `MassGap/Graded.lean`, `su2_massGapStrong_of_graded` |
| Strong goal for SU(2) | published; `ExcursionCondition` and `SmoothInBoxes` for each published family, one sector (An earlier form; superseded by `FiniteCriterion`.) | `MassGap/Excursion.lean`, `su2_massGapStrong_of_excursion` |

### Strong goal for all connected simple groups

| Conclusion | Hypotheses | Where |
|---|---|---|
| **Strong goal**, all connected simple groups | published; `SeedAlongCouplings` for simply connected groups; `LocalDecay` for the others | `MassGap/StrongAssembly.lean:79` |
| The same | published; `LocalDecay` for every group | `MassGap/StrongAssembly.lean:69` |
| Strong goal, all connected simple groups | published; `BoxCriterion` for every published family | `MassGap/LocalBox.lean:369` |

### SO(3) and local decay

| Conclusion | Hypotheses | Where |
|---|---|---|
| `LocalDecay` for one published family of a group doubly covered by SU(2), such as SO(3) | published; the two finite-box clauses on flux sectors (`CoreBox`, `CoreSmooth`), `RuleReached`, `PowerInsertions`, `PowerRare` | `MassGap/FluxSectors.lean:375` |
| Strong goal for SO(3) | published; `GradedCore`, `CoreGrowth` and `PowerInsertions` for each published family, in the flux sectors. `CoreBox` is not needed (`GradedCore` is expected to be false.) | `MassGap/GradedFlux.lean:384` |
| **Strong goal, all connected simple groups (older form, finite criterion)** | for one named published family per group, both **open**: `FiniteCriterion` if the group is simply connected, `PairDecay` if not. No hypothesis about the published theorem and no assumed covers | `translation/Translation/FiniteAllWitness.lean`; with the published theorem as a hypothesis `MassGap/FiniteAll.lean:38` |
| **Strong goal, all connected simple groups, one box for each group (main theorem since 28 December)** | published; `PowerInsertions` only for groups that are not simply connected; **open:** `TwistSeed` for each simply connected group, `TwistSeed` or `ClassNeutralSeed` for the others | `MassGap/LocalClauseReferee.lean`, `yangMillsMassGapStrong_split` |
| The same with the older, stronger clause (`new_of_old`) | published, with `PowerInsertions`; **open:** `ClassSeed` for a simply connected cover of each group. Nothing else | `MassGap/CoverSeedMain.lean:56`, `yangMillsMassGapStrong_of_box` |
| **Same goal, any finite cover and any subgroup of its fluxes** (the row above is a special case; for simply connected groups it is the same clause) | published, with `PowerInsertions`; **open:** `ClassNeutralSeed` for some finite cover of each group. Nothing else | `MassGap/NeutralCover.lean:177`, `yangMillsMassGapStrong_of_neutral` |
| **Every flux class comes from positive operators** (`ClassBridge`), for every finite central cover, up to rare long monopole lines | `WilsonRegularity` and even periods, which every published family has | `MassGap/BridgeOperatorProof.lean`, `classBridge` |
| **Every connected simple group has a finite simply connected cover in matrix form**; its fundamental group is finite (Weyl) | nothing | `MassGap/CoversFundamental.lean`, `exists_simplyConnected_cover`, `finite_fundamentalGroup` |
| For a trivial kernel, `ClassSeed` is equivalent to `OnePair` and to the old box test | `WilsonRegularity` | `MassGap/UniformReferee.lean`, `classSeed_iff_onePair` |
| **Strong goal, all connected simple groups (older form)** | published; **open:** `OnePair` for simply connected groups (two typical first slices give nearly the same law of the opposite slice, on one box; equivalent to the seed), `PairDecayAlong` for the others (next row: the gap itself) | `MassGap/OnePairAll.lean`, `yangMillsMassGapStrong_of_onePair_or_pairDecay` |
| **What the decay clause means**: for a published family, `PairDecayAlong` holds exactly if every sequence of volumes has a refinement with a published limit in which every phase has a gap. The same with one rate for `PairDecay` | published (`Strong.Realizes`) | `MassGap/PairReferee.lean`, `pairDecayAlong_iff`, `pairDecay_iff` |
| The block condition of `FiniteCriterion` fails in a spin model whose cells are exactly independent at distance 3, for every `R` and `δ` | nothing | `MassGap/ConversePlanted.lean`, `independent_not_blocksGood` |
| **Strong goal for SU(2), finite criterion (sufficient, stronger than a gap)** | published; `FiniteCriterion C R δ ℓ`: on **one** torus of fixed physical size, blocks contract between any two boundaries outside an event of fixed probability `badBlock R δ` (about `10⁻²²` at `δ = 1/2`). The cell size is free, the event may depend on the whole torus, no roughness, no healing, no growing period | `MassGap/FiniteCriterion.lean`, `su2_massGapStrong_of_finiteCriterion` |
| Strong goal for SU(2), finite criterion up to gauge | published; `FiniteCriterionGauge`: as above, but after each update one configuration may be moved by a gauge transformation of the torus. Implied by `FiniteCriterion`, same constants | `MassGap/FiniteGaugeCriterion.lean`, `su2_massGapStrong_of_finiteCriterionGauge` |
| Strong goal for SU(2), short-distance half and coarse start | published; **open:** `Split` and `Start` for a tower of coarser fields, on the box torus (`su2_massGapStrong_of_split_start`) or on the tori of the family (`su2_massGapStrong_of_split_start_cube`). The published construction supplies no tower on the box torus | `MassGap/SplitStart.lean` |
| The finite criterion can hold and can fail: `BlocksGood` is true for every group at tiny `β` (explicit, shrinking like `D⁻⁴`), and false for ℤ₂ at large `β` for every `R`, `δ`, `D` and every good set | nothing | `MassGap/FiniteReferee.lean`, `blocksGood_of_tiny`; `MassGap/FiniteRefereeControl.lean`, `not_blocksGood_Z2` |
| The same for all connected simple groups | the finite criterion for simply connected groups, `LocalDecay` for the others | `MassGap/FiniteCriterion.lean`, `yangMillsMassGapStrong_of_finiteCriterion_or_localDecay` |
| **Strong goal for SU(2), one open clause** | published; `GradedCondition` alone. No short-distance clause (Superseded by `FiniteCriterion`; false if `LayerOrder` holds.) | `MassGap/UltraGraded.lean:165` |
| **Strong goal for SU(2), improbable boundaries dropped** | published; `AveragedCondition`: the graded criterion only for boundaries in a set `G` whose complement has probability at most `e^(-θP)` on the torus, and bounded mean roughness | `MassGap/Averaged.lean:365` |
| **Strong goal for SU(2), calm boundaries only** | published; `CoreCondition`: boxes contract and heal for *calm* boundary conditions (in every window the `n`-th largest plaquette action is at most about `(K log D / n + c log β)/β`). No probability and no mean roughness is assumed; rarity of the rest is proved (`MassGap/AveragedCoreSet.lean:54`) | `MassGap/AveragedCoreSetGap.lean:207` |
| **Strong goal for SU(2), any unit of length** | published; `AnyUnit`: `AveragedCondition` for cells of some fixed number `ℓ` of units. Weaker than the clause for `ℓ = 1`, and superseded by the finite criterion | `MassGap/ScepticUnit.lean`, `su2_massGapStrong_of_anyUnit` |
| **Warning:** `GradedCondition` and `AveragedCondition` with `M ≤ B/(1-c₀)` are false | the hypothesis `LayerOrder`: boundary patterns that are typical cell by cell, up to a factor `10^13`, and steer too many cells. Expected if one unit of the family is much shorter than the correlation length; not proved | `MassGap/Sceptic.lean`, `not_gradedCondition_of_layerOrder`, `not_averagedTight_of_layerOrder` |
| What a certified coarse box would have to deliver: a box certified up to `e^a`, an action error `r` on each of `n` sites and a dominated refinement `e^b` give the box test if `a + 2nr + b ≤ 0.058` | all three inputs are open; with known methods they are out of reach (`docs/tracks/CAP.md`) | `MassGap/Certificate.lean`, `dominated_of_certificate` |
| Near independence of two slabs passes from a coarse field to a finer one, and the errors add. A bound for *typical* coarse fields is enough | abstract; not yet applied to the Wilson family | `MassGap/InfraredScales.lean:72`, `:151` |
| **Limit on methods:** for every group, coupling and spacing, one of the first `K` shells moves a given observable by less than `t`, except with probability `1/(K t²)` | nothing. So testing one observable against one shell cannot give a gap | `MassGap/Infrared.lean:140` |
| **Strong goal for SU(2), two inequalities** | published; `Contracts` and `HealsUp` for one explicit roughness `rough q`, with compatible constants (`RoughCondition`) | `MassGap/Rough.lean`, `su2_massGapStrong_of_rough` |
| `LocalDecay` for one published family, one sector, any group | published; `GradedCondition` alone | `MassGap/UltraGraded.lean:157` |
| Thermal excess of one torus: `(1-η)² Z ≤ ‖T‖^(2h)` on the torus of side `2h` | two slices at distance `h` are independent up to `η` in total variation | `MassGap/UltraThermal.lean`, `partition_le_of_near_product` |
| Strong goal for SU(2), one number | published; `DominatedAlong C Q e^0.058`: on one torus of fixed physical side `2Q`, the joint law of two opposite slices is at most `e^0.058` times a product law. **Equivalent** to `SeedAlongCouplings` (`:412`) | `MassGap/UltraSlabDom.lean:420` |
| Strong goal for SU(2), one number | published; `OneSlab C Q 0.0142`: on the torus `2Q × (4Q)³` two slices at distance `Q` are independent up to 0.0142 in total variation. Also equivalent | `MassGap/UltraSlab.lean:403` |
| Exact form of the defect: `defectAt h ≤ log B` if and only if the pair law is at most `B` times a product | nothing | `MassGap/UltraSlabDom.lean:343` |
| Strong goal for any simple group (expected to be usable only for simply connected ones) | published; `GradedCondition` for the whole torus | `MassGap/UltraSlabDom.lean:437` |
| Strong goal for SU(2) | published; `OneBox`: on one torus of fixed physical side `4Q`, slice observables at distance `2Q` decorrelate with factor `η`, and the defect at time `Q` is at most `U`, with `η e^(3U) ≤ 2/10⁴`. Stronger than `SeedAlongCouplings` | `MassGap/RefereeDefect.lean:204` |
| `LocalDecay` for one published family, any group | published; `HalfDecay`: connected word correlations at most `e^(-mP)` at half the period | `MassGap/RefereeDefect.lean:225` |
| Strong goal for SU(2) | published; `GradedCondition`, and `HalfDefect` for every `ε > 0`: `2 log Z(h × (2h)³) - log Z((2h)⁴) ≤ ε P` at half the period | `MassGap/Ultra.lean:314` |
| `LocalDecay` for one published family, one sector, any group | published; `GapCondition` and `HalfDefect` for every `ε > 0` | `MassGap/Ultra.lean:304` |
| Strong goal for a group with a `FluxCover` (a compact cover with finite central kernel and three filling properties) | published; `GradedCore`, `CoreGrowth` and `PowerInsertions` for one published family, in the flux sectors. `RuleReached` and `PowerRare` are proved | `MassGap/FluxCoverGraded.lean:49` |
| ~~Strong goal for SO(3), one open clause~~ **vacuous** | `RuleGradedCore`, which is **false** (next row). The theorem is correct but says nothing | `MassGap/GradedDefect.lean`, `SO3_massGapStrong_of_rule` |
| **`RuleGradedCore` and `RuleRoughCondition` are false** for every group with a double cover, SO(3) included | nothing. A box update keeps the flux class; contraction for all pairs would make the class constant | `MassGap/AveragedSector.lean`, `not_ruleGradedCore` |
| ~~Strong goal for SO(3) and groups with a double cover by SU(2), one-cell clause~~ **vacuous** | `FluxPaths`, which is **false** for the published families (`not_fluxPaths`, `MassGap/OneCellRefereeWilson.lean`): boundedly many one-cell steps cannot join two independent samples at small spacing | `MassGap/OneCellGap.lean`, `SO3_massGapStrong_of_paths` |
| **Strong goal for SO(3) and groups with a double cover by SU(2), one box** | published, with `PowerInsertions`; **open:** `ClassSeed`: the flux class zero has defect at most 0.05 on one box of fixed physical size; `ClassBridge` in the version for double covers, a hypothesis here. For general covers it is proved: use `massGapStrongFor_of_box` | `MassGap/FluxSeedGap.lean`, `SO3_massGapStrong_of_seed`, `massGapStrongFor_of_seed` |
| The per-sector criterion (`GradedCoreCalm`) is false too | two unproved hypotheses, `Reglues` and `TwoWeights`, both expected. So `GradedCore`, `LabelledCore` and `CoreAnyUnit` are expected to be false for these groups | `MassGap/AveragedSectorGlue.lean`, `not_gradedCoreCalm` |
| Strong goal, all connected simple groups, no unit of length | published, covers assumed; `FreeUnit` for simply connected groups; for the others `FluxAnyUnit` (**expected to be false**) or any other clause that gives the gap (`_of_method`) | `MassGap/AnyUnitAll.lean` |
| Strong goal for SU(2), cells of any size | published; `FreeUnit`. No divisibility of the periods | `MassGap/AnyUnit.lean`, `su2_massGapStrong_of_freeUnit` |
| Strong goal for one group, any number of flux sectors | published; `PairDecay`: the pair moments at two distances come exponentially close, to a limit that is not named. For a published family `LocalDecay` implies it, and it means a gap in every phase | `MassGap/GradedDefectPhase.lean`, `withMassGap_of_pairDecay` |
| Strong goal for a group with a `FluxCover` | published, with `PowerInsertions`; `LabelledCore`: the graded criterion in the sectors, and labels of slices (labels proved only for double covers) (`LabelledCore` is expected to be false.) | `MassGap/GradedDefectCover.lean`, `massGapStrongFor_of_labelled` |
| Strong goal for SU(N)/Z_N, every `N ≥ 2` | published; `GradedCore`, `CoreGrowth` and `PowerInsertions` for one published family. The cover is proved (`GradedCore` is expected to be false.) | `MassGap/FluxCoverSUSimple.lean:265` |
| **Strong goal, all connected simple groups, graded clauses only** | published, with `PowerInsertions`; covers **assumed** for groups that are neither simply connected nor quotients of some SU(N) (`CoversAssumed`, classical); **open**: `GradedCondition` for simply connected groups, `GradedCore` and `CoreGrowth` for the others (`GradedCore` is expected to be false.) | `MassGap/GradedAll.lean`, `yangMillsMassGapStrong_of_graded` |
| The same for one named published family per group | the covers and the open clauses for that family. The published theorem and `PowerInsertions` are used through the compiled proof | `translation/Translation/GradedAllWitness.lean` |
| The same for the named published family | the cover; `GradedCore` and `CoreGrowth` for that family. The published theorem is used through its compiled proof (`GradedCore` is expected to be false.) | `translation/Translation/GradedWitness.lean` |
| `LocalDecay` for one published family of a group doubly covered by SU(2) | published; `RuleGradedCore` (**false**, so vacuous; one criterion, no sectors), `CoreGrowth`, `PowerInsertions` | `MassGap/RefereeGraded.lean:490` |
| Strong goal for SO(3) | published; `CoreBox`, `CoreSmooth`, `PowerInsertions` for each published family, sectors with suitable constants `δ`, `c`. `RuleReached` and `PowerRare` are proved (`CoreBox` is doubtful.) | `MassGap/FluxReachRare.lean`, `SO3_massGapStrong` |
| Strong goal for SO(3) | `CoreBox`, `CoreSmooth`, `RuleReached` for one named family; the published theorem is used through its compiled proof | `translation/Translation/InsertionsWitness.lean:107` |
| `LocalDecay` for one published family, any group | published; `BoxCriterion`: a finite-box influence condition, an ultraviolet bound in boxes, and invisible sectors | `MassGap/LocalBox.lean:362` |

### Former goal and continuum construction

| Conclusion | Hypotheses | Where |
|---|---|---|
| Former goal for SU(2) | published; T3; calibration of its couplings | `MassGap/AssemblySU2.lean:296` |
| Former goal for SU(2), one reference box | published; `Carries R 0 e`; the box inequality `su2Cube r R + e ≤ 0.058`, `r` the published coupling at unit spacing | `MassGap/ReferenceSU2.lean:45` |
| The continuum construction, without a gap | published | `MassGap/Existence.lean:507` |
| `SeedAlongCouplings` | `UVAlong`, and descent along the same couplings | `MassGap/UVAlong.lean:138` |

### T3 (lattice, SU(2), large `β`)

| Conclusion | Hypotheses | Where |
|---|---|---|
| T3 | `TunedStep k₀ M δ L₀` alone, with `M > 0`, `L₀ ≥ 8`, `δ ≤ 0.0385` | `TrackTD/Main.lean:248` |
| T3 | `OneStep δ L₀ A` and `TwoSpacing C α b K`, with `δ ≤ 0.02`, `L₀ ≥ 8`, `C ≥ 0`, `K, b > 0`, `A > 4`, `A log 2 < (1+α/4) c₀`, `c₀ = 3π²/11` | `TrackSF/Flow.lean:156` |
| T3 | `StepLoss b δ L₀ A J` (the step inequality with a bounded total loss) and `TwoSpacing C α b' K`, with `b ≥ 2`, `L₀ ≥ 8`, `δ ≤ 0.02`, any `J`, and the rate conditions on `A` | `TrackOS/Loss.lean:59` |
| T3 | the step inequality at scale factor 3 (`StepTo 3`), and `TwoSpacing` with `α ≥ 1.6`, `L₀ ≥ 8`, `δ ≤ 0.02` | `TrackOS/Boxes.lean:108` |
| T3 | the split: `Carry b δ L₀ κ` (steps while the width exceeds `κ`, bounded loss), `LimitGap b δ L₀ κ` (each limit weight at width `κ` passes some box) and `TwoSpacing`, with `σ_min(b) < α/4`, `b ≥ 2`, `L₀ ≥ 8`, `δ ≤ 0.02`, `κ > 0` | `TrackCR/Split.lean:236` |
| T3 | `TwoSpacing`, and one box at one coupling with defect plus error `≤ 0.0385` | `TrackME/Reference.lean:47` |
| T3 | `UV` and `Descent` | `TrackBH/Ladder.lean:135` |
| T3 | a reference box, and closeness of blocked densities | `TrackG/Reduction.lean:127` |
| `UV` | `SplitH2`, about the averaging kernel | `TrackBI/UV.lean:86` |

### T2 (lattice, SU(2), every `β`)

| Conclusion | Hypotheses | Where |
|---|---|---|
| T2 | `TwistOnset` and `NeutralGap`, with `3ε/2 + δ ≤ 0.0285`, `L₀ ≥ 256` | `TrackBF/VortexDouble.lean:240` |
| T2 | complex zeros of `Z` stay away from each real interval | `TrackY/Propagation.lean:174` |
| T2 | a comparison with the decimation model | `TrackF/Comparison.lean:201` |

### From a seed or from T2, T3 to a lattice gap

| Conclusion | Hypotheses | Where |
|---|---|---|
| Exponential decay of the defect; gap `1/(200 L)` for `n ≥ 2200 L`; one gap for all `n` (any group, `β ≥ 0`) | a seed at `L` | `TrackA/Purity.lean:58`, `TrackA/Gap.lean:131`, `:161` |
| Gap uniform in volume at every `β` | T2 | `TrackA/Gap.lean:185` |
| Gap at least `c / twoLoopLength β` on large slices | T3 | `TrackA/Gap.lean:192` |

Notes:
- **`BoxCriterion` is probably false as stated for SU(2), and `CoreBox` is doubtful.** The referee's draft (track RQ) finds that both ask for
  contraction under every boundary, however improbable, and that a rough boundary can order the layer behind a face at weak
  coupling. This rests on a paper argument and a small simulation, not a proof. The implications stay proved, but their
  hypotheses may be impossible to meet. `ExcursionCondition` below is the repair.
- Historical: `ExcursionCondition` asks for contraction only when a roughness `h` is at most `K`, and that roughness heals on average. `K` must be at least
  `healing R δ c₀ · B`, which grows like `R^48`. **It is open whether any `R` and `K` meet both demands for SU(2)**: a strong constant field on a face
  may still order the layer behind it. The referee found no refutation for every `h`, but the `h` first proposed probably
  fails (`MassGap/RefereeExcursion.md`), and some configuration below `K` always exists (`RefereeExcursion.lean:260`).
- `GradedCondition` replaces the level `K`: the box may contract less well in proportion to the roughness, with total sensitivity `φ₀` such that
  `amplify R c₀ · B · φ₀ ≤ δ`. `amplify` grows like `R^4`, with a large constant. It is **open** for SU(2) at weak coupling (`MassGap/Graded.md`).
  The massive free field satisfies it uniformly in the spacing, for a very large box (on paper, `MassGap/FreeField.md`). For SU(2) this is no evidence: the box must
  exceed the confinement scale, and decay inside it is essentially the mass gap.
- `GradedCore` is the graded criterion in every flux sector, plus `Calm`: any two sectors contain configurations of moderate roughness that agree
  near the origin. **Open**. `Calm` is proved for every roughness that is bounded on flat configurations (`MassGap/RefereeGraded.lean:448`), and the sectors add nothing:
  `RuleGradedCore`, the criterion for one density, implies `GradedCore` for all 64 (`:490`). It is **false** (`AveragedSector.lean`).
- `SlabGrowth` replaces `SmoothInBoxes`, which implies it: conditional mean squares in a time slab may grow with the period, slower than every
  exponential. **Open.** A gap of the block dynamics alone does not give decay for general systems with reflection positivity (a counterexample on
  paper, its key identity in Lean, `MassGap/ClusterChain.lean:38`); for Wilson theories that is not decided. It holds at strong coupling (`MassGap/Excursion.lean:254`).
- **The graded criterion alone suffices for one sector.** It makes two opposite time slices nearly independent in total variation, and that bounds the trace of the transfer
  operator by its top eigenvalue. So `SlabGrowth`, `SmoothInBoxes` and `HalfDefect` are no longer needed for SU(2). `GradedCondition` is still **open**, and it contains the
  long-distance problem (`MassGap/Ultra.md`, section 6). It is false if `LayerOrder` holds; the current clause is `FiniteCriterion`.
- `AveragedCondition` is weaker than `GradedCondition` (`MassGap/Averaged.lean:379`). It is enough that the excluded boundaries become improbable as the spacing tends to zero, at
  any speed (`:373`). So patterns at the lattice scale can be excluded; strong fields at a fixed physical scale cannot. Healing cannot be replaced by a bound on the mean roughness:
  counterexample in Lean (`MassGap/AveragedModel.lean:212`). **Open.**
- `RoughCondition` names the roughness: a maximum over scales and boxes of the cost of the field at that scale, divided by the size of typical fluctuations, to a power `q`
  (`MassGap/Roughness.md`). It is bounded on flat fields and large on `-1` sheets and defect lines (proved). Both inequalities are **open**, and `HealsUp` needs the mean action per
  site to fall like `1/log D`. There is no simulation of this roughness yet.
- `HalfDefect` replaces `SlabGrowth` when there is one sector. It compares two partition functions at one coupling: no words, no fixed boundary links.
  Two hypercubic tori suffice (`MassGap/Ultra.lean:202`). **Open**, and it does not follow from the published statement (`MassGap/Ultra.md`).
- `OneBox` and `HalfDecay` speak only about expectations and partition functions on tori: no fixed boundary links, so the doubt about rough boundaries does not
  touch them. **Open.** They are forms of the gap itself, not weaker statements (`MassGap/RefereeDefect.md`, section 4).
- `FluxCover` is proved for SO(3) and for SU(N)/Z_N, every `N ≥ 2` (`MassGap/FluxCoverSU.lean:361`); SU(N)/Z_N is also proved simple and connected. The same holds for every quotient SU(N)/Z_d (`MassGap/FluxCoverSUZd.lean:324`). `TextbookCover` (`MassGap/FluxCoverSmooth.lean`) states it in classical terms: the cover, and continuous extension of maps from
  spheres of dimension 0, 1 and 2. Every compact connected simple group has one by classical theorems (references in
  `MassGap/FluxCover.md`; most were read, some numbers are marked as unchecked).
- `SeedAlongCouplings` and `LocalDecay` are asked of **every** published family, not of one.
- `translation/Translation/Strong.lean:56`: the same reduction from the published statement itself.
- `LocalDecay` (correlations of the lattice fields decay at a positive physical rate) replaces a gap of the
  whole transfer operator, `PhysicalGap`, which is **expected to be false** for groups like SO(3) because of
  magnetic flux sectors. This is a physical argument; Lean proves only that a flux-splitting hypothesis
  refutes `PhysicalGap` (`MassGap/OtherGroupsFlux.lean:91`). So `yangMillsMassGap_of_seed`
  (`MassGap/AssemblyAll.lean:30`) should not be used for those groups.
- The comparison of spacings (track CO): the exact identity behind it is proved against the compiled published source, for a torus and
  its covers, given matching incoming activities (`translation/locality/CopyGas.lean:201`). Even when finished, this route gives `Carries`
  only from a **non-explicit** spacing on, so it would not reach the explicit box at unit spacing below. **Stopped on 2026-12-28:** the vacuum
  constant can be compared (`translation/locality/CostOwn.lean:200`), but the outputs of a step cannot be paired label by label
  (`LiftFail.lean:132` and a paper step), and their totals per address depend on the splitting (paper).
- One reference box is enough given `Carries`, but it would be astronomically large. On a reading of the
  published source (a paper estimate, `MassGap/Reference.md`), `r ≥ 9·10⁵`, and a box of 1.3 fm has about
  `10^(10⁶)` sites on a side.
- `TunedStep` and `TunedStepAlong` carry the whole infrared difficulty. No proof is known, and we have not shown
  that they are weaker than their conclusions. `TunedStepAlong` is believable only for families whose couplings
  follow the two-loop length, which the published clauses do not state (`MassGap/TunedAlong.md`).
- Referee report (`docs/tracks/RT.md`): both tuned inequalities should be read with `δ > 0` and `M ≥ 5`. On paper they
  are false for `δ ≤ 0`, and indirect numerics say they are false for `M ≤ 1` at `L₀ = 8`. No fault was found otherwise.
  They ask for more than T3: every tuned weight must pass, not only the Wilson one (`TrackRT/Main.lean`).
- `PlaquetteBound` (`TrackZ/Plaquette.lean:34`) is not progress towards T2: it is equivalent to T2
  (`TrackBD/Main.lean:128`).

## 3. Open

- **What the main theorem rests on:** `ClassSeed` (`MassGap/CoverSeedGap.lean`) for the simply connected cover of every connected simple group. It contains the long-distance problem. For simply connected
  groups it is equivalent to `OnePair` (`MassGap/ConversePair.lean`). One page on it: `docs/STATUS.md`.
- T2 and T3 for SU(2), and the seed at any `β > 16/25` in this project.
- `OneStep`, `TwoSpacing` (`TrackME/Orbit.lean:30`, `TrackME/Reference.lean:31`).
- `TunedStep` (`TrackTD/Main.lean:66`), `TunedStepAlong` (`MassGap/TunedAlong.lean:278`).
- `StepLoss` (`TrackOS/Loss.lean:23`). Indirect numerics indicate that `OneStep` is **false** at `L₀ = 8`, `δ = 0.02`,
  `A > 4`; this is not proved. Larger `L₀` and the bounded-loss form are not contradicted (`docs/tracks/OS.md`).
- Strong abelian layers behind a fixed face, numerically (`docs/tracks/AF.md`): they order from β = 3.02(3) for the strongest field, and later for smoother ones. Thermal noise on the face destroys the order at β = 3.4 and 4.
  At β = 6 the order survives but one cell does not steer it. Evidence from one noise sample, not proof.
- The step at scale factor 3, numerically (`docs/tracks/NB.md`): it holds at all six crossover steps on 18⁴ and 24⁴. At the tightest one the logarithmic margin is
  -0.17 on 30⁴ and about -0.10 to -0.13 in the limit if lattice errors fall as 1/N², as expected; with 1/N its sign would be open. Evidence, not proof.
- `Carry` (`TrackCR/Split.lean:45`), `LimitGap` (`TrackCR/Stop.lean:139`). The split removes the uniformity from the
  crossover and nothing else: by `diag_iff` (`Split.lean:144`) `Carry` still says that every weak orbit weight has a gap.
- `UV`, `Descent` (`TrackBH/Ladder.lean:40`, `:35`), `TwistOnset`, `NeutralGap`
  (`TrackBF/VortexDouble.lean:174`, `:178`), `SplitH2` (`TrackBI/UV.lean:53`).
- `SeedAlongCouplings` (`MassGap/AssemblyGap.lean:77`): boxes of bounded physical size pass at the
  construction's own couplings. No method is known.
- `LocalDecay` (`MassGap/OtherGroups.lean:137`).
- `BoxCriterion` (`MassGap/LocalBox.lean`), for every group. Its third clause is proved when there is one sector, the case meant
  for simply connected groups; for SO(3)-type groups three other statements replace it: `RuleReached` (configurations only), `PowerInsertions` and `PowerRare`
  (ultraviolet, fixed period). `PowerRare` is **proved** for the published families (`MassGap/FluxSectorsRare.lean:314`), and
  `PowerInsertions` for the family in the published proof, for every simple group (`translation/Translation/InsertionsWitness.lean`,
  with the compiled proof imported). `RuleReached` is **proved** for every group doubly covered by SU(2), with a larger constant than 100
  in the core (`MassGap/FluxReachMain.lean:519`, SO(3) at `:559`); for 100 itself there is a sketch. Other groups with several sectors are not covered. SO(3) itself is a gauge group in Lean, simple and connected
  (`MassGap/FluxSectorsSO3.lean`).
- Calibration: the published clauses about the couplings do not give two-loop accuracy
  (`MassGap/Existence.lean:656`), so T3 alone does not reach the construction.
  The published proof does not give it either: it controls the one-loop slope with errors that do not sum. In Lean, with the
  proof itself imported (`translation/Translation/CalibrationWitness.lean`): its SU(2) family satisfies our hypotheses, and it is
  calibrated if and only if an explicit sum of step errors is bounded above. Expected, not proved (`MassGap/Calibration.md`).
- The goal itself (`MassGap/GoalStrong.lean:105`).

The goal still differs from Jaffe and Witten's text (`MassGap/GoalStrong.md`, section D), for example: the
coupling may drift with the volume (`MassGap/GoalStrongSanity.lean:97`), and only one phase needs a gap.

## 4. Priority and credit

**No priority is claimed for the range `β ≤ 16/25`.** Outside preprints claim more for SU(2): `β ≤ 0.8123`
and `0.419` (Rajabu), `0.6725` (Yan), `0.6246` (da Silva Junior), `0.56` (Kang). We have not checked them.
Links and status: `docs/tracks/CA.md`.

- One-box purity theorem: SYLforge.
- Lean transfer operator, Dobrushin comparison, purity proof and the vendored files in `vendor/seed-bridge`:
  José Cláudio da Silva Junior (MIT).
- The constant `1/4` behind all three ranges, the idea of integrating out a quarter of the links (behind `2/5`), and the flow through the ball: H. T. Rajabu. The proof here differs.
- Continuum definitions, and the existence theorem used as a hypothesis: the OpenAI construction (Apache-2.0).
- Step scaling: Lüscher, Weisz and Wolff. Flux criterion: 't Hooft. Decimation: Migdal, Kadanoff, Tomboulis.
- Others are credited in `docs/tracks/`.

## 5. How this was checked

- On 2026-12-28 `scripts/audit` passed for TrackBJ (79 declarations), TrackCA (141), TrackA (52) and
  TrackBD (134). For PF, CV, GU, ME, FA and SF this file relies on `docs/PLAN.md` and the track notes.
- On the continuum side, `docs/PLAN.md` records audits of the transfer, spectrum, assembly, existence and
  strong-goal files. The reference-box (95 declarations), `SO(3)` (34), `StrongAssembly` (10) and `Winding`
  (215) files passed the same audit. The translation was built and its axioms printed on another machine
  by the script in `translation/`, first with the published proof left out and then with the real one.
- The cited statements were reread for this update. Nothing was built.
- Tracks BB, BC, BG, OS, TD, NB, WC and IP are partial or in progress. This file cites results from OS, TD
  and WC; it uses nothing from the others.
