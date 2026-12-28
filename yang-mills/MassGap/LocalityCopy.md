# The identity `copy`

Continues `Locality.md`; same abbreviations and source (commit `c1bb5a55`, Apache-2.0). Files: `translation/locality/Copy*.lean` and `Cost*.lean`.

**Answer: `copy` is proved for a torus and a cover of it, for every type of polymer and every coarse field.** Stores, warnings, the
input `K`, regular inputs, paths of any length and mixed averages are included. The hypothesis is on the *incoming*
activities (`InputCopy`): they must match near every site.

**`cost_local` is proved for the published trajectories** (`family_cost_local`): every level, all periods `q ≤ t`, every live input in the
band, with the transplanted input on the larger torus. The transplant is lawful with the same constants, and `InputCopy` is proved for it. Three
things are missing for the field `cost_local` of `Winding.lean`: a bound on how the constants grow with the level, one transplant that also serves
`step_local`, and the flow itself. See "What `cost_local` still lacks".

The mass gap is not proved. `step_local` is not proved either.

## The chain

| Link | Status |
| --- | --- |
| `copy` on covers | proved, given `InputCopy`: `near_copy`, `CopyGas.lean:201` |
| `copy` → new vacuum constant, torus and cover | proved: `cover_cost_local`, `CopyGas.lean:239` |
| The same for two periods that do not divide each other | proved, given matching inputs on a common cover: `common_cost_local`, `CopyGas.lean:292` |
| Transplanted input, lawful; `InputCopy` for it | proved: `transplant_lawful`, `CostMoves.lean:345`; `copy_first`, `copy_second`, `CostCopy.lean:269`, `:134` |
| → `cost_local` for the published step, all periods `q ≤ t` | proved: `family_cost_local`, `CostLocal.lean:235` |
| → the error `e q / den m ^ P` | proved if the constants of the levels grow slowly: `family_cost_power`, `CostLocal.lean:270` |
| → the field `cost_local`, `MassGap/Winding.lean:153` | missing: that growth, and the same `lift` as `step_local` |
| `step_local`, `Winding.lean:151` | missing, and must be restated; see below |
| `Winding` → comparison of spacings | proved: `pairValue_of_winding`, `MassGap/WindingSource.lean:390` |
| → `Carries R M e` for `M ≥ M₀(R, e)` | `M₀` is not explicit |
| → `Carries R 0 e` with a known `e < 0.058`, as `su2_massGap_of_oneBox` needs (`MassGap/ReferenceSU2.lean:45`) | **missing: does not follow from the above** |

No link was found to be false or circular. The rows that are not theorems here are my reading of the source.

**The last row matters most.** Convergence as the spacing goes to zero says nothing about how far spacing 1 is from the limit. For `M = 0`
one needs a rate with explicit constants from the first step on. I do not expect that to be a purely ultraviolet statement.
So finishing `cost_local` and `step_local` would not reduce the SU(2) gap to one box at unit spacing.

**`step_local` for the literal step.** The step data `Chord` (`FullVolume/C/Ribbon.lean`) are chosen by `Classical.choice`, separately
for each period, with a number `order` that decides which terms go to `E` and which to `K`. Nothing ties the choices on two tori
together, so equality of the outputs as written does not follow from the source. Repairs: one number for both tori, or states up to equal density.

## Proved

All against the compiled source. Axioms: propext, Classical.choice, Quot.sound.

| Statement | Where |
| --- | --- |
| Stores (`Pack`) | `pack_lift`, `CopyPack.lean:319` |
| Gaussian average of a polymer | `attains_lift`, `CopyAverage.lean:124` |
| Admissible polymers | `stands_lift`, `CopyRoster.lean:346` |
| Averages over tags and forests | `spawn_lift`, `CopyPool.lean:140` |
| Regular inputs, paths, pairs; input `K` | `inhale_lift`, `bag_same`, `CopyLetters.lean:195`, `:206` |
| Chains; short letters | `fuel_lift`, `short_lift`, `CopyChains.lean:325`, `:358` |
| Warnings | `detect_lift`, `CopyVertices.lean:96` |
| **Activity of any polymer in a ball, any coarse field** | `entry_lift`, `CopyVertices.lean:214` |
| The labels in a ball correspond one to one | `labels_inj`, `labels_onto`, `CopyLabels.lean:207`, `:335` |
| Gas on a cover and its base, from the pairs `(x, image of x)` only | `cover_local`, `CopyCover.lean:122` |
| `copy` without flags; with flags | `near_copy`, `flagged_copy`, `CopyGas.lean:201`, `:212` |
| Gas at every coarse field and its pull-back | `cover_pool_local`, `CopyGas.lean:225` |
| **No incoming activities: no hypothesis on them** | `first_cost_local`, `CopyGas.lean:276` |

`cover_local` replaces the older hypothesis `copy` for *all* pairs of sites, which would also need covariance under translations.

`InputCopy` (`CopyLabels.lean:44`) only concerns inputs that are not identically zero. This is needed: the null activities of the source
(`pale`, NEXT`/Pane/Null.lean:23`) give every site infinitely many labels.

## `cost_local` for the transplanted input

**The transplant** (`transplant`, `CostInput.lean:174`; with the radius `(side - 1) / 10`: `moveTo`, `CostLocal.lean:126`). Keep the labels whose support
fits in a ball of radius `r`, move each to the origin, and put a copy at every site of the larger torus. Drop the others. Coupling, budget,
paths, clip and vacuum constant stay. It needs `10 r < side` and `200 ≤ side`. The periods need not divide each other.

**The statement.** `R` is live at level `m + 1` on period `q`, with coupling in the band. The vacuum constants per site of `R` and of its
transplant to period `t ≥ q` differ by at most

    levelSize m * exp (-(levelRate m * period q * den m))

`levelRate m > 0`. Both depend on the stages used at level `m`, not on a period, on `N` or on `R`. There is no lower bound on the period beyond the
one of the source: on tori too small for the comparison the trivial bound has the same form (`gas_trivial`).

Hypotheses: those of the source lemma `walls` (E6`/Wall.lean:62`), and `AsDivisors`: every side divides some later period. The source has it as a condition
on the schedule (NEXT`/Pane/Divisors.lean:21`). The proof uses it to find a common cover of the two tori among the periods.

| Statement | Where |
| --- | --- |
| Cover numbers do not change | `coverNumber_slide`, `CostSlide.lean:305` |
| Field derivatives, gauge invariance, flags | `regular_family`, `forced_family`, `CostValid.lean:100`, `:133` |
| Translations and reflections permute the copies | `moved_moves`, `CostMoves.lean:126` |
| **Lawful, same constants** | `transplant_lawful`, `CostMoves.lean:345` |
| The input and its transplant to a cover match | `copy_first`, `CostCopy.lean:269` |
| The transplants to a torus and to a cover of it match | `copy_second`, `CostCopy.lean:134` |
| One torus and a cover, exponential error, no condition on the ball | `half_cost`, `CostLocal.lean:62` |
| Two sides, from the ledger `Ledgered` of the source | `ledger_cost_local`, `CostLocal.lean:155` |
| **Published trajectories** | `family_cost_local`, `CostLocal.lean:235` |
| `lift_live`, if the free predicate `retain` of the recipe passes to transplants | `moveTo_lives`, `CostLocal.lean:224` |

### What `cost_local` still lacks

1. **Growth of the constants.** `family_cost_power` assumes `levelSize m ≤ A₀ den m ^ k` and `s √(den m) ≤ levelRate m * den m`, with `A₀` and `s > 0` the same for all levels.
   The constants belong to stages that change with the level. The source chooses how late a stage may start (`Delays`), so I expect a
   late enough start to give both. Not proved.
2. **One transplant.** `Winding` has one `lift` for all its fields. Track SL's `liftS` (`StepLift.lean:534`) works on states with a fixed list of labels and cuts by
   cover number; `moveTo` works on inputs with their own labels and cuts by radius. Either prove `InputCopy` for `liftS` as in `copy_first`, or
   show that `moveTo` serves `step_local`.
3. **The flow.** No `TorusFlow` is built from the published levels yet.

## More on `copy`

**Which `Deck` lemmas survive with stores.** `Paired` (`CopyStores.lean:112`) replaces `bleached` in `Stellar` by matching stores. The geometric
lemmas (`Nest`, `ringed`, `less`, `swans`, `makeup`) do not mention `Stellar` and are used as they are. Lemmas that take a `Stellar` apply to the
two sides with their stores removed (`Paired.bare`). The rest is proved again here.

## What is left

Guesses, in lines. `Locality.md` guessed 3,500 to 7,500 for all of `cost_local`. The files `Copy*.lean` have 3,820 and `Cost*.lean` 2,000; the first two
rows are left.

| Item | Lines |
| --- | --- |
| Growth of `levelSize` and `levelRate` with the level | 200 to 800 |
| The same transplant for `cost_local` and `step_local` | 200 to 600 |
| `step_local`, restated with a common number `order` | 500 to 1,000 |
| Sums over flagged polymers (`smilesPool`, `canopyPool`), from `flagged_copy` | 800 to 1,500 |
| Cut by size in the weighted norms, for `K` and for field derivatives | 1,500 to 3,000 |
| Path letters made by the step (`posting`, `plusone`); coupling correction `delta` | 800 to 2,500 |
| Projection, `lift_live`, `lift_start`, `lift_dist` | 1,000 to 2,000 |
| `Carries R 0 e` with explicit `e` | no estimate; no method known to me |

Together about 400 to 1,400 for `cost_local`, without the flow, and 4,600 to 10,000 for `step_local`; `LocalityStep.md` has a newer list for the latter.
I saw no obstruction in either.
