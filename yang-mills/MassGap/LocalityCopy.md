# The identity `copy`

Continues `Locality.md`; same abbreviations and source (commit `c1bb5a55`, Apache-2.0). Files: `translation/locality/Copy*.lean`, `Cost*.lean` and `Flag*.lean`.

**Answer: `copy` is proved for a torus and a cover of it, for every type of polymer and every coarse field.** Stores, warnings, the
input `K`, regular inputs, paths of any length and mixed averages are included. The hypothesis is on the *incoming*
activities (`InputCopy`): they must match near every site.

**`cost_local` is proved for the published trajectories** (`family_cost_local`): every level, all periods `q ≤ t`, every live input in the
band, with the transplanted input on the larger torus. The transplant is lawful with the same constants, and `InputCopy` is proved for it.

**The published run `witnessRun` satisfies every hypothesis of `family_cost_local`, but the slow growth that `family_cost_power` needs cannot be
deduced for it.** So we choose our own run, which has it (`own_run`), and the published existence proof works for that run too
(`priced_family`). For it the error is `e q / den m ^ P` with `e q → 0`, for every `P`.

**One transplant can serve both fields: `raise` of `StepCover.lean`, but only if labels with the same address are added up after each step** ("No pairing fits the outputs") (`liftS` along the covering map), on a sequence of periods in which each
divides the next. See "The common transplant". The field `cost_local` still lacks the flow itself and `lift_live` for `raise`.

**The sums over flagged polymers match exactly** on a torus and a cover, for supports in a ball (`smiles_sum`). See "Large fields of the output".

The mass gap is not proved. `step_local` is not proved either.

## The chain

| Link | Status |
| --- | --- |
| `copy` on covers | proved, given `InputCopy`: `near_copy`, `CopyGas.lean:201` |
| `copy` → new vacuum constant, torus and cover | proved: `cover_cost_local`, `CopyGas.lean:239` |
| The same for two periods that do not divide each other | proved, given matching inputs on a common cover: `common_cost_local`, `CopyGas.lean:292` |
| Transplanted input, lawful; `InputCopy` for it | proved: `transplant_lawful`, `CostMoves.lean:345`; `copy_first`, `copy_second`, `CostCopy.lean:269`, `:134` |
| → `cost_local` for the published step, all periods `q ≤ t` | proved: `family_cost_local`, `CostLocal.lean:235` |
| → the error `e q / den m ^ P` | proved for our own run: `own_run`, `priced_cost`, `CostOwn.lean:156`, `:200` |
| The published existence theorem for that run | proved, every simple gauge group: `priced_family`, `CostExists.lean:70` |
| The same error for the transplant of states that `step_local` uses | proved: `raise_cost`, `CostState.lean:244` |
| → the field `cost_local`, `MassGap/Winding.lean:153` | missing: a `TorusFlow` from the published levels, and `lift_live` for `raise` |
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

## The run

**`witnessRun`.** Everything `family_cost_local` assumes is a field of `Run` (`FullVolume/Cross.lean:30`): the conditions behind `walls`, and `AsDivisors`
as `kit.floor`. So the bound holds for every run (`run_cost_local`, `CostRun.lean:141`), and the published trajectory is one of the inputs
(`run_trajectory`, `:152`). The growth is different. `witnessRun` comes from `Classical.choose`, applied to a statement that does not mention the size of
`levelSize` and `levelRate`. I see no way to prove or refute their slow growth for this run.

**Our own run.** The source selects a run by a lemma that accepts further requests on the coupling at which a stage may start. We request that the
constants of `cost_local` are, from some level on, at most `1 + log log` of that coupling. The coupling grows like `log (den m)`. So the factor is at most
`A₀ den m`, and the rate times `den m` is at least `s √(den m)` (`Priced`, `CostOwn.lean:90`). These constants come from a `Book` for each level (`CostRun.lean:24`),
not from the ones stored in the run.

| Statement | Where |
| --- | --- |
| The bound at one level, from the ledger of that level | `level_cost_local`, `CostRun.lean:83` |
| **For every simple group and `β > 0`: a run with penalty `β`, all properties of the published choice, and slow constants** | `own_run`, `CostOwn.lean:156` |
| **Such a run has `cost_local` with error `e q / den m ^ P`, every `P`** | `priced_cost`, `CostOwn.lean:200` |
| The published existence proof for any run with these properties | `for_any_run`, `CostExists.lean:64` |
| One family with both | `priced_family`, `CostExists.lean:70` |

`for_any_run` is made from the published proof term by exchanging the run; the kernel checks the result.

## The common transplant

**Choice, for track SL: use `raise` (`StepCover.lean`) as `lift` for both fields.** The states of `Winding` live in a normed space with a fixed list of labels.
`liftS` stays in that space and keeps distances. `moveTo` makes its own labels, so it cannot be the `lift` of `step_local`. It is no longer needed for
`cost_local` either: `raise` is proved local directly.

**What SL gets.** `raise_cost` is `cost_copy` of `Pieces` (`StepGlue.lean:30`): the constants of `cutS s S` and of its transplant `raise S` differ per site by at most
`e q / den m ^ P`. For a state that is not cut, add the tail, as `Pieces` does. `covering_copy` gives `InputCopy` for every `Match` with a `Covering`. The values need
no symmetry, and the cut `s` only needs `Room`.

**What SL must provide.**

1. The input and its transplant are both live, with the same coupling, budget, paths, clip and vacuum constant. For `raise` this is `lift_live`, not proved.
2. The periods divide each other. For `q ≤ t` in the published schedule they need not. `divisor_chain` gives indices `φ 0 < φ 1 < …` with
   `period (φ q) ∣ period (φ t)` for `q ≤ t`. So build the flow on the periods `φ q`. It then compares only these tori. No `Match` for other pairs is needed.

| Statement | Where |
| --- | --- |
| A pairing along the covering map gives `InputCopy` | `covering_copy`, `CostState.lean:59` |
| The same for a cut state and `raise` | `raise_copy`, `CostState.lean:148` |
| The bound at one level for any two live inputs that match | `level_cost_cover`, `CostState.lean:181` |
| **`cost_copy` for `raise`** | `raise_cost`, `CostState.lean:244` |
| Periods that divide each other | `divisor_chain`, `CostState.lean:280` |

## Large fields of the output

The new input `K` consists of values `smilesPool` of families: flagged polymers together with clusters of unflagged ones. All statements hold at every coarse field and
its pull-back to the cover, given `InputCopy`.

| Statement | Where |
| --- | --- |
| The value depends only on supports, weights and flags, and moves with them | `word_carry`, `word_live`, `FlagWords.lean:318`, `:324` |
| The families in a ball correspond one to one, with values, supports and flags | `smiles_match`, `FlagCopy.lean:157` |
| **For each support and set of flags in the ball, the total value is the same on both tori** | `smiles_sum`, `FlagCopy.lean:200` |
| Families at a site that leave the ball: total at most `armK · exp (-(a (n - 2B)/(4B + 2)))` | `smiles_tail`, `FlagCopy.lean:326` |
| Sets of disjoint families in the ball | `canopy_match`, `FlagCopy.lean:241` |

`canopyPool` asks that a set of families covers all flags of the torus. On a cover the flags of a pulled-back field fill every sheet, so `canopyPool` is not a local
quantity. `canopy_match` is its local part. The source shows that the sum of `canopyPool` is the gas of the new input `K` (`inundated`,
NEXT`/Cadre/Syllabus.lean`), so the step on states only needs `smilesPool`.

**Not covered.** The correspondence in `smiles_match` may depend on the coarse field; the sums in `smiles_sum` do not have this problem. If the renumbering of the
output separates families with equal support and equal flags, SL needs a finer version of `smiles_sum`. The change of `order` and the
renumbering are not treated here.

## More on `copy`

**Which `Deck` lemmas survive with stores.** `Paired` (`CopyStores.lean:112`) replaces `bleached` in `Stellar` by matching stores. The geometric
lemmas (`Nest`, `ringed`, `less`, `swans`, `makeup`) do not mention `Stellar` and are used as they are. Lemmas that take a `Stellar` apply to the
two sides with their stores removed (`Paired.bare`). The rest is proved again here.

## No pairing fits the outputs

**One `Covering` per level, as `LocalityStep.md` asks for, does not make `step_copy` hold for the published labels.** The source averages its regular
output over all `Seat c = Signed × Site c` and keeps each summand as its own label, with weight `Rim c = 1/|Seat c|` (`choir`, `Song/Score.lean:42`;
used by `timbres`, `Meadow/Fir.lean:35`, and `bison`, `Marlin/Bison.lean:30`). The reset renumbers labels but never adds them up (`use`, `Shelves.lean:35`).
So on a cover the value at one address is split into more and smaller pieces, while `liftS W` keeps the size of each label.

| Statement | Status |
| --- | --- |
| A state whose labels at a site are all below some `β > 0` is as far from `liftS W f` as the sum of the two norms there, up to `ε`; `β` is the same for all covers, all `W` with `Covering` and all second states | Lean: `copy_far`, `LiftFail.lean:132` |
| An averaged label has at most `Rim N` times the size of its source, up to a constant; `Rim N ≤ 1/N` | Lean: `choir_small`, `rim_small`, `LiftFail.lean:220`, `:211` |
| Hence `step_copy` fails for the averaged part of an output, if that part is not zero | paper; not zero is a guess |
| From the second step on, `InputCopy` fails for the same reason, since it pairs labels one to one | paper |

`smiles_match`, `raise_cost` and `covering_copy` stay true. Their hypotheses do not hold for the outputs of a step as they are numbered now.

**Proposed change (paper).** Add up all labels with the same address after each step and put the sum in one fixed slot.

- The density does not change, and adding up is linear and does not raise the norm. So Lipschitz bounds of a step should stay.
- All such states have the same permutations, given by the addresses. So they lie in one `Home`, and `lift_live` needs no choice of permutations.
- The fixed pairing `coverMatch` then fits the slots, for all cutoffs and levels. `raise_cost` applies as it stands. The chosen sites are still a problem: see the next section.
- `step_copy` then compares totals at an address. For the large fields this is the form of `smiles_sum`.

The flow with added-up states must have the couplings of the published run. The next section checks this.

## Does a step depend only on totals?

Paper only: my reading of the source, nothing here is in Lean. Question: split a label into two with the same address and half the value. What changes?
Paths are relative to `YM/`; E6 = `AnalyticNext/CONNECTED_ACTIVITY_JETS_E6`, NEXT = `PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP`.

**Short answer.** The density and the new vacuum constant do not change. The coupling correction changes only through labels that wrap around the torus. The
output totals per full address do change, because of how sites are chosen. Two gaps remain before the route works.

| Place | Source | Result |
| --- | --- | --- |
| Input density: `E` is a sum; two `K` labels with one address never occur together | `RG/Activities.lean:114`, `:125`, `:131` | exact |
| Regular label in a polymer, factor `exp(t) - 1`: `(1 + v₁)(1 + v₂) - 1 = exp(t₁ + t₂) - 1` | E6`/Depot.lean:64`, `Batch.lean:46` | exact |
| `K` label in a polymer: linear, supports pairwise disjoint; other factors see supports only | E6`/Depot.lean:36`, `Eligibility.lean:22`, `:24` | exact |
| Hard core between polymers: equal support means blocked; tuples with `1/n!` | `Push/ABSOLUTE_SUMS/Ursell.lean:22`, `FiniteLog.lean:24` | exact |
| New large fields before the reset: powers with `1/n!`; flags and support are read from sites | `Push/ABSOLUTE_SUMS/Copies.lean:28`, NEXT`/Cadre/Aurora.lean:26` | exact |
| Cuts by size and number (`ripened`, `melody`, `bouquet`): path letters only | NEXT`/Meadow/Urb.lean:21`, `:58`, `Nil.lean:19`, `Blox.lean:21` | exact |
| `order`: depends on the list of addresses, which is the same for all states | `FullVolume/C/Ribbon.lean:34`, `Table/Vola.lean:45` | exact |
| Weight `Rim`: linear | NEXT`/Song/Score.lean:42` | exact |
| New vacuum constant `log (push 1) / sites` | `UVNext/COUPLING_RESET/Reset.lean:51`, `Advance.lean:49` | exact |
| Site of an output label: a cluster of one input label gets the site of that label, every other cluster a chosen site | NEXT`/Beam/Docket.lean:34`, `Song/Octet.lean:31` | **false**, second order in the label |
| Hence `E` and `K` per address after the reset, which subtracts a term placed at that site | `AnalyticBridge/VERIFIED_RESET_STEP/Residual.lean:27`, `:28`, `:29` | **false** |
| `delta` | `AnalyticBridge/VERIFIED_RESET_STEP/Isotropy.lean:75` | approximate, see below |

**`delta`.** It is linear in the labels, and by symmetry it is an average over sites, so the site of a label matters only through `projection` (`Projection.lean:89`).
For a label that does not wrap around the torus, seen from both sites, the coefficient is the same: it depends only on the curl (`hessian_curl`, `Affine.lean:97`).
A label that wraps counts as zero, and "wraps" (`Nonwrapping`, `Lattice/Support.lean:78`) depends on the site. Such labels have cover number at least about
`side / (10 (4B + 2))`. So with budget `H` and threshold `θ` the change is at most about

    6 H / θ² * exp (-(supportExponent * side / (10 (4 B + 2))))

For the slow constants of `own_run` this should have the form `e q / den m ^ P`, as in `priced_cost`.

**Gap 1: more than one step.** The kernel of `push` contains the coupling (`noise`, `RG/Block.lean:63`). After one step the two runs have the same density but slightly
different couplings, so the next densities differ. The induction "same density at every level" stops there. One needs: if the coupling in the kernel changes by `ε` and the
density stays, the next coupling changes by at most `C ε`. I found no such lemma. The published Lipschitz bounds change both together. A guess: 500 to 1,500 lines.
Alternative: make the added-up step the step of the run itself. `Relays` (`Shoot/Criteria.lean:88`) asks only for equal densities, a bounded drift and a free condition `next`.
But 69 files in `FullVolume` use `moment`, so that run of the source theorems would be large.

**Gap 2: `step_copy` for `E`.** The chosen site in `locate` is `Classical.choose`, separately on each torus. Nothing ties the choice on a cover to the choice below. So
`step_copy` cannot be proved for `E` in a norm that sees the site, added up or not. Repair: a step of our own that uses a site fixed by the support and compatible with covers, before the reset.
The bound in the source holds for every site of the support (NEXT`/Song/Octet.lean:55`), so this looks possible.

## What is left

Guesses, in lines. `Locality.md` guessed 3,500 to 7,500 for all of `cost_local`. The files `Copy*.lean` have 3,820, `Cost*.lean` 2,770 and `Flag*.lean` 720.

| Item | Lines |
| --- | --- |
| The flow on the periods of `divisor_chain`, for `cost_local` (`lift_live` is counted below) | 200 to 600 |
| `step_local`, restated with a common number `order` | 500 to 1,000 |
| From `smiles_sum` to the labels of the published states | 100 to 400 |
| Cut by size in the weighted norms, for `K` and for field derivatives | 1,500 to 3,000 |
| Path letters made by the step (`posting`, `plusone`); coupling correction `delta` | 800 to 2,500 |
| `lift_live`, `start_copy` (`lift_dist` and the projection are no longer needed) | 300 to 1,000 |
| `Carries R 0 e` with explicit `e` | no estimate; no method known to me |

Together, without the new items, about 200 to 600 for `cost_local` and 3,200 to 7,900 for `step_local`; `LocalityStep.md` has a newer list for the latter.
The table is older than "No pairing fits the outputs". That section adds: the added-up states and their symmetry, 300 to 700; an output depends on totals only, 500 to 2,000 (guesses).
