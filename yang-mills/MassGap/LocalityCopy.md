# The identity `copy`

Continues `Locality.md`; same abbreviations and source (commit `c1bb5a55`, Apache-2.0). Files: `translation/locality/Copy*.lean`.

**Answer: `copy` is proved for a torus and a cover of it, for every type of polymer and every coarse field.** Stores, warnings, the
input `K`, regular inputs, paths of any length and mixed averages are included. What remains is a hypothesis on the *incoming*
activities (`InputCopy`): they must match near every site. It is trivial for inputs without activities (`first_cost_local`).

The mass gap is not proved. `cost_local` in the form of `Winding.lean` and `step_local` are not proved either.

## The chain

| Link | Status |
| --- | --- |
| `copy` on covers | proved, given `InputCopy`: `near_copy`, `CopyGas.lean:201` |
| `copy` → new vacuum constant, torus and cover | proved: `cover_cost_local`, `CopyGas.lean:239` |
| The same for two periods that do not divide each other | proved, given matching inputs on a common cover: `common_cost_local`, `CopyGas.lean:292` |
| → `cost_local`, `MassGap/Winding.lean:153` | missing: a transplanted input that is lawful, and `InputCopy` for it |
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

**Which `Deck` lemmas survive with stores.** `Paired` (`CopyStores.lean:112`) replaces `bleached` in `Stellar` by matching stores. The geometric
lemmas (`Nest`, `ringed`, `less`, `swans`, `makeup`) do not mention `Stellar` and are used as they are. Lemmas that take a `Stellar` apply to the
two sides with their stores removed (`Paired.bare`). The rest is proved again here.

## What is left

Guesses, in lines. `Locality.md` guessed 3,500 to 7,500 for all of `cost_local`; the 14 files here have 3,820 and leave the first three items.

| Item | Lines |
| --- | --- |
| Transplanted input: definition, and `Lawful` on the larger torus | 400 to 900 |
| `InputCopy` for the transplanted input | 150 to 300 |
| `cost_local` as in `Winding.lean`: choice of radius, form of the error (`winding_form`) | 200 to 400 |
| `step_local`, restated with a common number `order` | 500 to 1,000 |
| Sums over flagged polymers (`smilesPool`, `canopyPool`), from `flagged_copy` | 800 to 1,500 |
| Cut by size in the weighted norms, for `K` and for field derivatives | 1,500 to 3,000 |
| Path letters made by the step (`posting`, `plusone`); coupling correction `delta` | 800 to 2,500 |
| Projection, `lift_live`, `lift_start`, `lift_dist` | 1,000 to 2,000 |
| `Carries R 0 e` with explicit `e` | no estimate; no method known to me |

Together about 750 to 1,600 for `cost_local` and 4,600 to 10,000 for `step_local`. I saw no obstruction in either.
