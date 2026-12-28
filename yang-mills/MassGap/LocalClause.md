# Track LC: a one-box clause that does not count non-local states

**The mass gap is not proved.** Labels: [Lean], [paper] (argued here, not formalized), [computed], [guess].

**Update:** the pieces called "Missing 1, 2, 3" below are now proved [Lean], see `LocalClauseMain.md`. If SU(2) confines, the second alternative passes on no large box (`docs/tracks/TZ.md` in the main project, [paper]).

## 1. Verdict

- **A weaker clause exists, but only for extra states whose symmetry is named.** For SU(2): the box test may pass for the periodic torus **or** for the sum over all twisted tori. This is `NeutralSeed` for the exact twisted partition functions. It no longer asks for confinement.
- It passes T1 exactly when it passes SU(2), if the fluxes of the flat Z2 field are summed too (`neutralSeed_flat` [Lean]).
- **For SU(2) the way to `PairDecay` is not complete.** The new steps are proved. Three pieces of lattice structure are missing (section 4). None of them contains a gap.
- **A test that allows "m light states" without naming them is dead** (section 3).
- The infrared problem is unchanged: the neutral sector must still be close to one state on one box.

## 2. Where non-local states enter

- **Not in `PairDecay`.** The brief assumed that it may see the whole slice. It does not. The test functions have compact support and are fixed before the period grows. The insertions have a fixed stencil. For a published family, `PairDecayAlong` says exactly that every sequence of volumes
  has a refinement with a gap in every phase (`pairDecayAlong_iff` [Lean]). I see no useful weaker form.
- **They enter one step earlier**, in `pairDecay_of_traces`: it asks that each block of slices has one light state in its **whole** trace. Blocks are sets of slices, so they can separate magnetic flux. They cannot separate electric flux.
- **Several local vacua do not contradict the goal** if each has a gap. `PairDecay` allows them (`sector_pairDecay` [Lean, a control family]). So "must fail for several vacua" is stricter than the goal. The clause below still fails there.

## 3. What is dead

| Test | Why |
|---|---|
| Any test that uses only partition functions on tori, also twisted by the centre of SU(2) | T1 and eight decoupled copies of SU(2) have the same functions, `8 Z`. So no such test passes T1 and refuses eight local vacua [paper] |
| defect `≤ log m + 0.05`, `m ≥ 2` | a massless model with the exact structure passes at every size `L ≥ 4096`, and its defect stays above `0.12` (`log_clause_massless` [Lean]) |
| defect within `0.05` of `log m`, `m` free | every defect above `log 20` passes (`free_integer` [Lean]). U(1) has a defect between 5.6 and 8.9 for the five couplings tried [computed] |
| the same with `m = 8` | four vacua, each with four massless fields `W`, are at `log 8 - 0.029` [computed, from the limit 0.1661 in `Threshold.md`] |
| flatness: `log Z(2L) + log Z(6L) - 2 log Z(4L) ≤ δ`, where the constant cancels | `n` gapped vacua and one with a photon. The deviation is of order `1/n` at every size (`diluted` [Lean] for the defect; `0.0016` for `n = 1000` [computed]). `PairDecay` is false there, since one phase has no gap |

**Is `m^(number of directions)` the obstacle?** No. T1 shows 8 light states in each of the four directions, one common factor. The descent fails for another reason: nothing keeps `m` unnamed states equal. `Z = 1 + exp(ε V)` is close to two states on a small box and to one on a large box. Between
them the defect is not near `log 1` or `log 2` [paper]. For fixed `m` and a tolerance far below `1/m` I have neither a proof nor a counterexample.

**Laws of a local region (candidate a).** T1 passes [paper]. But the cube must grow with the distance, or U(1) passes too. The descent works on traces, and a local law is not a trace. The side walls of the region would need a bound for nearly all boundaries, which is the older, doubtful kind of clause
(`Infrared.md`). Not pursued.

## 4. What works: name the symmetry

Let `A` be the centre and `Z φ` the SU(2) partition function with twist `φ` in the six planes, divided by `|A|³`. **Clause (open):** `NeutralSeed C Z`. For SU(2) it reads: on one box of bounded physical size

`2 log X(2L; 4L) - log X(4L; 4L) ≤ 0.05`, for `X` = the periodic partition function, **or** `X = (1/8) Σ_φ` (partition function with twist `φ`).

| Step | Status |
|---|---|
| Descent from one box to all larger ones, for either sum. Both are symmetric in the four sides, with one light state in each direction | [Lean], existing: `Twisted.coarse`, `defect_le` |
| If the twisted sum passes on one box, **each** of the electric sectors on the periodic torus has one light state on all larger boxes | [Lean] `electric_light_of_box`, for exact twisted functions |
| If each sector of a symmetry has one light state, pair moments of observables that respect the symmetry settle | [Lean] `sector_settle`, for one positive operator |
| The insertions of the family respect the electric sectors, and the energy does too | [Lean] `insertion_twist`, `energy_twist` |
| **Missing 1:** the twisted SU(2) functions satisfy `Twisted` with error 0, and `Covariant` | [paper]. Easier than `classBridge`: no rare set is needed |
| **Missing 2:** the trace of a power of the transfer operator times a centre twist is the twisted partition function, and the smeared words commute with the sector projections | [paper] |
| **Missing 3:** `smear_settle` and `pairDecay_of_traces` again, with `sector_settle` in place of `settle` | [paper], routine |

If the first alternative holds, the present theorem applies as it is. For a centre that is not of prime order, `NeutralSeed` also allows subgroups in between. `electric_light` covers only the full sum.

## 5. Hostile check of the clause

| Theory | Result |
|---|---|
| T1 | same defect as SU(2), when the Z2 fluxes are summed (`flat_defect` [Lean]). In the class zero alone it costs `log 8` (`flat_seed` [Lean]) |
| Deconfined centre flux, with a gap (also Z2 at large `β`) | passes by the second alternative (`neutralSeed_free` [Lean, a model]). This is right: local fields have a gap |
| U(1), weak coupling | fails. Photons carry no flux and give the neutral defect 1.94 at every size [computed]; then no subgroup passes (`no_box_of_neutral` [Lean]) |
| Adjoint Higgs, photon phase | fails, if the photon is massless [paper] |
| Several equal local vacua | fails (`copies_fail` [Lean]) |
| SU(2) in five dimensions | the neutral gluons are massless, so the test fails; our structure has four axes only [paper] |
| `W` | fails: defect at least 0.12 in the class zero [Lean]; the full sum adds `3 log |A|` [paper] |
| **T2**, charge a multiple of `p` | **still fails** on a fixed box for large `p`. Its symmetry is not a centre flux. One would have to take the sector θ = 0, which is SU(2) itself |

**Limits.** The clause removes only what a named symmetry explains. T1 passes only because its Z2 field is put into the flux group by hand. If SU(2) confines, as expected, the second alternative never holds on a large box, and nothing is gained for the truth of the clause.
What is gained: a proof need not show confinement.

## 6. Recommendation

- Use the two-alternative form as the target for SU(2) and SU(3), once the missing pieces are formalized. Do it only if a mechanism appears that gives a gap without confinement. Today none does.
- Replace the kill test T1 for `ClassSeed` by: *name the step that excludes light electric flux, or prove the twisted alternative.*

## 7. Files and checks

- `LocalClause.lean`, `LocalClauseSectors.lean`, `LocalClauseTwist.lean`: each alone with `lake env lean`, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`. Not run: `check.sh`, a full build. No existing file was changed.
- Numbers: free photon modes and flux sums on `T × S³`, a short script outside the repository (`/tmp/ym-lc/numbers.py`), criteria in its header. No SU(2) simulation.
- **For the integrator:** import the three files. Audit `log_clause_massless`, `free_integer`, `diluted`, `neutralSeed_flat`, `flat_seed`, `electric_light_of_box` (namespace `YangMills.CoverSeed.LocalClause`), `sector_settle`, `energy_twist`, `insertion_twist` (namespace `YangMills.LocalClause`).
