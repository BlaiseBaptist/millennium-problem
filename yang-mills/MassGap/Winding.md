# Track VD: two periods at one bare coupling

The mass gap is not proved. The two ultraviolet inputs of the SU(2) chain are **not removed**. They are reduced to a
statement about one step of the recursion on two tori (`Winding`), which is new work inside the published construction.
`CouplingMatch`, `VacuumDifference`, `CouplingWindow` and `VacuumMatch` are now theorems from it. The sum over all
steps is proved.

Files: `Winding.lean`, `WindingSource.lean`, `WindingCheck.lean`. Not imported in `MassGap.lean` or `Audit.lean`. Source paths
are in `lean/` at `c1bb5a55` (Apache-2.0): read and searched, not built, nothing copied.

## Theorems

| Theorem | Says | Hypotheses |
| --- | --- | --- |
| `compare` | two runs from one bare coupling on periods `q ≤ p` agree at level `m` up to twice the winding at `m`, for any number of steps | `OneTorus`, `Winding` |
| `survives` | the bare coupling tuned at `p` can be run on the torus of period `q` | the same, `q` large |
| `couplingWindow`, `vacuumMatch` | the extensions of `UVAlongSource` | and `Reads` |
| `uvAt_of_winding` | UV bound at every large period `q`, `U = (2 · period q)⁴ (4 e(q) + 2 error)` | the same |
| `couplingMatch`, `vacuumDifference` | the extensions of `ReferenceSource`, uniform in `p` | `OneTorus`, `Winding`, `Limits`, `ReadsLimits` |
| `su2_massGap_of_winding` | goal from `published`, the above and `descent` | `descent` is infrared and open |
| `su2_massGap_of_winding_box` | goal from the above and passing reference boxes | `box` is infrared and open |

`descent` is asked for all `R`, `U`. Given the UV bound this is equivalent to the seed, so nothing is lost.

## Why the differences do not grow

- Both runs start from the same bare coupling. At level `m` they differ only by winding at levels finer than `m`.
- Winding at level `j` is about `exp(-c · side)` with `side = period q · den j`. This beats every power of `den j`.
- A step may amplify by any fixed power `a` of the block. The bound needs an error `e(q) / den(m)^P` with `P ≥ a + 1`, and
  `P ≥ 5` for the vacuum constant (`P ≥ 6` for the older form `VacuumMatch`). `Winding.of_exp` gets every `P` from
  exponential bounds.
- In the source the amplification is small: a step contracts activities by 1/16 and nearly preserves the coupling (`ticket`).

**What is false:** comparing two couplings tuned *separately* to `bar`. They differ at every level by winding at unit scale,
about `exp(-c · period q)`. The vacuum constant multiplies this by `den(m)⁴`, which has no bound. The existing definitions
already compare at equal bare coupling, which is right.

**Uniformity in `p`.** The source has convergence in `N` at fixed `p`, with a threshold that may depend on `p`. Uniformity comes
from winding too: `beta N p` and `beta N p₀` almost agree as seen from period `p₀`, so all `p ≥ p₀` follow one period
(`offset_period`, `offset_mesh`).

## How the source computes one step, and where the period enters

- Coupling: `β(m) = β(m+1) + α(N, m) + reset`. `α` has no period. `reset` is a second derivative at the flat field, summed over
  the torus (`delta`, `YM/AnalyticBridge/VERIFIED_RESET_STEP/Isotropy.lean:75`).
- Vacuum: `v(m) = L⁴ v(m+1) - 4 log penaltyZ(β) + (log of Gaussian factors - z) / sites`, with `z` a sum of local terms at the flat
  field (`office`, `YM/SectorNext/VACUUM_NORMALIZATION/Ledger.lean:95`).
- So the period enters through sums over the torus: the determinant, `z`, `reset`, and the activities.

## The hypotheses

Classes: (i) a theorem of the source, (ii) short corollary, (iii) new work. The classes are my reading, not checked in Lean.

| Hypothesis | Class | Evidence |
| --- | --- | --- |
| `block`, `unit`, `reaches`, `start_*` | (i) | `YM/Lattice/Scale.lean:41`, `YM/RG/History.lean:230`, `YM/Shoot/Criteria.lean:100` |
| `step_live`, `own_band` | (i) | `Criteria.lean:102`; `bound`, `YM/FullVolume/Gain/Motion.lean:78` |
| `coupling_near` | (ii) | choice of units for the norm |
| `step_near` | (i) | `ticket`, `YM/FullVolume/Gain/Rate.lean:94`: `‖reading y - reading x‖ ≤ 8 glint ‖y - x‖`, `glint = 1/128`, and the same form for the coupling |
| `cost_near`, `cost_cauchy` | (ii) | only continuity is stated (`Curve.v`); from `office` |
| `track`, `covers`, `Reads` | (i) | `YM/FullVolume/Gain/Resolve.lean:31`, `:66`, `:40`; `wins`, `YM/FullVolume/Finale/Program.lean:60` |
| `cauchy` | (i) | `Winter.analytic`, `YM/FullVolume/Glide/Vac.lean`; at the tuned coupling also `activity_cauchy` |
| `lift`, `lift_live`, `lift_start`, `lift_dist` | (ii) to (iii) | the norm has weights `exp(price · cover number)` (`mass`, `YM/RG/Masks.lean:145`), so winding terms are small; the transplant itself is not defined there |
| **`step_local`** | **(iii)** | see below |
| **`cost_local`** | **(iii)** | see below |

`TerminalFlow`, `TorusLimits` and `published` keep the status given in `UVAlong.md` and `Reference.md`.

**What exists towards `step_local` and `cost_local`:**
- `relate` (`YM/RGComparison01/Library.lean:70`) and `compatible` (`Ciudad.lean:86`): exact equality on two tori of *truncated* local sums,
  at the same coupling and path, for fields without flags. The two periods need not divide each other. The flat field
  is allowed, so truncated `z` and `reset` agree exactly.
- `height_budget` (`YM/RGComparison01/High.lean:58`) bounds the rest by `2 (2g)^k`. **This is too weak**: `k` is limited by the scale, so
  the bound is not a power of `den(m)`. Terms that read the large-field activities `K` are in this rest, not compared.
- Perturbative orders: winding is bounded at each order for the constant per site as well (`windingVault`,
  `YM/WilsonCoeffUV/Winding/Vacuum.lean:141`; rank 0 is divided by the number of sites, `RootKernel.lean:13`), and along the actual
  recursion (`prior`, `YM/Integration/WilsonFiniteVacuumWindingDate.lean:57`). `UVAlong.md` says the constant drops out;
  that holds for `original`, not here.
- `period_power` (`YM/Integration/OriginalPeriodWindingPrice.lean:17`): the side exceeds every power of `hatBeta`.

**The new work:** cut by the *size of the support* instead of the order, so that the weights in the norm give
`exp(-price · side / cover size)`; compare all remaining terms exactly, including those with `K` and with flagged fields; do the same
for the determinant. Guess: 10,000 to 20,000 lines in the style of the source, whose `RGComparison01` has about 15,000 in its
two main folders. `cost_near`, `cost_cauchy` and the transplant: perhaps 1,000 to 3,000 more.

## Shortcuts

None found that avoids both facts.
- **Reflection positivity, chessboard bounds.** They bound `log Z` of a small torus from below by a larger one.
  `no_upper_bound_of_positivity`: positivity in all four directions allows any defect, since every state may be `k`-fold degenerate.
- **One torus, one coupling.** The test compares `tr Tⁿ` with `tr T²ⁿ`, which are two tori. Writing it with energies on one torus
  needs the vacuum energy subtracted, which is `v` again.
- **One bare coupling for all periods.** This removes the coupling match at one period, but then the published theorem would have to be
  proved for that family, which needs `survives` in the other direction. The vacuum difference stays.
- **Periods that divide each other.** Makes the transplant simpler (pull back a periodic field). It removes no estimate, and `relate` does
  not need it.
- **Ratios of twisted to untwisted `Z`.** Same torus and coupling, so `v` cancels. But they see only flux states, not all states, so
  they do not give the box test.

## Checks and limits

- `toy`, `toy_oneTorus`, `toy_winding`, `toy_limits`: the hypotheses are consistent, for a family whose bare couplings do not depend on `p`.
- `Winding` mentions one step, no tuned coupling and no partition function. It is not the UV bound under a new name. It
  should hold for every group in the weak coupling range, so it carries none of the infrared difficulty.
- `U` stays huge and `bar ≥ 9·10⁵`, so `descent` starts at very weak coupling.
- The period `q` must be large compared with `log² bar`, since winding at unit scale has to be below `ρ`.
- Names in the source are not descriptive. A comparison of whole steps between periods could have been missed.

Next: prove `cost_local` at the flat field first. It needs no flagged output field, and it shows whether cutting by support works with `K`.
