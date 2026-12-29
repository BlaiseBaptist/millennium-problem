# `BoxTransfer` compared with the "seed implies mass gap" bridge

Compared: `JoseClaudioSJr/yang-mills-mass-gap-lean` at `2c29c746`, folder `bridge/`, over
`OpenAI-YM-20261104` at `c1bb5a55`. We read its statements, imports and field uses. We did not
build it, and we did not audit its proofs.

## Verdict

`BoxTransfer` as stated is unlikely to be provable. It is not refuted. It needs the named
hypotheses `Hierarchy.ConstructionLaws` of `TransferPlan.lean`. Three facts are proved in Lean:

- `gap_of_sector_of_boxTransfer`: `Properties` lets any Wightman theory with the same field
  labels, OPE coefficients and trace asymptotics be installed as the selected phase.
  `BoxTransfer` would give all of them a gap.
- `not_lawsFromProperties`: if input 1 holds for one simple group, the extra hypotheses do not
  follow from `WilsonRegularity`, `BoxPasses` and `Properties`.
- `exists_noncovariant_insertions`: translation covariance of the insertions does not follow
  either, even with the couplings, the box test and the limiting theory kept.

## Facts the bridge uses that our specification does not provide

| # | Upstream fact | Used for | In `ConstructionLaws` |
|---|---|---|---|
| 1 | `WilsonData.translate`: insertions are lattice translates | P: a time shift is a power of the transfer matrix | `tokens.translate` (eventually in `N`) |
| 2 | `WilsonData.starToken`, `.reflection` | P: the reflected word is the operator adjoint, so the bound uses convergent moments and not sup norms | `star`, `tokens.reflection` |
| 3 | `AdjointOn.respects` (`L.adjoints`): `starToken` is the Wightman adjoint of the label | M | `adjoint` |
| 4 | `Phases.source` (`L.vacuumSectors`): a Wightman theory for **every** phase, with `commonAdjoint` | R: no cancellation between phases | `phases` |
| 5 | `PhaseSource.continuous`, `.sliceGrowth`, `.integrable`, `.surface`, `.boundary` on joint tests | M. For the selected phase we have only holomorphy at fixed space points, the Euclidean values and the boundary on tensor tests | `phases`, `selected` (integrability should follow from continuity and growth) |
| 6 | `Phases.selectedTheory`, `.selectedTube`: the selected source is `T.theory` with `T.continuation` | M for the selected phase | `selected` |
| 7 | `Phases.characterContinuity` of the surfaces; gives uniform bounds by Banach-Steinhaus | R: Fubini and continuity in the phase | `uniform` |
| 8 | `TableLaws.multilinear`, `.empty`, `.unit`, and `PhaseSource.unitOperator` (`L.fieldSpace`) | Their proof inserts unit fields at the ends of words | Not assumed. `empty` follows from `phases`; the others look like proof technique. Agent M should confirm |
| 9 | `WilsonTrajectory.bare`: every coupling is positive | N, O | Not needed: `WilsonRegularity.eventually_beta_pos` proves it for large `N`, all `p` |
| 10 | `WilsonTrajectory.periodFour` | Only that a side is at least 2 | Not needed: periods increase strictly |

The gap theorems do not use `ContinuumLimit.pointwise`, `phaseCorrelations`, `ope`,
`coefficients`, `fusionTrees`, `ward`, `ultraviolet`, or `FixedPointReturns`.
`phaseCorrelations` is used only for their single-phase and clustering theorems.

Common to both: `WilsonRegularity`, `Converges` (their `smeared`), and all of `Reconstructed`.

## Quantifiers: `SeedData` and `BoxPasses`

| | `SeedData` | `BoxPasses` | Effect |
|---|---|---|---|
| Periods `p` | An infinite set `Pi` | All large `p` | Ours is stronger. It is needed: we conclude for every refinement `order` |
| Spacings `N` | All `N >= N0 p` | Infinitely many `N`, for each `p` | Ours is weaker. Harmless: `Converges` has the limit along all `N` (`mem_of_iterated_limit`, `clusteringLimit`) |
| Box side | Any `b0 N p >= 2` with `mesh N * b0 <= ell` | Exactly `R * denominator N`, physical side `R` | Ours is a special case, with `ell = R` |
| Threshold | `0 < delta <= 0.008` | `0.058` | Ours is weaker. It needs the purity bootstrap (their `Purity` folder, sides `>= 256`), which holds at small spacing |
| Directions | All four | Time only | Equal by the axis symmetry of `boxEnergy`; O must prove it |
| Coupling | `beta N p` | `beta N p` | Same |
| Construction | A `run` with `Realizes B`: `WilsonTrajectory`, `WilsonData`, a `ContinuumLimit` for every volume sequence | `WilsonRegularity` and `Properties` of the given limit | The real difference; see the first table |
| Conclusion | Some refinement chosen inside `Pi` has the gap | Every limit along every `order` has a gap | Ours is stronger, paid for by "all large `p`" |

Trajectory: `WilsonTrajectory` also fixes `denominator 0 = 1`, nested odd blocks of ratio at
least 3, `4 | period`, a gentle step condition and a two-sided interval for `beta`. Of these only
positivity of `beta` and a side of at least 2 reach the gap theorem.

## Recommendation (needs Blaise's approval, since it touches `Reduction.lean`)

Replace input 2 by `BoxTransferWithLaws` and input 1 by `ConstructionPassingBoxWithLaws`. The
goal is unchanged: `existenceAndMassGap_of_plan` proves `ExistenceAndMassGap` from these. The
cost is that the laws must be extracted from the construction. The later upstream contract states
them, except `uniform`, which should follow from `Phases`. The October statement does not.
