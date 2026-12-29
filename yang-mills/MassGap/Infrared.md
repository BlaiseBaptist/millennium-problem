# Track IR: an attack on the infrared clause itself

**The mass gap is not proved. I found no mechanism that proves the clause.** Labels: **[Lean]**, **[paper]** (argued here, not formalized), **[guess]**.
Files: `Infrared.lean`, `InfraredScales.lean`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

Setting, after `Sceptic.md`: cells of one fixed physical size `ℓ`, larger than the correlation length `ξ`. The good set `G` is an event of the whole torus. One torus size.
The conclusion is near independence of two opposite slices in total variation.

## 1. Verdict

1. The new freedoms remove **lattice-scale obstructions**: `-1` patterns, frozen faces, strong abelian layers. They do not remove the infrared one. In a massless theory the *typical* boundaries are the
   obstruction, so no choice of `G` helps there.
2. `OneSlab` is equivalent to the known form of the gap (`seedAlongCouplings_iff_oneSlab`). So "weakest form" means fewer things to check, not a weaker statement.
3. Typicality alone has a precise value, and it is the same in every theory (section 2) [Lean].
4. One real gain: near independence passes from a coarse to a fine field using **typical** coarse fields only (section 3) [Lean]. This removes the doubtful point of `UltraFixed.md` lemma 1. It is short-distance work. It does not
   touch the infrared part.

## 2. What typical boundaries give for free [Lean]

Fix one observable `f`, `|f| ≤ 1`. The influence of shell `k` is the change of the conditional mean of `f` when shell `k` becomes known, given everything further out.

- `influence_sum_le` (`Infrared.lean:72`): the mean squares of the influences of all shells add up to at most 1.
- `loud_card_le` (`:81`): at most `1/ε` shells have mean square influence above `ε`.
- `wilson_exists_quiet` (`:140`): for the Wilson law of **every** gauge group, coupling, spacing and period, one of the first `K` shells has influence below `t`, except with probability `1/(K t²)`.

**Consequence.** Take any criterion that tests one observable, for typical boundaries, against one shell with the rest of the outside held fixed. Every theory meets it at some shell, also `ℤ₂` at `β ≥ 1` and U(1). So it cannot imply a gap. A useful
criterion has to do at least one of these:

- compare boundaries that are *independent* far out, not only in one shell;
- bound the sum of influences of single cells (`ℓ¹`), not of their squares (`ℓ²`). For a shell of `n` cells the free bound on the sum is only `√n`;
- treat all observables of a region together, with the region growing with the distance. That is what the slices do.

**Limit.** The theorem is about one observable at a time. For total variation of a whole cell the same sum is the mutual information of the cell and the outside of a collar. I expect it to be finite uniformly in the spacing, and did not prove it.

## 3. Down the scales with typical coarse fields [Lean]

`Indep₂ J η`: the two parts of a pair are independent up to `η`, tested on `|F| ≤ 1`.

- `Indep₂.step` (`InfraredScales.lean:124`): suppose the finer pair, given the coarse pair, is on average within `ε` of a product of separate refinements. Then `η` becomes `η + 3ε`.
- `near_of_typical` (`:72`): the refinement has to be close to a product only for coarse fields in one event `G`. The price is `2 P(Gᶜ)`.
- `Indep₂.chain` (`:151`): many steps, the errors add. `Indep₂.map` (`:113`): the way back, from fine to coarse.

**Use** [paper]. Let level `j` have spacing `1/den j`, with slabs around the two slices that get a little thinner at each finer level. Then `OneSlab` follows from two statements.
**Limit.** The published construction has hypercubic tori only, so it supplies no such levels on the torus `2Q × (4Q)³` of `OneSlab`. See `SplitStart.md`, sections 2 and 3.


| Statement | Kind | Status |
|---|---|---|
| **Split.** At each level `j ≥ M`, for coarse fields outside an event of probability `q_j`, the fine links of the two slabs are independent up to `ε_j`, and `3 ∑ (ε_j + 2 q_j)` is at most 0.007 | short distance | open. Expected `ε_j ~ (den j)³ exp(-c · collar · den j)`. No bound for *every* coarse field is needed |
| **Start.** At the fixed level `M`, the two slabs of the coarse field are independent up to 0.007 | **infrared** | open. It concerns a law on a fixed finite product of copies of SU(2), for infinitely many `N` |

- `UltraFixed.md` says that errors in mean do not work. That is right for domination with a large starting constant. It does not apply here, since `η` is small from the start.
- If the coarse slabs are computed from slightly thicker fine slabs, **Start** follows from the fine statement (`Indep₂.map`). So **Start** is the gap again, without the lattice spacing.
- It is not a finite computation in practice. The coupling at the unit scale is very small, so the torus must be astronomically large (track RB in `PLAN.md`).
- Kill tests [paper]: independent rings fail **Split**, since the error is multiplied by the number of rings. The free photon, `ℤ₂`, the conformal window and SU(2) in 5D fail **Start**. **Split** alone says nothing about confinement.

## 4. The classical tools, with typical boundaries

"Breaks" names the first step that has no proof or is false.

1. **Dobrushin–Shlosman, complete analyticity.** *Needs:* for independent typical boundaries `U, V`, a block of size `Rℓ` with total influence below 1. *Kill tests:* passes all, since the condition is false in each. *Breaks:* at the input. It turns a
   small number at one scale into decay, and it does not produce that number. For the free photon two opposite slices have a fixed distance from independence at every size (`RefereeDefect.md` section 1), so typical boundaries fail there by an amount that no `G` can remove.
2. **Disagreement percolation.** *Needs:* the chance that neighbouring cells disagree is below a percolation threshold. *Breaks* in the continuum limit, **even for the massive free field** [paper]. Two typical boundaries differ in about `D³` modes on a cell face (`D` steps per
   cell). Each mode shifts the next cell by about one standard deviation, so the total variation of adjacent cells tends to 1. A collar cures this, and then it is tool 1. The two-copy version of van den Berg gives no rate (`Averaged.md` section 9).
3. **Reflection positivity, chessboard.** *Gives:* `P(Gᶜ)` is small for local bad events. That is already used (`calm_compl_le`). *Breaks:* inside `G` it says nothing. Infrared bounds limit correlations by those of a massless field, so they allow the photon. *Fails* U(1), `ℤ₂`, 5D.
4. **Conditioning on centre vortices.** Write a link as a sign times a coset field `Û`. Given `Û`, the signs form a `ℤ₂` gauge theory with couplings of size at most `β`. Fröhlich's comparison
   ([PLB 83, abstract](https://www.sciencedirect.com/science/article/abs/pii/0370269379906841)) helps where that `ℤ₂` theory confines, which is strong coupling only. *Breaks:* at weak coupling a typical `Û` gives couplings near `β` on almost all plaquettes. The signs are then
   deep in the ordered phase, where fluxes are remembered at any distance [paper; for constant couplings this is the proved `ℤ₂` control]. **Typicality makes this worse:** only rare `Û` disorder the signs. All decay must come from `Û`, about which the method says nothing.
5. **Fortuin–Kasteleyn and random currents.** For Potts gauge theory a loop expectation is the chance that the loop bounds in a random plaquette complex ([2207.08339](https://arxiv.org/abs/2207.08339), excerpt). I found no version for a continuous group. *Breaks:* applied to the signs
   of tool 4, the couplings `β · tr Û_p / 2` take both signs. So there is frustration and no positive association. Typicality does not change the sign problem.
6. **OSSS, sharp thresholds.** The proof for dependent models needs monotonic measures ([1705.03104](https://arxiv.org/abs/1705.03104), excerpt). SU(2) has no known monotone structure. *Fails even if it had one:* sharpness says that decay is exponential up to the critical
   coupling. It does not say that there is none. A Potts gauge theory has a sharp *deconfinement* transition ([2308.07534](https://arxiv.org/abs/2308.07534), abstract). *Fails* `ℤ₂`.
7. **Log-Sobolev and Bakry–Émery along the coupling.** Typical boundaries exclude the frozen face of track PF, since zero action is improbable. *Breaks:* one layer of time links between two typical slices is a synchronization problem. For such models order in three
   dimensions is proved on the Nishimori line, SU(n) included ([2109.01617](https://arxiv.org/abs/2109.01617), abstract). The law of the slices is not exactly that of the theorem, so this is [paper]. A scheme that integrates single layers therefore meets order for *typical*
   slices too. Moving `β` at a fixed lattice is a change of physical scale, so it is the step inequality again (track Z). *Fails* U(1), 5D.
8. **Renormalization-group log-Sobolev, Polchinski, stochastic localization.** This gains most from typicality. Recent work allows a small fraction of bad localization paths, with a covariance bound on the others ([2610.17717](https://arxiv.org/abs/2610.17717), excerpt). That would
   replace the infimum over all fields that killed track PF. *Breaks* at the start of the path: at time 0 the covariance is that of the full measure. A uniform bound on it for block averages is already the infrared statement. *Also:* the conclusion is
   in mean square. Independent rings have that and fail the clause.
9. **Monotonicity or convexity in size or coupling.** The defect is a ratio of partition functions. It has no boundary, so typicality buys nothing. *Fails* the conformal window (plateau), stacking and nonlinear actions (`NW.md`).
10. **Information bounds.** The chain rule gives section 2: the information is summable over shells. *Breaks:* summable influences with a limit that is not zero are allowed for growing regions. *Fails* U(1), and the conformal window, where the information
    between a ball and the outside of twice the ball is the same at every size [paper]. Data-processing constants are suprema over inputs, and for adjacent cells they tend to 1 as in tool 2.

## 5. The common reason

- **Below `ξ`** typical fields look like those of a massless theory. Every tool that uses only structure, or only weak coupling, applies to that theory too.
- **At `ξ` and above** the clause with `ℓ > ξ` should be easy to satisfy. But "cells larger than `ξ`" already names the unknown: that a finite `ξ` exists, bounded along the couplings.
- What separates SU(2) from the conformal window is that the flow does not stop at a coupling of order one. None of the ten tools has a step where that enters. I agree with `NW.md` here.

## 6. What I would and would not fund

- **Best lead, small gain:** **Split** of section 3. It is short-distance work. It may be within reach of the published estimates, in thousands of lines [guess]. It leaves **Start** open, so it does not bring the goal closer in kind.
- **Tool 8** is the only one where typical fields repair a known failure. It lacks a bound at the scale `ξ`, and I know no source for one.
- **Do not fund** 2, 4, 5, 6 and 9.
- **A warning for simulations.** Resampling one cell with the rest of the outside fixed is close to the situation of section 2. A good result there is weak evidence unless U(1) at weak coupling fails the same test on the same boxes.
  Track CP has such a control, and its verdict should depend on it.

## 7. Limits

- I read abstracts or search excerpts of the linked papers, not the full texts. The use of monotone measures in tool 6 and the sign problem in tool 5 are partly from memory.
- The table in section 3 is not formalized for the Wilson family. The Lean file has the abstract steps only.
- Each file was checked alone with `lake env lean`. I ran no full build and no `check.sh`.

**For the integrator:** `MassGap.lean`: `import MassGap.Infrared`, `import MassGap.InfraredScales`. `Audit.lean`, namespace `YangMills.Infrared`: `loud_card_le`, `wilson_exists_quiet`, `near_of_typical`, `Indep₂.chain`, `Indep₂.map`.
