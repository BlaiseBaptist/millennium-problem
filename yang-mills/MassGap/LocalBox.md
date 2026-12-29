# Track FB: a box criterion for `LocalDecay`

The mass gap is not proved. This track proves that a criterion implies `LocalDecay`, and so the strong
goal. **The criterion is open for every group.** For `SO(3)` one of its three clauses is not a finite-box
statement, and I found no way to avoid that.

Files, in import order: `LocalBoxCone`, `LocalBoxHeat`, `LocalBoxInfluence`, `LocalBoxTorus`,
`LocalBoxWord`, `LocalBox`. Axioms: `propext`, `Classical.choice`, `Quot.sound`. No code was copied and
the lattice project was not changed.

## 1. The criterion

Space-time is cut into unit cubes (cells) in physical units. A *sector* is a set of configurations of
the torus given by a local rule, in which any two configurations are joined by changes of one cell at a
time. `BoxCriterion C` asks for a choice of sectors with:

| Clause | Content | Finite box? |
| --- | --- | --- |
| `BoxCondition` | In a cube of `2R + 1` cells, let `k(y, z)` bound the influence of the boundary cell `y` on the cell `z`. For each cell, the influences it receives, summed over `y` and over all positions of the cube that contain it, are less than the number of positions, by `δ`. `R` and `δ` are the same at all large periods and infinitely many spacings | Yes. Every boundary condition in the sector counts |
| `SmoothInBoxes` | A smeared word, averaged over a bounded box around it with the outside fixed, has mean square bounded uniformly in the spacing | Yes. Ultraviolet |
| `SectorsInvisible` | Restriction to the sectors does not change connected correlations of insertions in the limits | **No** |

With one sector, everything (`whole`), the third clause is a theorem. That is the version meant for
simply connected groups.

## 2. Proved

| Theorem | Content |
| --- | --- |
| `abstract_mixing` | Local symmetric projections: relaxation of their mean gives decay of correlations with only the two mean-square norms as constant |
| `weight_mixing`, `torus_mixing` | `BlockContracts` gives this on a lattice, at the rate `boxRate R δ`, uniformly in period and spacing |
| `localDecay_of_boxCriterion` | `Upstream.Realizes C` and `BoxCriterion C` give `LocalDecay C m` for some `m > 0` |
| `localDecay_of_box` | The same from the first two clauses only, for `whole` |
| `yangMillsMassGapStrong_of_boxCriterion` | The strong goal from the published theorem and the criterion |
| `yangMillsMassGapStrong_of_seed_or_boxCriterion` | The same, with the box test for simply connected groups |
| `su2_massGapStrong_of_box` | SU(2) from the published theorem and the first two clauses |
| `conserved_of_mixing` | A nearly conserved quantity, read in two far places, has small variance |
| `blockContracts_free` | Independent links satisfy the condition, so it is not contradictory |

### Why mean squares

`LocalDecay` needs a constant that does not depend on the spacing. The usual Dobrushin-Shlosman bound has
the sup norm of the observable, which may diverge as the spacing goes to zero. The proof here gets mean
squares: the block averages are symmetric, so their relaxation rate in sup norm is also their rate in mean
square, and a localized observable spreads at finite speed. After averaging over a box around the word,
the mean square is what `SmoothInBoxes` bounds.

Reflection positivity bounds the average over a *half space* by a published moment, but not the average
over a box. On a torus the half spaces of the two words overlap. So I could not remove `SmoothInBoxes`.

## 3. Is it believable? (paper arguments, not proved)

**Not one link at a time.** Changing one link by an amount of order one is a large disturbance at weak
coupling. Summed over `(1/a)³` boundary links, the bound diverges like `1/a`. So the condition compares
whole cells.

**Rough boundaries, SU(2).** This was the main worry. In a shell with field strength `F`, large compared
with `1/r²`, SU(2) links can be joined to a flat interior through a layer of thickness `F^(-1/2)`, because
the homotopy groups `π₀`, `π₁`, `π₂` of SU(2) vanish. The cost is about `F^(3/2) r³` instead of
`F² r⁴`. That gives `dE/dr ≥ c E^(4/3)/r` for the least action `E(r)` in a ball, hence
`E(r) ≤ (C / log(ℓ/r))³` **for every boundary condition** at radius `ℓ`. So violent boundaries are screened
classically, and within about 1 fm the usual exponential decay can take over. This is a heuristic for
minimizers only. I did not test it numerically.

- **SU(2), `whole`.** I believe `BoxCondition` for a large enough box, but only moderately: every boundary
  condition counts, and influence is measured on all modes down to the lattice spacing. The box must be many
  correlation lengths wide, since its surface must be small compared with its volume. So `R` is probably
  well above 1 fm, and a numerical test is out of reach.
- **U(1), weak coupling.** It must fail: `torus_mixing` would give exponential decay, against the massless photon.
- **SU(2) at short time extent.** It must fail for the same reason: the deconfined phase has a long-range
  order in the Polyakov loops.
- **ℤ₂ at `β ≥ 1`, `whole`.** It must fail, since the electric flux sectors are nearly degenerate (Track CV). The
  mechanism is a closed line of `-1` plaquettes on the boundary, which forces a sheet through the middle.
  **But local correlations of ℤ₂ at large `β` do decay.** So `LocalDecay` itself holds there, and a criterion
  with well-chosen sectors would be right to pass. "Fails for ℤ₂" is a property of the box test, not of
  every correct criterion for `LocalDecay`.

## 4. SO(3): why one sector is not enough

Two reasons, both for `whole`:

1. **Flux.** `conserved_of_mixing`, applied to the sign of the magnetic flux on two slices half a period
   apart: the flux changes only through monopole lines around the torus, so its two readings almost
   agree, while its variance is of order one. The bound tends to zero as the period grows. So
   `BoxCondition C (whole C)` is false if flux behaves as expected (`OtherGroupsFlux.lean`).
2. **Forced monopole lines.** Two opposite monopoles on the faces of a box force a line through it, of cost
   about `β/a` per unit length. The line passes the middle and moves with its ends. The influence does not
   decay with the size of the box.

The second reason applies to every criterion that takes the worst boundary condition on contractible
boxes. Averages over boundary conditions avoid it, but I found no proof that averaged bounds at one scale
give decay at all scales: information can travel in quantities that no single box sees, as flux does.

So the lines must be excluded first. The intended sectors for `SO(3)` are the 64 flux classes (six planes; an earlier version said eight, see
[FluxSectors.md](FluxSectors.md)), among
configurations without monopole lines longer than, say, half a unit. There the two obstructions are gone, and
inside a box the theory is that of the covering group. **I believe the criterion for `SO(3)` with these
sectors about as much as for SU(2)**, given the points below.

## 5. What is missing

For every group: `BoxCondition` and `SmoothInBoxes`. No method is known for the first at weak coupling.

For `SO(3)`-type groups also:

1. **The sectors in Lean.** The definition above, its Markov property at cubes (`Sector.split`) and its
   connectedness (`Sector.joined`). I expect the last one but have no proof.
2. **Long monopole lines are negligible.** On paper: chessboard estimates give probability at most
   `(P/a)⁴ (C e^(-cβ))^(1/(2a))`, which tends to zero at fixed period. This also needs a bound on the
   size of the insertions, for example a power of `1/a`. `WilsonRegularity` contains none.
3. **Local means agree between flux classes.** On paper: put the twist half a period away from the word
   and use the same box condition to bound its influence. Not formalized.

Items 2 and 3 together are `SectorsInvisible`. If they were proved, only the two finite-box clauses would remain.

## 6. To add elsewhere

- `MassGap.lean`: `import MassGap.LocalBox`
- `Audit.lean`: `#print axioms` for `YangMills.LocalBox.localDecay_of_boxCriterion`,
  `YangMills.LocalBox.localDecay_of_box`, `YangMills.LocalBox.yangMillsMassGapStrong_of_boxCriterion`,
  `YangMills.LocalBox.yangMillsMassGapStrong_of_seed_or_boxCriterion`.
- `README.md`, row `openDecay`: "It follows from `BoxCriterion` ([LocalBox.md](MassGap/LocalBox.md)), which is
  open; for `SO(3)` one of its clauses is not a finite-box statement."
