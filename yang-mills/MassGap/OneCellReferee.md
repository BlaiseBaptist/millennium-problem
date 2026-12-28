# Second reading of the one-cell clause for groups with flux

**The mass gap is not proved, and nothing here refutes it.** What is refuted is an open clause. Labels: [Lean] checked, [paper] argued here only.

## 1. Verdict

**`PathCore`, `FluxPaths` and `CoverPaths` are false** for the published Wilson families [Lean]. So `SO3_massGapStrong_of_paths` and
`yangMillsMassGapStrong_of_paths` have hypotheses that exclude each other (for the second, as soon as one simple connected group is not simply connected). The implications in `OneCell*.lean` are correct. Flux is not the reason. The
reason is short distances, and the same argument works for `SU(2)`.

## 2. The proof

Only `Joins` is used, with `τ = 1/4`.

1. Take the link `e` at the corner of cell `0`. It lies in a plaquette whose other three links lie in other cells (`tile_ne`).
2. If one cell changes and this plaquette is small before and after, `e` moves only a little (`step_short`).
3. The path has at most `A` configurations: put `r = 1` in the density bound. Each has density at most `A`, and `A` is fixed before the spacing. As the spacing goes to 0, `β → ∞`, so the
   plaquette is small along the whole path, except with probability at most `1/4` (`large_field`).
4. So `e` moves by at most `r`, for any `r > 0` fixed in advance. At the end it must agree with an independent configuration.
5. By gauge invariance `e` is spread over the group (`link_ball`). Two independent values are that close with probability at most `1/4`.
6. Total `1 ≤ 1/4 + 1/4 + 1/4` (`joins_bound`). Contradiction.

Some label always has share at least `1/(4k)`, with `k` = number of labels + 1, and meets `offCore ≤ mass²` (`exists_label`). So the condition on the mass does not help.

**Hypotheses of `not_pathCore`:** infinite gauge group, `WilsonRegularity C`, even periods, measurable cores, `CoreCovered`, `PowerRare`, finitely many labels. `R`, `δ`, `a`, `K`, the charge
and `Q` are arbitrary. `not_fluxPaths` needs only `Upstream.Realizes C`. `not_coverPaths` needs also that the group is infinite.

## 3. The questions

**Flux** [paper].

- Two allowed configurations that differ in one cell are in the same class once the period is large: `Q ≥ aP`, so a cell does not wind. Electric flux gives no counterexample to `StepsDown`.
- The heat bath of `labelWeight` stays in the class. The core enters only through `offCore`, so leaving it after an update is allowed.
- The electric difference can be put on a sheet at one fixed time, outside the slab `|t| ≤ Q/4`. So flux alone does not refute `Joins`.
- The bad event gives no way out: the refutation holds for `τ = 1/4`.

**Order of the constants.** `A` before the spacing is fatal. Moving `A` after `N` is not enough:

- `steps_separate` [Lean]: let `i` be a box that does not contain the changed cell, and `B` an event inside the box. Then `1 ≤ τ c(U,V) + A (P_U(B) + P_V(Bᶜ))`. The outside changes in one step, and in this step the inside is the same.
- [paper] A changed cell face carries about `D³` independent lattice variables. The box next to it sees them, so the two heat baths are nearly singular and `c ≥ 1/(2τ)`, unless `A` is exponentially large in a power of `D`.
  Since `c ≥ 1`, a path has at most about `K Q^K` real steps, so one step must change the face by a fixed amount. Its charge exceeds `K Q^K` for small `τ`.

**Other points.** `ℓ` deterministic: harmless, but it is bounded by `A`. `c` may depend on `N` and `p`: harmless, its bound is not used. One `Q` for each `N`: fine. "Frequently `N`": the refutation holds for all large `N`.

## 4. Controls

- `not_joins_of_conserved` [Lean]: `Joins` fails if a quantity seen in `Z` is conserved by allowed one-cell changes and is not nearly constant. This covers independent rings with a conserved value.
- `not_joins_tied` [Lean]: an example, two tied cells. There `StepsDown` holds (`steps_tied`) and `Joins` fails for every `τ < 1/2`.
- `ℤ₂` at large `β`: not done in Lean. With the flux as label the clause need not fail there.
- The controls are now of little weight: the clause fails also where it should hold.

## 5. Up to gauge, and a repair

- **Up to gauge** (`FiniteGauge.md`): it removes the Lean refutation, which moves one link by a gauge transformation. It does not remove the argument with `D³` variables, since those can be chosen gauge invariant [paper].
  So it is not enough. `contractsUpTo_of_paths` allows wild fields on the way because it counts disagreement and asks for no density. It compares any two good boundaries, so it cannot be used across classes as it stands.
- **Repair to try** [paper]: let one step change a **block** of cells, a ball of radius 1, not a single cell. Then a cell and a layer around it change together, and the field can be interpolated over a physical width. `path_osc` uses `Near` only as a
  relation between allowed configurations, so its proof should carry over. The class is kept if the ball does not wind. Neither `step_short` nor `steps_separate` applies to such steps: the plaquettes around a link can all change, and the inside of a box
  can change together with the outside.
- With such blocks, up to gauge would no longer be needed at the lattice scale. Whether the new clause holds is open. It should be tested against `joins_bound` first.

## 6. Checks

`OneCellReferee.lean` and `OneCellRefereeWilson.lean`, each with `LEAN_NUM_THREADS=2`, the first compiled to a temporary folder for the second. No `sorry`. Axioms `propext`, `Classical.choice`, `Quot.sound`. Not run: `lake build`, `check.sh`.
Suggested audit lines: `YangMills.OneCell.Referee.not_pathCore`, `not_fluxPaths`, `not_coverPaths`, `SO3_opens_false`, `steps_separate`, `not_joins_tied`.
