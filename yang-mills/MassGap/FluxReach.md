# `RuleReached` for SO(3)

Status labels: **Lean** (compiled and checked by `leanchecker`), **paper** (argued here only), **guess**.
Nothing here uses `CoreBox`, `BoxCondition` or a measure.

## Verdict

**Lean.** `RuleReached` holds for `SO(3)`, and for every group with a double cover by `SU(2)`, for some `δ > 0`, if the
constant `100` in `sparse` is replaced by a larger constant `c`. `δ` and `c` depend only on the group and its cover.
There are 64 references and `K P^K` changes, with one `K` for all periods and spacings.

**Lean.** `PowerRare` holds for the core with any `c > 0`. So the strong goal for `SO(3)` follows from the published
theorem, `CoreBox`, `CoreSmooth` and `PowerInsertions` for these sectors (`SO3_massGapStrong`).

**Paper, a sketch (section 6).** The original constant `100` also works. This is not in Lean.

No counterexample was found: instanton number, holonomy and large constant abelian fields do not block a path, because a
change may jump inside a cell. Only the flux in `H²(T⁴; Z₂)` is conserved, and the references realise all its values.

`CoreBox` is **open**, and the referee doubts it.

## Files (all Lean, namespace `YangMills.FluxReach`)

| File | Main theorems |
|---|---|
| `FluxReach.lean` | `linked_of_mix_clean`: one round of changes |
| `FluxReachCochain.lean` | `box_exact`, `torus_exact`: cochains mod 2 on the discrete torus |
| `FluxReachSphere.lean` | `extend_sphere`, `fill`: Lipschitz maps to `S³` extend over boxes of dimension at most 3 |
| `FluxReachWall.lean` | `exists_section`: a gauge with small links on all good walls |
| `FluxReachFlux.lean` | `period_Fl_eq`: a change inside a box keeps the flux |
| `FluxReachCount.lean` | `diam_lt_of_good`, `short_walls`: connected bad sets are short |
| `FluxReachRef.lean` | `ref_small`, `ref_period`, `ref_agree`: the 64 references |
| `FluxReachMain.lean` | `flux_step`, `reach`, `ruleReached`, `SO3_ruleReached` |
| `FluxReachRare.lean` | `powerRare_fluxCoreBy`, `SO3_massGapStrong` |

To add: `import MassGap.FluxReachRare` in `MassGap.lean`; in `Audit.lean` the theorems `SO3_ruleReached`,
`powerRare_fluxCoreBy` and `SO3_massGapStrong`. To use the result in the existing criterion, give `sparse` and `fluxCore` the
constant as a parameter (`sparseBy 100 = sparse` by `rfl`).

## Proof

Steps 1 to 5 are proved in Lean in this form; step 6 is a sketch.

Notation: side `S = P D`; `Q` = unit quaternions = SU(2); a cube is *bad* if it is not `clean` for `coverAt δ`;
cochains have values in `Z₂`. Order of choice: `M`, then `η`, then `δ` and `c`, then `P`, then `D`.

1. **Paths.** If every mixture of `U` and `V` (link by link) is allowed, the cells can be changed one after the other:
   `P⁴` steps. A mixture is allowed if its bad cubes lie in a set `Z` whose `Touch`-connected parts extend over less
   than `D/2`. So `Z` may contain anything, and a bounded number of such rounds gives `K P^K`.
2. **Flux.** `s_U(p)` = sign of the trace of a lift. `d s_U = 0` on clean cubes. For each `Touch`-component `κ` of the
   bad cubes, `d s_U` restricted to `κ` is a closed 3-cochain supported in a box, so it is `d q_κ` with `q_κ` in the same box
   (`H³_c(R⁴) = 0`). `ŝ_U = s_U + Σ q_κ` is closed on the torus; its six periods are the flux.
   A closed 2-cochain supported in a box has no periods. Hence a change in a ball with `2r + 4 ≤ P` does not change
   the flux: components away from the ball cancel, all others lie in one box of side less than `S`.
3. **References.** For `φ ∈ Z₂⁶`: `v(x,a) = exp(iπ Σ_{b>a} φ_ab f(x_b))` if `x_a = ⌊P/2⌋ D`, else `1`, where `f` goes
   from 0 to 1 over one cell. Plaquettes are within `π/D` of `1`, except the sign `-1` where `x_b` wraps. The flux
   is `φ`, and all links near the origin are `1`.
4. **Section on walls.** Let `V` have the flux of `U`. Then lifts `u`, `v` can be chosen whose plaquettes have equal signs
   outside the boxes of step 2. Cut the torus by hyperplanes at distances in `[M, 2M]`. On the faces of dimension 0, 1, 2, 3
   in turn, find `h : sites → Q` with `u(e) h(y) v(e)⁻¹` close to `h(x)` on every link in a good 3-face: on one
   face `u` and `v` are nearly flat, so `h` is a map to `S³` known on the boundary; that map is Lipschitz, so it misses a ball of
   fixed radius (pigeonhole, boundary dimension at most 2); inversion about its centre and Lipschitz extension fill the face.
   The slope is `C / M` with `C` absolute. **Nothing is needed inside the 4-blocks**, where instantons would obstruct.
5. **The two moves.** (a) `U → h V h⁻¹`: every mixture is clean on every cube in a good wall. Two touching cubes lie in one
   4-block, so a connected set that avoids good walls stays in one block or runs along blocks with a bad wall. Such a set
   of extent `L/2` meets at least `L/(C M)` bad cubes in a window of size `L`, against the core condition with
   `c > C M`. (b) `h V h⁻¹ → V`: move `h` to `1` in a bounded number of small steps; every mixture is clean everywhere.
6. **Keeping 100 (sketch, not in Lean; about 800 lines, a guess).** First remove isolated bad clusters of size at most `S₀`: on a clean shell around one,
   `U` is flat up to `S₀² δ`, so it extends inside as a pure gauge. The remaining clusters have at least `S₀/10` bad
   cubes, so widening by `C M` with `M ≪ S₀` costs a factor `1 + o(1)`, and `100` is enough.
