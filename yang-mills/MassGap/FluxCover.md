# `RuleReached` for every compact connected simple group: state

Status labels: **Lean** (compiled and checked by `leanchecker`), **assumed**, **open**, **guess**. `RuleReached` is proved in Lean for every
group with a `FluxCover`. In Lean, `SO(3)` and `SU(N)/Z_N` for every `N ≥ 2` have one. For the other compact connected simple groups it is
**assumed** (classical).
The mass gap is not proved: `GradedCore` and `CoreGrowth` are **open** for every group.

| File | Main theorems (Lean) |
|---|---|
| `FluxCoverLocal.lean` | `exists_local`: Lipschitz maps near `1` in a closed matrix group extend, with a uniform constant. Includes the closed subgroup theorem near `1` (`IsGroup.exp_near`). Nothing assumed |
| `FluxCoverFill.lean` | `fill`: maps on the boundary of a lattice box of dimension at most 3 extend, with a slope that depends only on the group and the old slope. Uses `CubeExt` |
| `FluxCoverCochain.lean` | `box_exact`, `torus_exact`: signed cochains with values in any abelian group |
| `FluxCoverGroup.lean` | the structure `FluxCover g`, the invariant distance, the cover `coverAt` |
| `FluxCoverFlux.lean` | `sgn_clean`, `d_Fl`, `period_Fl_eq`: the flux over `Z = π₁(g)` and its invariance |
| `FluxCoverSO3.lean` | `ofDouble`, `SO3.fluxCover`: the assumptions hold for `SU(2) → SO(3)` |
| `FluxCoverWall.lean` | `short_walls`: gauge changes that make the walls short |
| `FluxCoverRef.lean` | `ref_small`, `ref_agree`, `exists_path`: reference configurations in the torus |
| `FluxCoverMain.lean` | `ruleReached`, `powerRare`: the general theorems |
| `FluxCoverGraded.lean` | `massGapStrongFor_of_graded`: the strong goal from `GradedCore`, `CoreGrowth` and `PowerInsertions`; `SO3.ruleReached` |
| `FluxCoverSmooth.lean` | `cubeExt_of_sphere`: `CubeExt` from continuous extensions; the structure `TextbookCover g` |
| `FluxCoverSUFill.lean` | `fill_G`: Lipschitz maps from the boundary of a cube of dimension at most 3 to `SU(N)` extend continuously |
| `FluxCoverSU.lean` | `cubeExt_SU`, `PSU.fluxCover`, `PSU.ruleReached`: `SU(N)/Z_N`, nothing assumed; `isConnected`: a group with a `FluxCover` is connected |
| `FluxCoverSUSimple.lean` | `SU.isSimple`, `PSU.isSimple`, `PSU.massGapStrongFor_of_graded` |
| `FluxCoverSUQuot.lean` | `quotientCover`: every continuous quotient of `SU(N)` with scalar kernel, in any matrix form, has a `FluxCover`; `SO3_isSUQuotient` |
| `FluxCoverSUZd.lean` | `Zd m d`: `SU(N)/Z_d` as a gauge group, simple, with a proved cover; the kernel has `d` elements if `d` divides `N` |
| `GradedAll.lean` | `yangMillsMassGapStrong_of_graded`: the strong goal for all connected simple groups |
| `../translation/Translation/GradedAllWitness.lean` | the same for the named published families, with no published hypothesis |
| `../translation/Translation/GradedWitness.lean` | the strong goal for the published family from `GradedCore` and `CoreGrowth` alone |

## Assumed

`FluxCover g` has as fields: a compact matrix group `H`, a continuous surjection `H → g`, a finite central kernel `Z`, a torus that
contains it, and `CubeExt H`. All are classical for compact connected simple groups. The references are in the next
section.

`CubeExt` asks for Lipschitz extensions of Lipschitz maps from the boundary of a cube of dimension at most 3. `TextbookCover g` asks
instead that continuous maps from `S⁰`, `S¹`, `S²` extend continuously to the ball, and `cubeExt_of_sphere` proves `CubeExt` from
that (Lean). `CubeExt` has no uniform constant; `fill` gets one by compactness.

## References for `TextbookCover`

Let `g` be a compact connected matrix group with simple nonabelian Lie algebra. "Read" means that the statement and its number were read in
the text itself. Nothing in this table is a Lean proof.

| Needed | Theorem | Status | To adapt |
|---|---|---|---|
| `H`, `π`, finite `Z` | Weyl: the universal cover of a compact connected semisimple group is compact and `π₁` is finite. Milnor, *Morse Theory*, Cor. 21.5; Gorodski, *Lecture notes on compact Lie groups* (2025), Thm 3.2.15; Knapp, *Structure theory of semisimple Lie groups* (1997), Thm 3.11 | read | A simple nonabelian Lie algebra has trivial centre. `Z` is the kernel, a discrete normal subgroup of a connected group, so central |
| `H` is a matrix group | Faithful representation of a compact Lie group. Gorodski, Thm 7.3.3 | read | Average the inner product to make it unitary. The closed subgroup theorem gives the field `lieAlgebra` |
| `torus` | The centre lies in every maximal torus. Knapp (1997), Cor. (b) to Thm 3.7; Conrad, *Math 210C* notes, Cor. 11.5 (2) | read | Take `exp` on the Lie algebra of the torus; it is onto because the torus is compact, connected and abelian |
| `sphere`, `n = 0, 1` | `H` is connected and simply connected | definition | Hatcher, *Algebraic Topology*, exercise 1.1.5: `π₁ = 0` at all base points exactly when all maps `S¹ → H` extend to the disc (read) |
| `sphere`, `n = 2` | Bott: for `H` compact and simply connected the loop space is a CW complex with cells of even dimension only. Milnor, Thm 21.7 | read | No 1-cells, so `π₂(H) = π₁(ΩH) = 0`. Milnor does not state this consequence there. The extension to the ball is in Hatcher, p. 346, conditions (1) to (3) for `n`-connected spaces (read) |

**Not verified:** all numbers in Bröcker and tom Dieck (V.7, III.4, IV.2) and Knapp's book (Thm 4.69, quoted in his 1997 text). Neither book could be
opened. The docstring of `FluxCover` cites the first; its "Milnor, §21" is right. The attribution of `π₂ = 0` to É. Cartan is also unverified.

### Does every such group have a `TextbookCover`? (paper)

Yes, if it is **connected**. `IsSimple` alone is not enough: it sees only the Lie algebra, and `SU(2) × {1, -1}` satisfies it. A group
with a `TextbookCover` is connected, because `H` is path connected and `π` is onto (Lean: `FluxCover.isConnected`). The goal assumes `IsConnected`, so nothing is lost.

* **Matrix form.** `H` may have another matrix size than `g`, and any faithful representation will do.
* **Metric.** `TextbookCover` mentions only the topology. The proofs use the Frobenius distance of the chosen `H`; the constants `δ`, `c` depend
  on that choice, and nothing compares it with the trace of `g`.
* **Kernel.** `Z` must be the whole kernel of `π`, not the whole centre of `H`. So `H = g` with `Z = 0` is allowed when `g` is simply connected.
* **Torus.** It only has to contain `Z`. It need not be maximal; one parameter is enough for `SU(n)`.

## The test with `SO(3)`

`FluxCover.SO3.ruleReached` assumes nothing and has the same core as `FluxReach.SO3_ruleReached`. The rule differs: here a cube is clean if
some lift has all plaquettes within a fixed distance of `1`; there the traces must be positive. So the old theorem is not recovered word
for word.

## `SU(N)/Z_N`

`PSU m` is the group of the matrices `u ⊗ ū` with `u ∈ SU(m + 2)`. The proof of filling is by induction on the number of basis vectors that
move. The image of one basis vector is a Lipschitz map to a unit sphere of dimension at least 3. By Hausdorff dimension it misses a point
`p`. Away from `p` an explicit product of two unitary reflections has determinant 1 and moves `p` to the given vector, and the
rest lies in the smaller group. This uses `CubeExt` directly and not `SphereExt`.

## Still to do

The covers of the groups that are neither simply connected nor quotients of `SU(N)` are **assumed** (`GradedAll.CoversAssumed`): the types B, C, D, E₆ and E₇.
`GradedCondition` (simply connected groups), `GradedCore` and `CoreGrowth` (the others) are **open**.
