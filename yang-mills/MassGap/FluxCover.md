# `RuleReached` for every compact connected simple group: state

Status labels: **Lean** (compiled and checked by `leanchecker`), **assumed**, **open**, **guess**. `RuleReached` is proved in Lean for every
group with a `FluxCover`. That every compact connected simple group has one is **assumed** (classical); in Lean only `SO(3)` has one.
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
| `../translation/Translation/GradedWitness.lean` | the strong goal for the published family from `GradedCore` and `CoreGrowth` alone |

## Assumed

`FluxCover g` has as fields: a compact matrix group `H`, a continuous surjection `H → g`, a finite central kernel `Z`, a torus that
contains it, and `CubeExt H`. All are classical for compact connected simple groups. The references in the docstrings were written
from memory and have not been checked against the books.

`CubeExt` asks for Lipschitz extensions of Lipschitz maps from the boundary of a cube of dimension at most 3. `TextbookCover g` asks
instead that continuous maps from `S⁰`, `S¹`, `S²` extend continuously to the ball, and `cubeExt_of_sphere` proves `CubeExt` from
that (Lean). `CubeExt` has no uniform constant; `fill` gets one by compactness.

## The test with `SO(3)`

`FluxCover.SO3.ruleReached` assumes nothing and has the same core as `FluxReach.SO3_ruleReached`. The rule differs: here a cube is clean if
some lift has all plaquettes within a fixed distance of `1`; there the traces must be positive. So the old theorem is not recovered word
for word.

## Still to do

`SU(3) → SU(3)/Z₃` as a second instance. `GradedCore` and `CoreGrowth` are **open** for every group.
