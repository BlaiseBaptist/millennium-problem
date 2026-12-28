# `RuleReached` for every compact connected simple group: state

Status labels: **Lean** (compiled and checked by `leanchecker`), **assumed**, **open**, **guess**. The general theorem `RuleReached` is
**not proved yet**. The two parts judged riskiest, filling and flux, are.

| File | Main theorems (Lean) |
|---|---|
| `FluxCoverLocal.lean` | `exists_local`: Lipschitz maps near `1` in a closed matrix group extend, with a uniform constant. Includes the closed subgroup theorem near `1` (`IsGroup.exp_near`). Nothing assumed |
| `FluxCoverFill.lean` | `fill`: maps on the boundary of a lattice box of dimension at most 3 extend, with a slope that depends only on the group and the old slope. Uses `CubeExt` |
| `FluxCoverCochain.lean` | `box_exact`, `torus_exact`: signed cochains with values in any abelian group |
| `FluxCoverGroup.lean` | the structure `FluxCover g`, the invariant distance, the cover `coverAt` |
| `FluxCoverFlux.lean` | `sgn_clean`, `d_Fl`, `period_Fl_eq`: the flux over `Z = π₁(g)` and its invariance |
| `FluxCoverSO3.lean` | `ofDouble`, `SO3.fluxCover`: the assumptions hold for `SU(2) → SO(3)` |

## Assumed

`FluxCover g` has as fields: a compact matrix group `H`, a continuous surjection `H → g`, a finite central kernel `Z`, a torus that
contains it, and `CubeExt H`. All are classical for compact connected simple groups. The references in the docstrings were written
from memory and have not been checked against the books.

`CubeExt` asks for Lipschitz extensions of Lipschitz maps from the boundary of a cube of dimension at most 3. The textbook statement
`π₀ = π₁ = π₂ = 0` is about continuous maps. The two are equivalent by smoothing (paper; not in Lean). `CubeExt` has no uniform
constant; `fill` gets one by compactness.

## Still to do

Walls, the references in the torus, `flux_step`, the path (`reach`), `ruleReached` and the wrapper of `PowerRare`; the check that
the general theorem gives `SO3_ruleReached` back; `SU(3) → SU(3)/Z₃` as a second instance. `CoreBox` and `CoreSmooth` are **open** for
every group.
