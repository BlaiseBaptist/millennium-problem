# Track TZ: the step inequality for the sum over centre twists

**The mass gap is not proved.** Labels: [Lean], [paper], [computed], [read], [guess].

`X = (1/8) Σ_φ Z_φ` over the 64 centre twists, `D_X(L) = 2 log X(L × (2L)³) - log X((2L)⁴)`, `D` the same for the periodic `Z`.

## Verdict: dead

- **The step inequality for `D_X` cannot give the clause.** The flow ends at strong coupling. There `D = 0`, but `D_X = 3 log 2 = 2.08`. So the chain ends far above `0.05`, for every group [Lean].
- **At weak coupling it is the same inequality** as for `D`, up to terms that vanish: `D_X - D → -3 log 2` on every fixed box [paper; Lean from the decay of the twist ratios].
- **If SU(2) confines, `D_X` passes on no box with at least 256 cells** (section 3). So FK's finite check does not get smaller. It disappears.
- No part is easier to prove. The step inequality for `D` stays the main line.

**Why.** The sum over the temporal twists removes the electric states, as hoped. But the sum over the spatial twists adds the 8 magnetic classes. If flux is cheap, these are 8 equal states. The two sums cannot be separated: symmetry of the four sides needs both.

## 1. Does the flow argument go through?

| Property used by Track TD | For `X` |
|---|---|
| Symmetry in the four sides | yes [paper] |
| A positive operator in every direction | yes: twists commute with the transfer operator [paper] |
| `D_X ≥ 0`, purity induction from one box | yes [paper]; from `Twisted` it is [Lean] in MassGap (`FluxSeed.defect_le`) |
| The flow of weights, its length `2^N ≤ K ξ` | the same, it does not see `Z` [Lean, Track TD] |
| **The last weight passes on `L₀`** (`orbit_end`) | **false** |

File `YangMills/TrackTZ/Main.lean`:

| Statement [Lean] | Says |
|---|---|
| `defectX_strong` | if `abs(log f) ≤ ε`, then `abs(D_X - 3 log 2) ≤ (number of plaquettes) ε`: all 64 functions are near 1 |
| `orbit_end_X` | Track TD's last weight has `D_X` within `0.0385` of `3 log 2`, on the box where `D ≤ 0.0385` |
| `chain_end_X` | so the bound from the chain, `max(D_X(f_N, L₀), δ)`, is at least `2.04`, for every `δ` |
| `defectX_eq` | `D_X = D - 3 log 2 + 2 log(1 + s₁) - log(1 + s₂)`, `s` the sum of the 63 ratios `Z_φ/Z` on the two boxes |
| `defectX_sub_tendsto` | if all ratios vanish on both boxes, `D_X - D → -3 log 2` |
| `twist_cost_of_pass` | if `D ≥ 0`, `Z_φ ≤ Z` on the large box and `D_X ≤ 0.05`, then some twist has ratio below `0.37` on the small box |

A repair would need a flow that ends in a phase where centre flux is expensive. Decimation of a positive weight on SU(2) always ends at the constant weight.

## 2. Weak coupling, fixed box [paper]

- **Correction to the brief:** 28 twists have `n·ñ` odd, not 6 (counted). They have no flat connection and cost `e^(-cβ)`.
- The other 35 nonzero twists are equivalent to a twist in one plane. Their flat connections are isolated up to gauge, so there are no constant modes: `Z_φ ~ β^(-9V/2)`, `V` the number of sites.
- The periodic function has 12 constant modes with a quartic action: `Z ~ β^(-9V/2 + 3/2) log β`. This agrees with the term `(3/2) log β + log log β` of `D` in WC.md.
- So `Z_φ/Z ~ β^(-3/2)/log β`: the periodic sector dominates, and `D_X = D - 3 log 2 + o(1)`.
- The constant is the same on `L` and `bL`. The limit of the step is again `hS(bL) - hS(L)`, negative by WC for `b = 2, 3`, `L ≥ 8`. The sign is good and nothing is new.

## 3. Crossover

**A pass excludes confinement.** One pass at `L ≥ 256` gives `D_X → 0` on all larger boxes (purity induction). If all twist ratios tend to 1, then `D_X - D → 3 log 2`, so `D_X` stays above 2. Both cannot hold [paper, from the Lean descent].

**A pass needs a very expensive twist on one box** [paper]. Let `R` be the ratio of a one-plane twist on the cube `(2L)⁴`, and `r` the weight of all magnetic classes `m ≠ 0` against `m = 0`. Then `r ≥ 3R/8` and
`D_X ≥ log(1 + 2√r/(1 + r))`. So `D_X ≤ 0.05` needs `R ≤ 0.0018`.

**Estimate** [computed], with `M = 3.781 √σ` and flux energy `σl √(1 - 2π/(3σl²))` [read: Athenodorou, Teper, arXiv 2106.00364, Table 23 and eq. (8)]:

| Side `2L` of the cube, times `√σ` | `R` on the cube | leading terms of `D` |
|---|---|---|
| 1.5 | 0.47 | not small |
| 2.0 | 0.87 | not small |
| 3.0 | 0.999 | 0.12 |
| 3.4 | 1.000 | 0.035 |

- `R` is far above `0.0018` in the whole crossover. The flux formula is not reliable at 1.5 and below.
- `D` passes near side `3.3/√σ`; the leading flux terms (`6 e^(-EL)`) decide, not the glueball. Without electric flux it would be about `2/√σ`. **The hoped gain is real for the electric sum alone.** That is the neutral defect of Track H. It is not symmetric in the four sides, so it also needs a bound on the twists.
- No simulation: the points above decide the question.

## 4. Hostile part

| Theory | Result |
|---|---|
| **ℤ₂** | `X(β) = c^V Z(β*)`, `tanh β = e^(-2β*)`, checked by exact sums on four very small tori [computed]. So `D_X(β) = D(β*)`: summing over twists is duality. The test **fails** at strong coupling, where the theory has a gap and confines |
| SU(2), strong coupling | the same: `D_X` near `3 log 2` in a theory with a gap [Lean for the last weight] |
| U(1) | the class zero already fails (LocalClause.md). The sum over integer fluxes has infinitely many equal classes at strong coupling, so the end of the flow is worse [paper] |
| Conformal window, adjoint matter | not reopened. `X` is used on a large box only and no gap of a small twisted box enters. A massless neutral sector keeps `D_X` away from 0 [paper] |
| Trivial `z = 1` in place of `-1` | `X = 8 Z`, `D_X = D + 3 log 2`: the constant comes from counting the classes, not from dynamics |

The kill test that settles it is SU(2) itself: the chain has the wrong end in the theory it was made for. I did not check the other tests of the brief.

I did not decide whether the step inequality for `D_X` is true for SU(2) at all scales. Even if it is true, it only bounds `D_X` by about `2.12`.

## 5. What to change elsewhere

- **LocalClause.md:** the second alternative stays correct as logic, but no flow to strong coupling can reach it. It is a target only for an argument that gives a gap **without** confinement.
- **Do not port `TunedStep` to `X`**, nor to a partial sum over a subgroup that contains a nontrivial twist: the end value is then `3 log |B|` [paper].

## Checks

`lake env lean` on the single file: no errors, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`. No full build, no `check.sh`, no commit. Short scripts in `/tmp/ym-tz` (`est.py`, `dual.py`). For the integrator: import `YangMills.TrackTZ.Main`.
