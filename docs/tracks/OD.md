# Track OD: is the drop bounded below by the disorder of colour directions?

2026-12-28. **Verdict: dead.** The mass gap is not proved. The inequality `drop ≥ c (1 - A)` is false in five dimensions, and at weak coupling it is false for pure SU(2) in four
dimensions too. A form corrected for dimension fails in the conformal window. Disorder without a drop is common, so "aligned or dropping" is not a dichotomy.

Labels: [Lean], [paper] argued here, [computed], [read] in our notes, [guess]. Files: `YangMills/TrackOD/Glue.lean`, `YangMills/TrackOD/num/` (`criteria.txt`, written before the runs, and `out.txt`).

## 1. The definition

`H_x` is the holonomy of an `L × L` loop with corner `x`, `F_x` its traceless part, `W` the transport to the neighbouring block `y`.

    A(L) = E[(F_x · W F_y W*)²] / E[|F_x|² |F_y|²]

It is gauge invariant, lies in [0, 1] (Cauchy-Schwarz), and is 1 if everything lies in one maximal torus. Independent directions give 1/3. Blocks near the centre have `F ≈ 0` and carry no weight, so no special rule is needed.
Raw loops with `L` above about `β` see mostly short-distance noise, so there the links should be smeared over a length of order `L` [paper].

## 2. The kills of the plain form

**Weak coupling is disordered at every scale, in every dimension.** For `β → ∞` at fixed `L` the three colours are independent free fields. With `r` the correlation of two neighbouring fluxes, `A = (1 + 4r²)/(3 + 2r²)` [paper].

| | `1 - A` |
|---|---|
| Free field, raw loops, 4D, `L` = 1, 2, 4, 8 [computed] | 0.643, 0.629, 0.618, 0.611 |
| Free field, raw loops, 5D, `L` = 1, 2, 4, 6 [computed] | 0.636, 0.621, 0.611, 0.607 |
| The same, smeared, both dimensions [computed] | 0.65 to 0.67 |
| SU(2) Monte Carlo, `4⁴`, `L = 1`, `β` = 8, 16, 32 | 0.6517(3), 0.6486(3), 0.6465(2) |
| SU(2) Monte Carlo, `4⁵`, `L = 1`, `β` = 8, 16, 32 | 0.6434(1), 0.6401(1), 0.6382(1) |

Criteria G2 and G3 (`1 - A ≥ 0.3`, and agreement within 15%) are met.

1. **Five dimensions: fatal.** At `β → ∞` the defect *grows* per doubling, by an amount that tends to `(9/4) log 2 = 1.56` [read, `TD.md`], while `1 - A` stays near 0.6.
2. **SU(2) in 4D: fatal for the defect.** At `β → ∞` the drop of `D` from `L` to `2L` tends to about `29.6/L²` [read, `OS.md`]. This gets below `c · 0.6` for every `c > 0`. So the inequality with a uniform `c` is false for the theory it was
   meant for. The limit argument is `no_uniform_drop` [Lean]; its inputs (the limit of the drop, the lower bound on the disorder) are paper and computed.

## 3. The glued hierarchical step

Two cells with class angles `θ₁, θ₂` and cosine `c` between their directions. The half trace of the product is `cos θ₁ cos θ₂ - sin θ₁ sin θ₂ c` (`re_glue` [Lean]).

- **The mean half trace is blind to `A`** (`mean_glue_blind` [Lean]). If `c` has mean zero, independent directions and directions aligned up to a random sign give the same value. The alignment is the second moment of `c`; the
  coupling defined by the mean sees the first.
- **The same alignment allows both signs** (`same_alignment_opposite` [Lean]). With `c² = 1/3` in both cases, one glued pair is stiffer than its factors and the other is softer.

Full steps (`b = 2`, `d = 4`) with the joint law `1 + a P₁(c) + b P₂(c)`, which keeps both marginals. Coupling matched by the mean half trace [computed]:

| `a`, `b` | `1 - A` | `β = 10`: steps 1, 2, 3 | `β = 40`: steps 1, 2, 3 |
|---|---|---|---|
| 0, 0 (independent) | 0.667 | 10.36, 10.15, 9.90 | 40.38, 40.18, 39.94 |
| 0, 0.5 | 0.600 | 10.37, 15.9, 27.4 | 40.41, 63.6, 111 |
| 0, -1 | 0.800 | 10.35, 5.35, 2.28 | 40.33, 20.5, 8.9 |
| -0.3, 0 | 0.667 | 12.4, 17.0, 24.0 | 48.2, 67.4, 96.6 |
| 0.3, 0 | 0.667 | 8.8, 5.7, 3.5 | 34.3, 22.6, 14.2 |

For independent cells the rise at step 1 is a change of shape away from the Wilson form; after it the coupling falls by 0.20 to 0.25 per step.

**Criterion G1 fails**: at `1 - A = 0.667` the coupling rises by an amount proportional to `β`. So a drop is *not* bounded below by the disorder. Correlated orientations change the coupling at order `β`. The gain from commutators is of order one
(about 0.25 per step) and is visible only after the order `β` part cancels exactly. For independent cells that cancellation is `ζ = b²`. In the real theory it is classical scale invariance.

## 4. The corrected form and its kill

Dimension must enter as the classical factor:

    β(2L) ≤ 2^(d-4) β(L) - c (1 - A(L)),   β(L) = 4/g²(L).

In 5D this no longer claims a drop, and at weak coupling in 4D it agrees with the one-loop drop 0.2575 per doubling if `c` is at most about 0.39 [paper].

**Conformal window: fatal** [paper]. At a weakly coupled fixed point the gauge field is nearly free, so `1 - A ≈ 0.6`, and `β(2L) = β(L)`.

*The step that breaks.* In the proof of `mkStep_curv` it is `weight_curv`: the weight of a glued cell is a product of the weights of its parts, so the second-difference constants add and nothing else enters. Integrated-out quarks add loops of
every length. One-loop count per doubling: gluons lower `β` by 0.2575, each massless Dirac doublet raises it by 0.0234. They balance at 11 doublets. So the locality needed is a number: **the loops of
length between `L` and `2L` in the effective weight must raise `β` by less than `c (1 - A)`, at every `L`.**

*Locality of the original weight is not enough.* SU(2) with 22 adjoint scalars tuned massless has a positive nearest-neighbour weight, and the one-loop coefficient `(22 - n)/3` is zero there. With scalars of fixed length it is a pure SU(2) theory with extra loops
at the sites (`EN.md`). The colour directions are disordered and there is no drop at one loop. That the tuned point exists on the lattice is [guess]. So there are two ways to stop the running: alignment, and screening by light charged modes. `A` sees only the first.

## 5. Kill tests [paper unless marked]

| Test | Plain form | Corrected form |
|---|---|---|
| U(1), Z₂ | says nothing: `1 - A = 0`, or no direction at all | same |
| SU(2), 5D | **false** | consistent: the factor `2^(d-4)` |
| SU(2), 4D, weak coupling | **false** for `D` | consistent |
| Conformal window | **false** | **false** |
| Stacked theories | false for `D`: plateau between the scales, one factor disordered | needs one coupling per factor |
| Nonlinear actions | false at a first-order transition: `D` does not fall, directions disordered in both phases | no single coupling there |
| Adjoint Higgs | consistent if smeared: `A` near 1. Raw loops see W noise and give a false disorder | same |
| Massless field `W` | has no colour direction | same |

## 6. The second half

"`A` close to 1 is impossible for pure SU(2)" was not pursued. It is probably easier than the clause, but it is of no use: `A` is near 1/3 at weak coupling whether the coupling runs or not, so excluding alignment does not exclude a plateau.
What would have to be excluded as well is screening at coupling of order one, and that is the running itself.

## 7. What to keep

- A test for new ideas: **disorder of colour is not a source of a drop.** The free field has it, in every dimension.
- `mean_glue_blind` and the table of section 3: in the hierarchical model independence is used first to cancel the order `β` part, and only then for the gain.

**Limits.** Monte Carlo at `L = 1` only, statistical errors only. The free-field values leave out the constant modes of the torus. The glued step uses one grid (500 angles); its error was not studied, but the rises in the table are far larger than the 0.25 it resolves for independent cells.
`Glue.lean` was checked alone with `lake env lean`: no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`. No literature was searched; one-loop coefficients are from general knowledge.
