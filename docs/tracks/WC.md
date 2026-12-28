# Track WC: the step inequality at weak coupling

Status: **proved for SU(2) in four dimensions, with no hypothesis, for a number of steps `K(β) = ⌊log log β / 500⌋`, which tends to infinity.** For `b = 2` or `3` and every even `L₀ ≥ 8`, for all large
`β` and all `n, m ≤ K(β)`

`D(f_n, b^(m+1) L₀) < D(f_(n+1), b^m L₀)`,

strictly and without `δ` (`YangMills/TrackWC/Growth.lean:137`, `:144`). Here `f_n` is the `n`-times decimated Wilson weight and `D(f, L) = 2 log Z(L × (2L)³) - log Z((2L)⁴)`. For a fixed `K` it holds for
every `L₀ ≥ 8`, odd ones too (`Main.lean:115`, `:121`).

**The boxes are at most a power of `log β`.** T3 needs `n` and `m` up to order `β`, that is sides up to `e^(cβ)`. That is the infrared problem and nothing here touches it.

Files: `YangMills/TrackWC/*.lean`, 34 modules; import order in the part number of each heading. Parts 1 to 25 (`Main.lean`): fixed `K`. Parts 26 to 34 (`Growth.lean`): growing `K`. Numerics `num/fixed_box.py`. `scripts/audit TrackWC`: 1143 declarations, axioms only
`propext`, `Classical.choice`, `Quot.sound`.

## Proved

| Statement | Where |
|---|---|
| `step_growth_three`, `step_growth_two`: the inequality above for all `n, m ≤ K(β)`, even `L₀ ≥ 8` | `Growth.lean:137`, `:144` |
| `step_growth`: also with losses `k ≤ K(β)`; `Kg_tendsto`: `K(β) → ∞` | `Growth.lean:100`, `:94` |
| `stepTo_growth`: `StepTo b δ L₀ N` for every `N ≤ K(β)`, every `δ` | `Growth.lean:151` |
| `box_step`: for `β ≥ β₀(b)`, all `n, n' ≤ log log β`, all even `L` and all `a` with `(aL)^225 ≤ log β` and gap `1/(20 L²)`: `D(f_n, aL) < D(f_n', L)` | `Growth.lean:29` |
| `defect_q`: `D(g, L)` equals its leading term up to `33/(2^31 L^8)`, for `k (2^31 L^8)^28 ≤ log β`, `k (log β)^11 ≤ β`, `k` absolute | `CompareQ.lean:418` |
| `upper_q`, `lower_q`: `Z` with an explicit relative error `1/Q` | `Explicit.lean:77`, `:276` |
| `G0_le_one`: on even tori the integral with the holonomies held fixed is largest at the trivial ones, for every `β` | `Domin.lean:264` |
| `weights_q`: `f_n` is within `1/log β` of the Wilson weight at `β`, for all `n ≤ log log β` | `WeightsQ.lean:532` |
| `gap_two`, `gap_three`: `hS(bL) + 1/(20 L²) ≤ hS(L)` for `L ≥ 8` | `Gap.lean:195`, `:196` |
| `step_two`, `step_three`: for fixed `K`, `b = 2`, `3`, `L₀ ≥ 8` | `Main.lean:115`, `:121` |
| `step_bounded`: the same for every `b ≥ 2` with `Dec b L₀` (the constant falls under `b` from `L₀` on) | `Main.lean:108` |
| `dec_two`, `dec_three`; `Dec.mul`: products, so every `b = 2^i 3^j` at `L₀ ≥ 8`; `dec_big`: every `b` with `192 b³ L₀⁵ < 6^(L₀-1)` (`b = 5`: `L₀ ≥ 14`) | `Main.lean:42`, `:43`, `:69`, `:48` |
| `step_loss_bounded`: also with a loss `k ≤ K`, box `b^(m+1+k) L₀` on the left | `Main.lean:85` |
| `stepTo_bounded`: `StepTo b δ L₀ N` for every bounded `N`, every `δ` | `Main.lean:127` |
| `step_limit`: `D(f_n, aL) - D(f_n', L) → hS(aL) - hS(L)` for all `a, L ≥ 1`, all `n, n'` | `Main.lean:29` |
| `defect_limit`, `defect_lt`: the same for the Wilson theory itself | `OneLoop.lean:275`, `Main.lean:134` |
| `asymp_upper`, `asymp_lower`: leading asymptotic of `Z` on any fixed torus | `Asymp.lean:123`, `:229` |
| `AN_eq_cube`, `AN1_eq`: the Gaussian constant is `√V (2π)^(3(V-1)/2) / det' Δ`, cubed | `FP.lean:271`, `:490` |
| `hS_two`, `hS_three`, `hS_lt`: signs of the constant | `Modes.lean:411`, `:425`, `:441` |
| `AW_decW`: each fixed `f_n` is asymptotically a Wilson weight at the SAME coupling | `Weights.lean:412` |
| `AW.defect`: `D(f_β, L) - D(Wilson β, L) → 0` for every such family | `Compare.lean:226` |

## The argument

1. Full axial gauge. A lattice Stokes estimate bounds every link by the action, up to the four constant modes.
2. The flat connections have 16 central backgrounds (4 directions), all equal by symmetry. **The brief said 8. That is the number of spatial backgrounds; the integral has 16.** It cancels only in part,
   since `D` contains `2 log 16 - log 16`, but it is the same number at `L` and `bL`.
3. With the constant modes held exactly, the other variables are exactly Gaussian to leading order. The integral over the constant modes diverges slowly (the `log log β` term). It depends only on the shape
   of the box, so it cancels between `L` and `bL`. No asymptotic for it is needed, only that it diverges.
4. The rest is a lattice Laplacian determinant. The time product is a Chebyshev polynomial, which gives `hS(L) = 3 Σ_(κ≠0) log(1 + 4/P_L(μ_κ)) = 6 Σ_(κ≠0) log coth(L ω_κ/2)`, over the `(2L)³ - 1` nonzero
   spatial momenta.
5. `hS(bL) < hS(L)`: each old mode falls. One lowest mode falls by at least `1/(30 L²)`, and the new modes together add less, being exponentially small in `L`.
6. The step `f ↦ (f^(b²))^(*b²)` returns the coupling `β` to leading order at each fixed `n`. The one-loop shift of the coupling is of order 1, and changes `D` by `o(1)` at a fixed box.

7. For growing `K` every error is explicit, in one number `Q = 2^31 L^8` that bounds links, plaquettes and constants of the box. The one bound that was exponential in the volume was for constant modes away from the
   centre. Reflection and Cauchy-Schwarz replace it (`G0_le_one`): at every `β` such a background weighs at most as much as the trivial one. This needs even sides.

## How fast can `K` grow, and what stops it

On paper, except for the second row.

| Method | Boxes | K(β) | What stops it |
|---|---|---|---|
| Phase 1 with its constants written out | power of `log log β` | `c log log log β` | crude bound, exponential in the volume |
| **Here (proved)** | power of `log β` | `log log β / 500` | constant modes away from the centre are bounded, not computed |
| One loop along the whole valley of flat connections | small power of `β` | `c log β` | local errors `L^p β^(-a)`; `c = a/(p log b)`, small |
| The same with sharp local errors | `β^(1/2)` | `log β / (2 log b)` | the margin `1/L²` meets the running of the coupling, `1/β` per step |
| Finite-volume expansion to higher order | any fixed power of `β` | `C log β` | the order needed grows with the power |
| Multiscale | `e^(cβ)` | `cβ` | the lemma below |

- **The obstacle at `log log β` is neither the ultraviolet logarithms nor only a crude bound.** The leading term is `∫ da/a` over the flat connections, cut off at `|a| ~ β^(-1/4)` and at order 1, so it is of
  order `log β`. The part at `|a|` of order 1 is a true relative correction of order `1/log β`, and it is larger than the margin once `L² > log β`. But its dependence on the box should be only
  `O(1/(L² log β))`, which the margin allows. To use that, the determinants of the twisted Laplacians must be compared between `L` and `bL`, for all holonomies. **No multiscale argument is needed for this.**
- **At `L ~ β^(1/2)` the running coupling enters, and its sign is good.** The leading term contains `(3/2) log β + log log β`. One step in the box lowers the true coupling by `11 log b/(3π²)`; one decimation lowers
  the curvature of the weight by `(1 - b^(-2))/3`. The difference `δ_b` is `0.0075` for `b = 2` and `0.112` for `b = 3`, so `D(f_n, bL) - D(f_(n+1), L)` gets a further `-(3/2) δ_b/β`. For `b = 2` this is nearly
  zero, so two-loop terms matter there until `β` is large. **`b = 3` is the better choice.** The decimation number was checked numerically (`β` = 100, 200, 400: `0.2501`, `0.2963` from the third or fourth step on);
  the first steps also change the quartic term of the weight, and with its tadpole they make the difference larger, not smaller.

## The multiscale lemma (OPEN, not started)

For a weight `f` with `-log f(u) = β(f) ss(u) + O(ss(u)²)` near 1, put `β_L(f) = β(f) - (11/(3π²)) log L`, the one-loop coupling at side `L`. Let `δ_b = 11 log b/(3π²) - (1 - b^(-2))/3 > 0`.

> **Lemma (b = 3).** There is a `β*` such that for all `β`, all `n ≥ 0` and all even `L ≥ 8` with `β_(bL)(f_n) ≥ β*`
>
> `D(f_n, bL) - D(f_(n+1), L) ≤ hS(bL) - hS(L) - (3/2) δ_b/β_L(f_n) + R`, with `R ≤ (1/2) (1/(20 L²) + (3/2) δ_b/β_L(f_n))`.

`β*` must not depend on `n`, `L` or `β`. With `gap_three` the lemma gives the step inequality at once, for all `n + m + 1 ≤ N` with `(11 log b/(3π²)) N ≤ β - β* - O(log β)`, so `N = cβ` for every
`c < 3π²/(11 log b)` (`2.45` for `b = 3`). The coefficients are from a one-loop computation on paper; only the leading term at fixed box is proved. Its proof has four parts:

- (a) **Ultraviolet part.** Block the box `L` down to a box of bounded side, with effective action `β_L` plus irrelevant terms, bounds independent of the period, up to the vacuum energy.
- (b) **Two tori.** `D` cancels the volume term exactly. So the local terms of the effective actions on the tori with sides `L`, `2L`, `bL`, `2bL` must be the same functions, up to terms that wind around the torus.
- (c) **Small volume.** At bounded side and coupling `β_L`, the constant-mode integral to relative precision `o(1/β_L)`, for the effective action.
- (d) **Decimated weights.** (a) for `f_n` in place of the Wilson weight, uniformly in `n`, and the change of coupling between `f_n` and `f_(n+1)` to `o(1/β_L)`.

**Does the published construction contain the estimates?** (`MassGap/Locality.md` in the continuum project, read there, not checked again here.) Only in part.

| Part | Published |
|---|---|
| (a) | Yes for the Wilson weight: constants uniform over tori and large couplings (`anew`), exponential decay of the polymer terms (`first_logsPool`) |
| (b) | The decay that makes the winding terms small: yes. The exact equality of local terms on two tori: **no** (`copy`, an identity and not an estimate; that file guesses 3,500 to 7,500 lines for the first scale and 5,000 to 10,000 more for a step) |
| (c) | **No.** The vacuum constant is read at the flat configuration; there is no integral over constant modes |
| (d) | **No.** Only the Wilson weight is treated |

Even with the lemma, the last steps, from `β_L = β*` to strong coupling, stay open. That is the infrared problem.

## Table

`h(L) = hS(L) + 9 log 2`. The formula and the limit are proved for all `L`. The decimals are numerical.

| L | h(L) | h(2L) - h(L) | h(3L) - h(L) | sign |
|---|---|---|---|---|
| 1 | 16.98888 | +6.00619 | +2.33403 | numerical |
| 2 | 22.99507 | -6.95918 | -9.53744 | numerical |
| 3 | 19.32291 | -5.86528 | -6.72278 | numerical |
| 4 | 16.03589 | -3.27481 | -3.68070 | numerical |
| 5 | 14.30517 | -1.81418 | -2.05646 | numerical |
| 6 | 13.45764 | -1.10244 | -1.26523 | numerical |
| 7 | 13.01576 | -0.73941 | -0.85681 | numerical |
| 8 | 12.76108 | -0.53481 | -0.62365 | **proved, kernel** |
| 12 | 12.35520 | -0.21777 | -0.25646 | **proved, kernel** |
| 16 | 12.22627 | -0.11936 | -0.14097 | **proved, kernel** |
| all `L ≥ 8` | | < 0 | < 0 | **proved, kernel** |

## Assumes

Nothing.

## What this does not give

- **`n` and `m` of order `β`.** `K(β) = log log β / 500` is astronomically slow: `K ≥ 1` needs `log β ≥ e^500`. It shows that the argument is uniform, not that it is useful at any real coupling.
  So this is not `OneStep`, `StepLoss` or `StepTo` with `N` of order `β`.
- **Odd `L₀` with growing `K`** in explicit form. The reflection needs even sides.
- **The crossover near `κ = 2`**, where Track OS finds numerically that `b = 2`, `L₀ = 8` probably fails. That is at `n` of order `β`, so there is no conflict.
- **Anything about confinement.** By Track OS, U(1) satisfies the corresponding weak-coupling statement.
- **An explicit `β₀`.** The rate in `β` is explicit up to absolute constants that are proved to exist but not computed.
- **`TunedStep` for bounded `n, m`.** Not done. Missing, in order: (a) at fixed `n` the tuned power tends to 4 as `β → ∞`; (b) `AW` for real powers with a convergent exponent (`AW.pow` has natural powers).
  Then `AW.defect` and `Dz_limit` finish it as in `step_limit`.

## Failed

- `L₀ = 1`: `h(2) > h(1)`, so the inequality without `δ` fails there in the limit. Numerical, not formalized.
- `L₀ = 2` to `7`: the bound on the new modes is too weak. The first step from each is a finite check with at most `(6L)³` modes, by certified logarithms. Boxes from 8 on are covered.

## Next

1. `TunedStep` at bounded `n, m`, (a) and (b) above.
2. `K = c log β`: the one-loop determinant along the whole valley of flat connections, compared between `L` and `bL`. A finite-volume problem, with no multiscale argument.
3. The multiscale lemma above, for `b = 3`.

## Credit

Torons and the small-volume expansion: González-Arroyo, Jurkiewicz, Korthals Altes, Coste, Lüscher. Decimation: Migdal, Kadanoff. General `b` and the bounded loss were asked for by the coordinator.
