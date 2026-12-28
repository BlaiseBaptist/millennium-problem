# Track CAP: a certified computation through the crossover

Labels: [Lean], [source] (our notes or data), [paper] (argued here, not formalized), [claimed] (preprint, not checked), [guess].
**The mass gap is not proved. No certificate exists. Numerics here are tests of a method.**

## 1. Verdict

1. **A finite chain exists on paper. With known methods it is hopeless, and a large cluster does not change that.** The cost is exponential in the
   number of variables that must be integrated together. It is not a matter of a constant factor.
2. **The weakest link is one coarse step at coupling of order one** (link 2), not the final box.
3. **The number that decides:** the certified error per site of one coarse step, for *every* coarse field. It must be about `7·10⁻⁶` or less.
   Nothing certified is known between `β` about 0.8 [claimed] and the published start `β ≥ 9·10⁵` [source, `Reference.md`].
4. A useful by-product is possible: the box method of section 4 may push the lattice gap in 4D past 0.81, to `β` of 1 to 1.5 [guess]. That is not the goal.

## 2. The chain

Convention `β = 4/g²`. One doubling lowers `β` by `11 log 2/(3π²) = 0.2575` at one loop.

| Link | Exact statement | Quantified over | Variables | Accuracy | Status |
|---|---|---|---|---|---|
| 0. Start | At unit spacing the action is Wilson at `β₀ = reference` plus a remainder of norm `≤ r₀` | all large `p`, infinitely many `N` | none | explicit `r₀` | published without numbers, and `β₀ ≥ 9·10⁵` [source] |
| 1. Weak steps | An action in the ball `B(A_k, r_k)` is mapped into `B(A_(k+1), r_(k+1))` | every action in the ball, every coarse field | one lemma for all `k` | summable errors | open with explicit constants. `3.5·10⁶` doublings from `9·10⁵` to 2.1 |
| 2. Crossover steps | The same, for `β` from about 10 to about 2.1 | the same | see below | `r` about `7·10⁻⁶` per site | **open, no method.** 31 doublings from 10, 8 from 4 |
| 3. Box | `Dom` with `e^a`, `a` well below 0.058, for one model action on `8⁴` sites | one action. The ball costs `2 · 4096 · r` | 49,152 real, 36,867 without gauge | `log Z` to about 0.02 in all | open. The Wilson box should pass at `β` near 2.0 [source, ME] |
| 4. Back down | Given the coarse field, the two fine slices are dominated by separate refinements, factor `e^b` | every coarse field, or typical ones at an additive price | short distance | `b ≤ 0.058 - a - 2nr` | open (`UltraFixed.md` lemma 1; **Split** in `Infrared.md`) |
| 5. Goal | links 2 to 4 give `Dominated` for the fine Wilson law, hence the box test | | | | **[Lean]**, `dominated_of_certificate`, then `su2_massGapStrong_of_dominated` |

- **Variables in link 2.** To know the new action near one coarse site with range 1, integrate about `3⁴` blocks of `2⁴` sites: 1,296 sites, 15,552 real
  variables, for each coarse field on the region. Range 1 will not give `10⁻⁶`; the range needed grows with the accuracy [paper].
- **The marginal direction.** The error in `β` adds up over the steps. The other directions should shrink by about 4 per step. So the ball must follow one
  trajectory. That is allowed: the published coupling at unit spacing is one number.
- **The finite criterion instead of links 3 and 4** (`Finite.md`): one block of radius `R` cells, exceptional probability about `10⁻²²`. At `R = 1` that is a block of
  81 cells, each at physical scale and at every spacing. `Sceptic.md` expects `R ≥ 110`, which is `2·10⁹` cells. Not cheaper.
- **Without links 1 and 2** the box sits at `β = 9·10⁵`. Then its side is about `10^(10⁶)` [source, RB].

## 3. The ball of actions

Norm: `A = A_k + ∑_x u_x`, and `r` bounds the distance of each `u_x` from a constant, in sup over all fields.

**What a change of the action costs** [Lean, `Certificate.lean`]. Let `ε = n r`, `n` the number of sites.

| Form | Cost | Names | Allowed `r` at `n = 8⁴`, everything else perfect |
|---|---|---|---|
| Domination, budget 0.058 | constant times `e^(2ε)` | `tilted_le`, `Dom.tilted` | `7.1·10⁻⁶` |
| Total variation, budget 0.0142 | `η + 3ε` | `near_tilted`, `indep_tilted` | `1.2·10⁻⁶` |
| Domination with a small additive error | `η = 6(B - 1 + δ)` | `DomUpTo.step`, `DomUpTo.indep` | `2.9·10⁻⁷` |

- **Domination tolerates 6 times more.** It also keeps a bad start harmless in link 4. But it needs a bound for every coarse field.
- Rough coarse fields break the sup norm. If they are paid for by their probability, the error is additive and the third row applies.
- **The sup norm is wasteful** [paper, from BD]. It allows a change of `β` of about `10⁻⁶` on the box. The measured slope of the defect at `L = 4` is at most 52,
  against `49,152` from the sup bound. Near the threshold it should be about 0.2. So the true radius is about 0.1 in `β`. To use that, one needs decay
  of correlations for every action in the ball, which is what the box is meant to prove.
- At `R = 1`, `δ = 1/2` the block criterion would tolerate about `6·10⁻⁶` too [paper: `544 · 2 · 81 r ≤ δ`]. Smaller boxes do not give a larger ball.
- A better norm exists in 2D: tensors with the Hilbert-Schmidt norm. Every tensor within 0.02 in each of 63 sectors flows to the trivial one
  ([2506.03247](https://arxiv.org/abs/2506.03247), text read; computer-assisted). That radius does not shrink with the volume.
- No track has measured the remainder of a true blocked action. The orbits in OS and NB are decimations, not the exact flow.

## 4. Methods compared

| Method | Scaling | Reach | Missing for the chain |
|---|---|---|---|
| Polymer or character expansion with remainder | free of the volume; converges only at small `β` | 4D: `β ≤ 0.8123` [claimed, Rajabu] | a factor 2.6 in `β` to 2.1 |
| **Transfer matrix cut in representations**, plus propagation of purity | any `β`; exponential in the slice | 3D: `β ≤ 1.80`, side 4, [2612.00919](https://hexagonmath.org/abs/2612.00919v2) [claimed; text read]. Fails at 1.85 | 4D slices are far larger, section 5 |
| Moments, sums of squares (dual certificates) | loop length; infinite volume, all `β` | free energy per plaquette to 0.1%, loops to length 24, [2404.16925](https://arxiv.org/abs/2404.16925) [abstract] | the box needs about `10⁻⁶` per plaquette. It bounds local means, not a gap |
| Single-link or block Dobrushin tables | block size, times a sup over boundary fields | `β < 1/3` [Lean, CA], 0.42 [claimed] | the sup over boundaries. False for all boundaries at weak coupling (PF) |
| Polynomial (Christoffel, Taylor) bounds on `Z` | degree of order `β` times plaquettes, about `5·10⁴` on the box | `2⁴` cell at small `β` [guess] | exact moments of that degree |
| Rigorous tensor renormalization | volume free, ball included | 2D Ising to `β = 0.12`, 27% of critical (same paper) | no such map in 4D, or for gauge fields. A leg would carry at least the slice states of section 5 |

Gap certificates by semidefinite programs ([2411.03680](https://arxiv.org/abs/2411.03680), excerpt) are for frustration-free chains. I found no use for them here.

**Best candidate:** the second row. It is the only one that has reached intermediate coupling, though only in 3D and unreviewed.

## 5. The test

Code and output in `YangMills/TrackCAP/num/`. Mac, 3 threads, `nice`, about 80 s per run.

**A. Certified brackets on the smallest 4D cell** (`cell.rs`, `cell.txt`). Torus `t × 1³`. The spatial slice has 3 links and 6 gauge invariant dimensions.
`D(t) = 2 log Z(t) - log Z(2t)`. The electric cut is `E ≤ 16`, 19,767 states. Errors kept: cut, Chebyshev tail, leakage, rounding.

| `β` | `D(2)` lower, upper | width | `D(4)` lower, upper | U(1) `D(4)` | Z₂ `D(4)` |
|---|---|---|---|---|---|
| 1 | 0.64526, 0.64533 | 0.00007 | 0.0796, 0.0797 | 0.451 | 1.418 |
| 2 | 1.910, 1.926 | 0.016 | 0.973, 1.009 | 2.077 | 2.063 |
| 2.5 | 2.271, 2.349 | 0.078 | 1.42, 1.61 | 2.658 | 2.077 |
| 3 | 2.43, 2.70 | 0.27 | 1.5, 2.2 | 3.063 | 2.079 |
| 4 | 2.0, 3.7 | 1.7 | -0.1, 4.3 | 3.607 | 2.079 |

- **At a fixed cut the width of `D(2)` grows by a factor 26, 9, 5, 3.5 for `β` = 1 → 1.5 → 2 → 2.5 → 3.** States needed for width 0.058 (`need.txt`): 291, 2,254, 5,082, 10,410, 19,767 at `β` = 1, 1.5, 2, 2.5, 3.
- The leakage bound dominates, not the cut. A sharper bound would gain some `β`, not change the exponent.
- **`D(1)`, `D(2)`, `D(4)` are above 0.058 for all three groups** from `β = 1` on. This cell cannot tell SU(2) from the controls. Only larger boxes can.
- Check: at `β` = 1 and 2, plain sampling of `Z(1)` and `Z(2)` lies in the bracket or within one standard error of it.

**B. Exact size of the basis on real slices** (`count.rs`, `count.txt`). Number of gauge invariant states with electric energy `≤ E`, in exact arithmetic. The cut leaves out 0.5% of the electric
weight and ignores the magnetic term. So the column is an estimate, and optimistic.

| `β` | `2×2` slice, 3D (12 dimensions) | `2³` slice, 4D (48 dimensions) | states^(1/48) |
|---|---|---|---|
| 1.0 | 5 | 13 | 1.06 |
| 1.5 | 35 | 3,575 | 1.19 |
| 2.0 | 35 | `6.6·10⁵` | 1.32 |
| 2.3 | 147 | `7.9·10⁷` | 1.46 |
| 2.6 | 147 | `6.4·10⁹` | 1.60 |

- Check: 505 neutral states with `E ≤ 10` on the `2×2` slice, as in the 3D preprint.
- **A side-4 seed in 4D** needs slices with 48, 96 and 192 dimensions from above, and `4³` (384) from below by a trial state. If states^(1/dimension) stays the same [guess], the counts at `β = 2` are
  `10⁶`, `10¹²`, `10²³`, and `10⁴⁶` for `4³`. At `β = 1.5` they are `10³·⁶`, `10⁷`, `10¹⁴`. At `β = 1`: at most `3·10⁴` for 192 dimensions.
- So desktops may reach `β` near 1 to 1.3, a cluster perhaps 1.5 [guess]. `β = 2` needs a new idea, not more machines.

## 6. Kill tests

| Theory | Where the chain fails |
|---|---|
| Z₂, `β ≥ 1` | link 3: `D → 3 log 2` at every size [Lean elsewhere, E and BF]. On the test cell 1.42 at `β = 1` |
| U(1), weak coupling | links 1 and 2: the centre `β_k` does not fall, so no finite number of steps leaves weak coupling (`u1_never_stops`, for decimation). If a box is tried anyway, link 3 fails, `D` near 1.9 or more |
| Conformal window | link 2: at the fixed point the image ball lies over the same coupling, and `β_(k+1) < β_k` cannot be certified. A box there fails at `D* > 0` [paper] |
| SU(2) in 5D | link 1: `β_k` grows |

So the fact that the flow does not stop enters at one place: the list of centres `A_k` in link 2. Structure alone cannot supply it. The verified numbers must.

## 7. What I would and would not fund

- **Do not fund** the full chain, a box on a cluster, or more robustness lemmas.
- **Cheap and informative:** measure the per-site remainder of one exact blocking step near `β = 2.5`, for typical and for rough coarse fields. If it needs
  hundreds of couplings to reach `10⁻³`, link 2 is dead in this form. It is Monte Carlo, so evidence only.
- **A real theorem, not the goal:** the 4D version of the side-4 seed to extend the proved range of `β`.
- **What would change the verdict:** a contraction in a norm that does not shrink with the volume (as in 2D), for blocked SU(2) fields at `β` about 2 to 3.

## 8. Limits

- `cell.rs` uses `f64` with an a priori rounding bound that I set by hand. It is not interval arithmetic, so "certified" means up to that. The two preprints marked [claimed] have no human review.
- The estimates for link 2 are counts, not a proof that no cheaper scheme exists.
- `Certificate.lean`: checked alone with `lake env lean`, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`. No full build. Its hypotheses are open. That the constant in `near_tilted` is best for small `ε` is [paper].
- **For the integrator:** `import MassGap.Certificate`; audit names in `YangMills.Certificate`: `Dom.tilted`, `indep_tilted`, `DomUpTo.step`, `DomUpTo.indep`, `Dom.chain`, `dominated_of_certificate`.
