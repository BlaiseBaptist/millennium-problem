# Track G: reference box plus blocked densities

Status: a **conditional reduction, not a solution**. H1 is proved only at strong coupling, H2 is not
proved at all, and `SU2ScalingSeed` remains open.
Files: `YangMills/TrackG/{Disintegration,Compare,PathBlocking,Reduction,Controls,Current}.lean`.
Axioms: `propext`, `Classical.choice`, `Quot.sound` only.

## Proved

- `fill_map`, `lintegral_lift`: product Haar on the fine links disintegrates exactly over the block
  links. Each path solves for its last link.
- `isBlocked_pathDensity`, `partition_eq_integral_pathDensity`: for `β ≥ 0`, any `UGroup`, any block
  size `R` and any block torus `N`, `Z_β(R N) = ∫ pathDensity R β V dV`. The density is positive and
  is the law of the straight-path holonomies under the Wilson weight.
- `DensityClose.log_integral`: log-ratio within `ε` of `c`, off a set with a fraction `≤ η ≤ 1/2` of
  each mass, gives `|log ∫f - log ∫g - c| ≤ ε + 2η`.
- `defect_transfer`: closeness on the block tori `M × (2M)³` and `(2M)⁴`, with volume terms `8M⁴v`
  and `16M⁴v`, moves the defect by at most `3(ε + 2η)`.
- `scalingSeed_of_refBox_of_terminalClose`: H1 and H2 with `δ + 3(ε + 2η) ≤ 0.058` give
  `SU2ScalingSeed`, for any family `κ` of probability kernels.
- `scalingSeed_of_cubic`: the same from the cubes `M⁴` and `(2M)⁴`, with 17 in place of 3.
- `current_cond_zero`, `current_cov_zero`: see "Attempt on H1".

## Assumes

- **H1, `RefBox βr Rr M δ`**: at one coupling `βr` and one box `L = Rr M ≥ 256`, the defect is `≤ δ`.
- **H2, `TerminalClose κ βr Rr M s ε η`**: for every `β ≥ β₀` there is `R` with
  `Rr ≤ R ≤ s · twoLoopLength β` such that the Wilson measure at `β` blocked by `R` and the one at
  `βr` blocked by `Rr` have close densities on the same block torus. The volume constant `v` is
  shared by the box and its double. `ε`, `η` do not depend on `β`.

The bound `R ≤ s · twoLoopLength β` puts the paper's two-loop calibration (its Sections 6 and 7) inside
H2. "Equal terminal coupling" is only the choice of `R`: no terminal coupling is defined here.

## Are H1 and H2 honest hypotheses?

- H1 alone is weak. `refBox_strong` proves it at `βr = 1/100`, `L = 512`. With that reference H2
  alone implies T3 (`scalingSeed_of_strongReference`). The difficulty moves; it does not shrink.
- H2 is used only through partition functions (`TerminalClose.toConst`).
- **For kernels that forget the fine links, H2 is the conclusion again.**
  `terminalClose_const_strong_of_seed`: the seed with threshold `0.033` at even scales gives that H2
  with an error the reduction accepts. So the theorem over all `κ` includes a trivial instance.
- For kernels that keep block variables, H2 compares densities, and we know no trivial derivation of
  it from the seed. That is not a proof that none exists. `blockedClose_refl_path` shows only that
  the closeness relation is satisfiable, at equal parameters.
- Heuristic, not proved: straight paths are a poor choice. Block Wilson loops have perimeter `≥ 4R`
  in lattice units, so at large `R` the path density should be nearly constant and H2 collapses to
  the trivial case. A real H2 needs an averaging kernel, as in Balaban's work or the OpenAI
  construction. No such kernel is defined here.
- With small `s` the terminal coupling is weak: H2 is the renormalization-group part and H1 carries
  the nonperturbative part. With large `s` it is the reverse.

## Skeleton of the O(4) proof

Source: OpenAI, *Sharp mass bounds for the two-dimensional O(4) model*. Read: Sections 1, 2 and 9,
the statements and main steps of 3, 5, 6.4, 7.2 and 8, part of 11. The appendices were not read and
no proof was checked line by line.

| Step | Depends on |
|---|---|
| Doubling criterion for `Δ(n) = 4 log Z(n,n) - log Z(2n,2n)` (Sec. 2) | General; constants change with dimension |
| Stiffness falls by `(log ℓ)/π` per factor `ℓ` in scale (Sec. 3.1-3.8) | Two dimensions (`Σ 1/k²` is logarithmic) and noncommuting quaternion rotations |
| Small stiffness gives decay of charged observables (3.9-3.10) | Global colour rotation, Haar measure on S³, disagreement percolation |
| Mixing for all local observables (3.11) | O(4) only: a spin is two circles, then Ising signs; Ginibre, FKG, random cluster |
| `Δ(n) ≤ C(1+β)^p n^p exp(-cn/Ξ(β))` (3.12) | Mixing uniform under weakened bonds, then integration in `β` |
| Exact block map, contraction, coefficients (Sec. 4-6) | Strategy general; estimates specific to the 2D sigma model |
| Terminal matching, relative comparison (Sec. 7-8) | Mostly general given the class; uses positivity and reflection positivity |
| Choice of one reference box (Sec. 9) | General |

The reference box works because `Ξ(β) = exp(πβ + C sqrt((1+β) log(2+β)))` has the exact leading
exponent. Then `Ξ(β_K)/L^K = exp(O(sqrt(K log K)))`, while the comparison allows boxes up to
`exp(cK)`; the paper takes `log M_K ~ K^(3/4)`. A mixing length with a clearly larger exponent would
leave no admissible reference box, so a fixed-coupling gap with a poor length would not be enough.

## Does the OpenAI Yang-Mills construction contain H2?

Partly. Statements only were read, in `/tmp/ym-ref/openai/repo`; nothing was built.

- Exact blocking: `YM/RG/Push.lean`, `push_integral`; `YM/RG/History.lean:242`, `partition_eq`.
- Equal terminal coupling at every cutoff: `History.Selected.reaches`, `β N p 0 = bar`.
- Convergence as the cutoff is removed, at a fixed period and level:
  `YM/UVExtension/Upland/Summit.lean`, `winding` and `treetops` (activities and couplings), and
  `YM/UVExtension/Hearth/Trail.lean`, `strippedOn` (a sup-norm Cauchy statement for densities with
  the vacuum scalar removed, under hypotheses we did not trace).

Missing for our H2, as far as the search went:

1. The vacuum scalar is removed separately for each period. We found no statement that it is the same
   per site for periods `p` and `2p`.
2. The bare coupling `β N p` depends on the period, so box and doubled box need not share a coupling.
3. The boxes are cubic (`scalingSeed_of_cubic` is meant for that case).
4. The couplings form a sequence, while T3 needs every `β ≥ β₀`.
5. The public running statement fixes only the leading slope of `β` against `log(1/a)`. T3 needs the
   two-loop length up to a constant factor. We found no such statement.

A file name search cannot exclude a relevant lemma: the project has about 9,500 Lean files with
uninformative names.

## Attempt on H1

At a weak reference coupling, H1 is `SeedAt` there: an instance of T2, open in itself. We tried to
port Section 3 of the paper.

**Where it breaks: the first step, the variance gain.** The O(4) identity is
`stiffness = average cell stiffness - Var(E[current | cell boundary])`, and the gain is that variance.
The literal gauge current is `Re tr(X U_p)`, `X` a fixed traceless matrix. Lean proves that its integral
against `φ · boltz` is zero whenever `φ` depends only on links not touching the base point of `p`, and
that currents based at different sites have zero covariance. So plaquettes based inside a cell
contribute nothing to the variance, and there is no sum over scales to produce a logarithm. In O(4)
the colour frame is global; here a gauge rotation at one point averages it away.

This rules out only the fixed-frame current. Repairs would use a gauge fixing, or a current transported
to a common frame. Then the current is nonlocal, a constant field strength has a potential that grows
across the cell, and the exact averaging identity is lost. We did not find a replacement.

Later steps with no analogue known to us:

- Passing from charged to neutral observables uses the two-circle split and Ginibre and Ising
  inequalities. We know no such inequalities for SU(2) plaquettes, and in a gauge theory every
  physical observable is neutral.
- The method would also have to give the exponent `3π²/11` of the two-loop length to leading order.

Dobrushin's method does not reach: `seed0_bound` needs `18 β s < 1` with `s > 1`.

## Next lemma

A gauge-covariant current for which the stiffness identity holds with a controlled error and whose
conditional variance has a positive lower bound at every scale. It must fail for U(1).

On the H2 side: in the OpenAI construction, period-independence of the vacuum scalar per site at a
common bare coupling.

## Credit

Reference-box strategy, comparison of blocked densities and the normalization lemma (their Lemma 8.9):
OpenAI, O(4) paper. Vendored Wilson corridor and `Dob.Seed.seed0_strong`: José Cláudio da Silva Junior.
