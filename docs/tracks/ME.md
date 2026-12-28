# Track ME: candidate mechanisms for descent

Status: **descent is not proved, and no candidate has a proof of its key step.** Most mechanisms fail a kill test.
One reduction survives cleanly (a fine reference box) and one mechanism survives with evidence but no method of
proof (one decimation step against one doubling). Together they give T3 from three named open inputs.

Files, in import order: `YangMills/TrackME/{SmallBox,Reference,Orbit}.lean`, numerics `num/mk_step.rs`.
`scripts/audit TrackME`: 40 declarations, axioms only `propext`, `Classical.choice`, `Quot.sound`.

## The new point

Tracks U and BE rejected the decimation rate because T3 needs the exponent `c₀ = 3π²/11 = 2.692` and
decimation gives about 2.77. That is not an obstacle if one fine lattice controls all finer ones: then an exponent up to
`(1 + α/4) c₀` is enough, where `α` is the order of the lattice error. For `α` near 2 the limit is `1.5 c₀ = 4.04`.
The factor 3/2 is from the public notes of arhancanli (unrefereed); the combination with decimation is ours.

## Proved

Every group, `β ≥ 0` (`SmallBox.lean`):
- `seedAt_of_2`, `seedAt_of_4`, `seedAt_of_8`: defect `≤ 0.0105`, `0.025`, `0.0385` at some `L ≥ 2`, `4`, `8` gives the seed at
  `128 L`, `64 L`, `32 L`. So a computer-assisted box can have side 4 to 8, not 160.

SU(2) (`Reference.lean`, `Orbit.lean`), with `ξ = twoLoopLength`:
- `su2ScalingSeed_of_oneBox`: `TwoSpacing`, and one box at one coupling with defect plus error `≤ 0.0385`, give T3.
- `su2ScalingSeed_of_lossy`: `TwoSpacing C α b K` and `LossySeed s` with `4 (s - 1) < α` give T3.
- `lossySeed_of_oneStep`, `su2ScalingSeed_of_oneStep`: `OneStep δ L₀ A`, `SharpFlow A ε L₀`, `TwoSpacing` give T3 when `L₀ ≥ 8`,
  `δ, ε ≤ 0.02`, `c₀ < A log 2 < (1 + α/4) c₀`. `rate_four_admissible`: `A = 4` fits for `α ≥ 1/2`.

## Assumes (all open)

With `f_n = decW su2 2 β n`, the decimation orbit of the Wilson weight:
- **`OneStep δ L₀ A`** (Orbit:30): for large `β` and all `n + m + 1 ≤ A β`,
  `defectW f_n (2^(m+1) L₀) ≤ max (defectW f_(n+1) (2^m L₀)) δ`. The infrared content is here.
- **`SharpFlow A ε L₀`** (Orbit:36): for large `β`, `defectW f_⌊Aβ⌋ L₀ ≤ ε`. A statement about weights on one copy of SU(2).
- **`TwoSpacing C α b K`** (Reference:31): a box `L ≥ ξ(βr)` at `βr ≥ b` bounds the defect of a box of comparable physical size at
  every `β ≥ βr`, with error `C (L/ξ)⁴ ξ^(-α)`. Ultraviolet. arhancanli claims a version on paper, for the published
  construction and its couplings; I did not check it, and it does not cover every `β` as stated here.

## Kill tests

The five given ones, and four more found on the way:
- **θ = π** (arhancanli, `core/CORE.md`, unrefereed, read in full). Same perturbation theory and site reflection positivity, but
  defect at least 1.15 at every even size. Kills anything that uses only those.
- **Position-dependent couplings** 0 and `β` (same source): the defect grows like `n²`. Kills bounds uniform in the couplings.
- **Critical adjoint Higgs** (same source): positive Wilson loops, massless. Kills arguments from positive loop couplings.
- **SU(N), N ≥ 5**: bulk transition in simulations. Kills arguments for all `β` and all `N`.

## Candidates

| Mechanism | Lemma needed | Who, where it stopped | Verdict |
|---|---|---|---|
| Centre vortices, twisted partition functions | `TwistOnset` and `NeutralGap`; flux free energy falls by a fixed factor per doubling | 't Hooft, Mack-Petkova, Tomboulis-Yaffe; Tracks H, AA, BF, BH | As a goal it is right. The known tools (duality, positivity, sign of the twist) also hold for ℤ₂, U(1) and θ = π: dead as a method. Says nothing on the neutral sector |
| Decimation, Tomboulis form | `TwistComparison`, all steps | Tomboulis 0707.2179; Ito-Seiler 0711.4930: common parameter `t*` unproved | Dead: would confine U(1) |
| Decimation, rate-limited | `OneStep` for at most `Aβ` steps | Ito-Seiler say the speeds must be used; nobody did, as far as I found | **Survives**, see below |
| Fine reference box | `TwoSpacing`, and one passing box | OpenAI O(4) paper; Track G; arhancanli | **Survives**: a passing box is a finite check that fails for each control |
| Computer-assisted bound at one coupling | rigorous bound on the defect at one fine `βr` | Francescato 2612.00919: 3D, `β ≤ 1.80`, claimed. Rajabu: 4D, `β ≤ 0.8123`, claimed. Bootstrap (Kazakov-Zheng 2404.16925): plaquette to about 0.1% | Passes the tests, as the last step of the reference box. No rigorous method near the size needed |
| Large N, master loop equations | uniqueness of the solution at large `β` | Chatterjee, Basu-Ganguly, Cao-Park-Sheffield: small `β` | Dead: the equations are the same in every phase, including short time extent |
| Stochastic quantization | uniform-in-volume mixing at large `β` | Shen-Zhu-Zhu: small `β`; continuum construction in 2D and 3D only | Dead: contraction from group curvature, sees no difference between 4D and 5D |
| Dual, spin foam | positive weights or a correlation inequality | Oeckl-Pfeiffer; Tracks F, AA | Dead: no positivity of the 4D SU(2) vertex; positive characters also hold for U(1) and ℤ₂ |
| Reflection positivity, chessboard | an upper bound on the twisted defect | Track X; Borgs-Seiler use these to prove deconfinement | Dead: ℤ₂, U(1), θ = π |
| Gribov, orbit-space curvature | positive regularized Ricci curvature with a scale | Singer; Moncrief-Marini-Maitra 1809.06318; Mondal 2301.06996: both conditional | Dead: the sign of the curvature is the same in 5D and at short time extent; 3+1 lacks the scale |
| Random surfaces, lower-dimensional sigma models | decay of a 3D sigma model uniformly in the background | Durhuus-Fröhlich; Cao-Nissim-Sheffield 2509.04688 | Dead at large `β`: with the trivial background the 3D model orders. Gives an area law, not a gap |
| Adiabatic continuity, small twisted torus | no transition as the circle or torus grows | Ünsal-Yaffe 0803.0344; Misumi 2612.00849: fixed number of sites | Dead: with adjoint matter in the conformal window the small-circle gap is there and closes |
| Boundary-uniform cube condition | the condition (D), or BP, at one physical scale | Bhattacharjee et al., hexagon 2610.00341v7 | Not a mechanism: a criterion like ours. They state that the passage at coupling of order one is open |
| Zeros in complex `β`; tensor RG | zero-free strip; controlled truncation | Track Y; Meurice 2612.06189: roadmap | No argument to test |
| Differential inequality in `β` | `PlaquetteBound` | Tracks Z, BD | Equivalent to T2 |
| Multiscale log-Sobolev | | another agent | Listed only |

Claims of a full 4D proof (Faizal-Shabir 2606.19362, De Miguel Bueno SSRN 6141826, Jacobsen 2506.00284): unconfirmed. I read the
first abstract; SSRN refused access. None is used.

Entries without a link in "Sources" are from memory or from other tracks' notes.

## Kill tests on `OneStep`

| Test | What fails |
|---|---|
| ℤ₂ | `SharpFlow`: decimation keeps an ordered phase at large `β` |
| U(1) | `SharpFlow`: at linear rate the weight is still weak (`TrackBE.u1_slow`). `OneStep` is expected false too: the defect stays constant while decimation moves the coupling by about `e^(-cβ)`. So a proof must use the non-abelian term quantitatively |
| 5D | `SharpFlow`: decimation flows to weak coupling |
| Short time extent | the time side cannot be decimated beyond its length; the boxes here have a fixed shape |
| Conformal window | `OneStep`, already at weak coupling: matter lowers the true drop of `β` per doubling below the decimated one. The margin is 3%, while one fundamental Dirac flavour costs 9% |
| θ = π | the weight is not a positive plaquette weight; no orbit is defined |
| Couplings 0 and `β` | the orbit is for equal couplings |
| N ≥ 5 | only large `β` is claimed |

**Caution.** These say that the statement is not refuted by a control. They do not supply a proof.

## Numerical evidence for `OneStep` and `SharpFlow` (not proof)

`mk_step flow`: steps to `sup |f - 1| < 1/20` are `4β - 2` for `β` from 8 to 64; exponent 2.75 to 2.77. So `A = 4` or a little more.

`mk_step eff`: drop of the one-loop effective coupling per decimation step at `β = 64`: 0.017, 0.236, 0.249, 0.250, 0.250, ...
The true drop per doubling is 0.2575. `OneStep` needs decimated `≤` true, and it holds at every step computed. The margin is
0.007 from the fourth step on. Check of the formula: it gives 3.07 for the Manton/Wilson ratio of Λ parameters, the
value I remember from the literature.

`mk_step def`, first step (`n = 0`), statistical errors. True values are Track BD's data (`num/analyse.py`):

| β | decimated, `L = 2` | true, `L = 4` | decimated, `L = 3` |
|---|---|---|---|
| 1.8 | 1.0(3) | 0.0(1) | |
| 2.0 | 7.9(4) | 0.0(2) | |
| 2.2 | 14.5(5) | 0.3(2) | |
| 2.3 | 16.2(5) | 1.9(2) | 7(2) |
| 2.4 | 15.8(5) | 6.3(2) | 11(2) |
| 2.5 | 16.3(6) | 8.9(2) | 12(2) |

Validation: the program gives 13.0(5) for the Wilson weight at `β = 2.2`, `L = 2`; Track BD has 12.84(4).
Not tested: later steps, `L ≥ 8`, and the true side at `L = 6` (stopped to free the machine). On small boxes lattice errors help the
inequality, so the 3% margin is not tested by these numbers. At strong coupling the inequality without `δ` is false (tubes).

Where a reference box could sit: the test passes at `L = 4` up to about `β = 2.0` by the strong-coupling estimate; the Monte Carlo
error (0.15) is larger than the threshold (0.025). That is far from the range where any spacing comparison is proved.

## Failed or not done

- `OneStep`: no proof, at any `L`. Each `Z` alone has a one-sided decimation bound (Track F); the defect is a difference of three
  logarithms, and nothing fixes its sign. This is the same difficulty as in Tomboulis's argument, not a way round it.
- A first version of `TwoSpacing` was false for `L` far below `ξ` (errors `L^(-2)`) and too strong when two-sided (rounding `L'` costs
  `1/ξ`). The present one is one-sided with `L ≥ ξ`.
- With `α = 1` the limit is `1.25 c₀ = 3.37`, still above 2.77.

## Next lemma

1. `SharpFlow A 0.02 8` for some `A < 5.8` (`A < 4.8` if `α = 1`). Track BE proves about 147 where 4 is the truth. Self-contained,
   one-variable analysis on SU(2). It says nothing about the real theory by itself.
2. Try to refute `OneStep` before trying to prove it: `f_1` to `f_2`, then `L = 8` against `L = 16`, and U(1), where it should fail.
3. `OneStep` at `n = 0` for `β → ∞` at fixed box: a Laplace expansion on both sides. It is finite and decides whether
   the inequality survives at small volume.

## Sources

Read in full: arhancanli [CORE](https://github.com/arhancanli/yang-mills-mass-gap/blob/main/core/CORE.md),
[TARGET](https://github.com/arhancanli/yang-mills-mass-gap/blob/main/weak-target/TARGET.md),
[SUMMARY](https://github.com/arhancanli/yang-mills-mass-gap/blob/main/paper/SUMMARY.md).
Read in part: [Bhattacharjee et al.](https://hexagonmath.org/abs/2610.00341) (abstract, conclusion, remarks on the cube condition).
Read through an automated page summary only: [arhancanli, PAPER](https://github.com/arhancanli/yang-mills-mass-gap/blob/main/paper/PAPER.md),
[Ito-Seiler](https://arxiv.org/abs/0711.4930), [Kazakov-Zheng](https://arxiv.org/abs/2404.16925), [Meurice](https://arxiv.org/abs/2612.06189),
and the abstract pages of [Francescato](https://hexagonmath.org/abs/2612.00919v2), [Misumi](https://arxiv.org/abs/2612.00849),
[Faizal-Shabir](https://arxiv.org/abs/2606.19362).
Search excerpts only: [Borgs-Seiler](https://link.springer.com/article/10.1007/BF01208780), [Ünsal-Yaffe](https://arxiv.org/abs/0803.0344),
[Moncrief-Marini-Maitra](https://arxiv.org/abs/1809.06318), [Mondal](https://arxiv.org/abs/2301.06996),
[Cao-Nissim-Sheffield](https://arxiv.org/abs/2509.04688), [adjoint matter, two flavours](https://arxiv.org/abs/1510.03335) (numerical evidence for a
conformal window), [θ = π](https://arxiv.org/abs/1703.00501).

## Credit

Purity induction: SYLforge, José Cláudio da Silva Junior, Track X. Decimation flow: Migdal, Kadanoff, Tomboulis; Tracks F, U, BE.
Reference box: OpenAI's O(4) paper, Track G. Monte Carlo data for the Wilson weight: Track BD.
