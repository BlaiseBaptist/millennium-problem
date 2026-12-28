# Track MR: the blocked SU(2) action near beta = 2.5, measured

**The mass gap is not proved. Everything here is simulation [computed]: evidence, not proof.** Labels as elsewhere: [Lean], [paper], [computed], [read], [guess].

## Verdict

By the criteria fixed in advance: **hopeless in the sup norm. The number that kills it is about 0.8.** That is the error of the best few-coupling action in the log density of *one* coarse link, over all values of that link.
CAP asks for about `7·10⁻⁶`. **More couplings do not help:** 2 couplings give 0.82(6), 33 give 0.79(6).

| Question | Result at `β = 2.5` | Class |
|---|---|---|
| (A) remainder, typical fields | 5.5% of the force with 33 couplings, 4.7% with 57. It stalls | hopeless with 33 (limit 5%), just below the limit with 57 |
| (A) remainder over a whole link | rms 0.8 in `log P` | **hopeless** (limit 0.3) |
| (B) second eigenvalue | 0.36(5) | possible; at `β = 2.7` 0.49(4), so undecided over the whole range |
| (B) gain in a norm free of the volume | 0.52(2) for all but one of 10 directions | contracts (no level was fixed in advance) |
| (B) influence on a box | sum above 1 up to side 6, U(1) looks the same | **undecided**, as in Track CP |

So CAP's hope (B) is half true: the step does contract, in an average norm. But (A) fails: each step makes a new remainder of 5% that no short list of loops describes.

## What was simulated

- Wilson action, `β = 4/g²`. Coarse link: `V` has density `exp(p ½tr V Q⁺)/N(p|Q|)`, `Q` = 0.2 straight path + 0.8 mean of six staples, `p = 24β`. It is an exact block step with a density.
  The pilot chose this kernel from 24 points. Noisier kernels are far worse (56% at `p = 5`).
- Exact identities: force `= E[p vec(Q V⁺) | V]`; Hessian `= Cov` of two forces given `V`; change of the action `δS'(V) = E[δS | V]`. So no fit of an action enters the true values.
- Basis: all 26 loop classes up to length 8, powers 2 to 4 of the plaquette, 4 products; then 24 functions of smeared links. Noise is removed by two halves of each run.
- **Checks.** Plaquettes 0.60224(13) and 0.65232(13) on `8⁴` against 0.60248(8), 0.65233(6). Fixed `V` on `4⁴`: 257 means agree with a separate `f64` CPU program (`χ²` = 324; the CPU errors are somewhat too small, its seeds
  give 406 among themselves). Joint law unchanged by the constrained update. Schwinger-Dyson identities hold for all 26 loops, most to 0.5%, worst 1.1(4)%.

## (A) The remainder

Relative rms error of the force, typical fields:

| | 1 coupling | 7 | 12 | 33 | 57 |
|---|---|---|---|---|---|
| SU(2) `β = 2.3` | 0.176 | 0.088 | 0.078 | 0.070 | |
| **`β = 2.5`** | 0.140 | 0.071 | 0.062 | **0.0555(5)** | **0.0469(6)** |
| `β = 2.7` | 0.118 | 0.058 | 0.048 | 0.042 | |
| `β = 3.0` | 0.102 | 0.046 | 0.038 | 0.032 | |
| `β = 2.5`, two steps | 0.217 | 0.113 | 0.106 | 0.099(6) | |
| control SU(2) `β = 1` | 0.049 | 0.021(11) | 0.01(3) | 0.00(4) | |
| control U(1) `β = 2` | 0.084 | 0.016 | 0.013 | 0.012(1) | |

- **Rough fields.** With the couplings of typical fields: 0.20 (random links), 0.23 (10% of the links times -1). Refitted there: 0.107 and 0.150.
- **One link moved through the whole group** (256 links, rms of `log P - model`; `log P` itself falls by 16):

| Couplings | fitted to typical fields: near the top (`log P` down by 5) | whole path | fitted to typical and rough fields: whole path |
|---|---|---|---|
| 2 to 3 | 0.31, 0.25 | 0.80, 0.78 | 0.82, 0.92 |
| 7 | 0.19 | 1.39 | 0.87 |
| 33 | 0.15(2) | 1.70(5) | **0.79(6)** |

  With 10% of the other links flipped, the joint fit gives 0.77 to 0.83 with 2 to 3 couplings and 0.67(6) with 33.

- The action is short ranged: links in a common plaquette carry the Hessian (rms 3.0 and 2.5), the next shell 0.18 to 0.05, then noise. The remainder is many-body and short ranged, not a long tail [guess].

## (B) Contraction

- **Eigenvalues** (Swendsen, 10 operators, `16⁴ → 8⁴`):

| | SU(2) 2.3 | 2.5 | 2.7 | 3.0 | U(1) 2.0 | SU(2) 1.0 |
|---|---|---|---|---|---|---|
| first | 2.98(5) | 1.96(3) | 1.56(3) | 1.48(4) | 1.18(5), next step 0.95(11) | 0.09(5) |
| second | 0.30(4) | 0.36(5) | 0.49(4) | 0.32(8) | 0.30(5) | 0.09(5) |

  **New for the budget: in the crossover the coupling is not marginal.** An error in it grows by 1.5 to 3 per step. CAP let it only add up. The first value still rises with the number of operators (1.56 to 1.96 at 2.5). At `8⁴`: 1.90(3), 0.38(3).
- **Norm free of the volume:** rms force per link. Gains at `β = 2.5`: 2.59(2), **0.52(2)**, 0.27(3). In random fields 3.19(8), **0.74(3)**, 0.36(3). U(1): 2.23(2), 0.66(3). The second gain rose from 0.2 to 0.5 when long loops were added, so it is not converged.
  Check: 5.5% made per step and a gain of 0.52 predict about 10% after two steps; 9.9(6)% was measured.
- **Influence.** Shift of a plaquette, in its own standard deviations, per typical move of an outside link: 0.035, 0.014, 0.006, 0.0025, 0.002 at squared distance 1 to 5 (box 6). Sum over a box of side 2, 4, 6: 4.3(3), 1.7(1), 1.15(7); U(1): 2.7, 1.5, 1.04. It falls like
  `7/n`, so the box would need `n` of at least 7. This is a lower bound, and massless U(1) gives the same. It says nothing about a gap. Flat abelian fields: 1.0(3). For single links the Dobrushin sum is about 5 [paper, from the Hessian]; it must be below 1.

## Budget for a certified chain

| Item | Needed | Measured or known |
|---|---|---|
| Steps | 8 from `β = 4`, 31 from 10 (CAP) | |
| Coupling | 0.1 in `β` at the box (CAP), so about 0.02 at `β = 3` and 0.003 per step before it | amplification about 6 from 3.0 to 2.1 [paper, from the table] |
| Couplings | enough for the remainder | 33 to 57 leave 5%. From 12 to 57 the error falls like `n^(-0.13)`: no useful number reaches 1% |
| Norm | sup over all coarse fields | contraction seen only in an average norm, 10 directions |
| Accuracy per step | `7·10⁻⁶` per site in sup | 0.8 rms for one link. If about 10 site terms contain a link, that is 0.04 per site: **over 5,000 times too large** [paper] |
| Variables together | 15,552 real for one site at range 1 (CAP); a coarse field on that region has 972 | Hessian range 1 to 2 agrees with range 1 as the least |
| Cost here | | sampling: 256 links in one field to 0.05, 20 to 45 minutes on the GPU. Certifying: a net over 972 dimensions, times integrals in 15,552. **Not feasible on any machine** by a known method |

**What a certified version would have to replace:** (1) each average given `V` by an enclosure valid for every `V`; (2) the list of couplings by a remainder kept as a whole, as a ball in a norm; (3) the rms norm by one that controls `log Z` on the box, with rough fields paid by their probability; (4) the 10 directions by all.

**What survives.** A chain that never writes the action down: carry the 5 to 10% remainder as a ball, use a gain below 1 and one tuned coupling. For that the last box must tolerate a remainder of 10% in the average norm. Nobody has a bound of that kind, and (3) is where the infrared problem returns. I would not fund it before (3) has a lemma.

## Limits

- `rms` stands in for the median and the 95% point (changed after the pilot, before production). A sup is larger, so this makes the verdict safer. The influence uses rms over a cell's plaquettes, not the maximum.
- One family of kernels. A better kernel or basis may lower 5% a little; the values over the whole link hardly respond to the basis. The pilot outputs were not kept, only their summary in `criteria.txt`.
- The U(1) eigenvalue at the first step is 3 errors above 1, since the Wilson start is not on its fixed line. By my own rule that makes B1 formally undecided. This does not touch (A).
- The two-step run has slow modes; its 9.9% may be a little high. Runs skipped to save time: `32⁴` eigenvalues, box 6 at `β = 1`. No CPU repeat of the production points; bigarch results count as provisional.
- Single precision on the GPU. Highest temperature logged 73 C (GPU), 64 C (CPU).

**Files:** `YangMills/TrackMR/num/`: `criteria.txt`, `src/`, `shaders/`, `jobs*.sh`, `analyse.py`, `tables.txt` (all tables), `raw.tar.gz`.
