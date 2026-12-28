# Track HM: gap proofs from quantum many-body theory

2026-12-28. Labels: [Lean], [paper] (argued here, not formalized), [computed], [read] (in our notes or an abstract I opened), [guess]. **The mass gap is not proved.**

## 1. Verdict: dead

**The comparison `H - E0 >= c H_psi - delta` fails on the volume, before any kill test.** The error `delta` is at least `c` times the parent energy of the true vacuum, which is a sum over cells. A box of fixed physical size has
`exp(b beta)` cells. So the trial vacuum must be right to `exp(-b beta)` per cell [Lean]. A local weight is wrong by order one per cell, and a finite order of perturbation theory by a power of `1/beta` [paper].
The versions that avoid the volume put the whole infrared question into their hypothesis (section 3).

Files: `YangMills/TrackHM/Compare.lean`; `YangMills/TrackHM/num/{oneplaq,maxwell}.py` with outputs.

## 2. The inequality and its volume dependence

`H = (g²/2) sum E_l² + (1/g²) sum (1 - tr U_p/2)`, `A_l = (g/√2)(X_l - X_l log psi)`, `H_psi = sum A_l* A_l`, `gamma` the gap of `H_psi`, `Omega` the true vacuum. Wanted: `c H_psi <= H - E0 + delta`.

| Lean, namespace `YangMills.TrackHM` | Content |
|---|---|
| `error_ge` | `delta >= c sum_l ‖A_l Omega‖²` |
| `exact_forces` | `delta = 0` and `c > 0` force `A_l Omega = 0` for all `l`: the trial vacuum is the true one |
| `cells_lt` | a useful bound (`c gamma > delta`) needs `cells * (defect per cell) < gamma`. **`c` drops out** |
| `not_useful_eventually` | cells `>= exp(b beta)/M`, defect per cell `>= C beta^-p`, `gamma <= G beta^q`: for large `beta` no `c, delta` is useful |
| `box_of_compare` | what would be enough: levels `>= c mu_j - delta` with `sum exp(-T(c mu_j - delta)) <= 1/40` give the box test with 0.05 |
| `photon_fails` | that hypothesis forces `T * (every excited level) > pi`. A photon on a box of side `2T` has `pi` in the continuum |

The theorems are about abstract forms. That the Kogut-Susskind Hamiltonian and `ClassSeed` fit them, and the min-max step from forms to levels, are [paper]. `ClassSeed` is about the Wilson transfer operator; I did not treat the limit between them.
The lower bound on the defect per cell is a hypothesis in Lean. Evidence for it:

- **Free photon, local weight** [computed]: the best plaquette weight has defect 0.043 per site in lattice units, against a zero-point energy of 2.39. With `s = 16` (matched at a long wavelength) it is 1908. A short-range weight has a frequency
  analytic in `k`, starting with `s k²`; the vacuum has `|k|`.
- **Second fatal point, without volume** [paper]: at high momentum the comparison needs `c r_k² <= omega_k²`. A weight matched at the physical scale has `s ~ xi/a`, so `c <= const (a/xi)²`. So `c` is not uniform. For one plaquette
  `delta` grows like `1/g²` as soon as `c r² > 1` [computed, test B passed].

## 3. Versions that avoid the extensive energy

| Version | Volume problem | What is left |
|---|---|---|
| **Ground state transform**, `psi = Omega` | gone: `c = 1`, `delta = 0`, and the gap equals the Poincaré constant of `Omega²` | a restatement. It holds for every theory. The gap of `Omega²` is the open question, for a nonlocal 3D weight that nobody can write down |
| **Martingale method** on `Omega²` | gone | needs conditional laws with a gap for all frozen links, or decay between typical regions. The first is the obstruction of `PF.md`, the second is tool 1 of `Infrared.md` |
| **Stability** (Bravyi-Hastings-Michalakis, Michalakis-Pytel, Nachtergaele-Sims-Young; abstracts [read]) | gone: only the perturbation *per cell* counts, and the energy density may shift | the perturbation must be small against the gap of `H_psi` at the same scale. On the lattice this is a power of `1/beta` against `exp(-b beta)`. On cells of physical size it says that the blocked theory is close to a gapped one: strong coupling at the physical scale, the **Start** clause again. The theorems are also for bounded spins, and a blocked transfer operator is not local in time |
| **Quasi-adiabatic continuation** | gone | assumes a gap along the whole path |
| **Relative entropy or energy density** | gone | no gap: a small density error does not control long distances |

So the answer to question 1 is: the volume can be avoided, but only by assuming decay at one physical scale.

## 4. Kill tests [paper]

| Test | Step that fails |
|---|---|
| U(1), 3+1 | trial version: the comparison. The compact 3D weight should have a gap of its own (monopoles) [guess], while the photon has none, so the comparison must be false. Exact version: the gap of `Omega²` |
| Adjoint Higgs, large hopping | the same two steps, as in U(1), if the photon phase exists [guess] |
| SU(2) in 5D; conformal window | the gap of `Omega²`, or smallness at the physical scale |
| Z2 at large `beta`, stacking, nonlinear actions, field `W` | not worked out: the route is dead before them |

The U(1) test passes in the sense that a step fails. But **nothing in the comparison itself sees the group**: no step says why it should hold for SU(2) and not for U(1).

## 5. Frozen links

- Trial weight at strong 3D coupling: no problem, all conditional laws have a gap [paper]. But then the vacuum is wrong at the lattice scale.
- Trial weight with coupling set by the physical scale, `B ~ xi/a`: same problem as `PF.md`. Freeze all links except the `z` links of one layer. They form a 2D O(4) model at coupling `B`, ordered on any block smaller than `exp(cB)`, so the block gap falls with its size [paper].
- True vacuum: the same is expected for blocks below `xi` [guess].

## 6. Numerics

One plaquette, criteria fixed in the script header before the run.

- **Test A failed: such a test has no power.** `delta_SU2 / (3 delta_U1)` tends to 1: at `g² = 1/256` the six cases with `c r² < 1` lie between 0.989 and 1.004. At weak coupling SU(2) is three copies of U(1), and both agree with the harmonic formula
  `(1 - c r - sqrt((1-c)(1 - c r²)))/2`.
- So a uniform `c` on a small graph would say nothing about confinement. I therefore did not run the theta graph, the 2x2 torus, the cube or the adjoint loops; the plan asked for them only if a step survived.

## 7. Limits and advice

- The no-go covers trial vacua whose defect per cell is at least a power of `1/beta`. It does not cover a trial vacuum built with errors `exp(-b beta)` per cell; that would be a solution of the theory down to the physical scale.
- Do not fund variants with a better trial vacuum. `box_of_compare` stays usable if someone has a comparison on blocks of physical size.
- Trial vacua in the literature: Greensite-Olejnik ([0707.2860](https://arxiv.org/abs/0707.2860)) and Karabali-Kim-Nair ([hep-th/9804132](https://arxiv.org/abs/hep-th/9804132)), abstracts read. Both are for 2+1 dimensions and give no operator inequality in the abstract.
  Stability: [1001.0344](https://arxiv.org/abs/1001.0344), [1109.1588](https://arxiv.org/abs/1109.1588), [2010.15337](https://arxiv.org/abs/2010.15337), abstracts read.
- Checked with `lake env lean` on the one file: no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`. No full build.
