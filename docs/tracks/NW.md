# Track NW: a new mechanism for the infrared statement

Status: **no mechanism found that proves it.** One new candidate, concavity of the defect in the scale, passes the kill tests as a
*statement* and all solvable tests made, but there is no idea for a proof, and one test shows that no proof from the usual inequalities
can exist. The mass gap is not proved.

Files: `YangMills/TrackNW/Concave.lean`; numerics `num/{concave,stack,fixedpt,sigma}.rs`, `num/spectrum.py`, outputs `num/*.txt`.

## Two new kill tests

1. **Very nonlinear plaquette actions** (van Enter and Shlosman, [cond-mat/0306362](https://arxiv.org/abs/cond-mat/0306362), CMP 255, 21; text read).
   Their Theorem 2: for the plaquette action `((1 + L(U))/2)^p`, `L` the normalized trace, `d ≥ 3` and `p` large, the free energy is not differentiable
   at some temperature. They state it for compact groups including SU(n); the argument is written out only as a sketch, for U(1) in `d = 3`.
   The weight is `exp` of a power series in the character with positive coefficients, so it is reflection positive with positive characters, for the
   same group SU(2) and dimension 4. On paper a seed at every coupling makes the free energy `C¹` (the defects decay exponentially, locally
   uniformly, and second derivatives grow at most like the volume). So **the analogue of T2 is false for this family.** Kills every argument for all `β`, and
   every crossover lemma, that uses only group, dimension, positivity and nearest-plaquette form.
   Related, numerical: the scalar glueball gets light near the endpoint of the bulk line in the fundamental-adjoint SU(2) action
   ([1309.1614](https://arxiv.org/abs/1309.1614), excerpt only).
2. **Stacking.** Two decoupled theories with far apart scales. Defects add. The product has every positivity property of the factors and a gap, but the
   gap is at the longer of the two scales. A property that fails for the product cannot follow from inequalities that are kept by products
   (reflection positivity, convexity, entropy inequalities, positive characters).

A relative of 2, on paper: SU(2) with matter light on the cutoff scale, of small physical mass, near the conformal window. It has a gap, but `D` stays on a plateau for
as many doublings as one likes.

## Candidates

| Mechanism | Key inequality | Verdict |
|---|---|---|
| **Scale concavity** | `D(L) D(4L) ≤ D(2L)²` above 0.058 | Survives as a statement. No proof idea; see below |
| Local gap thresholds (Knabe, Gosset-Mozgunov, Anshu) for the heat-bath generator, which is a frustration-free sum of projections | gap of one block of side `n` `> c/n²` for all boundary conditions | Dead, by Track PF: at `β ≥ 27/2` a block with frozen links has gap at most `C_β/n³` (`condPoincare_slab`), below the threshold for large `n` |
| Bayesian inference: given two time slices, the time links are a synchronization problem on the Nishimori line | decay of the posterior correlation of the time links | Dead: in 3 space dimensions they order at large `β`, SU(n) included ([Garban-Spencer](https://arxiv.org/abs/2109.01617), abstract). Same for U(1). Several time steps need the gap |
| Interpolation in a Higgs field | `D(β, κ=0, L) ≤ D(β, κ, L)`, gapped at large `κ` | Dead: false by an exponential factor. The gap at large `κ` is of order one in lattice units, at `κ = 0` it is `e^(-cβ)`. For U(1) the gap closes on the way |
| Entropy inequalities in the scale (strong subadditivity, as in the entropic c- and a-theorems) | `r S'' - (d-3) S' ≤ 0` | Dead: true in the conformal window and for free photons. Bounds the change of a central charge, never forces it to zero |
| Supersymmetry: exact results with a gluino, then raise its mass | `D(m=∞) ≤ F(D(m))` | Dead: no inequality in the mass is known, and the same start with more adjoint matter is conformal |
| Unique continuation from short distance | three-circle bound for `D` in complex `L` | Dead: analyticity holds in the conformal window too; it gives upper bounds on the modulus, no sign |
| Correlation inequalities for all positive-character weights | gap monotone in the weight | Dead: kill test 1 |
| Hamiltonian at fixed physical volume | `gap(2ℓ) ≥ c gap(ℓ)` once `ℓ` is of order one | Restatement of descent |

## Scale concavity

**Lemma (open).** `ScaleConcave G β L₀`: `D(β, L) D(β, 4L) ≤ D(β, 2L)²` for `L ≥ L₀` while `D(L), D(2L) > 0.058`.
In words: the relative drop per doubling never slows down.

**Why it would matter.** The drop at one *short* physical distance, where perturbation theory applies, is carried to all larger scales. Descent needs
control at every value of `D` in the window; here the infrared input is one inequality without constants, and it is false exactly where the flow has a plateau.

### Proved (Lean, axioms `propext`, `Classical.choice`, `Quot.sound`)

| Theorem | Statement |
|---|---|
| `su2ScalingSeed_of_concave` | `ConcaveDrop U K r β₀` with `r < 1` gives T3. `ConcaveDrop`: for `β ≥ β₀` some `L ≤ K ξ` has `D(L) ≤ U`, `D(2L) ≤ r D(L)`, and concavity from `L` on |
| `seed_iff_drop` | every group: if concavity holds from `L₀ ≥ 256` on, a seed exists iff `D` vanishes or drops at one doubling from `L₀` on |
| `z2_not_concaveDrop` | ℤ₂, `β ≥ 1`: concavity from `L₀ ≥ 256` on forbids every drop from there on |
| `concave_not_add` | two positive log-concave sequences tending to 0 whose sum is not log-concave above 0.058 |
| `step_add` | a bound `u(k+1) ≤ Φ(u k)` with `Φ` superadditive is kept by sums |

Assumes: `ConcaveDrop` (open) in the first; concavity in the second and third.

### Kill tests

| Theory | Step that fails |
|---|---|
| U(1), 4D, weak coupling | concavity. `D → D_∞ > 0` from above, `D - D_∞ ≈ c/L²`, `c > 0`, so there are drops and the ratio is above 1 (paper, `C(L)/3` of Track OS) |
| ℤ₂, `β ≥ 1` | concavity or the drop (Lean) |
| SU(2), 5D | concavity on small boxes, where lattice errors make `D` drop; later there is no drop, `D` grows like `(9/4) log L` (paper) |
| Short time extent | the drop. With the time side fixed, `D` grows like the spatial volume (paper) |
| Conformal window | concavity: `D` falls, then levels off at `D* > 0` (paper). Same pattern computed in 3D O(N), `N = ∞`, at the critical point: `D = 1.239, 1.095, 1.067, 1.060, 1.058`, ratios `1.102, 1.020, 1.005` |
| Stacking | concavity, although the gap is there. **So concavity is stronger than the gap** |

### Attack

- **Fixed `L₀`, `β → ∞`: false** (paper, from Track OS's expansion). `D ≈ (3/2) log β`, and the sign is that of `C(L) + C(4L) - 2C(2L)`:
  `-13.0, +3.7, +4.8, +2.7, +0.42, +0.09` at `L = 1, 2, 3, 4, 8, 16`. It can hold only for `L` above a multiple of `β`, where the running beats `1/L²`.
  T3 needs it from a physical length on, so this does no harm.
- **2D gauge theory, exact** (SU(2) and U(1), heat-kernel weight): holds at every area scanned.
- **2D O(N), `N = ∞`, exact**, asymptotically free with a gap: holds from a cutoff length on (last failure at `L = 0` to 6 for `β = 0.6` to 1.4). Below that it fails, up to
  ratio 1.04, as predicted.
- **2D O(3), Monte Carlo**: not refuted. Triple (4, 8, 16): ratio 0.475(53), 0.849(30), 0.999(26) at `β = 1.3, 1.5, 1.7`. Triple (2, 4, 8): 0.811(14), 1.016(13), 1.057(12). The excess at
  `β = 1.7`, `L = 2` is five sigma and looks like the cutoff failure seen at `N = ∞`; the last value at `L = 4` decides nothing. Statistical errors only; the error of the
  `β` integration was not estimated. No run in the scaling window at `L ≥ 8`.
- **Infinitesimal form: false for SU(2) in a spectral model.** With rough known masses, `D` is a flux part `~ e^(-2σL²)` plus a glueball part `~ e^(-mL)`. The second takes over
  near `L√σ = 2.2`, and there `d² log D / d(log L)² > 0` (up to +7). `D` is about 0.002 to 0.013 there, below the threshold. The doubling form has ratios below 0.07 for `L√σ` from 1 to 1.6.
  This is stacking inside one theory: the sectors have different rates.
- **Stacked O(N) copies** (`β = 0.5` and `1.2`, `N = ∞`): ratio 1.11 and 1.03 at `L = 8, 16`; at `L = 8` and above each copy alone is below 1. Also 1.05 and 1.10 for two other pairs.
- 4D SU(2) itself: Track BD's data are too noisy at `L = 8`. At `β = 2.5` the lemma would ask for `D(8) ≤ 4.9`.

### Why I would not fund it

It is stronger than what is needed, it fails for a gapped product theory, and so its proof must use that SU(2) theory has a *single* scale. I know no inequality
that says that. A step bound `D(2L) ≤ Φ(D(L))` with `Φ` superadditive survives stacking, but that is Track BH's `NFP`/`Descent`, and plateaus still have to be excluded by hand.

## The common obstruction

Every candidate uses one of two kinds of input, and each kind is met by a theory without the conclusion.
1. **Structure** (group, dimension, positivity, locality, centre): shared by the nonlinear actions, by stacking, and by light matter.
2. **Weak coupling data** (asymptotic freedom, two-loop length, small boxes): shared by the conformal window and by light matter.

What separates pure SU(2) from all of them is quantitative: the running has no plateau at coupling of order one, for this weight. That is a fact about numbers, not a
symmetry or a positivity. So a proof needs renormalization group control down to a coupling of order one, and then a verified computation there. The second half is
Track CR's `LimitGap`. This is a judgement, not a theorem; it does not exclude a structural idea nobody has had.

## Next

- If anyone measures `D` or a flow coupling at `L, 2L, 4L` anyway (Track NB), read off the ratio. A value above 1 in the scaling window would kill the lemma.
- Use kill test 1 on `LimitGap`: any proof has to use that the limit weights are not strongly nonlinear.

## Credit

First-order transitions: van Enter, Shlosman; Kotecký, Shlosman. Synchronization: Abbe, Massoulié, Montanari, Sly, Srivastava; Garban, Spencer. Local gap thresholds: Knabe;
[Gosset-Mozgunov](https://arxiv.org/abs/1512.00088); [Anshu](https://arxiv.org/abs/1909.01516) (the `n⁻²` in every dimension is from memory). Entropic c-theorem: Casini, Huerta (from memory).
Fixed-box constants: Track OS. Purity: SYLforge, José Cláudio da Silva Junior. Also searched: [2611.11534](https://arxiv.org/abs/2611.11534), [2611.39042](https://arxiv.org/abs/2611.39042),
[2612.00849](https://arxiv.org/abs/2612.00849) (abstracts or excerpts); none has a new weak-coupling mechanism in infinite volume.
