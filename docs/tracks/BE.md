# Track BE: the hierarchical model separates SU(2) from U(1)

Status: goals 1 and 2 are proved for `TrackF.mkFlow`, with no unproved input. Nothing here controls the real
4D theory. Axioms: `propext`, `Classical.choice`, `Quot.sound`. Files: `YangMills/TrackBE/`.

## Proved: SU(2) (`d ≤ 4`, `b ≥ 2`)

`coup f` is the least `κ` with `Curv torusSU2 f κ` (second differences of `log f` at least `-κ s²`).
It is at most `β` for the Wilson weight.

| Statement | Where |
|---|---|
| `mkStep_curv`: one step maps `κ` to `next b κ = κ - 3κ/(120 + 80 b² κ)`, for class functions | `Conv.lean` |
| `coup_step`: the same for `coup` | `Linear.lean` |
| `inv_step`: `1/κ_new ≥ 1/κ + 3/(κ(120 + 80 b² κ))` | `Real.lean` |
| `su2_linear_steps`: `abs (log f_n) ≤ ε` for all `n ≥ (40 + 80b²/3) β + 80b²/3 + 40 log(π²/ε)`, `n ≥ 1` | `Linear.lean` |
| `su2_scale`: a scale `b^n ≤ C exp(c β)` works, `c = (40 + 80b²/3) log b` (about 101.7 at `b = 2`) | `Linear.lean` |
| `hier_uv`: `coup f_n ≤ U` for all `n ≥ (40 + 80b²/3) β + 80b²/3 + 40 log(1/U)` | `Linear.lean` |
| `hier_nfp`: `coup f ≥ u₀ > 0` gives `coup (Φ f) ≤ coup f - 3u₀/(120 + 80b²u₀)`; no upper limit on `coup f`, any class function | `Linear.lean` |

**Form of the inequality.** The request was `1/β_{n+1} ≥ 1/β_n + c`. We prove `β_{n+1} ≤ β_n - c` at large
`β`, `c = 3/(80b²)`, which is `1/β_{n+1} ≥ 1/β_n + c/β_n²`. The requested form with a constant `c` would
reach strong coupling in at most `1/c` steps from every `β`. That contradicts Track U's numerics (about
`4β` steps), so it should be false. We have not proved a linear lower bound on the SU(2) step count.

Proof of the step:
1. `arccos_sq_second_diff` (`Angle.lean`): along a rotation at `x`, the second difference of the squared
   class angle is at most `2s²(1 - |x₁₀|²/3)`. Flat space gives `2s²`. This is the curvature of `S³`.
2. `refined_group` (`Gain.lean`): so a class function has the better constant `κ(1 - |x₁₀|²/3)` at `x`.
3. `spread` (`Gain.lean`): a weight with constant `K` has mean `|x₁₀|² ≥ 3/(20(2 + K))`. It cannot
   concentrate on the maximal torus, where the gain vanishes.
4. `conv_gain` (`Conv.lean`): Track F's Jensen argument with 2 and 3 gains the factor `1 - 1/(20(2 + κ₁ + κ₂))`.

## Proved: U(1) (`b = 2`, `d = 4` only)

`Dual τ f`: the Fourier coefficients are positive, summable, and `c(k+1)c(k-1) ≥ e^{-τ} c(k)²`.

| Statement | Where |
|---|---|
| `overlap`, `LC.conv`: convolution on `ℤ` maps `τ` to `τ/2` up to `e^{-4/τ}`, for `τ ≤ 10⁻⁹` | `Lattice.lean` |
| `bes_turan`: `I_{k+1}(2h) I_{k-1}(2h) ≥ (1 - 2/h) I_k(2h)²`, `h ≥ 1` | `Bessel.lean` |
| `u1_step`: one step maps `τ` to at most `τ + 12 e^{-4/τ}` | `Slow.lean` |
| `u1_slow`: for `β ≥ 2·10¹⁰` and `n ≤ e^{β/5}`, `abs (log f_n) ≥ (1/2) log(β/16)` somewhere | `Slow.lean` |
| `su2_u1_separation`: for `β ≥ 2·10¹⁰`, SU(2) has `abs (log f_n) ≤ 1` for all `n ≥ 147β + 200`; U(1) has `abs (log f_n) ≥ 10` somewhere for every `n ≤ e^{β/5}` | `Slow.lean` |

The Gaussian is a fixed point of the 4D step. The error `e^{-4/τ}` comes from the discreteness of the dual group
(Poisson summation, `theta_small` in `Theta.lean`). `2·10¹⁰` is an artefact of crude constants.

## The real theory

- `seed_exp_of_comparison` (`Real.lean`) **assumes** `LinearComparison b A B`: Track F's comparison for SU(2) at
  one `n` with `threshold b β ≤ n ≤ Aβ + B`. It gives the SU(2) seed at some `L ≤ C exp(A log b · β)`, for all
  `β ≥ 0`: T2 with a rate. It does not give T3. T3 needs the exponent `3π²/11 ≈ 2.69`; our threshold forces
  `A log b ≥ 101.7` at `b = 2`. Even Track U's numerical rate (`2.8`) is not `2.69`.
- **U(1).** Track F's comparison allows any large `n`, and for U(1) it would give a seed at every coupling, which
  is expected to fail in the Coulomb phase (no proof here). At `n ≤ Aβ + B` the U(1) decimated weight is still
  weakly coupled (`u1_slow`), so the comparison there gives no seed and does not conflict with a Coulomb phase.
  So at the linear rate it could hold for SU(2) without the U(1) objection. For U(1) at that rate it is
  uninformative; we have no argument that it is false. The version that forces a small decimated defect needs
  more than `e^{β/5}` steps for U(1), and there it is expected to be false. We have no evidence that the SU(2) one is true.

## For Track BH: the inequality to look for

In the model UV and NFP are one inequality, `coup_step`, integrated by `pot_next`: `pot b κ = 40 log κ +
(80/3) b² κ` falls by at least 1 per step. `uv_of_potential` (`Real.lean`) is the real-theory form. Given `V β L` with

- `V β L₀ ≤ log₂(twoLoopLength β) + C`,
- `V β (2L) ≤ V β L - 1` while `defect β L > U`,
- `V β L ≥ 0` while `defect β L > U`,

it proves `TrackBH.UV U K β₀`, written out (TrackBH is not imported), with `K = 2 L₀ 2^C`. It also assumes
`twoLoopLength β > 0` and `log₂(twoLoopLength β) + C ≥ 0` for `β ≥ β₀`. All are explicit hypotheses. `V` may be
the number of doublings left, so the statement is a reformulation: the content is a `V` with a provable step.

The analogue of step 2-4 above is a coercive bound: the blocked action's Hessian lower bound improves by a
relative amount `c/β` per doubling, with `c > 0` from the commutator term and `c = 0` for abelian groups. For T3
the constant must be exact: `β` must fall by `11 log 2/(3π²) ≈ 0.258` per doubling to leading order. A smaller proved
drop gives only an exponential scale with the wrong exponent. The model's proof loses a factor of about 27 to 43
(`3/320` per step at `b = 2`, against 0.258, or Track U's 0.25 to 0.4).

What does not carry over: real blocking makes multi-plaquette terms, so there is no single `κ`, and
`spread` uses that the weight is a function on one copy of the group.

## Literature

Read at abstract level only, so our proofs have not been compared with these.
- Müller-Schiemann, CMP 97 (1985) 605: convergence of the iterations. CMP 110 (1987) 261: continuum limit of the
  hierarchical 4D SU(2) model, with asymptotic freedom and positive string tension. This very likely contains a
  sharper form of goal 1, so we claim no novelty for the result, only the Lean proof.
- Ito, CMP 95 (1984) 247; PRL 55 (1985) 558 (confinement in the hierarchical 4D models); PRL 58 (1987) 439
  (origin of asymptotic freedom, 2D O(N)).
- Ito-Seiler, arXiv:0711.4930, section 4 (text read): the recursion does not distinguish the groups, but "the velocities
  of the convergences" are "very different". They give no rate or proof there.
- Gawedzki-Kupiainen, CMP 106 (1986) 533: hierarchical O(N) sigma model. Seen as a citation only.

## Unfinished

The sharp SU(2) constant; a linear lower bound for SU(2); U(1) for general `b` and moderate `β`.

## Next lemma

The sharp asymptotic drop of `coup` per step. The losses are the constant `1/3` at step 1 and the crude `spread`.
