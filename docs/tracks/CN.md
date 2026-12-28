# Track CN: two-sided control of the decimated SU(2) weights

Status: **one two-sided bound is proved, and it moves the strong-coupling end of the step from width `1/50` to `1/14`** (Lean, any fixed width
below `1/13` with a larger box). **The two-sided cone that would play the role of LN.md's is not kept by the step** (computed). The
crossover and weak coupling are untouched. The mass gap is not proved.

Files: `YangMills/TrackCN/{Osc,Square,Fix,Main}.lean`; `num/{orbit,closed,shape,coef}.py`, output `num/results.txt`. `κ` is the width (`Curv`).

## Proved [Lean; axioms `propext`, `Classical.choice`, `Quot.sound`]

| Statement | Where |
|---|---|
| `nn_convPow_odd`: an even number of convolution factors gives nonnegative character coefficients, for every continuous class function | `Square` |
| `orbit_nn`: every weight of the tuned orbit (real powers) has nonnegative coefficients | `Square` |
| `drop_le`: nonnegative coefficients and width `κ` give `(1 - 2κ) f(1) ≤ f ≤ f(1)` on the whole group | `Osc` |
| `Fh_bound_fix`: Track C's gauge fixing (`12 tanh β < 1`) for every class potential `0 ≤ h ≤ 2`, every group | `Fix` |
| `defect_14`: width at most `1/14` gives defect at most `10⁻³` on every box `L ≥ 1024` | `Main` |
| `defect_small_13`: for each `κ < 1/13` and `δ > 0` one box size serves all such weights | `Main` |
| `su2ScalingSeed_of_tunedStepAbove_14`: T3 from ES's `TunedStepAbove` with `w ≤ 1/14`. That hypothesis is **open** | `Main` |

**Why it works.** Positivity is the other side. The curvature at the identity is a sum over characters with nonnegative weights, and each nontrivial
character contributes at least as much curvature as half its largest drop. So `κ` bounds the whole drop, by `2κ` and not `κπ²/2`. The constant 2 is
attained by `1 + a cos θ` [paper]. With `β = -½ log(1-2κ)` one has `tanh β = κ/(1-κ)`, and `12 tanh β < 1` is exactly `κ < 1/13`.

**What it is worth.** Little for the number of steps: the last widths fall like `κ⁴`, and only 1 of 13 computed orbits has a weight between `1/50` and
`1/14`. ES.md guessed that a gap up to `1/16` would remove RT's reason for `δ > 0`, to leading order. The width is now reached, but the bound
at `L = 1024` is `10⁻³`, not 0, and RT's bad source widths go up to `0.13`. So `δ > 0` stays.

## Candidates for an invariant [computed]

Notation: `v = log f` as a function of `x = cos θ`, `r = -v''/v'`, `g(θ) = (1 - θ cot θ)/(θ sin θ)`. Wilson has `r = 0`, the Gaussian `exp(-θ²/2t)` has `r = g`.
Thirteen orbits: Wilson at 0.5, 2, 8, 24, heat kernel, and five nonlinear starts; `b = 2` and 3; one tuned. The tuned one uses `ζ = 4 - 0.6/κ`, not TD's rule.

| Candidate | On all orbits | Kept by the operations separately? |
|---|---|---|
| I1: `log f` concave in `cos θ` (`r ≥ 0`) | entered, never lost | **no**: `f * g` breaks it |
| I2: `log f` convex in `θ²` (`r ≤ g`) | entered, never lost | powers: yes, trivially. Convolution: no failure in 1,267 random pairs from its own class. **No proof** |
| I1 and I2 together | entered, never lost | **no**: 59 of 1,268 pairs fail (5 rechecked, all stay); the full step fails too |
| I3: `c_n` log-concave in `n` | entered, never lost | convolution: yes. Powers: **no** (all `c_n` equal is a counterexample) |
| I4: `log c_n` against the heat kernel (`-log c_n/(n²-1)` falls) | entered, never lost | convolution: yes. Powers: a stronger form, `log c_n` convex in `n²`, fails |
| I5: `(Δf)/f` increasing in `θ` | entered, never lost | not tested |

- Failure of the full step on the cone I1 and I2: `r` = 0 up to `θ = 0.84` and `g` beyond, width 0.05. After one step the minimum of `r` is `-1.2·10⁻⁴`, at width
  `10⁻⁴`, the same on both grids. 1,349 members, 5 failures, 4 rechecked on the finer grid: two at small width stay, two at width 19 were grid errors.
- So every candidate holds on the orbits, but the ones tested as a class are not closed, except perhaps I2. A true invariant must be narrower than the cone, or allow an error at small width.
- **I2 is the one to try next.** It is the side that `Curv` does not give. I have no proof, also not for radial functions on `ℝ³`: scaling the integration variable leaves a
  factor `s^(3/2)` with the wrong sign.

## The consequences asked for

**(a) Late weights against Wilson.** The best Wilson weight of the same width differs from `log f_n` by at most `0.89 κ²` in sup norm for `κ < 0.8` [computed], for example 0.013 at
`κ = 0.12` and 0.37 at `κ = 0.68`. This does not bring in Tracks D to BK (`β ≤ 0.55`): they use that the energy is linear in each link, and none is stated with an error term.
The limit rises to `1/14` by the route above, without them.

**(b) One-parameter description, widths 0.5 to 5.** After five steps `log f_n` is the logarithm of the heat kernel of the same width up to `0.014` in sup norm, from four starts [computed]. Not proved.
Between orbits at equal width the difference is at most `2.5·10⁻³` for `κ` from 1 to 6.6. That is larger than TN's figure, which compares orbits of one tuning in rms.
(For `κ > 5` the part of the group with `f < 10⁻¹² f(1)` is left out. Below `κ` about 0.3 the comparison between orbits is invalid, because the power is capped at 8.)

**(c) Cost in the defect.** A sup-norm error `ε` in `log f` changes `D(L)` by at most `192 L⁴ ε` [paper]. At `L = 8` this is `7.9·10⁵ ε`: about `10⁴` for the heat kernel, `2·10³` for the difference between
orbits. To lose only 0.01 one needs `ε ≤ 1.3·10⁻⁸`. To first order the cost is the sum over plaquettes of the *difference of the means of the error on the two boxes*, which is small
only if the boxes already agree, that is, given decay. **So closeness of weights does not replace the reduction to one coupling, which is what LN.md says is missing.**

## Does it use SU(2)?

No. `Fix` is proved for every group. For U(1) the same two facts hold on paper: even convolution powers have nonnegative Fourier coefficients, and
`Σ a_n n² ≥ Σ a_n`. So this is a statement about weights at strong coupling, true for U(1) as well, and it cannot give a gap at weak coupling. The kill tests do not apply: no mechanism
for the crossover is claimed. I2 has a U(1) form too, where the Gaussian is the edge.

## Not done

A proof of I2; any two-sided bound on `(log f)''` itself; TD's exact tuning; an interval check of the numerics.

Credit: `Fix.lean` adapts Tracks C and ES, which follow the vendor files `Dob*` (MIT, José Cláudio da Silva Junior).
