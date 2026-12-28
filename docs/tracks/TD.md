# Track TD: a tuned decimation that needs no comparison of spacings

Status: **T3 follows from one open inequality, `TunedStep`, with nothing else assumed** (`YangMills/TrackTD/Main.lean:248`). `TunedStep`
is not proved. The flow is proved, for every slack `M > 0`, every number `k₀` of free steps and every box `L₀ ≥ 8`.

Files, in import order: `YangMills/TrackTD/{Budget,Tune,Main}.lean`; numerics `num/`. `scripts/audit TrackTD`: 128 declarations,
axioms only `propext`, `Classical.choice`, `Quot.sound`. Notation: `c₀ = 3π²/11`, `ξ` the two-loop length, `κ` the width (log-curvature)
of a weight, `Psi κ = c₀ κ - (51/121) log(1+κ)`, which is `log ξ` up to a constant.

## The scheme

1. Step: `f → (f^ζ)^{*4}`, normalized, with a real power `ζ`. `ζ = 4` is Migdal-Kadanoff.
2. Target width `κ'` from `Pot κ' = Pot κ - log 2`, where `Pot = Psi + M · Slk` and
   `Slk = log(κ/(1+κ)) - 1/log(3+κ) + log(1+κ)/log(3+β) + κ/(1+β)`. `Slk` is increasing and at most 2 for `κ ≤ β`.
3. `ζ` is the largest power `≤ 8` whose OUTPUT has width at most `κ'`.
4. The first `k₀` steps are free: the target width stays at `β`.

Tuning on the output is what makes the flow provable. A formula `ζ = 4 - x/κ - y/κ²` with Track SF's one-sided bound would need `y` large enough
to beat a loss of `β^6.5`. The weight would then fall faster than the true coupling and the step inequality would be false at order `1/κ`. With
the output as the criterion the bound on the width is exact by construction, and no two-sided estimate is needed.

## The trade-off (exact)

Margin of a step `κ → κ'`: `log 2 - (Psi κ - Psi κ')`, the doubling minus the true change of `log ξ`.
- The margins add up to `N log 2 - (Psi β - Psi κ_N)` (`margin_sum`). So `2^N ≤ K ξ` holds with some `K` exactly when the total margin is bounded, and `log K`
  is the budget. Necessary for every scheme: `budget_necessary`.
- Against the one-loop rate the step must be FASTER by `0.040/κ` (drop `0.2575 + 0.040/κ`; the `β^(-51/121)` factor). Against the true theory the margin
  must be summable. A margin `ω/κ` with fixed `ω > 0` at every scale is impossible: `ω ≤ const/log β` (`minimax`).
- The scheme has margin at least `log 2 · q/(1+q)`, `q = M g/c₀`,
  `g = 1/(κ(1+κ)) + 1/((3+κ) log²(3+κ)) + 1/((1+κ) log(3+β)) + 1/(1+β)` (`margin_ge`, `orbit_margin`).
  - `κ ≪ √M`, down to `κ ≈ 0.40`: close to 100%. The step inequality is then close to plain monotonicity of the defect in `L`.
    Below `0.40` the cap `ζ ≤ 8` binds and the weight falls like `κ⁴`, whatever `M` is (Track RT, `tune_close`). Harmless for `δ > 0`.
  - `κ` of order `β`: about `0.26 M/β`, so order `1/κ`.
  - in between: `0.26 M/(κ log β)`, the best possible order by `minimax`, or `0.26 M/(κ log²κ)` where that is larger.
- `M` is free. It costs a factor `e^(3M) w^(-M)` in `K`, `w = endWidth L₀` the final width (about `5·10⁻⁹` at `L₀ = 8`). T3 does not see it.

## Proved

| Statement | Where |
|---|---|
| `su2ScalingSeed_of_tunedStep`: `TunedStep` for SU(2) gives T3 | `Main.lean:248` |
| `scaling_of_tunedStep`: the same for every group with a covering torus | `Main.lean:225` |
| `orbit_curv`, `orbit_end`: width at most the target at each step; the last weight passes on the box `L₀` | `Main.lean:116`, `:150` |
| `two_pow_steps_le`: `2^N ≤ K ξ(β)`, explicit `K`, with the factor `β^(-51/121)` | `Main.lean:175` |
| `orbit_margin`: margin of every step after the free ones | `Main.lean:262` |
| `orbit_zeta_ge`: for `κ ≥ 50` the power is at least `4 - 0.1/κ` (from Track SF's sharp step at real powers) | `Main.lean:269` |
| `zeta_ge`: `ζ ≥ 4 - (4(κ-κ')-1)/κ - 7/(3κ²)`; at the one-loop drop this is `4 - 0.030/κ` | `Tune.lean:191` |
| `margin_sum`, `budget_necessary`, `minimax`, `margin_ge` | `Budget.lean:94`, `:101`, `:115`, `:293` |
| `u1_not_tunedStep`: `TunedStep` is false for U(1) if U(1) has no seed at arbitrarily large `β` | `Main.lean:311` |
| `step_fails_of_noSeed`, `z2_step_fails`: without a seed, every sequence of weights from Wilson to strong coupling breaks the inequality; ℤ₂ at every `β ≥ 1` | `Main.lean:318`, `:327` |

**Exceptional steps.** `k₀` free steps cost a factor `2^(k₀)` in the box, included in the theorem. They cover the change from Wilson to heat-kernel shape. On
paper this change helps the inequality: at equal curvature the heat-kernel weight has the longer length, by `c₀ · 5/12 = 1.12` in the logarithm (a
factor 3.1), and the quartic term dies like `16^(-n)`.

## Assumes

- **`TunedStep G T k₀ M δ L₀`** (`Main.lean:66`), open for SU(2): for large `β` and `n + m + 1 ≤ N(β)`,
  `D(f_n, 2^(m+1) L₀) ≤ max (D(f_(n+1), 2^m L₀)) δ`. One choice of `k₀`, `M`, `L₀ ≥ 8`, `δ ≤ 0.0385` is enough.
- `u1_not_tunedStep` takes the U(1) Coulomb phase as a hypothesis.

## Is it the target in disguise?

No proof that it is not. In this sense it is a one-scale statement: each instance (`StepAt`, `Main.lean:62`) has one weight, one target width and two boxes
of ratio 2, and does not mention `β` except through the slack, nor `ξ`. T3 is only the telescoped case `n = 0`. I see no way to get `TunedStep` back
from T3, which says nothing about small boxes or about the weights `f_n`. But the boxes go up to the correlation length, so the infrared problem is inside it, and by
`budget_necessary` the true length must be known to a bounded factor. The content of `Carry` has moved into the step; it has not gone away.

## Controls

| Theory | Verdict |
|---|---|
| ℤ₂ | violated, Lean, `β ≥ 1`, for every sequence of weights |
| U(1) | violated, Lean, given the Coulomb phase. On paper it fails already at weak coupling: `D_f(2L) - D_g(L) = 0.386/κ - 9.9/L²` up to higher orders, positive for `L > 5.1 √κ` |
| SU(2) in 5D | violated, paper: at large `β` the difference tends to `C₅(2L) - C₅(L)`, which is `+0.62` at `L = 12` and tends to `(9/4) log 2` |
| SU(2) in 4D, large `β` | `-(3/2) margin/(c₀ κ) - 29.7/L²` up to higher orders (paper): both terms have the right sign. The lattice errors help at every `L ≥ 2` |

The constants `9.9`, `29.7` and `C₅` are from Track OS's exact fixed-box program (`TrackOS/num/fixed_box.rs`), rerun. The scheme itself does not see the group: the flow
ends at strong coupling for U(1) too. The group enters through the inequality, and through the size of the tuning: `4 - 0.03/κ` for SU(2), `4 - 1.03/κ` for U(1).

## Numerics (evidence only)

`num/flow.rs`:
- With `M = 0` the box is `2^n = ξ · e^(-1.2 to -1.7)` at `κ < 1`, for `β = 8` to `96`: no growth. One-loop tuning alone leaves a growth like `β^0.25` (Track TS).
- `(ζ - 4) κ` is between `-0.031` and `-0.057` after the first five steps, as `zeta_ge` predicts.
- The width at `θ = 0` equals the target and is the largest second derivative on the group to `4·10⁻⁵`. So the bound on the width is attained for `κ ≥ 1`; `flow.rs` did not test below that.
- Margins in the logarithm of the length (`M = 5`, `β = 32`): `0.051` at `κ = 32`, `0.063` at 18, `0.091` at 9.6, `0.166` at 4.3. Plain Migdal-Kadanoff has `0.022` to `0.030` there.

`num/mismatch.sh`, `mismatch.py` (gradient-flow coupling, one tuned step at `N = 6` against no step at `N = 12`, `c = 0.3`). A proxy for the scale, not the defect. The sign needed is
negative; units are the logarithm of the length; statistical errors only:

| κ | `M = 0`, plaquette / clover | `M = 5` | `M = 20` |
|---|---|---|---|
| 4.80 | -0.116(23) / +0.121(36) | -0.168(23) / +0.055(36) | -0.297(24) / -0.125(38) |
| 3.79 | -0.104(23) / +0.037(31) | -0.211(23) / -0.096(31) | -0.366(24) / -0.293(32) |
| 2.77 | -0.038(15) / +0.033(18) | -0.213(15) / -0.164(18) | -0.423(15) / -0.392(18) |

The two definitions of the coupling differ by lattice errors of up to 0.24. So `M = 0`, and with it plain Migdal-Kadanoff (0.03 lower), is undecided. `M = 20` has the right sign for both; `M = 5`
does for `κ ≤ 3.8`. At `N = 4` against 8 the clover values are positive in more cases: the lattice errors there are larger than the signal. The defect itself at `L ≥ 8` was not simulated.

## More or less plausible than `OneStep` plus `Carry`?

- **Plausible: about the same or slightly more, as one statement against two.** The margin at `κ` of order one is as large as we like, where `OneStep` has a fixed 3 to 5% and is most in
  doubt. In the bulk at `β → ∞` it is smaller than that of `OneStep`: about `0.26 M/(κ log β)` against `0.0202 + 0.06/κ` in the logarithm of the length. There it relies on two-loop perturbation theory
  with errors `O(1/κ²)` per step, which the margin beats for large `κ`. I know of no control that refutes it for SU(2).
- **Provable: less.** A proof of `OneStep` might be soft, with 3% to spare. A proof of `TunedStep` must follow the true coupling to two loops, uniformly in the box, with a total error that is bounded
  over all scales. No known method does this for a ratio of partition functions. In exchange `Carry` is not needed; given `OneStep`, `Carry` is equivalent to T3.
- So `TunedStep` is the better statement of what has to be true, and `OneStep` the better first target for a proof.

## Failed or not done

- No proof of `TunedStep` in any range. (Track OS has the strong-coupling end for the usual flow; not repeated here.)
- That the tuned width is attained (no overshoot) is numerical. In Lean only `width ≤ target` is proved.
- The 5D and weak-coupling lines above are paper arguments.
- `TunedStep` for one `M` is not shown to imply it for a larger `M`: the weights differ.

## Next lemma

The weak-coupling expansion of `D_f(2L) - D_g(L)` at fixed `L` for SU(2), with a rigorous remainder: leading term `-29.7/L²`. It would prove `TunedStep` for `n` and `m` bounded and `β → ∞`,
and it is the same for `OneStep`.

## Credit

Sharp step: Track SF, after F and BE. Orbit reduction: Track TS. Fixed-box constants and the gradient-flow program: Track OS. Purity test at side 8: Track ME. ℤ₂: Track BF.
