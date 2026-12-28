# Track CR: weak-coupling part and crossover part of the step inequality

Status: **the split is proved, and compactness removes all uniformity from the crossover part, exactly. T3 stays open: it follows from
`Carry`, `LimitGap` and `TwoSpacing`, all three open.** The hoped-for gain is only partial: the step input is about weak weights, but on
boxes in the infrared, so it still contains confinement.

Files, in import order: `YangMills/TrackCR/{Compact,Stop,Split}.lean`; numerics `num/limits.rs`, output `num/limits.txt`.
Axioms: `propext`, `Classical.choice`, `Quot.sound`.

Notation: `f_n = decW su2 b β n`; width = the least `κ` with `Curv torusSU2 f κ`; `N = stop b κ* β` the first `n ≥ 1` with width at most `κ*`;
`D(f, L) = defectW su2 f L`.

## Final theorem

`su2ScalingSeed_of_split` (`Split.lean:236`): for any `b ≥ 2`, `L₀ ≥ 8`, `κ* > 0`, `δ ≤ 0.02`, `sigmaMin b < α/4`, T3 follows from

1. **`Carry b δ L₀ κ*`** (`Split.lean:45`), OPEN. For every `J` there is `J'` such that for large `β`, for `n < N` and
   `N ≤ n + m + 1 ≤ N + J + J'`: if `D(f_(n+1), b^m L₀) ≤ δ` then `D(f_n, b^(m+1+k_n) L₀) ≤ δ`, with `Σ k_n ≤ J'`.
2. **`LimitGap b δ L₀ κ*`** (`Stop.lean:139`), OPEN. Each limit weight `g` has some `j` with `D(g, b^j L₀) < δ`. No `β`, no uniformity.
3. **`TwoSpacing C α b' K`** (Track ME), OPEN.

Versions with the plain inequality `StepAbove` (`Split.lean:39`) and `∃ L₀`: `b = 2`, `α ≥ 1/8` (`:251`); `b = 3`, `α ≥ 1.52` (`:260`).

## Proved

| Statement | Where |
|---|---|
| `abs_defectW_sub_le`: `D(·, L)` is Lipschitz in `sup abs(log f - log g)`; every group, every positive continuous weight | `Compact.lean:76` |
| `log_lipschitz`: width at most `κ` gives `abs(log f(uγ(s)u⁻¹x) - log f(x)) ≤ κ(π²+1) abs(s)` | `Compact.lean:155` |
| `isCompact_wts`: class weights of width at most `κ`, nonnegative character coefficients, `abs(log f) ≤ κπ²`: compact | `Compact.lean:247` |
| `stop_le`: `N ≤ (β + h0 log(β/κ*))/c0 + 2` | `Stop.lean:51` |
| `limits_nonempty`, `isCompact_limits`: the limit weights exist and form a compact set | `Stop.lean:128`, `:132` |
| `limitGap_iff`: `LimitGap` is EQUIVALENT to: for large `β` the weight at step `N` passes, with a fixed margin, on one of finitely many boxes | `Stop.lean:155` |
| `StepAbove.enlarge`, `Carry.enlarge`: a larger `L₀` asks for less, with no loss of rate | `Split.lean:57`, `:64` |
| `StepAbove.mono`: a larger `κ*` asks for less in the step | `Split.lean:75` |
| `stepAbove_of_stepTo`, `carry_of_stepLoss`: both are weaker than Track OS's inputs | `Split.lean:90`, `:96` |
| `orbit_pass`: `Carry` and `LimitGap` give a gap for every `f_n`, `n ≤ N`, on the box `b^(N-n+i) L₀`, `i` bounded | `Split.lean:128` |
| `diag_iff`: once `f_N` passes, the instances of the step that are used are equivalent to "every `f_n` passes on `b^(N+j-n) L₀`" | `Split.lean:144` |
| `limitGap_tiny`: `LimitGap 2 0.02 8 10⁻⁹` | `Split.lean:270` |
| `u1_never_stops`: U(1), every `κ*`, every `A`: at large `β` no step `1 ≤ n ≤ Aβ` has width at most `κ*` | `Split.lean:284` |

## The steps of the idea

1. **Stopping rule.** The upper bound of Track SF is enough. **A lower bound on the flow is not needed**: if the box found is below `ξ`, purity for the
   Wilson weight enlarges it (`wilson_pass_mono`). The converse bound was therefore not proved.
   *Trap*: stopping when Track SF's bound `orb` reaches `κ*` gives a two-sided rate for free, but is useless. `orb` lags behind the true width by
   `O(log β)` steps. At `β = 64`, `b = 2`, `κ* = 3` it stops at step 273 instead of 243, where the true width is 0 to machine precision. `Terminal` is then trivial and
   the crossover is back in the step input. The stop must use the true width.
2. **Compactness.** Equicontinuity of the logarithms is enough; it follows from the width bound alone. That late orbits form one curve is not needed.
   Numerically it holds: orbits of `β = 8` and `β = 16.047`, matched in width at `κ = 2.77`, differ by `5·10⁻¹¹` in `log f`. So the limit set should be
   one arc, with widths from about `κ* - 0.26` to `κ*` (`b = 2`).
3. **One box for all.** Purity for general weights is not needed either: finitely many `j` are enough, since the step input allows any `J`. In Lean the
   spectral input (`Syl.SymSpec`) exists for the Wilson weight only. On paper it needs a positive transfer matrix, hence nonnegative character coefficients. The limit weights
   have them (they are in `Wts`); a general positive class weight need not, so the monotonicity should not be assumed there.
4. **Quantifiers close.** Fix `L₀` from the step input; the pointwise gap then gives `J`; the step input holds for every `J`, with "large `β`" depending on it. One
   caveat: `LimitGap` at `L₀` is not shown to imply `LimitGap` at `b^i L₀`; that would need purity for the limit weights. So take both at the same `L₀`.

## Use the limit weights, not all weights of width at most `κ*`

`PointGap` (`Stop.lean:143`) asks for a gap for every weight in the compact set. Paper argument that it is **false for large `κ*`**: the even weight
`exp(t cos²θ)` is in the set, with width `2t`. It is an SO(3) theory. At large `t` its Z₂ monopoles are suppressed, the flux sectors become degenerate, and the
defect should tend to `3 log 2`, as for ℤ₂. The bulk transition of the SO(3) Wilson action is near `β_A = 2.5` (from memory), which is width `8β_A/3 ≈ 6.7`.
Below that I know of no counterexample. `LimitGap` avoids the question.

## What the split does not do

By `diag_iff` the telescoping only uses the step where both boxes already pass. For `n` far below `N` the weight is weak, but the box `b^(N-n) L₀` is as large as the correlation length or larger.
So "N stops at `κ*`, hence the step is about weak coupling" is wrong. Perturbation theory on boxes below the scale of the gap, including the margin `-29.6/L²` of Track OS, is
never used. Given `LimitGap`, `StepAbove` implies a gap for every weak weight of the orbit, at the decimation scale. That is asymptotic scaling up to a power, i.e. the infrared part of T3.

U(1) satisfies `Carry` at weak coupling for an empty reason: no box passes. This is not evidence that `Carry` is free of confinement for SU(2), where boxes do pass.

## How hard is `LimitGap`?

- It is a T2-type statement for a one-parameter family of fixed weights that are not Wilson weights.
- **Proved range:** `κ* ≤ 10⁻⁹` (`limitGap_tiny`), from the trivial bound at `L₀ = 8`. `seedUpTo_su2_two_fifths` is about Wilson weights with `β ≤ 2/5` and does not apply as it stands.
  On paper, plain Dobrushin uniqueness (18 neighbours, influence at most `κπ²/2`) should cover all of `Wts κ*` for `κ* < 0.011`; redoing Track SC for the limit curve might reach 0.3 to 0.4.
- **Needed range:** Track OS's numbers put the first believable `κ*` near 3 for `b = 2` without losses (measured slack compatible with 0 at 2.5 and 2.8, wrong sign at 2.25). By Track OS's
  matching (`κ = 1.99` is Wilson `β ≈ 2.49`, spacing halved per step), `κ = 2.77` is roughly Wilson `β ≈ 3.3`, and `D ≤ 0.02` needs `L ≈ 80`. This is an estimate.
- So the distance is a factor of about 7 in the coupling with the best hope, and a box of `80 × 160³` with an error below 0.02. No rigorous method known to me comes near.
- With losses allowed, or with `b = 3`, `κ*` may be smaller. But finitely many lossy steps through the crossover and `LimitGap` are the same content under two names.
- **What makes it easier than T2:** no uniformity, one arc, any box, and any method for one weight at a time. An open neighbourhood of each solved weight comes for free (`continuous_box`).

## Controls

| Theory | Where the scheme fails |
|---|---|
| U(1) | The rate: `N` is not linear in `β`, for every `κ*` (Lean, `u1_never_stops`). For `κ*` above about 1 also `LimitGap` (Coulomb phase, paper) |
| SU(2), 5D | No stop: the width doubles per step at `b = 2`, so at large `β` it never reaches `κ*` (paper, Track OS). `stop_le` uses `ζ ≤ b²`, that is `d ≤ 4` |
| ℤ₂ | No torus, so width must be replaced by the oscillation. At large `β` the decimation stays ordered: no stop (paper). For any other sequence of weights ending at strong coupling the step fails, Lean, `β ≥ 1` (`TrackTD.z2_step_fails`) |

## Judgement

The split is clean and worth keeping: it isolates the bad region near `κ = 2` in a statement without `β`, and compactness costs nothing. It does not make the problem
easier in kind. Uniformity in `β` has moved into `Carry`, where it has to be: an infrared statement for arbitrarily weak weights. `LimitGap` is T2 at intermediate coupling, far outside every
proved range. Neither half is known to be easier than what is known to be out of reach.

## Not done

- Lower bound on the width at the stopping step (numerically at least `κ* - 0.31`). Without it Lean does not exclude that the limit weights are trivial and `LimitGap` empty.
- `SymSpec` for weights with nonnegative character coefficients. It would give purity for the limit weights and remove the caveat in step 4.
- `Carry` in any range.

## Next lemma

`SymSpec` for `ZW su2 f 1`, `f` a class weight with `Nn f`: the vendored transfer-matrix proof with `exp(-βS)` replaced by `f`.

## Credit

Decimation: Migdal, Kadanoff. Flow bound: Tracks F, BE, SF. Step inequality, losses and numerics near `κ = 2`: Tracks ME, OS. Purity: SYLforge, José Cláudio da Silva Junior,
Track X. The idea of splitting at a fixed width and using compactness came with the brief.
