# Track TA: the goal from the published theorem and one inequality

**The mass gap is not proved.** One hypothesis besides the published theorem is left, `TunedStepAlong`. It is open.

Files: `TunedAlong.lean` (SU(2)), `TunedAlongGroups.lean` (every gauge group), `third_party/ym-decimation/YangMills/TrackTD/`
(copies, checksums in `SHA256SUMS-TD`). "Lean" marks what is proved; the rest is argument on paper.

## The theorem

`su2_massGapStrong_of_tunedStepAlong` (`TunedAlong.lean:529`): `YangMillsMassGapStrongFor SU2` follows from

| Hypothesis | Says | Status |
|---|---|---|
| `published : UpstreamFullExistence` | the published existence theorem | built and accepted by Lean's kernel, see `translation/README.md` |
| `step` | for each published family there are `k₀`, `k₁`, `L₀ ≥ 2`, `M > 0`, `δ ≤ 0.058` with `TunedStepAlong k₀ k₁ M δ L₀` | **open** |

`su2_massGapStrong_of_family` (`:538`) needs both for one family only.

`TunedStepAlong` (`:278`): at every large period `p`, for infinitely many spacings `N`, for all `n + m + 1 ≤ total`,
`D(f_n, 2^(m+1) L₀) ≤ max (D(f_(n+1), 2^m L₀)) δ`. Here `D` is the box value and `f_n` the tuned weights of that `N`, `p`.

## The schedule

1. `D = denominator N`, `total = k₀ + k₁ + ⌈log₂ D⌉`. Only the number of steps sees `D`, so the block factors (odd, at least 3)
   need not be powers of 2. Rounding costs a factor 2 in the box.
2. `Pot` is Track TD's potential: the logarithm of the two-loop length plus the slack `M · Slk`.
3. The first `k₀` steps are free. Each later step lowers `Pot` by `drop = (Pot(β) - Pot(s)) / (k₁ + ⌈log₂ D⌉)`, with
   `β = beta N p` and `s = endWidth L₀`. So the last width is `s` exactly (`width_end`).
4. The passing box has side at most `2^(k₀+k₁+1) L₀ D`. This is `SeedAlongCouplings`.

| Published clause | Used for |
|---|---|
| `beta N p → ∞`, uniformly in `p` (`WilsonRegularity`) | the theorem; nothing else about the couplings |
| the slope `beta / log D → 2 oneLoop`, uniformly in `p` (`LatticeData.running`) | reachability: `drop ≤ (1 + ε) log 2` (`drop_le`), so the power is at least `4 - 0.1/κ` while `κ ≥ 50` (`zeta_along`) |

Both hold for every drift in `p` and every slow correction that the clauses allow. The factor-two window, divisibility and block sizes are not used.

**Missing clause.** None for the proof. For the inequality to be believable, `drop ≤ log 2` is needed at infinitely many `N`.
By `calibrated_iff_drop` (Lean) some `k₁` gives this if and only if the family is calibrated by the two-loop length. The published theorem
does not state that.

### Why not the couplings at coarser spacings as targets

That schedule is expected to fail for some published families. Add `(-1)^M ε_M` to the couplings, with `ε_M → 0` very slowly. The limit
should not change. A width that follows these couplings falls too fast by about `2 ε_M` at every second block. The slack must
cover that each time, so it must be at least the sum of the `ε_M`, which can diverge. Then the box is not bounded. The schedule here uses one
coupling at a time and does not see this.

## Is the inequality believable for every published family?

Only with `δ > 0` and `M ≥ 5`: on paper it is false for `δ ≤ 0`, and indirect numerics say it is false for `M ≤ 1`
(Track RT in the lattice project; `RefereeTuned.lean` here). `k₁` gives no slack at fine spacings (`margin_le_along`).

- **Slowly converging couplings: yes.** A bounded change of the couplings changes `drop` by `O(1/log D)`, which a larger `k₁` absorbs. In Lean:
  `Calibrated.shift`. The family in `Referee.md`, A1, is of this kind.
- **Couplings too strong at unit scale: yes.** Then `drop` is smaller and the margin larger.
- **Couplings too weak at unit scale, without bound: no.** The coupling clauses allow this (`exists_uncalibrated`). Then `drop > log 2` by more than
  the slack covers, and some step falls too fast. The limit should then be free, which the short-distance clause on the trace excludes. That is a
  heuristic, not a proof. If it is wrong, the hypothesis is false for that family, and only `su2_massGapStrong_of_family` is useful.
- With `drop ≤ log 2` every step has at least the margin of Track TD (`margin_along`, Lean). So the evidence in `docs/tracks/TD.md` applies.
- **Side 1** is excluded: a doubling from 1 to 2 raises the value at weak coupling (`Referee.md`, A2). From side 2 on the leading order falls.
- **Vacuity.** The hypothesis is asked only of published families. If there are none, `published` is false.

| Theory | Verdict |
|---|---|
| Any gauge group without passing boxes at its couplings | false for all constants (`not_tunedStepAlongG`, Lean) |
| U(1), ℤ₂ | so false, given the Coulomb phase and the ordered phase. Both are hypotheses here; ℤ₂ is proved in the lattice project (Track BF) |
| SU(2) in 5D | false at weak coupling: the value grows with the box (paper, Track TD) |

## Is it the seed under a new name?

Partly, and one form is.

- The proof uses only the steps with `n + m + 1 = total`. By `passes_iff_diagonal` (Lean, for `δ ≥ 0.0385`) those say exactly that **every** tuned
  weight `f_n` passes at the box `2^(total-n) L₀`. That is the seed for `n = 0` and more of the same for `n > 0`. It should not be presented as progress.
- `TunedStepAlong` asks for all `n + m + 1 ≤ total`, also for boxes far below the physical size, where both values are large. There it compares
  one weight with its own decimation on two boxes, and weak-coupling expansions can test it. I know no way to get that from the seed.
- It is stronger than the seed, not weaker. The boxes still go up to the physical size, so the infrared problem is inside it.

**What happened to calibration and comparison.** They are no longer hypotheses, but they are not gone. The inequality is expected to be true only if
the couplings are calibrated. So it contains Track TD's inequality and the calibration together. The gain is one statement about one spacing at a time.

## Other groups

`yangMillsMassGapStrong_of_tunedStepAlong` (`TunedAlongGroups.lean:272`) gives `YangMillsMassGapStrong` from `published`, the inequality
`TunedStepAlongG` for simply connected simple groups, and `LocalDecay` for the other connected ones. Both of the latter are **open**.

- Track TD's proof does not cover this: its `MaxTorus` is one circle whose conjugates cover the group, which exists only in rank one.
- Here the width is measured along all one-parameter subgroups, with speed fixed by the Wilson weight, plus a bound `κ R` on the oscillation. For
  large `R` that bound should follow from the first. This needs that one-parameter subgroups cover the group, which is not proved here and not used.
- The coupling is rescaled by `couplingScale = c₀ · 2 oneLoop`, which is 1 for SU(2) (Lean). `51/121` is the same for all simple groups.
- `dropG_le` is the slope statement for every group. The bound on the power (`zeta_along`) is proved for SU(2) only.

## Limits

- No case of the inequality is proved here, and there are no new numerics.
- Whether `Realizes` implies calibration is open.
- The new modules are not imported in `MassGap.lean` or `Audit.lean`, since this track edits no existing file.
- The copies are from uncommitted files of Track TD, taken on 2026-12-28. `Tune.lean` is identical; `Budget.lean` and `Main.lean` are excerpts, described in
  their headers. SHA-256 of the originals: `Budget` `be360542…`, `Main` `790c74ac…`, `Tune` `8022c6e0…`.

## Credit

Tuned step, potential and margins: Track TD. Reduction from the seed: Tracks CG and CC. Side 1 and slow couplings: the referee report.
