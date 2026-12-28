# Track BD: the scale bound, and D(β, L) against D(β, 2L)

## Test criterion for step scaling (recorded 2026-12-28 00:41, before any D(β, L) was computed)

What had been seen by then: the notes of Track Z (`∂_β D` for SU(2) at `L → 2L` = 1 → 2, 2 → 4,
200 or fewer independent sweeps per point), and our own `∂_β D(β, 2)` at 19 couplings plus one point
at `L = 3`. No integrated `D` and no pair `(D(β, L), D(β, 2L))` from this code.

Pairs: `(2, 4)`, `(3, 6)`, `(4, 8)`. The last two decide; `(2, 4)` is reported only.
Window: `0.058 ≤ D(β, L) ≤ U`, with `U = 3` fixed as the primary choice, and `U = 10` reported too.
`Δ = D(β, L) − D(β, 2L)`, `σ` its statistical error (the errors along one curve are correlated in β).

- **Against step scaling for SU(2)**: `Δ ≤ −3σ` at some β in the window for both `(3, 6)` and
  `(4, 8)`, still there after a second seed with more statistics.
- **Warning**: the same for one of the two pairs only, or `Δ/D(β, L)` falling towards 0 at fixed
  `D(β, L)` from `(3, 6)` to `(4, 8)` by more than 3σ. Reported as unfavourable.
- **Consistent with it**: `Δ ≥ 3σ` at every measured β in the window for both pairs. This is not
  evidence about `L ≥ 256`.
- **Inconclusive**: anything else, including errors too large to separate `Δ` from 0.

The method must also detect failures where they are expected: ℤ₂ near β = 0.44, where `D → log 8`
at every `L` above the transition, and U(1) near β = 1.01. If it does not, an SU(2) pass means little.
Every pair measured is reported.

Validation required first: exact ℤ₂ on `2⁴` (`num/exact_z2.rs`); ℤ₂ `D(β, L) → 3 log 2` for large β after integrating
through the transition; small-β character expansion; agreement with the independent scalar code.
