# Track VW: the step inequality on boxes up to a power of `β`

Status: DONE for the goal of the track. The step inequality holds on boxes up to a power of `β`, with no hypothesis [Lean].
`ValleyLaw` itself is not proved and is no longer needed. This is weak coupling, far below the correlation length. It says
nothing about the infrared part, and the mass gap is not proved.

## Result

`step_beta_two` (`YangMills/TrackVW/Main.lean:612`) and `step_beta_three` (`Main.lean:605`) [Lean]. For `b = 2` or `3` and each `L₀ ≥ 8`
there is `c > 0` such that for all large `β` and all `n, m ≤ c log β`:

    defectW su2 (decW su2 b β n) (b^(m+1) L₀) < defectW su2 (decW su2 b β (n+1)) (b^m L₀).

The general form is `step_beta` (`Main.lean:491`): `b ≥ 2`, `L₀ ≥ 4` and `Gap b L₀`. The largest box is `L₀ b^(c log β) = L₀ β^(c log b)`.
The constant is small: `c log b ≤ 1/1600`. "Large `β`" is not explicit and may depend on `b` and `L₀`.

## Is `ValleyLaw` true as stated?

Probably, but this is only argued [paper], not proved. It asks for more than the step needs: an error `β^(-a)`, the full
asymptotics of the zero-mode integral (the constants `l₁, l₂, t₁, t₂`) and a function `u(β, n)`. The step needs only this:

- Cut the constant modes at `|h| < s`, `s = (1024 Q³)⁻¹`, with the SAME `Q = 2^31 (bL)^8` for the boxes `L` and `bL`. The core integral
  `Jc N β s` depends only on the shape of the box, so it cancels between the two. Only `Jc ≥ c log β / β³` is used.
- Outside the core, the one-loop weights of the two boxes differ by at most `K/L²` (`rho_compare`, VL). Relative to the core this is
  `K/(L² log β)`, which is below the gap `1/(20 L²)`.
- Every other error is a constant over `Q`. The two defects together lose at most `222/Q`.

## Where the proof is (all [Lean], in `YangMills/TrackVW/`)

- `Det.lean:251` `det_ch`: the determinant around a flat connection. `Torus.lean`: local expansion and coercivity.
- `Gauss.lean:307` `GG_eq`: the Gaussian integral around a flat connection, exact.
- `Coord.lean:409` `lintegral_mixed`: Weyl's formula in one direction, a torus chart in the others. `Fluct.lean`: cubic errors.
- `Valley.lean:244, 396` `out_up`, `out_lo`: the valley outside the core, from above and below.
  The sixteen central holonomies are equal by symmetry (WC, `Center.lean`). They give the factor 16, so one core is enough.
- `Core.lean:328, 488` `Zup_hi`, `Zup_lo`: core and valley together.
- `Weights.lean:201` `weights_w`: the decimated weight stays within `β^(-1/48)` of a Wilson weight for `n ≤ c₀ log β`.
- `Main.lean:109` `T_cmp` (two boxes), `:262` `compare_w`, `:395` `defect_w`, `:450` `Dzz_sub`, then `step_beta`.

## Which estimates of WC lost, and what replaced them

- `iter_q` lost a power of the radius at each step. `weights_w` does not.
- WC needed `k Q^28 ≤ log β`. Here `Gx` (`Core.lean`) needs `k Q^10 log β ≤ β^(1/5)`, because the valley outside the core is
  computed at one loop instead of only being bounded.

## Checks

`scripts/audit TrackVW` passed: 481 declarations, only the three standard axioms, no `sorry`, all nine modules build [Lean].
No numerics were run. No file outside `YangMills/TrackVW/` and this note was changed.

## Where to resume

There is no open lemma for this goal. Two things are left, neither started:

- Import `step_beta_two` / `step_beta_three` where `step_power_two` / `step_power_three` (VL) are used, and drop the hypothesis `ValleyLaw`.
- `ValleyLaw b L₀` as stated stays open. It would need the asymptotics of `Jc N β s` with a power error. Nothing here needs it.
