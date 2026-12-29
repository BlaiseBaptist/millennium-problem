> **Corrected after `Referee.md`.** `compare` is now `CarriesUpTo σ 0.05` instead of `PowerCarries`, and
> `L₀ ≥ 2` instead of `L₀ ≥ 1`: both old forms are expected to be false in cases they allowed. The table
> below describes the first version.

# Track CC: from one decimation step to the SU(2) goal without calibration

**The mass gap is not proved.** Two hypotheses besides the published theorem are open. The two-loop
calibration of the couplings is no longer one of them.

Files: `Decimation.lean`, `DecimationSU2.lean`, `DecimationStrong.lean`, `third_party/ym-decimation/`.

## The theorem

`su2_massGap_of_oneStep`: `YangMillsMassGapFor SU2` follows from

| Hypothesis | Says | Status |
|---|---|---|
| `published` | the published existence theorem | built and accepted by Lean's kernel, see `translation/README.md` |
| `oneStep : OneStep δ L₀ A`, `A > 4`, `δ ≤ 0.058`, `L₀ ≥ 1` | one decimation step lowers the box value at most as much as one doubling does, for the first `A β` steps, at large `β` | **open**, infrared |
| `compare` | for each published family there are `σ > θ` and `k σ < α` such that, at infinitely many spacings `M`, `Carries R M (C₀ R^k D^(-α))` holds for all `R ≤ D^σ` | **open**, ultraviolet |

Here `D = denominator M` is the inverse spacing and `θ = A log 2 / (3π²/11) - 1`. `θ = 0.0301` at `A = 4`. Every
`A > 4` is allowed for the flow, so for `k = 4` the condition is `α > 0.1202`, as in Track SF.

`su2_massGapStrong_of_oneStep` is the same for the strong goal, from `UpstreamFullExistence`.

Proved and no longer assumed: `SharpFlow` (copied from the lattice project), the bridge from its definitions, the
step from the lattice to the continuum.

## Proof

1. The published slope of the coupling is `11/(3π²)`, uniformly in the period `p`. So for every `ε > 0` and all large `M`,
   `D^(1-ε) ≤ exp((3π²/11) β(M,p)) ≤ D^(1+ε)` for all `p`. Nothing else about the drift is used; the factor-two window
   of `Trajectory.bare` is not needed.
2. `OneStep` and `SharpFlow` give a passing box of side `n = 2^⌊A β(M,p)⌋ L₀`. Its physical side `n / D` lies between
   `D^(θ-ε)` and `D^(θ+ε)` (`le_decimationSide`, `decimationSide_le`).
3. Fix one `M` where the comparison holds. The physical side depends on `p`, but it takes finitely many values, so
   "for all large `p`" can be chosen for all of them at once.
4. A box 1200 times larger passes with value at most `0.008` (`cubeDefect_small`). So the comparison may have error up to
   `0.05`, and no small-box thresholds are needed (`L₀ ≥ 8` and `δ ≤ 0.02` in Track SF become `L₀ ≥ 1` and `δ ≤ 0.058`).
5. The comparison carries this box to finer spacings. Its physical side stays below `D^σ`, a fixed number, since `M` is
   fixed. That is `SeedAlongCouplings`.

## Which error suffices

Let the error at side `R` and spacing `M` be `err(R, M)`. What is needed: at infinitely many `M`, `err(R, M) ≤ 0.05` for all
`R ≤ D^σ`, for one `σ > θ` (`CarriesUpTo`).

| Error | Suffices? | Lean |
|---|---|---|
| `C₀ R^k D^(-α)` | yes, if `k θ < α` (choose `σ` between) | `PowerCarries.carriesUpTo` |
| the same with `α < k θ` | no: it tends to infinity at the decimation box | `power_error_diverges` |
| `C₀ R^k β^(-κ)`, `k > 0` | no, for every `κ` | `running_error_diverges` |
| `C₀ (1 + log R)^k (log D)^(-κ)` | yes, if `k < κ`; `β` is proportional to `log D` | `LogCarries.carriesUpTo` |
| `err(R, M) → 0` at each fixed `R`, no rate | no conclusion, since `R` grows with `M` | |

"No" means that this error bound is too weak at the box that decimation gives. It does not say that the comparison fails.
A decimation rate equal to the true one would not help a power of the coupling much: the published clauses allow
a drift such as `√log D` (`exists_uncalibrated`), and then `R` would still grow faster than every power of `log D`.

So the source's errors, which are powers of the running coupling, are useful here only if they grow at most like a
power of `log R` in the side.

## Is calibration gone?

Yes as a hypothesis: no two-loop length and no bound on the drift appears. Part of its content is in `compare`:
the comparison says that spacings `M` and `N` of the *same* construction agree at equal physical size. That is
relative, not a match with the two-loop formula. It is what tuning the coupling at unit scale should give. The source has no
such statement with a rate (`Reference.md`). `Winding.md` compares two periods, and its limits in the spacing have no rate
either, so it does not give `compare`.

## Against the route through `TwoSpacing` and calibration

`Transfers σ` is the weakest form of the comparison: a box of side `R ≤ D^σ` that passes with room at spacing `M` gives
passing boxes of bounded physical size at finer spacings.

- `transfers_of_twoSpacing`: `TwoSpacing C α b K` and calibration give `Transfers σ` for every `σ < α/4`.
- `PowerCarries.carriesUpTo` and `CarriesUpTo.transfers`: `compare` gives it too.

So `su2_massGap_of_oneStepAlong`, with `Transfers`, assumes no more than either route, and
`su2_massGap_of_twoSpacing` recovers the older one from it. `compare` itself and `TwoSpacing` with calibration are not
ordered in Lean. `compare` asks only for the couplings of the construction and infinitely many `M`, where `TwoSpacing`
asks for all pairs of large couplings; but it asks for the same physical side, where `TwoSpacing` allows a factor `K`.

**Warning.** Given the lossy boxes, `Transfers` is *equivalent* to the seed (`seedAlong_iff_transfers`). This shows that
it cannot be weakened. It also means that it must not be presented as an easier statement. `compare` is the honest
hypothesis: it does not mention whether a box passes.

`OneStepAlong` is the weakest form of `OneStep` used: only the couplings of the construction, and only `n + m + 1 = ⌊A β⌋`.

## Limits

- `OneStep` has no proof, and its margin in the numerics is 3% (Track ME).
- The comparison is needed on boxes of physical side up to `D^σ`, larger than any fixed size. A proof must control
  how its error grows with `R`.
- Nothing here was checked against the source beyond what `Reference.md` and `UVAlong.md` report.

## Build

The library needs this in `lakefile.toml`:

```toml
# Our own code; see third_party/ym-decimation.
[[lean_lib]]
name = "YangMillsDecimation"
srcDir = "third_party/ym-decimation"
globs = ["YangMills.+"]
```

`Decimation.lean` builds without it. `DecimationSU2.lean` and `DecimationStrong.lean` need it.

## Credit

Decimation: Migdal, Kadanoff, Tomboulis. The idea that a fine reference box tolerates a wrong exponent: arhancanli's
public notes, Track ME. `sharpFlow`: Track SF. Box decay: SYLforge, José Cláudio da Silva Junior.
