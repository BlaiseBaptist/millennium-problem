# Track AF: does a strong constant abelian field on a face order the layer behind it?

Simulation only. It is evidence, not proof. Specification: `RefereeExcursion.md`, section 6, part A.

## 1. Criterion, written before any result

**Setup.** SU(2) Wilson action, `T = 8`, side `L`, fixed face `U₂(0, x) = exp(i θ x₁ σ₃)`. The remaining symmetry is U(1), rotation about
`σ₃`. `W_k(x)` is the charged part `a₁ + i a₂` of `U_k(1, x) U_k(0, x)†`, for `k = 1, 2, 3`. For `k = 1, 3` this is the referee's `w`.
For `k = 2` it differs by a phase that depends only on `x₁` and cancels in the referee's `O`.

**Observables.** All are divided by `⟨|W|²⟩`, or its square for `q2`.

| Name | Meaning | Needs a pin |
| --- | --- | --- |
| `Rpin` | the referee's `⟨O⟩`: two independent copies with pins, cube of side 4 at distance `L/2` on all axes | yes |
| `Rfar` | the same over all sites at distance at least `L/4` from the pin on some axis. Less noise | yes |
| `G3` | `Re W(x) W*(x + L/2 e₃)`, no phase from the field | no |
| `Gd` | the same at distance `L/2` along all three axes. The field phase is 1, as `2θ L/2` is a multiple of `2π` | no |
| `ξ/L` | second-moment correlation length along `x₃`, from `S₃(0)` and `S₃(2π/L)` | no |
| `q2` | `⟨abs(Q)²⟩`, `Q` = mean of `W_U W_V*` over the layer, `U`, `V` independent. It sees order at any momentum, also a crystal | no |
| `B` | Binder ratio `⟨abs(Q)⁴⟩ / ⟨abs(Q)²⟩²`: 2 for no order, falls towards 1 with order (more if a crystal moves) | no |
| `Smax` | largest value over all momenta of the averaged structure factor, divided by the volume | no |

The two copies are independent, so `⟨O⟩ = Σ ⟨W⟩_χ ⟨W⟩*_χ'`. The rotation `χ → χ + δ` is an exact symmetry, so `⟨O⟩` must be
`cos(χ - χ')` times its value at equal pins. I test this at a few points only and run equal pins elsewhere.

**Ordered at β**: all of these.

1. `Rpin` or `Rfar` at the largest `L` is more than 3 errors above 0 and is not below its value at `L = 16` by more than 2 errors
   (or 15 %, since a finite-size part of order `1/L` exists in an ordered phase too).
2. `ξ/L` does not fall with `L`.
3. `q2` and `Gd` stay well above the `1/L³` law: from `L = 16` to `48` a factor above `1/3`, where no order gives about `1/27`.

**Not ordered**: `ξ/L` falls with `L` and `q2` falls about like `1/L³`. **Undecided**: anything else.
The critical `β` is where `ξ/L` crosses for two sizes. Its error covers the crossings of both pairs of sizes and of the pin observable.

**Order without a pin response.** If the pin test says no and the tests without pin say yes, the layer counts as ordered, with a remark: then the
pin is too weak or the crystal is not held by it.

**Errors.** Jackknife over at least 10 blocks. The integrated autocorrelation time `τ` is measured on `S₃(0)` and `|Q|²`. A block should be longer than
`2τ`, and the run longer than `20τ`. Otherwise the point is marked as poor.

**Metastability.** In each run, copy `U` starts ordered (annealed at large `β`) and copy `V` starts random. If the single-copy
values of `S₃(0)` differ by more than 3 joint errors, the point is undecided until a longer run agrees.

**Noise on the face: criterion, written before any such run.** (Question of the sceptic, `Sceptic.md` sections 1 and 2.) The fixed face is
`V_k(x) A_k(x)`: `A` the abelian field, `V` a time slice of a periodic thermal configuration at the same `β`, in Coulomb gauge.
Without a smooth gauge the product has no meaning. Two forms: *raw*, and *projected*, where in each block of side 8 the charged part of
the noise has no component on the four momenta of the crystal at `θ = π/2` (step 5 of the sceptic). `W` is measured against `A`, not against the noisy face.
The noise breaks U(1), so an overlap of two copies proves nothing alone. Both copies have the same noise, and pins at angle difference `0` or `π`.
With `Rfar`: steering `S = (Rfar(0) - Rfar(π))/2`, hold of the noise `N = (Rfar(0) + Rfar(π))/2`.

- **Order survives and one pin steers it**: `S` above 3 errors at `L = 32` and not below half its value at `L = 16`.
- **Condensed but held by the noise**: `S` small or falling, while `N`, `Gd` and `q2` do not fall like `1/L³`.
- **Destroyed**: all of them fall. **Undecided**: the rest.

## 2. Validation

- Plaquette, periodic `16⁴`, no field: `0.60228(12)`, `0.62992(12)`, `0.65185(7)` at `β = 2.3, 2.4, 2.5`; the values I remember from the literature are about
  `0.6023, 0.6300, 0.6520`. The program of track HT gives `0.65220(14)` at `2.5` (`L = 12`) and `0.79952(6)` at `4` (`L = 8`), against `0.79966(4)` here.
- Fixed links and pin, heat bath with overrelaxation against Metropolis: 8 long comparisons (correlated observables), largest difference 2.8 errors.
  Seven of the eight have the same sign, so a small bias or a slow Metropolis run is not excluded.
  A first version started each algorithm from its own random start at `β = 4` and `8` with a field. It differed by up to 12 errors. From a common start the
  difference at `β = 4` is gone. I read this as metastability. I did not repeat the case `β = 8`, `θ = π/2`.
- Free field: `β⟨|W_k|²⟩ = 0.8608(7)` at `β = 400`, exact `0.8622`. Action per site `37.523(10)`, exact `37.5` up to order `1/β`.
- U(1): at `θ = π/2`, `β = 3.2`, `L = 16`, `Rfar = 0.090(3), 0.009(10), -0.093(3)` for pin differences `0, π/2, π`.
- No field (`θ = 0`), `β = 4` and `10`: no order, `ξ/L = 0.02`.

## 3. Changes to the specification

- **The uniform pin is nearly blind at `θ = π/2`.** The order is a crystal at momenta `(±π/2, ±π/2, 0)`, and a uniform pin on a cube of side 4 has no
  component there. With it `Rfar` was `-0.036(13)` at `β = 3.2`, `L = 32`. I used a *matched pin*: same cube, largest angle `0.6`, but following
  the pattern of the annealed state. The hypothesis allows any change in one cell.
- The global U(1) angle is updated by an exact heat bath in runs with a pin. Otherwise it needs a time of order `L³` to find the pin.
- "Ordered start" is an annealed `L = 16` state, repeated for larger `L`. For runs with a pin both copies start there.
- `β = 20` was run only for `θ = π/8`. `L = 48` only for `θ = π/2`. Part B was not run.

## 4. Result without noise

**`θ = π/2`: `β_c = 3.02(3)`.** It meets the criterion of section 1.

| `β` | `ξ/L`, `L` = 16, 32, 48 | `q2`, same | `Rfar`, matched pin, same |
| --- | --- | --- | --- |
| 3.0 | 0.15, 0.07, 0.11 (falling during the run) | 0.0014, 0.00003, 0.0002 | 0.020(3), not run, 0.004(2) |
| 3.05 | not run, 0.19, 0.20 | not run, 0.0037, 0.0029 | not run, 0.044(3), 0.038(2) |
| 3.1 | 0.20, 0.22, 0.24 | 0.0074, 0.0067, 0.0060 | 0.063(4), 0.070(3), 0.063(3) |
| 3.2 | 0.22, 0.25, 0.28 | 0.0135, 0.0109, 0.0109 | 0.090(3), 0.086(4), 0.085(5) |

At `3.0` a random start (`L = 32`) and an ordered start (`L = 32, 48`) both end without order. At `3.1` a random start orders by itself at `L = 32`.
The interval is set by `3.0` and `3.05`. `T = 16` at `β = 3.1`, `L = 32` agrees with `T = 8` in the overlap.

**The other `θ`: only ranges.** Charged lines along `x₃` form early, but in the plane they move like a liquid. The table gives `|Q|/⟨|W|²⟩`
from a common ordered start at `L = 32`, first and last tenth of the run. Without order it would end near `0.01`.

| `θ` | `β`: start → end (sweep units) | Reading |
| --- | --- | --- |
| `3π/8` | 4: 0.10 → 0.013 (1500). 5: 0.20 → 0.10 (1500). 6: 0.25 → 0.26 (380). 8: 0.42 → 0.36 (380) | not ordered at 4, probably ordered at 6. `β_c` about 5(1) |
| `π/4` | 6: 0.18 → 0.06 to 0.08 (1500). 8: 0.31 → 0.12 (1500). 10: 0.40 → 0.34 (410). 14: 0.51 → 0.47 (380) | probably not ordered at 6. `β_c` probably 8 to 14 |
| `π/8` | 10: 0.17 → 0.06 (410). 20: 0.38 → 0.20 (410) | probably not ordered at 10, undecided above |

By the strict criterion these three are **undecided** above the lower ends: no `L = 48`, the two starts disagree (`π/4` and `π/8` from `β = 6`), and `τ` is too long.
At `L = 32`, `Gd` is not usable for them, as the start has period 16.

## 5. Conversion

`F = θ/a²`. The coupling at the scale `F^(-1/2)` is `β + 0.186 log θ` at one loop: a shift of `+0.08` at `π/2` and `-0.17` at `π/8`.

- For `π/2`: `3.1`. The referee's typical layer has `2.3` to `2.7`. So the layer orders at a rise of `0.4` to `0.8`, which is a field about `9` to `75` times the typical one.
- The referee's rise is `5.9 log A`. So the window is closed for this pattern if `A` is above about `1.07` to `1.15`. His lower bounds for `A` are `1.07` to `1.08` without smoothing and `1.3` with it.
- For `3π/8` with `β_c = 5(1)` the same count gives `A` about `1.25` to `1.9`.
- The critical coupling at the scale of the field is **not** the same for all `θ`. It grows as `θ` falls. So there is no scaling, and `π/2` is a lattice effect in part: the lattice holds the crystal.
  A smooth field corresponds to small `θ`, where I find no order below about 6 (`π/4`) or 10 (`π/8`).
- One-loop running at `β` near 3 and the typical value `2.3` to `2.7` are both rough. I would trust the factor in `F` only to an order of magnitude.

## 6. Excess action (question of the sceptic)

Excess over the same slab with a trivial face. The area is `r² = 1/F = 1/θ` in lattice units. "Total" is the face term `β(1 - cos θ)` plus the slab on both sides.
"Free energy" replaces the slab action by its integral over `β`. This is the better measure of how improbable the face is. Reference is a trivial face, not a typical one.

| `θ`, `β` | Total action per `r²` | Free energy per `r²` |
| --- | --- | --- |
| `π/2`, 3.05 (orders) | 4.1 | 3.1 |
| `3π/8`, 5 (about where it orders) | 6.2 | 5.2 |
| `π/4`, 8 and 14 (range) | 8.5 and 14.8 | 7.6 and 14.0 |
| `π/8`, 10 (not ordered yet) | 8.1 | 7.3 |

Against `30 + 3 log R`: at `π/2` the budget 30 pays for about 7 areas `r²`, so a cell side up to about `2.7 r`. For `3π/8` about 5 areas, for `π/4` 2 to 4.

## 7. Noise on the face (criterion in section 1)

`θ = π/2`, one noise sample per size and coupling, both copies from the ordered start. `S` is the steering by one matched pin, raw / projected.

| `β` | `S`, `L = 16` | `S`, `L = 32` | `Gd`, `L = 32` | Reading |
| --- | --- | --- | --- | --- |
| 3.4 | 0.001 / 0.000 (errors 0.0005) | not run | 0 at `L = 16` | crystal gone |
| 4 | 0.006(1) / -0.001(1) | 0.0002(4) / -0.0007(5) | 0 | **destroyed**. The field follows the noise |
| 6 | 0.058(3) / 0.050(5) | 0.003(1) / 0.003(1) | 0.14 | **condensed but held by the noise**. One pin does not steer it at `L = 32` |

Without noise the crystal exists from `3.05`, and `S` is `0.092` at `β = 3.2`, `L = 16`. So thermal noise moves the threshold of the crystal from 3 to between 4 and 6, and it
stops the steering at all three couplings. The projection of step 5 did not help. It removes only four momenta to first order. A better
projection, chosen from the measured response of the crystal, was not tried, so step 5 is not refuted.

## 8. Weak points

- `π/2` is the most lattice-like case. Its low `β_c` says little about smooth fields.
- For `θ < π/2` the melting is slow, the annealed states are not proved to be the ground states, and the values are ranges.
- The matched pin and the ordered start favour order. For `π/2` the random start at `β = 3.1` confirms it.
- Noise: one sample, short runs, a gauge choice, no random start, no `L = 48`.
- Runs for `θ = 3π/8` (`β = 6`) and `π/4` (`β = 10`) of 1500 units were planned and cancelled to make room for sections 6 and 7.

Files in `YangMills/TrackAF/num/`: `abel.rs`, `ana.py`, `dec.py`, `free.py`, `runs.txt` (all commands), tables. Build in `/tmp/ym-abel`.
