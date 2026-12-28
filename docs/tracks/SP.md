# Track SP: the step inequality, one direction at a time, or through purity

2026-12-28. Labels: [Lean], [paper] (argued here), [computed], [read] (in our notes), [guess]. **The mass gap is not proved.**

## 1. Verdict: dead

**No candidate has a sign at each sub-step, and none gives a smaller lemma than the step inequality.** The step inequality itself is not refuted.

- **One direction at a time:** at weak coupling every time sub-step has the wrong sign, in every order, for `b = 2` and `3`.
- **Purity:** majorization and mixing channels are impossible, because the fine slice has more states.
- **Other paths:** no sign, by short arguments. Not simulated.

Closest: the three spatial sub-steps at `b = 2`. Each has the good sign, but only because they change the unit of time (section 3).

## 2. One direction at a time

**Set-up.** `S` is the set of directions already decimated (0 = time). A plane with `g` of its directions in `S` gets the power `b^(s-g)`, `s = |S|`, and is then tiled `b^g` times. All four directions give exactly `f_(n+1)`.
For heat-kernel shape with width `κ`, the coupling of a plane falls by `(b^g - 1)/(3 b^(s-g))` in units of its classical value [paper]. The true coupling at equal physics changes by a one-loop
constant `C(S, plane) - C(∅)`, computed on lattices with spacings 1 and `b` (`oneloop.rs`). Let `E` be true change minus decimated change. Then for `L² ≫ κ`

`D[S] - D[∅] = φ(S)/κ + (lattice errors, order 1/L²)`, `φ = G_E Σ_electric E + G_B Σ_magnetic E`, `G_E = 5.013`, `G_B = -4.513`.

`G_E`, `G_B` come from `dD/d log κ = 3/2` and `dD/d log T = -28.58` at the box of the clause [paper + computed]. The good sign is `φ` increasing.

| S | {1} | {1,2} | {1,2,3} | {0} | {0,1} | {0,1,2} | all |
|---|---|---|---|---|---|---|---|
| φ, `b = 2` | +2.87 | +6.08 | +6.89 | -9.41 | -6.57 | -2.49 | **+0.012** |
| φ, `b = 3` | +5.90 | +14.52 | +12.44 | -19.75 | -15.78 | -4.47 | **+0.170** |
| lattice errors, `b = 2`, `L = 8` | +0.07 | +0.14 | +0.20 | +0.30 | +0.38 | +0.46 | +0.53 |

- **`b = 2`:** each spatial sub-step is good (+0.8 to +4.1), before or after time. **Each time sub-step is bad** (-6.9 to -9.4). `b = 3`: the same, and the third spatial step before time is also bad (-2.1).
- The net is 200 to 800 times smaller than the terms at `b = 2`, and 25 to 120 times at `b = 3`.
- **Best order:** the three spatial directions, then time: `D` never falls below its start. But that says only that the last fall is smaller than the rise, which is the inequality again.
- Lattice errors are positive for every `S`. On boxes with `L² ≪ κ` they win and every `D[S]` is above `D[∅]`; that is the range of `WC.md`, where the inequality is known.
- **Migdal's own order** (move and integrate one direction before the next) is worse. It ends in an anisotropic theory whose mean coupling is too small by 0.28 (`b = 2`) or 0.68 (`b = 3`).

**Checks.** The one-loop program gives `-0.41667` for Wilson minus heat-kernel shape (`-5/12` in `TD.md`), 0.2597 at `N = 40` for all four directions (exact 0.2575; `b = 3`: 0.4127 against 0.4081), and
slopes in the anisotropy that extrapolate to 0.456 and -0.270, which are 4 times the published SU(2) values 0.11403 and -0.06759 (Karsch 1982, search excerpt only). The lattice errors for all four directions match the table in `WC.md`.

**Strong coupling** [paper]. Leading tubes, `u` the fundamental coefficient. Time is exactly neutral. The first spatial direction raises `D`. The second lowers it for `u < 1/4`, and all three together for `u < 1/16` (`b = 2`). There `D` is mostly below `δ`.

**Exact small systems** [computed] (`exact.rs`).
- Z2, 3D, space `2 × 2`, `K = 0.4`, half time 2: the full step raises `D` from 0.2185 to 0.6365, yet the time sub-step lowers it to 0.1717. At `K = 0.7` the first spatial sub-step also lowers it (1.2264 to 1.1262).
  So sub-steps fail even where the full step holds.
- One SU(2) plaquette: the time sub-step lowers `D` at `β = 2` (by 0.00024 of 0.0010) and raises it at `β ≥ 4`.

## 3. Why the spatial steps look good

The brief expects time to be free and space to cost. For `D` it is the other way round. The exact time step is `T → T^b`. The decimated one is `K^b V^b` in place of `(KV)^b`, a different operator. Its electric and magnetic couplings
get errors of opposite sign (-0.455 and +0.190), which is a change of the time unit, and `D` is very sensitive to that (-28.6).

**Divide the anisotropy out.** The change of `D` is then `(3/2) Ē/κ`, with `Ē` the mean of `E` over the six planes:

| directions done | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| `Ē`, `b = 2` | -0.132 | -0.163 | -0.097 | **+0.008** |
| `Ē`, `b = 3` | -0.343 | -0.422 | -0.163 | **+0.114** |

So the dip of `IP.md` is still there. It is smaller (0.16 against 0.7 to 1.2 in `κ` at `b = 2`), but still 20 times the margin. It does not depend on the order.

**Leave time alone?** Decimating space only has a margin of `+6.89/κ` per step in place of `+0.012/κ`. It fails at the end of the flow [paper]: the magnetic coupling goes as `κ → κ/2 - 1/4` and is gone after about `log₂ κ` steps, while the electric one
doubles. What is left are free rotors with nearly equal energies, so `D` is large and the last box does not pass. The margin was bought by moving to a worse theory.

## 4. Purity of the slice state

**The direction in the brief is reversed.** `D = -log tr ρ²`, and the step needs `D(fine) ≤ D(coarse)`. So the coarse state must be the *less* pure one: `ρ_fine` would have to majorize `ρ_coarse`.

| Idea | Outcome |
|---|---|
| Majorization | **Impossible**: a spectrum with full support on more states never majorizes one on fewer (`not_majorizes`) [Lean]. The fine slice has `b³` times the links and `T` is positive definite. This is exact for finite gauge groups. For SU(2) the same should follow from `tr ρ^α` as `α → 0` [paper] |
| Mixing channel (row sums 1) | Impossible: it cannot create the missing states (`no_mixing`) [Lean] |
| Channel between different dimensions | The bound loses the ratio of the dimensions, exponential in the volume [paper] |
| Some channel from one state to the other | Always exists (discard and replace), so it says nothing |
| Araki-Lieb-Thirring for the time step | True: it orders `log Z` and gives log-majorization. This does not order the purity: `(4, 4, 1/16)` against `(4, 2, 1/8)` (`logMajor_purity`) [Lean] |

What stops these ideas is ultraviolet: majorization compares all powers of `ρ`, small ones too, and there the finer lattice always has more states. Only powers near 2 can work, and that is `D` itself.

## 5. Other paths [paper]

- **Action density held fixed.** The ends have different free energies (strict Jensen in `bond_move_upper`), so it cannot be held fixed up to `f_(n+1)`. If the free energy of the full box is subtracted along the path,
  the slope is `2⟨V⟩_half` alone, a finite-size effect with no sign from structure.
- **Tuning the power to cancel the dip.** This needs `D` along the path to choose the power. `IP.md` already says that a monotone path exists exactly when the inequality holds.
- **Random positions of the moved plaquettes.** A common shift changes no partition function, by translation symmetry, so the average is trivial. Independent shifts per block destroy the exact tiling.
- **Moving inside the block-spin law.** The blocked theory has the same `D` exactly. The step is then the comparison of a many-loop action with a one-plaquette one. A sign for general loop terms is excluded by `CL.md`; a sign for these
  particular terms is the open statement.

## 6. Kill tests

| Test | One direction at a time | Majorization |
|---|---|---|
| U(1), weak coupling | `E = 0` up to `e^(-cκ)` for the Gaussian shape, only the good lattice errors remain: each sub-step passes. Along SU(2)'s tuned schedule it must fail, and does so through the size of the drop | dead for every group |
| Z2 | sub-steps fail; the full step must fail too along a flow to strong coupling [Lean, `TD.md`] | dead |
| SU(2), 5D | not computed | dead |
| `ZFine` | not covered: `E` uses the one-plaquette heat-kernel shape and its one-loop constants | dead |

So the sub-steps do use the numbers that `CL.md` asks for. They fail because those numbers have the wrong sign.

## 7. Limits

- Section 2 is one loop at `1 ≪ κ ≪ L²`, with corrections of relative order `1/log κ`. No 4D simulation of a sub-step was made: at `L ≤ 4` the lattice errors hide the effect for `κ` of about 2.
- The crossover near `κ = 2` was not examined for sub-steps.
- The Lean file is about finite spectra. That `T` is positive definite on the gauge-invariant functions is [paper].

**Do not fund this lens further.** Reusable: `oneloop.rs`, the one-loop coupling of each plane on a lattice with any spacings, for any test of an anisotropic scheme.

## 8. Files and checks

`YangMills/TrackSP/Majorize.lean`: checked alone with `lake env lean`; no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`. `YangMills/TrackSP/num/`: `oneloop.rs`, `substeps.py`, `exact.rs`, with their output in `.txt`. No full build, no commit.
