# Referee report (track RV, 2026-12-28)

I looked for errors in five groups of theorems. No proved theorem was found to be wrong. Two hypotheses of
the new decimation theorem are expected to be false in cases that the theorem allows. "Lean" marks what is
proved in `RefereeDecimation.lean`; everything else is a paper or numerical argument.

## Defects, by severity

### A. False or empty

**A1. `compare` is expected to be false as quantified.** `DecimationSU2.lean:107`, the same in
`DecimationStrong.lean:18`. *Paper argument.*

- It asks every published family for `PowerCarries` (`Decimation.lean:75`): an error `C₀ R^k D^(-α)` at every
  side `R ≤ D^σ`, so an error `C₀ D^(-α)` at `R = 1`.
- That needs the bare couplings to approach their continuum line at a power rate in the spacing. No published
  clause says so. A convergence rate in the limit of the correlations is not claimed either.
- Take a published family and lower `β(M, p)` by `c / log D`. The shift tends to zero, so the continuum limit should
  be the same and the new family should also be published. At spacing `M` the box of side `1` is then physically
  larger by a factor `1 + O(1/log D)`, so its value is lower by about `1/log D`, which is more than `C₀ D^(-α)`.
  So `PowerCarries` fails for it, for all `σ`, `k`, `α`, `C₀`.
- Lean: `not_powerCarries_of_slow` is the last step, with the slow approach as a hypothesis.
  `slow_couplings_pass` shows that the published clauses on the couplings allow an approach at rate `1/(1 + log D)`
  to a line. Not proved: that such a family has continuum limits, that is, satisfies `Realizes`.
- The shift does not hurt `CarriesUpTo σ 0.05` or `Transfers σ`, which allow a fixed error.
- *Repair:* replace `PowerCarries` by `CarriesUpTo σ 0.05`; or allow a factor `K` in the side, as `TwoSpacing` does; or
  assume the comparison for one family only, as `su2_massGap_of_oneStepAlong` does.

**A2. `OneStep δ 1 A` is expected to be false, for every `δ` and `A > 0`.** The theorem allows `L₀ ≥ 1`
(`DecimationSU2.lean:105`) and says that `L₀` is free (`:104`). At `L₀ = 1` it is then empty.
*Tree-level computation and Monte Carlo.*

- Take `n = m = 0` and `β → ∞`. `OneStep` compares the box `2` at `β` with the box `1` after one step. One step moves the
  coupling by a bounded amount, so both sides are `(3/2) log β + log log β + h(L) + o(1)` with the same constants, and
  the inequality needs `h(2) ≤ h(1)`. The `δ` does not help, since the defect tends to infinity.
- Expanding at the trivial flat connection, with the constant modes kept,
  `h(L) = 2F(L, 2L, 2L, 2L) - F(2L, 2L, 2L, 2L)` up to one common constant, where
  `F = (3/2) log V - 3 Σ_{p≠0} log Σ_μ 4 sin²(p_μ/2)`:

  | L | 1 | 2 | 3 | 4 | 6 | 8 | 12 | 16 | 32 |
  |---|---|---|---|---|---|---|---|---|---|
  | h | 16.99 | 23.00 | 19.32 | 16.04 | 13.46 | 12.76 | 12.36 | 12.23 | 12.11 |

- So `h(2) - h(1) = +6.0`: the inequality fails at `L₀ = 1`.
- Monte Carlo for the Wilson weight. The one-step weight should agree with it up to `O(1/β)`:

  | β | defect, box 1 | defect, box 2 | difference (limit 6.0) |
  |---|---|---|---|
  | 32 | 19.5(3) | 23.3(1.3) | 3.8(1.3) |
  | 128 | 21.6(2) | 28.6(1.6) | 7.1(1.7) |

  With the one-step weight itself, box 1 at `β = 32` gives 19.5(1). At `β = 128` my program gave 9.9(4), which disagrees
  with the expansion. I discard that run: the table of the weight is cut off at `10⁻¹³`, which spoils the
  integration path. I did not repeat it with a better table.
- Lean: `not_oneStep_one`, from two facts about these boxes that are hypotheses there. One is `TrackE/SU2.lean:129`; the
  other (`excess`) is the statement above and is not proved. `oneStep_double`: `L₀ = 1` is the strongest case.
- **For `L₀ ≥ 2` the statement survives this test.** `h` falls at every doubling computed, from 2, 3, 4, 5, 6, 8, 12, 16. This is
  item 3 of "Next lemma" in `docs/tracks/ME.md`, to leading order.
- *Repair:* require `L₀ ≥ 2`, or use `OneStepAlong`. The latter asks only for `n + m + 1 = ⌊Aβ⌋` and so never compares a
  small box at weak coupling.
- `Decimation.md:36`, "`L₀ ≥ 8` ... become `L₀ ≥ 1`", is right about the proof and misleading about the hypothesis.

### B. Weaker than it sounds

**B1. `OneStep` contains the infrared problem.** Lean, `seedAt_of_oneStep`: for `A > 4`, `δ ≤ 0.058`, it gives a passing box at
every large `β` with no comparison of spacings. So it contains the open target T2 at large `β`, with a near-physical
size. `OneStep` and `compare` are not two easier halves. I found no way to derive the whole target from `OneStep`
alone, and no inconsistency between the two for `L₀ ≥ 2` apart from A1.

**B2. `Transfers`** (`Decimation.lean`) is equivalent to the seed once lossy boxes exist. The files say so.

**B3. `boxTransferWithLaws`** (`AssemblyAll.lean:17`) has more hypotheses than the passing box: a continuum limit that
already satisfies `Properties` and `ConstructionLaws`. "No hypothesis is left" (`:16`) refers to the interfaces.

**B4. The goal** leaves the coupling free to drift with the volume, asks for a gap in one phase only, and ties fields to
polynomials only at short distance. All three are already listed in `GoalStrong.md`, section D.

**B5. `su2_uniform_gap`** is at strong coupling and fixed spacing and gives no value of `m`. Its docstring says so.

### C. Wording

| Where | Text | Problem |
|---|---|---|
| `docs/RESULTS.md:60` | "The step from a passing lattice box to a continuum gap", under "Proved with no hypothesis" | Only the box is named as a hypothesis. The limit theory with its laws is one too (B3) |
| `docs/RESULTS.md:85`, `:87`, `:91` | "published; `SeedAlongCouplings`" | The seed is asked of **every** published family, not of one |
| `README.md:23` | "short-distance agreement with free Maxwell fields, which fixes the field content" | It fixes the number of fields in each dimension and their leading short-distance behaviour. `GoalStrong.md` D3 says that the lattice form is not prescribed |
| `README.md:46` | "correlations of the lattice fields decay exponentially" | Up to an error `η` that vanishes only as the period grows. `StrongAssembly.md` has it right |
| `DecimationSU2.lean:104` | "`A`, `δ`, `L₀` are free within the stated bounds" | See A2 |

I found no sentence in either file that claims the mass gap or hides that a hypothesis is open.

## What was attacked and survived

**1. The goal and `HasMassGap`.**
- The window `(0, Δ)`, the spectral measure, the sign of the energy and the vacuum clause fit together. The finite
  supremum follows from one excited state.
- Junk values: projections of non-measurable sets are never used, and the energy window is measurable.
- A trivial or free limit is excluded by the short-distance clause.
- Field count: a free conserved current whose divergence becomes a product of fields in the interacting theory does
  not change the number of fields, since that product is already counted.
- Disconnected groups enter `published`. The reference fields are invariant under the whole group, not only its Lie
  algebra (`GoalStrongFree.lean`, `Admissible`), so a group such as `SU(3)` with charge conjugation is no obvious
  counterexample.

**2. `SeedAlongCouplings` and `LocalDecay`.**
- *Order.* `K` is chosen before the period and the spacing. That is what a physical size means. The seed is asked of all large
  periods, so the physical scale must stay bounded along them. If it ran to zero or infinity on a subsequence, the limit
  would be free or trivial, which the published clauses exclude. Informal.
- *Threshold.* The vacuum energy cancels exactly, so the defect is `-log Σ pᵢ²` and tends to zero with the size if there
  is a gap and one vacuum. Any positive threshold is then met. Sides of at least 256 cost nothing, as `N → ∞`.
- *Groups.* A large centre gives more electric flux sectors, but finitely many for each group, with energy growing with the
  size; `K` may depend on the group. `G₂`, `F₄`, `E₈` have trivial centre and no flux sectors. Bulk transitions sit at
  finite coupling and do not matter as `β → ∞`. A reducible faithful representation has the same weak-coupling limit.
- *Loophole.* Neither is trivially true for a published family by a choice of quantifiers. Both hold vacuously if no
  published family exists, but then `published` is false.
- *`LocalDecay` for groups like `SO(3)`.* `K` depends on the word and the test, and the period is chosen after `s` and `η`.
  Magnetic flux sectors that look alike locally do not spoil it. Several true phases would; none is expected.

**3. `boxTransferWithLaws`.** I read the chain: box, spectrum, lattice gap, clustering, limit, phases, energy gap.
`TransferSpectrum` is abstract, but its trace identity fixes the eigenvalues. `∃ᶠ N` suffices because the limit is along
all `N`. The passage from the average to the selected phase uses positivity in every phase and full support. No
definition was found to do the work. I read the statements and the glue, not every proof in the `Transfer*` and
`Spectrum*` files.

**4. Junk values in the decimation chain.** Weights are positive, so the logarithms are real. The sides are positive for
`L₀ ≥ 1`. The floors are used with `Aβ ≥ 8`. Division by `log D` is used only where `log D > 0`. The vendored copies of the
Track files are identical to the originals; the excerpt file was compared by reading.

**5. `su2_uniform_gap`** (`TrackBJ/Match.lean:209`). It is what it claims to be. The operator is the usual transfer matrix with
time links integrated out, `Z_eq_trace` ties it to the partition function, `m` is chosen before `n`, and the vacuum is
strictly positive. The bound covers all states orthogonal to it. `n = 1` and `β = 0` are harmless.

## Not checked

- The published existence proof, and whether all its clauses can hold together.
- A Lean or fully rigorous proof of A1 or A2.
- `OneStep` for `L₀ ≥ 2` beyond leading order, in particular in the crossover region. The margin per step is 3%.
- The physical claims about confinement, flux and uniqueness of the vacuum: standard, not proved.
- The Lean files of the lattice project other than those named. For `docs/RESULTS.md` I compared the cited statements in
  sections 1 and 2 with the text at the given lines, not their proofs.
