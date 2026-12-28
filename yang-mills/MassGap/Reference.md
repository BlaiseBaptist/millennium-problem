# Track RB: one reference box

The mass gap is not proved. The open problem for SU(2) is reduced to one inequality plus one comparison between
lattice spacings. **Both are open.** As a computation the inequality is hopeless where the published
construction works, and no comparison is known where a computation is thinkable.

Files: `Reference.lean`, `ReferenceSU2.lean`, `ReferenceSource.lean`. They are not imported in `MassGap.lean` or
`Audit.lean` (this track edits no existing file).

## The inequality

    E(β, n) = 16 log Z(n⁴) - log Z((2n)⁴),      E(r, R) + e ≤ 0.058

`Z` is the SU(2) Wilson partition function with probability Haar measure, `β = 4/g²`. `r` is the coupling at unit
spacing, `R` the side in unit cells, `e` the error of the comparison (`su2Cube`, `su2_massGap_of_oneBox`).

- `E` bounds the box test `D` (`defectAt_le_cubeDefect`) and uses only hypercubic tori, as in the source.
- **Side:** any. **Threshold:** 0.058 minus `e`. The boxes that must have side 256 are the fine ones, and those
  are large anyway. So the smaller thresholds of Track ME (0.025 at side 4, 0.0385 at side 8) are not needed.
- **How many `N` and `p`:** one `N`. At unit spacing the published theorem gives the same `r` for every period
  (`Trajectory.bare`), so `p` drops out. At a finer spacing `M`, `E` is Lipschitz in `β` with constant
  `192 n⁴` (`cubeDefect_near`), so a window of couplings is a finite grid (`referenceBox_of_grid`).
- The published window at spacing `M` is a factor 4 wide. That is useless: the physical size of the box changes by
  `exp(2.69 Δβ)` across it. The source has a better one internally (`window_of_steps`).

## Theorems

| Theorem | Says | Hypotheses besides `published` |
| --- | --- | --- |
| `su2_massGap_of_reference` | goal from `Carries R M e` and `ReferenceBox R M e` | both open |
| `su2_massGap_of_oneBox` | the same at unit spacing, one inequality | `Carries R 0 e`, `box`: open |
| `su2_massGap_of_grid` | the same at spacing `M`, finitely many inequalities | `Carries`, `window`, `grid`: open |
| `su2_massGap_of_externalBox` | reference box at any coupling, such as 2.4 | `carries`, `box`: open |
| `su2_massGap_of_source` | from facts of the source and two extensions | `TorusLimits`: read in the source, not verified; `CouplingMatch` (twice), `VacuumDifference`, `box`: open |
| `seedAlong_iff_reference` | given a comparison, seed ⟺ some reference box passes | a two-sided comparison with vanishing error: open |

`published : Upstream.Realizes C` is the published theorem for one family, not verified by us.

`Carries R M e`: for all large `p` and infinitely many `N`,
`E(β(N,p), R·den N) ≤ E(β(M,p), R·den M) + e`. It is one-sided and does not say that a box passes.

## Which error is enough

- Any error `err R M` that tends to 0 as `M → ∞` at each fixed `R` (`seedAlong_iff_reference`). It may grow with
  `R` in any way. Then the seed is equivalent to one passing box, so nothing is lost.
- So a power of the running coupling is enough. If the error is given per step, it must have a finite sum: `A β̂^(-κ)`
  with `κ > 1` works (`compare_of_steps`, `summable_running`). The source's `β̂^(-0.08)` does not.
- The constants decide only where the reference box must sit. That is what makes it hopeless below.

## What the source has

Paths in `lean/` at `c1bb5a55`. Read and searched, not built.

| Statement | Where | Use |
| --- | --- | --- |
| `reaches (N p) : A.β N p 0 = A.levels.clock.bar` | `YM/RG/History.lean:230` | one coupling at unit spacing |
| `activity_cauchy`: for all large `N₁`, `B`, `deviation I.p F H ε` between the activities of the two cutoffs, at fixed period and level. "This does not include the scalar." | `YM/FullVolume/Finale/Program.lean:282` | **a comparison in `N`**, at fixed period |
| `convergence`, `analytic`: couplings and activities converge, uniformly in the tuned coupling on compact sets (`TendstoUniformlyOn`) | `YM/FullVolume/Glide/Vac.lean:46`, `:50` | the same with an offset |
| `uv`: "Disk independent of cutoff and period. Full not subsequence." | `YM/UVExtension/Upland/Plinth.lean:62` | the same, second route |
| `turn`: `‖β N p m - β N p (m+1) - alpha N m‖ ≤ hatBeta(m+1)^(-0.08)`; `alpha` has no `p` | `YM/MatchingLedger/Compass/Sail.lean:27` | window for all `p` |
| `relate`: exact equality of local terms on two tori, one step, same coupling and path; "no assumption that the whole R.eval is transplanted" | `YM/RGComparison01/Library.lean:70` | start of a period comparison |
| `field_independent`: `v → -∞` as `N → ∞` | `YM/FullVolume/Scalar.lean:130` | why `v` must cancel |
| "No v estimate in this norm: v cannot have a finite UV limit." | `YM/FullVolume/Finale/Program.lean`, header | the gap |

`activity_cauchy` was not in Track UC's notes. It means that the change of spacing at one fixed period is
already there, apart from the vacuum constant `v` and a rate. I found no rate.

**Does `v` cancel?** In `E` the two tori have the same bare coupling and the bulk parts have equal volume. So `v`
cancels up to its dependence on the period. That is `VacuumDifference`.

**Missing, with my estimate of the work:**
1. `CouplingMatch`: the unit-scale coupling on a torus of fixed period, at the bare coupling of period `p`, converges in
   `N` uniformly in `p`. Way: run both tori from the same bare coupling, use `relate` at each step, and bound
   the terms that wind around the torus. Hard: the coupling reset is computed on the torus.
2. `VacuumDifference`: the same argument for `v`, with errors smaller than `den(m)^(-4)` per site. Hard, the
   larger of the two. Powers of the coupling are not enough here; winding errors are.
3. A rate in `activity_cauchy`. Without it no explicit spacing is known at which a passing box counts, so
   `su2_massGap_of_source` asks for passing boxes at arbitrarily fine spacings.

All three are ultraviolet, and I expect them to be true. They would be a long project inside the source's machinery.

## Size

Inputs from memory of the lattice literature: `√σ a = 0.266, 0.187, 0.133` at `β = 2.4, 2.5, 2.6`; glueballs at
`3.8 √σ` and `5.5 √σ`. Free gas of glueballs and closed strings; not a proof, and too optimistic near the
deconfinement size. Track BD's Monte Carlo at `L = 4` (`D = 0.2 ± 0.2` at `β = 2.2`) agrees but cannot resolve 0.058.

| | `D ≤ 0.058` | `E ≤ 0.058` | `E ≤ 0.01` |
| --- | --- | --- | --- |
| side | `1.9/√σ`, 0.9 fm | `3.0/√σ`, 1.3 fm | `3.3/√σ`, 1.5 fm |
| coupling at which a side passes | 8: 2.43, 16: 2.63 | 12: 2.42, 16: 2.50 | 12: 2.39, 16: 2.47 |

**Where the source works.** Its threshold is `x^(-1/2) exp((log log x)²) ≤ 1` for `x ≥ bar`
(`YM/Price/Intent.lean:127`), so `bar ≥ 9·10⁵`. There a box of 1.3 fm has about `10^(10⁶)` sites on a side. With an
error `C R⁴ a²` the reference lattice needs about `10^(3·10⁶)`. With an error `C R⁴ β̂^(-1.1)` (the size of
the source's allowance per site) it needs `β̂` near `10^(4·10⁶)`, and a side exponential in that. At much smaller
`R` I expect the inequality to be false: at fixed side the defect tends to infinity with `β` (`TrackE/SU2.lean:129`, main
project), but no bound uniform in the side is proved.

**Where a computation is thinkable.** `n = 12`, `β` near 2.4: the larger torus is `24⁴`, an integral over 4 million
dimensions. `log Z` is of order `10⁶` and is needed to 0.01. Monte Carlo can do it with an error bar, which is no
proof. I know of no certified method: proved expansions stop near `β = 1/3`. Even with one, the comparison would have to
start at `β = 2.4` with an error below about 0.04. That asks for constants of order one where the source needs
`β ≥ 9·10⁵`.

**Verdict: hopeless with present methods**, because the two ranges do not meet. Going from `β = 9·10⁵` to 2.4 covers a
factor `exp(2.4·10⁶)` in length, and that passage is the infrared problem itself. Each unit of `β` costs a factor
15 in the side: even a comparison valid from `β = 10` needs a side near `10¹⁰`.

## Controls

- **In the comparison's range they fail at the box.** `not_referenceBox_of_no_seed`: if a theory has no seed and the
  comparison holds, every reference box fails.
- **ℤ₂:** `D ≥ 3 log 2 - 7·8 L⁴ (6 e^(-2β))^(2L)` for `L ≥ 2` (`TrackBF/Seed.lean:162`, main project, proved). For
  `β ≥ 3` this is above 2 at every side, so the box fails. The comparison should hold, since `D → 3 log 2` up to
  exponentially small terms (paper).
- **U(1):** photons alone give `D` near 1.9 at every size, plus about `(3/2) log(8πβ)` from electric flux (paper and
  numerics). The box fails by a factor 30 or more. The coupling does not run, so the fair control has constant `β`, where the
  comparison holds. If `β → ∞` is imposed, `D` grows and the comparison fails too.
- **Not confirmed at strong coupling.** There ℤ₂ and U(1) pass the box, and then the *comparison* must fail. At `β = 0` every
  box passes (`cubeDefect_zero`), and a comparison from there is the whole seed
  (`seedAlong_of_carries_from_zero`). So a comparison from `β = 2.4` is not automatically an ultraviolet statement: a
  proof of it must use the non-abelian group.
- A finite group or U(1) has no published family; the controls are about the lattice statements.

## Limits

- `TorusLimits` is my reading of the source, and it holds trivially for every family (`TorusLimits.trivial`). That the
  integral converges when the density does is my step.
- The search was by name and pattern in about 37,000 files with undescriptive names. A comparison under another name
  could have been missed.
- The inequality at unit spacing is only useful if `Carries R 0 e` holds with `e < 0.058`. With an error proportional to
  `R⁴` it does not; then the grid form at a finer spacing is needed.

Credit: the published construction (Apache-2.0), cited only. The idea of one fine reference box: OpenAI's O(4) paper, Track G,
arhancanli's public notes, Track ME. Purity induction: SYLforge and José Cláudio da Silva Junior.
