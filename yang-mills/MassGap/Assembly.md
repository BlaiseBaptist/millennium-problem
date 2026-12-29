# Track CG: the assembly for SU(2)

The mass gap is not proved. `su2_massGap` (`AssemblySU2.lean`) says what is still missing for SU(2).

| Hypothesis | Meaning | Status |
| --- | --- | --- |
| `published : UpstreamExistence` | the published existence theorem, restated | built and accepted by Lean's kernel, see `translation/README.md` |
| `openSeed : ∀ C, Realizes C → C.SeedAlongCouplings` | boxes of bounded physical size pass the test at the bare couplings of the construction | **open** |

`EuclideanToHamiltonian` is no longer a hypothesis: `Spectrum.euclideanToHamiltonian`
(`SpectrumM.lean`, other track) proves it. `AssemblyGap.lean` still takes it as an argument.

`openSeed` is asked of every published family because `UpstreamExistence` only says that one exists.
`su2_massGap_of_family` needs it for one family. That is the weakest form here.

## Results

`AssemblyGap.lean` (any gauge group)
- `energyGap_of_physicalGap`, `massGap_of_physicalGap`: `∃ m > 0, PhysicalGap C m` replaces
  `BoxPasses`. The same `m` serves every sequence of volumes.
- `physicalGap_of_seedAlongCouplings`: the recommended route. No calibration.
- `seedAlongCouplings_of_scalingSeed`, `seedAlongCouplings_of_boxPasses`: it is implied by a scaling
  seed with calibration (any length `ℓ`), and by `BoxPasses`.
- `seedAlongCouplings_iff_exists_length`: if every large coupling has some seed, it is equivalent to
  "a scaling seed with calibration, for some length `ℓ`".

`AssemblySU2.lean`
- `scalingSeed_of_su2ScalingSeed`: the lattice target of the main project is our `ScalingSeed`.
- `oneLoop_SU2`: the published slope for SU(2) is `11/(3π²)`, in every color frame.
- `calibrated_twoLoop_iff`, `calibrated_of_steps`: what calibration means for the couplings.
- `su2_massGap`, `su2_massGap_of_family`, `su2_massGap_of_su2ScalingSeed`. The last one starts from
  `SU2ScalingSeed` and needs the third hypothesis `calibration`.

## Normalizations

- Action. Here: `exp (-β ∑ₚ (1 - Re tr Uₚ / (n+1)))` (`boxEnergy`, `partitionFunction`). There:
  `β ∑ₚ (1 - Re tr Uₚ / d)` (`G5B_Wilson.lean:89`, `:117`), `d = n + 1 = 2`. Each unoriented plaquette
  is counted once on both sides, and Haar measure has mass one. So `β` is the same number; there is no
  factor. Proved: `partitionFunction_eq_ZqG`, `boxTest_SU2_iff`.
- Time is axis 3 here and axis 0 there. Permuting the sides does not change `Z`.
- `twoLoopLength` uses `β = 4/g²`, the usual relation for this action.
- Slope. `twoLoopLength β` grows like `exp (β/s)`, `s = 11/(3π²)`. The published statement has
  `β / log (1/a) → 2 · oneLoop`, and `oneLoop_SU2` proves that this is the same `s`. This settles the
  point left open in Track V (`C_A = 8` in their inner product).

## Calibration: how `beta N p` is chosen

Paths are in `lean/` of the published repository at `c1bb5a55`. I read statements and some proofs. I
built nothing there.

1. `beta N p` is the coupling of the finest level: `C.path.β N p N` (`YM/Source/Construction.lean:38`).
2. It is found by shooting: an intermediate value argument, for each `N` and `p` separately, picks the
   bare coupling for which the coupling at level 0 (unit spacing) is exactly `bar`
   (`YM/Shoot/Reach.lean:156`, `YM/RG/History.lean:230`). `bar` is one constant for all `N`, `p`.
3. One step obeys `|β(m+1) - β(m) - s log(block m)| ≤ drift` (`YM/RG/History.lean:214`). `drift` is at
   least 1 (`YM/PCalc/Loop.lean:112`) and at most `log(block) / J²`, `J → ∞` slowly (`History.lean:105`).
   The published slope is the sum of these bounds (`YM/Shoot/Race.lean:23`). The error is `o(log 1/a)`.

**Does an internal theorem give `twoLoopLength (beta N p) ≤ A · denominator N`?** I found none. The
sharper internal statements do not suffice as they stand:

- `YM/MatchingLedger/Compass/Sail.lean:27`: `β(m) - β(m+1) = α(N,m)` up to `β̂^(-0.08)`, where `α` is
  the one-loop shift and does not depend on `p`.
- `YM/Integration/FVA1Physical/Wilson/ResetRate.lean:15`: the same up to `β̂^(-0.1)/64`. The summed
  error is shown to vanish only on windows of fixed width (`:53`). Over all levels these bounds have no
  bounded sum: blocks are smaller than every power of `β̂` (`Compass/Deck.lean:84`), so there are too
  many levels. Nor could they: the two-loop term itself adds up to a multiple of `log β̂`.
- `α` is compared with `-s log(block)` only up to `drift`, as in 3.
- Only the first coefficient of the continuum beta function is computed
  (`YM/FVA2/Lambda/AtLast.lean`, `ms_to_position_slope`). I found no two-loop coefficient.

**The closest result** is `scene_reset_uniform`
(`YM/Integration/FVA1Physical/Wilson/SceneResetRate.lean:39`): the step equals a formal expression in
the coupling up to `14 β̂^(-(r+1/4)/2)`, for any order `r`, uniformly in `N`, `p`. For `r ≥ 2` this error
has a bounded sum. It would reduce calibration to finite-order lattice perturbation theory:
(i) `∑ (α + s log(block))` is bounded on the needed side; (ii) the next coefficient of the formal
expression is the two-loop one, up to terms with bounded sums. Neither is there, and (ii) is a real
calculation. The theorem assumes a `Docket`; runs with one exist (`RunReadout.lean:27`), but I did not
check that the published run is one of them.

`calibrated_of_steps` is the Lean form of this: a one-sided two-loop recursion with errors of bounded
sum gives `Calibrated twoLoopLength`.

## Which form of the open statement

Recommended: `SeedAlongCouplings`. It asks for less than `SU2ScalingSeed` with calibration, and it
matches the tuning: the coupling at unit scale is fixed, so "bounded physical size" means a bounded
number of unit cells. It does not make the problem easier: at unit scale the coupling is still weak
(Track V).

`SU2ScalingSeed` is a cleaner target, about the lattice alone. If it is proved, calibration remains.
Without two-loop precision no fixed length can replace it: by `exists_uncalibrated` the published
clauses about the couplings allow errors that no power of `β` absorbs.

## Uncertain

- `calibration` and `openSeed` are asked of every family with `Realizes`, not only the published one.
  I expect calibration to hold for all of them (a coupling that is too weak at unit scale should give a
  free limit, which `TraceTest` excludes), but this is a heuristic.
- The search covered about 37,000 files by name and by pattern, and names there are not descriptive. A
  two-loop statement under an unrelated name could have been missed.
- `ScalingSeed`, `Calibrated` and `SeedAlongCouplings` are sufficient. I did not prove that a mass gap
  implies any of them.
- The new modules are not imported in `MassGap.lean` or `Audit.lean`, since this track edits no
  existing file.

Credit: the published construction (Apache-2.0), only cited here. `toUGroup_SU2` and the comparison of
box tests follow `YangMills/TrackBJ/Continuum.lean` of the main project.
