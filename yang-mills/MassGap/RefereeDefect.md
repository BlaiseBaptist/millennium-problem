# Referee's report: `HalfDefect`, and what is needed beside it

**The mass gap is not proved.** Labels: [Lean] is in `RefereeDefect.lean` unless another file is named, [paper] is an argument I did not
formalize, [guess] is neither.

## Verdict

1. `HalfDefect` is plausible for SU(2), and I found no cheap reason for it to be false or vacuous. It contains no infrared information: a conformal theory passes it.
2. Beside a defect bound, no boundary conditions and no large period are needed. One torus of fixed physical size, decay of its slice observables, and a bounded defect give the box test [Lean].
3. **That pair is stronger than `SeedAlongCouplings`, which was already on file.** Every pair I found is a sufficient condition for a known form of the gap, not a weaker statement. The pairs differ only in
   what has to be estimated.
4. For words, decay at half the period is enough with no defect clause at all [Lean]. That is a finite-volume form of the gap itself.

## 1. `HalfDefect`

Let `μ_i` be the eigenvalues of the transfer operator on a slice of side `2h`, and `S(t) = Σ (μ_i/μ_0)^t`. Then `D(h) = 2 log S(h) - log S(2h)`. This is the Rényi entropy of order 1/2 of the thermal
state at time length `2h`. It is at least 0, and it counts the states that are still excited at half the period.

- **Truth for SU(2)** [paper]. The bulk terms of the two tori cancel exactly. At fixed `P`, if the spectrum on a slice of side `P` has a continuum limit with finite traces, `D` tends to a finite number as `N → ∞`. For a
  confining theory that number tends to 0 as `P → ∞`: glueballs give about `P³ e^(-M P/2)`, and electric flux around the slice about `e^(-σ P²/2)`. So the clause asks for much less than one expects.
- **The order of limits matters.** At a fixed lattice size `D` tends to infinity with `β` (`TrackE/SU2.lean:129` in the main project). The clause escapes this because the physical size is large before `N` grows.
  It needs couplings `beta N p` whose physical scale does not drift to zero as `p` grows. With such a drift the gap clause would fail too.
- **Not vacuous.** The clause quantifies over `h` with `2h` equal to the side. It would be empty for odd sides, but published families have period divisible by 4 (`even_period`, `Ultra.lean`).
- **Measured defects** (`docs/tracks/BD.md`): `D(2.3, L)` is 14.64(4), 7.5(1), 1.8(2) for `L = 2, 3, 4`, and 1.2(6), 1.2(1.2) for `L = 6, 8`. It falls quickly with `L`, as expected. The errors at `L = 6, 8` are far above
  0.058, and the boxes are small in physical units. So the data are consistent with the clause and do not test it.

| Kill test | `HalfDefect` | Infrared clause | Comment |
| --- | --- | --- | --- |
| Massive free field | holds | holds | [paper] |
| Free photon | see the comment | fails | A gas of photons gives a bounded `D`. The compact zero modes of U(1) add about `(3/2) log β`, which is unbounded if `β → ∞` with `N` at fixed `p`. `Ultra.md` section 5 is right only for bounded `β` [paper] |
| Conformal window | holds, `D` tends to a positive constant | fails | So the clause alone never gives a gap [paper] |
| Independent rings, about `P³/a³` | fails | holds | `D` is proportional to the number of rings. The words do decay there, so the clause is not necessary for `LocalDecay` [paper] |
| `k` decoupled copies | holds for fixed `k`, `D` is `k` times larger | holds | Fails if `k` grows with `N` faster than the bound allows [paper] |
| ℤ₂ or SO(3), several flux sectors | holds | fails | [paper] |

The free photon must fail the box test: on a slice of side `2h` its lowest 12 states have ratio `e^(-π)` at time `h`, so `D` is about 1 [paper].

## 2. One box instead of all periods

Let `h = 2q`, and take tori with cross-section `(2h)³`.

`defectAt_le_of_sliceDecay` [Lean]: if slice observables at distance `h` decorrelate with factor `η`, and `2 log Z(q) - log Z(2q) ≤ U`, then `D(h) ≤ 4 e^(3U/2) √η`.

*Proof.* The defect at `q` gives `S(q) ≤ e^U`. The step `eigen_le` of `UltraSlice.lean` gives `(μ_i/μ_0)^h ≤ 4 η e^U` for every excited state. So `(μ_i/μ_0)^q ≤ 2 √η e^(U/2)`, and the excited part of `S(h)` is at most this times `S(q)`.
The shorter time supplies the entropy bound, and the decay supplies the smallness.

`seedAlongCouplings_of_oneBox` [Lean]: `OneBox C Q η U` with `η e^(3U) ≤ 2/10⁴` gives `SeedAlongCouplings`. Hence `su2_massGapStrong_of_oneBox`. `Q` is a fixed physical length.

| | `GapCondition` + `HalfDefect` | `OneBox` |
| --- | --- | --- |
| Boundary links | every configuration, or graded with a roughness | none: expectations on a torus |
| Physical size | all large `P` | one, `4Q` |
| Defect | at most `εP` at all large `P` | at most `U` at one size, so ultraviolet only |
| Decay | exponential in `P` | one number `η` below an explicit threshold |
| Spacings | infinitely many for the gap, all small ones for the defect | infinitely many for both |
| Free photon, conformal window | gap clause fails | must fail for any theory without a seed, by the theorem |

- The infrared part of `OneBox` follows from block relaxation on that one torus (`sliceDecay_of_relaxing`, `Ultra.lean`). It does not need it.
- `OneBox` is plausible for SU(2) with `Q` large: for a massive Gaussian field the largest correlation of two slices is `e^(-m h)`, in any volume and at any spacing [paper].
- `p` still appears, because the coupling is `beta N p`. The torus of side `4Q` at that coupling need not belong to the family, so the published theorem says nothing about it.
- Rough configurations still occur in the state, but only with their probability.

**Partition functions only** [Lean: `defectAt_le_of_long`]. The decay can be replaced by the defect of a longer box, `2 log Z(2h) - log Z(4h) ≤ δ`. With `e^δ - 1 ≤ ρ⁴` one gets `D(h) ≤ 2 ρ e^U`. This is interpolation between a short and a long time at
one cross-section. It has no observables, but it is a statement of the same kind as the box test.

## 3. The other candidates

- **A finite list of observables, or a cone.** Not enough with `HalfDefect` [paper]. In a product of a gapped theory and one light mode, observables of the first factor decay and the defect stays bounded, but the
  slice has no gap. The proof needs the test functions `conj(ψ_p) ψ_q / k` for the unknown eigenfunctions. A list works only with a lower bound for its overlap with the second eigenfunction. I know none.
- **One eigenvalue ratio at one box.** This is what section 2 uses (`slabDefect_double_le`). By the theorem it is stronger than the box test.
- **Decay of the defect.** A bounded defect is not enough, since a conformal theory has a constant one. Any condition on the defect alone must bring it below the constants of all such theories. The purity theorem says that 0.058 does.
- **Words instead of slice observables** [Lean: `localDecay_of_halfDecay`]. If every word has connected correlation at most `e^(-mP)` at half the period, at large `P` and infinitely many `N`, then `LocalDecay (2m)` holds, by reflection positivity. `HalfDefect`
  is not needed. The bound allows any prefactor that grows slower than exponentially in `P`, at a slightly smaller `m`. A massless photon has a power of `P` and fails. But the rate must be common to all words, and this is just the gap for words on a finite torus.

## 4. Is this progress?

Logically, no. `SeedAlongCouplings` already says: one box of bounded physical size, partition functions only, infinitely many spacings, no boundary links. `OneBox` implies it. In the main project `seed_iff_gap_uv` (`TrackCV/Seed.lean:177`) shows that at
fixed `β` a seed is the same as a uniform gap and a sublinear defect. So the weakest statement beside a defect bound is the gap, and the box test is its one-number form.

As a method there is a small gain. The number 0.058 for the sum over all excited states splits into an ultraviolet bound `U`, which may be large, and the decay of the slowest slice observable. The doubt about rough boundaries does not touch this route. I have no method for the decay.

## 5. Suggested changes

1. List `OneBox` beside `GradedCondition` + `HalfDefect`, marked as stronger than `SeedAlongCouplings`.
2. In `Ultra.md` section 5, say that the free photon has a bounded defect only at bounded `β`.
3. The ultraviolet estimate worth proving first is the bound `U` at one fixed `P`. The growth in `P` is needed for the route with all periods only.

## 6. Check

`LEAN_NUM_THREADS=2 lake env lean -j2 MassGap/RefereeDefect.lean`. Five theorems are audited; they use only `propext`, `Classical.choice` and `Quot.sound`. I did not run the full build or `check.sh`, and no simulation. The file is not imported in
`MassGap.lean`.
