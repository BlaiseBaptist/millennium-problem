# Track BJ: fidelity of the definitions

Status: part 1 and `docs/RESULTS.md` done. Part 2 (distance to the continuum) was dropped on instruction.
Files: `YangMills/TrackBJ/{Defs,Match}.lean`. `scripts/audit TrackBJ`: 79 declarations, axioms only
`propext`, `Classical.choice`, `Quot.sound`.

## Proved

`Defs.lean` imports Mathlib only. In `Match.lean`:

| Theorem | Statement |
|---|---|
| `Z_eq` (:83) | the Wilson partition function written from Mathlib equals `R5.ZqG su2 β ![a,b,c,d]`, all real `β`, sides `≥ 1` |
| `Z_eq_trace` (:185) | `Z(m+2,n,n,n)` is the integral of the iterated kernel `K` on the diagonal, `β ≥ 0` |
| `transferGap_of_hasGap` (:145) | Track A's `HasGap` gives `TransferGap`, a gap of the integral operator with kernel `K` |
| `su2_uniform_gap` (:209) | `0 ≤ β < 1/3`: one `m > 0` with `TransferGap β n m` for all `n ≥ 1` |
| `gap_of_boxDefect` (:217) | defect `≤ 0.058` at one `L ≥ 256` gives the gap `1/(200L)` for `n ≥ 2200 L` |
| `twoLoopLength_eq` (:226) | `twoLoopLength β` is `(b₀g²)^(b₁/2b₀²) exp(1/(2b₀g²))` at `g² = 4/β`, for `β > 0` |
| `b0_su2`, `b1_su2` (:237, :241) | `b₀ = 11/(24π²)`, `b₁/(2b₀²) = 51/121` |
| `classical_limit` (:256) | for a constant field in one plane and one colour direction, `β = 4/g²` gives the density `F²/2` |

Assumes: nothing. The general coefficients in `Defs.lean` (`11N/3`, `34N²/3`) are the textbook values,
typed in, not derived.

## Does `HasGap` mean the physical gap?

Yes, for the lattice theory in a finite periodic box:
- there is a top eigenvalue with an almost everywhere positive eigenvector, the vacuum;
- every orthogonal state is reduced by at least `exp(-m)` relative to the vacuum per lattice time step. This
  covers all momenta and all electric flux sectors, not only zero momentum;
- `Z_eq_trace` ties the kernel to `Z`, so it is the transfer matrix of this action.

Points to keep in mind:
- `m` is a lower bound in lattice units, not the mass. `HasGap` with `m ≤ 0` says nothing about a gap, so a
  theorem must state `m > 0`, as these do.
- The Hilbert space is all of `L²`, not only gauge-invariant states. Integrating the time links averages over
  gauge transformations, so the operator is zero on the rest and the gap is the same (paper argument).
- Uniform in the spatial volume is not a statement about the infinite-volume theory.

## Discrepancies found

None in the mathematics of the vendored definitions. In the text:
1. `Target.lean:9` says all three targets are open. T1 is a statement for each `β₁`, and it is proved for
   `β₁ < 1/3`.
2. `Target.lean` calls T3 a seed "bounded in physical units". That reading uses two-loop scaling as the
   definition of the lattice spacing. The statement itself only bounds `L` by `K · twoLoopLength β`.
3. `docs/PLAN.md` says T1, T2, T3 are ordered by strength. T3 does not contain T2: it covers only `β ≥ β₀`.
4. `docs/PLAN.md` ("Best range so far") still gives `1/(2√3)`; it is now `1/3`.
5. `MassGap/Transfer.md` and `TransferMain.lean` (worktree `ym-cloud`) still list `EuclideanToHamiltonian` as
   unproved. `SpectrumM.lean:293` proves it.
6. `PlaquetteBound` (Track Z) is presented as sufficient for T2; Track BD proves it equivalent.

## Failed

`Continuum.lean` did not build (the SU(2) gauge group instance and one shift identity). It was moved out, to
`/tmp/ym-bj/`. The same comparison is proved in `MassGap/AssemblySU2.lean:45` and `:59`.

## Next lemma

A converse to Track A: a uniform gap gives a seed at some `L`.

## Credit

The transport argument follows `PublicBridge.lean` of José Cláudio da Silva Junior (MIT).
