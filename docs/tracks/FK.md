# Track FK: an ultraviolet statement plus a finite check

**The mass gap is not proved.** Labels: [Lean], [paper], [computed], [read], [guess].

## Verdict

1. **The reduction exists, and it is mostly not new.** Given one ultraviolet statement (U), the SU(2) scaling seed (T3) is *equivalent* to one strict inequality for one Wilson weight on one box [Lean].
   Track RB had this along the published couplings (`seedAlong_iff_reference`, `MassGap/Reference.lean:262`), Tracks G and ME had one direction.
2. **The decimation steps add nothing.** If (U) is strong enough to handle the steps above level `J`, it compares `f_0` with `f_(N-J)` directly. The steps below `J`, their signs and the derivative of `D` in the coupling are not needed [Lean].
3. **"Finite" does not mean "feasible".** The check is out of reach of every known method, at every coupling where (U) might be proved.
4. This is no mechanism. All infrared content sits in the value of one number, and nothing says why that number should be small.

What is new here: (U) at a *fixed* number of cells, so that any vanishing error is enough; the check at natural numbers; the version without a rate; the orbit form with one level; the ℤ₂ control for (U).

## The statements

`R(β)` is the side of a cell, between `s ξ(β)` and `t ξ(β)`; `s` may be small, so that a cell is weakly coupled. A box has `M` cells on a side. `D` is the defect. File: `YangMills/TrackFK/Main.lean`.

- **(U), densities, `CellUV`, open.** For each fixed `M` and each `βr ≥ b`: at all large `β`, the Wilson densities at `β` and `βr`, blocked to the same `M` cells, agree up to `e(βr, M)` and a constant per cell that is the same on both tori.
- **(U), values, `BoxCauchy`, open.** Weaker: `D(β, R(β) M) ≤ D(βr, R(βr) M) + e(βr, M)` at all large `β`.
- **(F).** Natural numbers `k ≥ b`, `M ≥ 1` with `D(k, R(k) M) + e(k, M) < 0.0385`.

| Theorem [Lean] | Says |
|---|---|
| `seed_iff_check`, `seed_iff_check_of_cellUV` | if `e(·, M) → 0` for each `M`, at any rate and with any dependence on `M`: T3 ⟺ (F). For densities the error counts 9 times |
| `seed_iff_limit` | with no rate: if `D(β, R(β) M)` has a limit `D∞(M)` for each `M`, then T3 ⟺ `D∞(M) < 0.0385` for some `M` |
| `su2ScalingSeed_of_orbitUV` | an orbit with box `2^N L₀ ≤ K ξ`, one-sided closeness per step with errors `r_i`, and **one** level `J` with `D(f_(N-J), 2^J L₀) + Σ_(i≥J) r_i ≤ 0.0385` give T3 |
| `finite_net_iff` | a strict inequality on a compact set of weights ⟺ finitely many inequalities with margins, using `abs_defectW_sub_le` of Track CR |
| `z2_box_limit`, `z2_check_fails` | ℤ₂: there are cells with side tending to infinity on which `D` converges at every `M`, to `3 log 2`. Every check with `β ≥ 1` and side at least 256 fails |

Axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`. Checked alone with `lake env lean`; no full build.

**The rate matters for (F), not for the logic.** With a computable `e` and `R`, (F) can be searched: a strict inequality between integrals of `exp(-k S)` over finitely many SU(2) links can be verified by a long enough expansion with exact moments [paper].
So, given an effective (U), a true T3 has a finite proof of this form. If T3 is false, the search never ends. With an ineffective (U), no single check proves anything.

## Does (U) hide something?

- **Not the infrared.** `M` is fixed before `βr` grows, so (U) is a continuum limit in a fixed finite physical volume, with weakly coupled cells. ℤ₂ satisfies the value form and has no gap [Lean].
- **At small `b` it does.** At `β = 0` every box passes, and a comparison from there is the whole seed (Track RB). (U) is ultraviolet only if `b` is large.
- **The marginal direction** enters once: in `R(β) ≤ t ξ(β)`, that is, two-loop running up to a bounded factor. The size of the cell is then tuned to equal coupling, so coupling errors do not add up in `e`. Along the published couplings `R` is the
  denominator and even this is not needed (Track RB).
- **Weaker than `PerCell` and `TwoSpacing`** (Track TS): those need an error of a power of the spacing, because their box has a number of cells that grows like a power of `ξ`. That box came from `OneStep`. Without `OneStep`, `M` is fixed and the condition goes away.
- **Closeness of normalized densities is not enough.** `D` is made of the normalizing constants. They must match up to `o(1)` on both tori. This is the vacuum constant, which the published construction leaves out [read: `Reference.md`, `UVAlong.md`]. Still missing there:
  the match of couplings between periods, the vacuum constant, and an explicit rate.

## Why the original idea with steps does not help

- **Plain decimation.** Its box is about `ξ^1.03`. Blocked to level `N - J`, `f_0` is far beyond its correlation length, not weakly coupled: the margins of about 0.0075 per step add up to order `β`. The two sides of a step are close, but the errors have no bounded sum (compare `cells_blow_up`).
- **Tuned decimation.** The box is at most `K ξ`, so the margins have a bounded sum (`budget_necessary`, Track TD). If the tail of the sum is small, they can be counted as errors, and `su2ScalingSeed_of_orbitUV` applies. Two terms of Track TD's slack depend on `β` and have a
  tail that is not small; they must be dropped, or the sign must be used to keep them out of `r`.
- **The tail is slow** [paper]. With margins of order `1/κ²` it is of order `1/κ_J`, with Track TD's slack of order `1/log κ_J`. The one-box form can have an error that is a power of the spacing. So the orbit form needs a larger check.
- **`diag_iff` is not contradicted.** The levels below `J` would say that more weights pass. T3 does not need them.

## How large is the check?

`D ≤ 0.03` at side about `2.1/√σ` [guess: a free gas of glueballs and strings, Track RB; string tension at `β = 2.5` from memory], then two-loop scaling [computed]. The larger torus has side `2L`.

| `βr` | side `L` | real variables | doublings down to 2.1 |
|---|---|---|---|
| 2.5 | 11 | `3·10⁶` | 2 |
| 3 | 40 | `5·10⁸` | 3 |
| 4 | 520 | `10¹³` | 7 |
| 10 | `4·10⁹` | `10⁴⁰` | 31 |
| `9·10⁵`, published start | `10^(10⁶)` | `10^(4·10⁶)` | `3.5·10⁶` |

- Accuracy: about 0.01 in `2 log Z - log Z`, where each `log Z` is of order `10⁶` already at `βr = 2.5`. In the weight: `0.01/(192 L⁴)`, about `4·10⁻⁹`.
- A plain expansion has degree of order `β` times the number of plaquettes: more than `10⁷` at `βr = 2.5`, with exact moments in `3·10⁶` variables. **No computer can do that**, and Track CAP found no better certified method beyond `β` of about 1 to 1.5 on far smaller boxes.
- Monte Carlo can estimate the number at `βr = 2.5`. That is no proof, and (U) with error below 0.03 from `βr = 2.5` is itself out of reach.
- CAP's chain (a certified action at unit scale, box `8⁴`) trades the large box for 8 to 31 certified coarse steps. That is a different finite check, with its own obstacle.

## Kill tests

| Theory | Step that fails |
|---|---|
| ℤ₂, large `β` | (F): `D` near `3 log 2` [Lean]. (U) holds in the value form |
| U(1), weak coupling | (F) at constant `β`, `D` near 1.9 or more [paper]. With SU(2)'s `ξ` put in by hand, (U) fails too |
| SU(2) in 5D | (U): no continuum limit with this scaling [paper] |
| Conformal window; adjoint Higgs phase; field W | (F): `D` stays above a positive number at every `M` [paper] |
| Two stacked theories | none. The clause may be true there; (F) passes only at very large `M`. So `M` cannot be bounded in advance |
| Very nonlinear actions | (U) starts only at large `b` [paper] |

Since (F) is a number and not an argument, passing these tests is no evidence for SU(2).

## Not done, and next

- (U) is not proved in any range. The orbit theorem was not applied to Track TD's weights.
- Port to the current goal: `seedAlong_iff_reference` (RB) followed by the last step of `su2_massGapStrong_of_tunedStepAlong` should give the strong goal for SU(2) from the published theorem, (U) along the couplings and one box. A few lines, not written.
- The only useful open piece is ultraviolet: the vacuum constant on two tori with an explicit rate (`Locality.md`, `LocalityStep.md`). It would make the reduction unconditional. It would not make the check feasible.

## Credit

Reference box and blocked densities: OpenAI's O(4) paper, Track G. One box and lossy seed: Track ME, after arhancanli's public notes. Equivalence along the couplings: Track RB. Compactness: Track CR. ℤ₂ bounds: Tracks E and BF. Purity: SYLforge, José Cláudio da Silva Junior.
