# Track J: obstructions

Files: `YangMills/TrackJ/{Structure,Wilson,TwoLevel,FirstOrder,Ring,Main}.lean`.
Check: `scripts/lean-slot lake build YangMills.TrackJ.Main` (prints the axioms).

## The structure

`WilsonLike Z` (`Structure.lean`) for `Z : ℝ → ℕ → ℕ → ℕ → ℕ → ℝ` has three fields:

1. `symSpec`: `Syl.SymSpec (Z β)` for every `β ≥ 0`.
2. `laplace`: for every box, `Z β a b c d = ∫ exp(-β s) dν(s)` for all real `β`, with `ν` a
   probability measure on `[0, 12·abcd]`.
3. `strong`: the bound of `Dob.Seed.seed0_bound`, for all `β, s, R, L` in its range. With `L = 512`
   it gives the seed for `β ≤ 1/100`.

Derived from it, not assumed: `Z 0 = 1`; `0 < Z`; `exp(-12 β V) ≤ Z ≤ 1` for `β ≥ 0`; `log Z`
antitone, convex and real-analytic in `β` (`WilsonLike.elementary`); `log Z` per unit length antitone
in the length (`WilsonLike.freeEnergy_antitone`).

## Proved

- `wilson_wilsonLike (G : UGroup d) : WilsonLike (wilsonZ G)`, for every gauge group, where
  `wilsonZ G β a b c e = ZqG G β ![a,b,c,e]`. The abstract defect, T2 and T3 at `wilsonZ` are
  definitionally those of `Target.lean`.
- `defectOf_extensive`: a factor `exp(-c(β)·abcd)` does not change the defect. Used to compute the
  defect of both families.
- `FirstOrder.exists_wilsonLike_not_allCouplings (B)`: some `WilsonLike Z` meets the seed at every
  `L ≥ 256` for all `β ∈ [0, B]`, and has defect exactly `log 2` at every `L > 0` for some `β > B`.
- `wilsonLike_not_imp_allCouplings (B)`: so `WilsonLike` plus the seed on `[0, B]` does not imply T2,
  for any `B`. Tracks C and D cannot reach T2 by enlarging the range alone.
- `Ring.fam_wilsonLike`, `Ring.fam_allCouplings`, `Ring.fam_late`: a `WilsonLike` family that
  satisfies T2, but for every `K` has `K · twoLoopLength β < L` at every seeded `L`, for all large `β`.
- `wilsonLike_allCouplings_not_imp_scaling`: so `WilsonLike` plus T2 does not imply T3.
- `obstruction`: the three facts above in one statement, for SU(2).

## The families

Both are `f^V + g^V`, `V = abcd`, in `q = exp(-σβ)`; the eigenvalues in each direction are `f^(bcd)`
and `g^(bcd)`. The work is showing nonnegative coefficients in `q` for every `V`.

- First order: `f = (A/2)(1 + rq + 2r²q²)`, `g = A(1 + q − 2q²)`, `r = 2^18`, `A` fixed by `f(1) = 1`.
  `g^V` alone has negative coefficients. In degrees `≤ V/18` they are positive by a recursion; above
  that `f^V` dominates. The starting idea `1 + w^V` fails here: at `β = 0` it needs `w = 0`, and
  coefficientwise domination of `g` by `f` allows equality only as `β → ∞`.
- Ring: `f = (1+q)/2`, `g = (1−q)/2`, `σ = 12`. This is the 1D Ising model on a ring of `V` spins. The
  seed needs `8L⁴ ≳ e^{12β}`, so `L ≳ e^{3β}`, against `e^{2.69β}` for the two-loop length. `σ = 12`
  is the largest value the support bound `12V` allows.

On paper, not in Lean: the first-order family has a single crossing (`f − g` is a quadratic in `q`
with one positive root), so it fails T2 at one coupling only.

## Assumes

Nothing. No theorem has an unproved mathematical input as a hypothesis.

## What the families lack, and what a proof must use

What is proved is only this: a proof of T2 or T3 must use something that does not follow from
`WilsonLike`. The rest of this section is judgement and literature, not Lean.

| Property of SU(2) theory | First order | Ring | Enough by itself? |
|---|---|---|---|
| 4D locality (nearest-neighbour action, product Haar measure) | not built in | local in 1D only | No: ℤ₂ and U(1) gauge theory are local |
| Gauge invariance, centre and flux sectors | absent | absent | No: same examples |
| Non-abelian group | absent | absent | Probably not: finite non-abelian groups are expected to order at large `β` |
| Continuous group with asymptotic freedom | absent | absent | Needed for T3; no known proof route |

- U(1) in 4D has a massless phase at weak coupling (Guth; Fröhlich–Spencer), and ℤ₂ orders (Track E).
  So a proof of T2 must separate SU(2) from abelian groups. `wilson_wilsonLike` holds for all of them.
- Wilson-action SU(N) with larger N is reported numerically to have a first-order bulk transition. At
  coexistence one expects a defect near `log 2`, as in our first family. If so, a T2 proof cannot work
  uniformly for all SU(N); it needs input particular to SU(2).
- T3 needs control of the rate at which the scale grows. T2 with no rate is not enough.

## Limits

- The structure sees only untwisted box partition functions. It says nothing against arguments that
  use twisted partition functions, Wilson loops, plaquette correlations, or the DLR equations.
- Fixed-order strong-coupling coefficients of SU(2) are not in the structure. The ring matches the SU(2)
  mean action `6V` for `V ≥ 2` but not its variance (paper computation), so adding them would exclude
  these two families. Whether modified families survive is open.
- The two violations are by two different families.

## What failed

Nothing planned was dropped.

## Next lemma

Add locality: a family given by a reflection-positive nearest-neighbour action with product a priori
measure, violating T2. ℤ₂ from Track E would do it: apply `wilson_wilsonLike` to that group.
