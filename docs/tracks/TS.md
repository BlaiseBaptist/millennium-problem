# Track TS: the two-spacing comparison

Status: **`TwoSpacing` is not proved.** It is expected to be true for `K` large enough, and it is false for `K < 1`. It does not hide
the infrared problem when `βr` is large. A much weaker form, `Carry`, is enough for T3 and is still open.

Files, in import order: `YangMills/TrackTS/{Weak,Sharp,Truth,Cells}.lean`; numerics in `num/`. `scripts/audit TrackTS`: 72 declarations, axioms
only `propext`, `Classical.choice`, `Quot.sound`. Notation: `ξ = twoLoopLength`, `D` the defect, `c₀ = 3π²/11`.

## Proved

| Statement | Where |
|---|---|
| `su2ScalingSeed_of_oneStep_carry`: T3 from `OneStep δ L₀ A` and `Carry su2 A L₀ e`, for `A > 4`, `e < 0.0385`, `δ + e ≤ 0.0385` | `Weak.lean:44` |
| `carry_of_scalingSeed`, `carry_iff`: T3 gives `Carry`; given `OneStep`, the two are equivalent | `Weak.lean:56`, `:75` |
| `carry_of_twoSpacing`: `TwoSpacing` gives `Carry` for every `e > 0`, under Track ME's rate condition | `Weak.lean:133` |
| `not_twoSpacing_of_lt_one`: `TwoSpacing` is false for `K < 1` | `Truth.lean:24` |
| `twoSpacing_of_scalingSeed`: T3 and `DefectFloor` give `TwoSpacing` with `C = 0`, for every `α` | `Truth.lean:43` |
| `z2_carry`: ℤ₂ satisfies `Carry` (`A > 0`, `L₀ ≥ 1`, `e ≥ 10⁻²⁸`) and has no seed for `β ≥ 1` | `Truth.lean:113` |
| `exponent_condition_sharp`: `4 (s - 1) < α` cannot be relaxed to `≤` | `Sharp.lean:210` |
| `coupling_errors_insufficient`: with a box `ξ^s`, `s > 1`, errors `(L/ξ)⁴ βr^(-κ)` are not enough, for any `κ` | `Sharp.lean:237` |
| `lossy_everywhere_insufficient`: a box `ξ^s` passing at every large `β` is not enough, for any `s > 1` | `Sharp.lean:257` |
| `carry_of_perCell`: Track G's closeness of blocked densities, with error `c ξ^(-α)` per block, gives `Carry` | `Cells.lean:36` |
| `cells_blow_up`: if `A log 2 > c₀`, then `(L/ξ)⁴ β^(-κ) → ∞` for the reference box, for every `κ` | `Cells.lean:66` |
| `su2ScalingSeed_of_orbit`: a decimation with box `≤ K ξ` gives T3 without any comparison | `Cells.lean:114` |
| `su2ScalingSeed_of_polyOrbit`: with box `≤ β^p ξ`, errors `C (L/ξ)⁴ βr^(-κ)`, `κ > 4p`, are enough | `Cells.lean:153` |

The three "not enough" results use Track BH's gas with one extra state. It has all of `Syl.SymSpec` but is **not a gauge
theory**. They say that the abstract argument cannot do better, not that SU(2) behaves this way.

## Assumes (all open for SU(2))

- `Carry G A L₀ e` (`Weak.lean:28`): for arbitrarily large `βr` there is `K` (it may depend on `βr`) such that at all large `β` some
  `L' ≥ 8`, `L' ≤ K ξ(β)`, has `D(β, L') ≤ max (D(βr, 2^⌊Aβr⌋ L₀) + e) 0.0385`.
- `DefectFloor μ b`: `D ≥ exp(-μ L/ξ)` for `L ≥ ξ`. Used only in `twoSpacing_of_scalingSeed`.
- `PerCell`, `OrbitStep`, `OrbitEnd`, `CouplingSpacing` (`Cells.lean`), and Track ME's `OneStep`.

## 1. Is it true as stated?

Expected, for `K` large. The edge cases:
- **`K < 1`**: false (`β = βr`). `su2ScalingSeed_of_oneStep_sharp` only assumes `0 < K`, so it is empty there. `K ≥ 1` should be stated.
- **Corrections to two-loop scaling**: a factor `1 + O(1/β)` in length. Bounded, so `K` absorbs it.
- **Rounding `L'`**: costs up to a relative `1/ξ(βr)`, so `α ≤ 1` on a route that needs matched couplings. Only `α > 0.12` is needed.
- **`D` not monotone**: only matters above the purity threshold. Below it `D` is antitone (`TrackX.wilson_defect_antitone`).
- **`L` just above `ξ(βr)`**: harmless. `ξ` is about `58/√σ` at `β = 2.4` (`ξ = 217`, `√σ a = 0.266` from memory), so if there is a gap, `D` is already
  tiny there. With `K` free one may take `L'` several times longer, and no lattice artifact matters. That is
  `twoSpacing_of_scalingSeed`.

**Monte Carlo.** It cannot test the statement: the data have `L ≤ 8` and `ξ(2.0) = 80`. As a check of scaling only, `num/kneed.py` finds the `K` for which
`D(β, L') = D(βr, L)` on Track BD's curves: 0.45 to 0.81 for `L → L'` = 2 → 3 and 2 → 4, 0.92 to 0.99 for 3 → 4, 1.3 to 1.5 for 3 → 6 and 4 → 6 (large errors).
So scaling holds within a factor of about 2, with no sign of a violation.

## 2. Does it hide the infrared problem?

No, for large `βr`.
- **ℤ₂**: `Carry` holds and there is no gap (Lean). It is easy there, since `D → 3 log 2` at fixed `L`. The full `TwoSpacing` should hold too (paper).
- **U(1), weak coupling** (paper): `β` does not run, so the fair comparison is at constant `β`, where it is trivial. With SU(2)'s `ξ(β)` put in by hand it
  should fail, because `D` grows like `log β` at every `L`. That is a failure of scaling, not of the gap.
- **SU(2) in 5D** (paper): the coupling falls with distance, `D` grows like `log(βL)`. The same two remarks apply.
- `PerCell` gives it without mentioning the size of any defect.

Two cautions. At small `βr` the comparison contains the seed (Track RB), so `b` must be large. And given `OneStep`, `Carry` is equivalent to T3, so whatever
`OneStep` does not supply has to be in it: two-loop scaling up to a constant, at every large `β`.

## 3. The weakest version

`Carry`. Compared with `TwoSpacing`: one box per `βr`, arbitrarily large `βr` instead of all, any dependence of `K` on `βr`, a fixed error (0.0185 if
`δ = 0.02`) instead of a power of the spacing, an upper bound only, and no condition linking `A` to `c₀`. By `carry_iff` nothing weaker works with `OneStep`.
The power of the spacing returns only when `Carry` is proved by adding up errors per block.

## 4. The published construction, and which errors are enough

- The reference box has about `(ξ^0.03)⁴` blocks of physical size at `A = 4`, `(ξ^0.056)⁴` at `A = 4.1`. This is exponential in `βr`. **Errors per block that are
  powers of the coupling can never be enough** (`cells_blow_up`, `coupling_errors_insufficient`). A power `ξ^(-α)` is needed, `α > 0.12` for `A` near 4,
  `α > 0.224` at `A = 4.1`. Symanzik's `a²` up to logarithms would leave much room.
- **In the source** (read at `c1bb5a55`, not built): cutoffs are compared at equal terminal coupling with no rate (`activity_cauchy`,
  `YM/FullVolume/Finale/Program.lean:282`), and without the vacuum constant. One step contracts differences by 1/16 (`ticket`,
  `YM/FullVolume/Gain/Rate.lean:94`). That is a power of the spacing only for bounded blocks. The block sizes are monotone in a grade
  (`Rolls.grow`), and `Buy.ladder` (`YM/Next/SCHEDULE/Pre.lean:56`) seems to force them to grow with it. So 1/16 per step is probably not enough, and a contraction by a
  power of the block size would have to be extracted. One of its cost bounds has the form `L^(-2/5)` (`Buy.cone`), which would do. My reading, unchecked.
- **Work of known type**: (a) that rate; (b) the same for the vacuum constant per site, on both tori; (c) locality in the volume (Track VD's `Winding`); (d) two-loop
  running to a bounded factor at every `β`, or only along the construction's couplings if the comparison is done on the continuum side. VD guesses 10,000 to
  20,000 lines for (c). I expect (a) and (b) to be of similar size; this is a guess.

**A smaller box instead.** Tune the bond-moving power: `ζ = 4 - x/κ` in place of 4, `κ` the current coupling, `x = 4 log 2/c₀ - 1 = 0.030`. This matches the one-loop
rate. `num/tune.rs`: `2^N/ξ` grows like `β^p` with `p` from 0.23 to 0.26 for `β` from 8 to 96 (0.36 between 96 and 128, unexplained, same on a finer grid). The usual step
gives a factor from `e^1.0` at `β = 8` to `e^11.3` at `β = 128`.
- Then errors `βr^(-κ)` with `κ` a little above 1 are enough (`su2ScalingSeed_of_polyOrbit`).
- With the two-loop term matched as well, the box has bounded physical size and no comparison is needed (`su2ScalingSeed_of_orbit`).
- **The price**: `OneStep` for the tuned step is stronger. The margin per step falls from about 0.0075 to about `0.024/κ`, and to a summable amount in the second case.
  The first needs `OneStep` to order `1/κ`, the second needs two-loop accuracy.
- The provable flow bound (Track SF) loses `β^6.5`, which would ask for `κ > 26`. A sharper one-link analysis is needed to use `p ≈ 1/4`.

## 5. Can the continuum chain use a gap that shrinks like a small power of the spacing?

Not by itself. The chain needs a seed at `L a ≤ K` with `K` fixed. A box `ξ^1.03` gives only a physical gap of at least about `a^0.03`, which tends to 0. In
`lossy_everywhere_insufficient` the box passes at every `β` and the limit has two degenerate states. A free field of mass `a^0.03` is a field-theory
example (paper). What would rescue it is a comparison between spacings with an error smaller than the loss, which is `TwoSpacing` again, and
`exponent_condition_sharp` says how small.

## Limits

- `PerCell` asks for closeness of densities off a set of mass `c M⁴ ξ^(-α)`. Large fields have a probability per block that does not fall with `βr`, so the densities must
  be close there too, or the comparison must be made for partition functions block by block. This form may be too strong.
- `OrbitStep` allows any weights `f`. For arbitrary `f` it may be as hard as T3. Only the tuned step above is meant.
- U(1) and 5D are paper arguments.

## Next lemma

For the owners of `OneStep`: test the tuned step numerically, since its margin is thin. For the comparison: a rate `den(M)^(-α)`, `α > 0.12`, in `activity_cauchy`, first at
fixed period and without the vacuum constant.

## Credit

`TwoSpacing` and the lossy seed: Track ME, after arhancanli's public notes. Blocked densities: OpenAI's O(4) paper, Track G. Gas family: Track BH.
ℤ₂ bounds: Tracks E and BF. Flow: Tracks BE and SF. Monte Carlo data: Track BD.
