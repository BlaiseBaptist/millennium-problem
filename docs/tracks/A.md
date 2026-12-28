# Track A: seed implies a volume-uniform transfer gap

Status: goals 1-4 proved. Files: `YangMills/TrackA/{Purity,Operator,Gap}.lean`.
Axioms: `propext`, `Classical.choice`, `Quot.sound` only.

## Proved

`HasGap G hβ n m` (Operator.lean) concerns the actual operator `T = R5.transferOpG G` on
`L²` of the slice `(ℤ/n)³`: `‖T‖ > 0`; a unit, a.e. positive `e` with `T e = ‖T‖ e`; and
`‖T f‖ ≤ exp(-m) ‖T‖ ‖f‖` for all `f ⊥ e`. For every `G : UGroup d` and `β ≥ 0`:

- `symSpec`, `seed1_eq`, `seed2_eq`, `seed3_eq`.
- `defect_decay`: `SeedAt G β L`, `S ≥ L` give `defect G β S ≤ 2 exp(-S/(100 L))`.
- `gap_at_scale`: with `b ≥ L`, `n ≥ 2b`, `2 exp(-b/(100 L)) ≤ 0.008`, the gap is
  `1/(100 L) - log 156 / b`; also `0 ≤ log Z(t,n,n,n) - t log ‖T‖ ≤ (1/39) exp(-m t)` for `t ≥ n`.
- `gap_of_seed`: gap `1/(200 L)` for every `n ≥ 2200 L`.
- `gap_of_seed_asymptotic`: any `m < 1/(100 L)` for all large `n`.
- `uniform_gap_of_seed`: one `m > 0` for all `n ≥ 1` (not explicit: small `n` use compactness).
- `uniform_gap_of_T2`, `scaling_gap_of_T3`.
- `gap_strong_coupling`: unconditional for `0 ≤ β ≤ 1/100`, from `Dob.Seed.seed0_strong`.

## Assumes

The seed, as `SeedAt`, `SU2AllCouplings` or `SU2ScalingSeed`. The last two are open. Nothing else.

## Limits

- Finite-volume lattice statements, uniform in `n`. No infinite-volume or continuum limit is taken.
- `scaling_gap_of_T3` needs `n ≥ C * twoLoopLength β`; smaller tori get no rate.

## Failed

Nothing.

## Next lemma

The seed itself. Within this track: a converse (a uniform gap implies the seed at some `L`), which
would show T2 is equivalent to the gap rather than only sufficient. Not attempted.

## Credit

Purity theorem: SYLforge. Lean proof `Syl.purity_abstract` and the Wilson instantiation adapted in
`Purity.lean`: José Cláudio da Silva Junior (MIT), also the author of the vendored corridor.
