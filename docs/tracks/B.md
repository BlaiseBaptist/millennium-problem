# Track B: the seeded couplings

Files, in import order: `YangMills/TrackB/{Coupling,Upgrade,Openness,Critical,Equicontinuity}.lean`.
Check with `scripts/lean-slot lake build YangMills.TrackB.Equicontinuity`.

T2 is not proved. It is reduced to a "no critical point" statement, in four equivalent forms.

## Proved, for every `G : UGroup d`

`seededSet G = {β | 0 ≤ β ∧ ∃ L, 256 ≤ L ∧ defect G β L < 0.058}`.
`leastSeed G β = sInf {L | SeedAt G β L}` (junk value 0 if empty; statements also assert existence).
`IsCritical G βc`: `0 ≤ βc`, every `0 ≤ β < βc` is seeded, and `0.058 < defect G βc L` for all `L ≥ 256`.

| Theorem | Statement |
|---|---|
| `ZqG_pos`, `analyticAt_ZqG`, `analyticAt_defect` | `Z > 0`, and `Z` and the defect are real analytic at every real `β` |
| `abs_defect_sub_le` | `β ≤ β'` gives `\|defect β' L − defect β L\| ≤ 192 L⁴ (β' − β)` |
| `defect_upgrade` | `0 ≤ β` and `SeedAt G β L` give `defect G β (400 L) < 0.037` |
| `exists_seedAt_iff_lt` | for `β ≥ 0`, the `≤ 0.058` and `< 0.058` seeds define the same couplings |
| `isOpen_seededSet_rel` | the seeded set is open in the subtype `[0, ∞)` |
| `Icc_subset_seededSet`, `Ico_subset_seededSet` | it contains `[0, 1/100]`, and `[0, 1/18)` |
| `SeedUpTo.extend` | `0 ≤ β₁` and `SeedUpTo G β₁` give some `ε > 0` with `SeedUpTo G (β₁ + ε)` |
| `seedAt_extend` | `SeedAt G β L` and `10¹⁵ (β' − β) L⁴ ≤ 1` give `SeedAt G β' (400 L)` for `β ≤ β'` |
| `seedUpTo_of_lt`, `seedUpTo_explicit` | `SeedUpTo G β₁` for every `β₁ < 1/18`; in particular `1/100 + 1/25` |
| `not_allCouplings_iff` | the seed fails at some coupling iff a critical `βc` exists (unique: `IsCritical.unique`; `βc ≥ 1/18`: `IsCritical.ge`) |
| `allCouplings_iff_isClosed` | all couplings seeded iff the seeded set is closed (closed in `ℝ` or in `[0, ∞)`: `isClosed_seededSet_rel_iff`) |
| `allCouplings_iff_bounded` | iff for every `β₁`, seeds exist on `[0, β₁)` and `leastSeed ≤ M` there |
| `allCouplings_iff_apriori` | iff for every `β₁`, *if* `[0, β₁)` is seeded *then* `leastSeed` is bounded on it |
| `allCouplings_iff_equicontinuousOn` | iff the functions `β ↦ defect G β L`, `L ≥ 256`, are equicontinuous on `[0, ∞)` |
| `IsCritical.tendsto_leastSeed` | `leastSeed G β → ∞` as `β ↑ βc` |
| `IsCritical.rate` | a seed `(β, L)` with `β < βc` has `1 < 10¹⁵ (βc − β) L⁴`, so `L ≳ (βc − β)^(−1/4)` |
| `IsCritical.steep` | for `β < βc`, some `S ≥ 256` and `x ∈ (β, βc)` have `∂_β defect(x, S) > 0.021/(βc − β)` |
| `IsCritical.excited` | at `βc`, for all `L ≥ 256`, `Z(L × (2L)³) > 1.029 · μ₀ᴸ` with `μ₀` the top transfer eigenvalue of the slice `(2L)³` |

The SU(2) cases are `su2AllCouplings_iff_{isClosed,bounded,apriori,equicontinuousOn}` and
`su2_critical_of_not`.

The bounded form needs the seeds' existence stated with the bound: with `sInf ∅ = 0`, a bound on
`leastSeed` alone would be satisfied by couplings with no seed. The a priori form is the one to attack.

## Assumes

Nothing beyond the definitions. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## Credit

`symSpec` is adapted from `bridge/Purity/SylWilson.lean` in JoseClaudioSJr/yang-mills-mass-gap-lean
(MIT). `Syl.purity_abstract` and `Dob.Seed.seed0_bound` are vendored from there; `1/18` is the
threshold of that Dobrushin bound with `L → ∞` in place of its fixed `L = 512`.

## Does anything about SU(2) exclude `βc`?

Not found. What blocks it (the remarks on other groups are from the literature or heuristic, not
proved here):

1. Every theorem above holds for every closed unitary group, and for some groups `βc` should exist.
   Openness, analyticity, purity and reflection positivity therefore cannot suffice.
   - ℤ₂: at large `β` the flat sectors make the defect tend to a positive constant (Track E).
   - U(1): 4D compact U(1) has a massless Coulomb phase (Guth; Fröhlich–Spencer).
   - SU(N), `N ≥ 5`: numerics show a first-order bulk transition on the Wilson axis. Two coexisting
     phases give `Z ≈ 2 e^{−fV}`, so the defect should tend to `log 2 > 0.058` there, although the
     theory is believed to confine on both sides. So "compact, connected, simple, non-abelian" is
     not enough either: T2's analogue for SU(5) is expected to be false. A proof must
     use something that separates SU(2) from SU(5), and must rule out phase coexistence as well as a
     massless point.
   - Finite subgroups of SU(2), such as the binary icosahedral group, should fail at large `β`, so
     the continuous group matters, not only its approximate values.
2. Analyticity is for fixed `L`. The Lipschitz constant grows like `L⁴`; equicontinuity asks for
   control uniform in `L`, which is the absence of a phase transition itself. Our route gives no
   uniform constant because the seed at `β` controls only `β' − β ≲ L⁻⁴`.
3. `rate` and `steep` do not contradict anything known: `leastSeed` may grow as fast as it likes.
   In particular an upper bound such as `leastSeed β ≤ C (βc − β)^(−a)` with `a < 1/4` would
   exclude `βc`, but we know no such bound.
4. Strong-coupling methods stop at a fixed `β`; weak-coupling methods control a box only while its
   side is below about `twoLoopLength β`, where the defect is not yet small. The intermediate range
   has no estimate for SU(2) specifically.

## Next lemma

For SU(2): if `[0, β₁)` is seeded, bound `leastSeed` on `[0, β₁)`. It would suffice to bound
`sup_{S ≥ 256} |∂_β defect(β, S)|` locally uniformly in `β` (by `IsCritical.steep`). The
derivative is a difference of plaquette expectations on two tori times the volume (Track I), so what
is needed is that this difference be `O(S⁻⁴)`, uniformly up to `β₁`.
