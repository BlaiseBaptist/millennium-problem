# Track BF: the SU(2) twist ratio as a second running coupling; ℤ₂ control

**Status.** Part 1 (current, SU(2)): unconditional inequalities, plus reductions of T2 and Descent to
inputs that are **open**. T2 is not proved. Part 2 (parked, ℤ₂ control): complete. All files of this
track compile, contain no `sorry`, and pass `scripts/audit TrackBF` (2026-12-28). An intermediate
version of `Peierls.lean` and `Seed.lean` had errors and a `sorry`; the present files do not, so the
line "unfinished, not proved" in `docs/PLAN.md` is out of date.

# Part 1: vortex weight for SU(2)

Files, in import order: `YangMills/TrackBF/{VortexSymm,VortexBound,VortexDouble}.lean`. They do not
import Part 2.

Notation, on `L × (2L)³`: `v = vor G β L = 1 - Z_twist/Z` for the twist through one temporal plane;
`exc G β L` is the weight of the excited states inside the neutral sector; `D = defect G β L`.

## Proved, for every gauge group with `-1 ∈ G`, `β ≥ 0`, `L ≥ 2`

- `pel_le_vor`: `p_el ≤ (3/2) v`. One twist bounds all seven electric fluxes. Uses `Ztw_unit`, spatial
  symmetry of twisted partition functions, proved here for every group.
- `defect_two_sided`: with `p = (1 - p_el)(1 - exc)`, `-log p ≤ D ≤ -2 log p`.
- `defect_le_vor_exc`: `(3/2) v < 1 → D ≤ -2 log((1 - (3/2) v)(1 - exc))`.
- `seedAt_of_vor_exc`: `256 ≤ L` and `(3/2) v + exc ≤ 0.0285` give the seed. Converse
  `vor_exc_of_defect`: `D ≤ 0.058` gives `v ≤ 0.0582` and `exc ≤ 0.0564`.
- `vorB_double`: doubling one side of the twisted plane, on any box: `v' ≤ v² e^{D'} / 2`, where `D'` is
  the time defect of that box. `Ztw_swap01`: the two sides of the plane are interchangeable.
- `parallel_doubling`: doubling both sides of the twisted plane, `L × (2L)³ → 2L × 4L × (2L)²`, gives
  `v' ≤ e^{3D} v⁴ / 8`. This pushes the ratio towards 1 once `v < 2 e^{-D}`.
- `onset_of_su2AllCouplings`: T2 implies `TwistOnset su2 ε L₀` for every `ε > 0` and `L₀`.

## Assumes: the unproved inputs, each an explicit hypothesis

- `TwistOnset G ε L₀`: `∀ β ≥ 0, ∃ L ≥ L₀, v ≤ ε`. Open for SU(2). Necessary for T2.
- `NeutralGap G ε δ L₀`: `∀ β ≥ 0, ∀ L ≥ L₀, v ≤ ε → exc ≤ δ`. Open. Not shown to be necessary.
- `TransverseGrowth G U K L₀`: while `D ≤ U`, doubling the two sides across the twisted plane
  multiplies `v` by at most `K`. Open.

With them:

- `su2AllCouplings_of_vortex`: `TwistOnset` and `NeutralGap` with `(3/2) ε + δ ≤ 0.0285`, `L₀ ≥ 256`
  imply T2. **This is the smallest pair found.**
- `onset_improve`, `su2AllCouplings_of_coarse`: `TransverseGrowth` improves a coarse onset `ε₀` to every
  `ε > 0`, if `K e^{3U} ε₀³ ≤ 4` and a coarse neutral gap `(ε₀, δ₀)` holds. Then `D ≤ U` along the way is
  derived, not assumed. Example (hand arithmetic): `K = 16`, `δ₀ = 0.1` allows `ε₀ = 0.2`, against
  `ε ≤ 0.019` without it.
- `descent_of_vortex`: Track BH's `Descent` (unfolded) from `NeutralGap` and "from `D ≤ U`, one twist has
  `v ≤ ε` at some scale among the first `M` doublings". This asks less than `TwistDescent` and
  `NeutralDescent`: one twist, one scale, and a neutral bound only where the twist is already small.

## What is missing, and why reflection positivity stops

- Doubling **across** the twisted plane is the open direction. With `F = -log(Z_twist/Z)`,
  `F(2n) = 2 F(n) + D_tw - D`, where `D_tw` is the same defect for the twisted box. A lower bound on
  `Z_twist(2n)` needs an upper bound on `D_tw`: the twisted box must have one dominant state too.
  Positivity gives only `D_tw ≥ 0`, which is the wrong side.
- `TransverseGrowth` carries little that is special to SU(2). In a Gaussian (Coulomb) theory `F` is
  proportional to (area along)/(area across), so `K` near 4 is expected there as well. The SU(2) content
  is in `TwistOnset` and `NeutralGap`. For ℤ₂, `twistRatio_z2_le` (Part 2) makes `TwistOnset` false at
  every `ε < 1/2`, by the values at `β ≥ 1`. For U(1) it should fail in the Coulomb phase (heuristic).
- No monotonicity of `v` under a full doubling is proved.

## Literature

- Tomboulis–Yaffe: `Z_twist/Z → 1` fast enough gives an area law. That is confinement of Wilson loops,
  not a mass gap, so it does not supply `NeutralGap`. Statement taken from Greensite's review,
  hep-lat/0301023, through a search summary; the original was not read.
- Tomboulis, arXiv:0707.2179, claims the ratio tends to 1 at every coupling. Objections, from the appendix of
  Kanazawa, arXiv:0805.2742 (read in part), agreeing with Track F's reading of Ito–Seiler: (1) the common
  interpolation parameter `t*` is not shown to exist, since `∂Ψ/∂t ≠ 0` does not continue the solution
  to `λ = 1`; (2) for `r < 1` the modified recursion flows to weak coupling at large `β`; (3) no step is
  identified that fails for U(1).
- Nothing here uses decimation, an interpolation in `t`, or a comparison of couplings, so gap (1) is
  not repeated. The equivalent difficulty is not removed: it sits in `TwistOnset`.

## Next lemma

An upper bound on `D_tw` for SU(2) while `D ≤ U`, which gives `TransverseGrowth`. After that, `TwistOnset` at
a coarse `ε₀` such as `0.2`, which must fail for U(1).

# Part 2 (parked): no ℤ₂ seed at any scale for β ≥ 1

Files: `YangMills/TrackBF/{Loop,Peierls,Seed,Control}.lean`. Axioms of every headline theorem: `propext`,
`Classical.choice`, `Quot.sound`.

## Proved

With `z2 = TrackE.z2` (the matrices `±1`, `1 × 1`):

- `z2_no_seed`: `1 ≤ β → ∀ L, ¬ SeedAt z2 β L`. One `β₀ = 1` for all `L`.
- `exists_z2_no_seed`: `∃ β, 0 ≤ β ∧ ∀ L, ¬ SeedAt z2 β L`.
- `z2_not_allCouplings`: `¬ ∀ β, 0 ≤ β → ∃ L, SeedAt z2 β L`. The ℤ₂ analogue of T2 is false.
- `z2_seedUpTo_lt`: `SeedUpTo z2 β₁ → β₁ < 1`.
- `z2_control`: the ℤ₂ Wilson theory is `WilsonLike` (Track J), contains `-1`, and violates T2.
- `not_forall_group_allCouplings`: T2 is false when quantified over all `UGroup`s.
- `twistRatio_z2_le`: for `β ≥ 0`, `L ≥ 1` and every twist `m ≠ 0`,
  `Z_twist(m)/Z ≤ 8 L⁴ (6 e^(-2β))^(2L)` on `L × (2L)³`.

The defect:

- `z2_defect_lower`: for `β ≥ 0`, `L ≥ 2`,
  `3 log 2 - 7 · 8 L⁴ (6 e^(-2β))^(2L) ≤ defect z2 β L`.
- `z2_defect_lower_explicit`: for `β ≥ 1`, `L ≥ 256`, `3 log 2 - 10⁻²⁹ ≤ defect z2 β L`.
  The constant `3 log 2` is best possible: it is the limit as `β → ∞` at fixed `L` (Track E).

Step scaling. `StepDrop G U η L₀`, for any `UGroup`: for `L ≥ L₀` and `β ≥ 0`, a defect in
`[0.058, U]` at `L` drops by at least `η` at `2L`. It is Track BH's `NFP`, unfolded, with `b = 0`,
restated here because Track BH was unaudited and still being edited.

- `z2_not_stepDrop`: `3 log 2 < U → 0 < η → ∀ L₀, ¬ StepDrop z2 U η L₀`.
- `z2_step_dichotomy`: for **every** `U`, `η > 0`, `L₀`, ℤ₂ does not satisfy both `StepDrop z2 U η L₀`
  and `∀ β ≥ 0, ∃ L ≥ max L₀ 256, defect z2 β L ≤ U`.
- `not_forall_group_stepDrop`: for `U > 3 log 2`, no proof of the drop is uniform in the group.

## Assumes

Nothing beyond the hypotheses displayed.

## Argument (route b)

1. Track H (needs only `-1 ∈ G`): `exp(-D) = Σ_e q_e² exp(-D_e) ≤ q_0 = (1/8) Σ_m Z_twist(m)/Z`.
   So if the seven nonzero twist ratios are at most `ε`, then `D ≥ 3 log 2 - 7ε`. Spatial axis
   symmetry (`Ztw_perm`) reduces them to twists through the `(0,1)` planes.
2. Restrict to the directions 0, 1, 2. Frustrated plaquettes are edges between 3-cubes, and each cube
   has an even number of them. The twist makes the flux through every `(0,1)` plane odd.
3. Take a smallest even set of frustrated plaquettes with odd flux. A closed trail in it has odd
   flux too, otherwise removing it gives a smaller set. Its flux is the same in every plane `x₂ = c`,
   so it has at least `2L` distinct plaquettes (`exists_loop`).
4. Keep the first `2L` plaquettes `T` of the trail. There are at most `8L⁴ · 6^(2L)` choices.
   Flipping the signs on `T` changes the weight by exactly `e^(-2β·2L)`.
5. The flipped sum is a partition function with some sign field, so it is at most `Z` by the
   Griffiths comparison `TrackAA.Zs_le`. This step replaces the cancellation of small closed surfaces:
   no cluster expansion, no count of surfaces, no homology of small components.

A closed surface of area `L²` is not needed. A line of length `2L` in one 3D slice already beats `L⁴`.

## What it means

- A proof of T2 must use a property of SU(2) that ℤ₂ lacks. Test: replace `su2` by `z2` in the proof;
  some step must fail.
- It says nothing on whether T2 is true for SU(2), and it does not separate SU(2) from U(1).
- `β₀ = 1` is not sharp. The bound works for `β` a little above `(log 6)/2 ≈ 0.896` (0.92 is enough at
  `L = 256`, paper estimate). Non-backtracking trails would give about `(log 5)/2 ≈ 0.805`.
  The transition is expected at the self-dual point `log(1 + √2)/2 ≈ 0.441` (literature, not proved).

## How far the step-scaling control reaches

- It bites only for `U > 3 log 2 ≈ 2.079`. A claimed proof of the drop for SU(2) with such a `U` must
  fail for ℤ₂.
- For `U < 3 log 2` the drop is **not** refuted, and I expect it to hold for ℤ₂ (heuristic): at the
  first-order transition `D ≈ 2 log(1 + 8x) - log(1 + 8x²)` with `x → x²` on doubling, and `D ≤ U`
  keeps `x` below 1. ℤ₂ then fails the other input instead: at `β ≥ 1` no scale `L ≥ 256` has
  defect at most `U`. So for `U < 3 log 2` the group-specific content sits in the ultraviolet input.
- `U = 3 log 2` exactly is not decided.

## Where the argument breaks for SU(2)

Use the split of Track AA: `U_ℓ → ±U_ℓ`, with ℤ₂ couplings `κ_p = β Re tr U_p / 2` given `U`.

1. **`Wt_flip`, the main break.** For ℤ₂ a frustrated plaquette costs exactly `2β`. For SU(2) flipping
   the signs on `T` gains only `exp(-2β Σ_T |Re tr U_p|/2)`, and `Re tr U_p` can be near 0. There is
   no gap, so there is no uniform gain per plaquette.
2. **`cube_cob` and `flux_cob`.** They say the signs multiply to 1 around a cube and over a plane. The
   signs of `tr U_p` for SU(2) do not: a cube can carry a ℤ₂ monopole. A frustrated line can then end,
   and the twist can be spread over a plane by many small rotations, so no line of length `2L` is forced.
3. **`Sw_le`.** Given `U`, Griffiths bounds the flipped sum by the one with couplings `|κ_p|`, not
   `κ_p`. So `Z_s ≤ Z` for arbitrary sign fields `s` is not given by this proof for SU(2).
   (`Z_twist ≤ Z` does hold, by Track H.)

What breaks is the **discreteness** of ℤ₂. All three failures occur for U(1) too, which is expected to
have a massless phase. So this comparison shows where continuity enters, not where non-abelian
structure enters. A proof for SU(2) needs a further step that fails for U(1).

## Failed or rejected

- Routes (a) and (c) were not tried; (b) closed first.
- Refuting the step drop for ℤ₂ at every `U ≥ 0.058`: not possible by this route, see above.

## Possible continuation (parked)

The same failure for U(1) at large `β` (Coulomb phase: `Z_twist/Z` bounded away from 1 uniformly in
`L`). The sign-flip argument does not apply there, since frustration can spread out at small cost.
