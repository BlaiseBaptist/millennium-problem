# The strong goal from two hypotheses

**The mass gap is not proved.** Lean proves that two hypotheses imply the proposed strong goal,
`YangMillsMassGapStrong`. The first is a published theorem whose proof we rebuilt and Lean's kernel accepts (`translation/README.md`). The second is an
open problem. The approved goal is still `YangMillsMassGap`; the strong goal implies it.

## The theorem

`yangMillsMassGapStrong_of_localDecay` ([StrongAssembly.lean](StrongAssembly.lean)).

**Assume:**

1. **Published existence** (`UpstreamFullExistence`). For every closed subgroup `G` of `U(n)` with simple
   nonabelian Lie algebra there are a free reference theory `B` and a family `C` of Wilson lattice
   theories on periodic four-dimensional boxes, with spacings `a_N → 0`, periods `ℓ_p → ∞`, couplings
   `β(N, p)` and local gauge-invariant lattice fields. Every sequence of periods has a subsequence along
   which the correlations converge, first as `a_N → 0`, then in the volume. The limit has all the
   published properties: Wightman axioms in every phase, stress tensor, operator product expansion,
   agreement with the free theory `B` at short distance, and the rest.
2. **Local decay** (`LocalDecay`), for connected `G` and each `B`, `C` as in 1. There is a rate `m > 0`
   such that, for every product `w` of lattice fields smeared at positive times, there is a constant `K`
   with the following property. For every time `s = 1, 2, …` and every `η > 0`, for all large periods and
   for infinitely many spacings,

   `| ⟨Θw · w(s)⟩ − |⟨w⟩|² | ≤ K exp(−m s) + η`.

   Here `Θ` is time reflection, `w(s)` is `w` moved by `s`, and lengths are in physical units.

**Then** for every connected `G` as in 1 the same `B` and `C` have limits, along a subsequence of every
sequence of periods, with all the published properties and with a **mass gap**: in the selected phase
the Hamiltonian has no spectrum in `(0, Δ)` for some `Δ > 0`, and the set of such `Δ` is bounded.

The proof gives `Δ = m`, the same for every limit of the family.

## Other versions

| Theorem | Open hypothesis |
|---|---|
| `yangMillsMassGapStrong_of_seed_or_localDecay` | The box test for simply connected `G`, local decay for the others |
| `su2_massGapStrong` | SU(2) only: the box test |
| `su2_massGapStrong_of_localDecay` | SU(2) only: local decay |

**Box test** (`SeedAlongCouplings`): there is `K` such that, for all large periods and infinitely many
spacings, some `L ≥ 256` with physical size `L a_N ≤ K` satisfies
`2 log Z(L × (2L)³) − log Z((2L)⁴) ≤ 0.058` at coupling `β(N, p)`, where `Z` is the Wilson partition function.
For a published family it implies local decay (`Strong.Realizes.localDecay_of_seed`).

## Status of the hypotheses

| Hypothesis | Status |
|---|---|
| Published existence | Published. Rebuilt here and accepted by Lean's kernel |
| Local decay | **Open for every group.** Expected to be true. It is the infinite-volume decay that a mass gap should produce |
| Box test | **Open.** Stronger than local decay. Expected for simply connected groups; not used for groups such as SO(3), where magnetic flux should make it fail ([OtherGroups.md](OtherGroups.md)) |

The open hypotheses are asked only of families with every published property. That is weaker than in
`su2_massGap` and `yangMillsMassGap_of_localDecay`, which ask it of families with part of them. If no such
family exists, the open hypothesis holds trivially, but then the published theorem is false.
Local decay is not known to be necessary for the conclusion: it concerns the average over phases, and the
conclusion only the selected one.

## On the published definitions

[translation/Translation/Strong.lean](../translation/Translation/Strong.lean) proves the same three
reductions from the published statement itself. The open hypothesis is then asked only of the published
constructions. The conclusion, `PublishedMassGap`, is the published statement for connected groups plus
`HasMassGap` for every limit, and it implies `YangMillsMassGapStrong`.
[PlugInStrong.lean](../translation/PlugInStrong.lean) applies this to the published theorem, so only the open
hypothesis is left. Run it as described in [translation/README.md](../translation/README.md), with
`translate-strong.sh` in place of `translate.sh`.

Tested on 2026-12-28 against the published statement with `sorry` in place of its proof; the published proof
was not built. Everything compiled and passed `leanchecker`. Of the 440 definitions and statements compared
between our build and the translated one, 371 are identical, 69 equal by definition and none different.
The reductions use only `propext`, `Classical.choice` and `Quot.sound`. The plugged-in results also show
`sorryAx`, which is the published theorem's missing proof.

## What still differs from Jaffe and Witten

- **Volume.** The coupling may change with the volume by a bounded amount, so different sequences of
  volumes may give different theories. The limit is not shown to be unique.
- **Phases.** Only the selected phase is said to have a gap.
- **Fields.** They match the invariant polynomials in the curvature through their behaviour at short distance, not
  through a prescribed lattice formula. `Θ = (β/2g) Tr F²` is not stated as an identity.
- **Operator product expansion.** Its coefficients are not prescribed.
- **Groups.** Connected closed subgroups of `U(n)` with simple Lie algebra. This is meant to cover every
  compact simple group, but that is not proved in Lean here.
- **More than was asked.** The statement requires a Wilson lattice limit and many technical properties. If
  one of them failed for the real theory, the strong goal would be false even if the mass gap were true.

Details are in [GoalStrong.md](GoalStrong.md), section D.
