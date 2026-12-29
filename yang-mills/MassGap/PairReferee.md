# Track PD: second reading of `PairDecay`

**The mass gap is not proved.** `PairDecay` is open. Labels: [Lean] checked, [paper] argued here, not formalized.

## 1. Verdict

`PairDecay m` says: for every word of observables, the lattice pair moments at time distances `s ≤ s'` differ by at most `K exp(-m s)`, up to an
error that vanishes for large periods. "Published family" means a lattice family with `Strong.Realizes`. "Phase" means one of the pure theories
into which the infinite-volume limit splits. The goal speaks about one of them, the selected phase.

1. **The clause is sound.** I found no wrong quantifier. For a published family it is neither trivially true nor trivially false.
2. **We now know exactly what it says** [Lean]. For a published family and `m > 0`, `PairDecay m` holds if and only if every sequence of volumes has
   a refinement with a published limit in which **every phase** has the gap `m`. The number `m` is the same for all sequences.
3. **So it is a gap statement, not a step towards one.** It asks two things beyond the goal: a gap in the phases that are not selected, and one `m`
   for all sequences of volumes. If each limit has one phase, only the common `m` remains.
4. **It can fail** and **it can hold**, for real lattice families with the real definition [Lean]. Those families are not published ones.
5. **A weaker clause is enough** [Lean]: `PairDecayAlong` lets `m` depend on the sequence of volumes. I recommend it for the main theorem.

I did not prove or refute the clause for SO(3) or any other group.

## 2. Quantifiers

| Question | Finding |
|---|---|
| `K` before `s, s'` | Needed. If `K` may depend on `s, s'`, the clause is true for every published family and every `m` [Lean, `free_constant`] |
| `K` depends on the word and the test | Right. The constant found in the converse is `exp(m)` times a bound for the pair moment at distance 1 |
| `K` independent of the sequence of volumes | Automatic. Moments of a published family are bounded for large periods [Lean, `smear_bounded`] |
| Infinitely many `N`, different for each `s, s', η` | Harmless. For a published family the limit in `N` exists along all `N`. "Infinitely many" and "all large" are equivalent [Lean, `pairDecay_iff_uniform`] |
| Start at `s = 1` | Harmless. Changing the start changes only `K` [paper] |
| The same `m` for all words | Right. A gap is one number for all states |
| `star'` | The laws determine the adjoint insertions for all small spacings, so all choices give the same moments [Lean, `TokenLaws.smear_eq`] |
| Can `TokenLaws` be empty? | Not for a published family: its data contain such an adjoint (`tokenLaws`). For other families it can be empty, and then the clause is true for no reason. The main theorem does not use it there |
| `m ≤ 0` | Not a gap. The main theorem asks for `m > 0` |

## 3. Converse and what is extra

The previous status said that `LocalDecay` is not known to imply `PairDecay`. For a published family it does, with the same `m` [Lean,
`pairDecay_of_localDecay`]. The two bounds are compared after the limits, where the choice of `N` no longer matters.

**Several phases or flux sectors.**

- The weight of a phase does not matter, only that it occurs. A light phase without a gap already makes the clause false [Lean, `not_pairDecay`],
  even if the selected phase has a gap. `two_phases_never_settle` shows the same with explicit numbers.
- Flux sectors with different one-point values are allowed. That broke `LocalDecay`, not `PairDecay` [Lean, `sector_pairDecay`, `sector_not_localDecay`].
- The earlier refutation (a box update keeps the flux class) does not apply. This clause contains no update and compares no boundaries.
- Would the published statement allow a gapless phase next to a gapped selected one? I found nothing that excludes it, but I built no example.
- A clause about the selected phase only would be weaker still. The lattice moments see only the mixture, so I see no way to write it as a statement about them [paper].

**What `PairDecayAlong` says** [Lean, `pairDecayAlong_iff`]: every sequence of volumes has a refinement with a published limit in which every phase has
a gap `m > 0`, where `m` may depend on the limit. It gives the goal for one family (`withMassGap_of_pairDecayAlong`).

## 4. Controls

All use coupling 0, so the links are independent. The insertions are sums or products over many links.

| Family | Group | Result |
|---|---|---|
| Noise averaged in time with weight `(1+t)⁻²` | every group with more than one element, so SO(3) and SU(2) too | `PairDecay m` false for every `m > 0` |
| Phase factor of the links within 4 time units | ℤ₂ | `PairDecay m` true for every `m`. The moments at distances 1 and 9 really differ |
| One global sign, the same at all points | ℤ₂ | `PairDecay m` true, `LocalDecay m` false, for every `m > 0` |

**What the controls lack.** The insertions are not local, and the coupling does not run. The noise insertion is also not gauge invariant. I did not check reflection
positivity of the noise family. In the second family the moments stop changing at a finite distance, so it is not a model of exponential decay.
A true massless gauge theory, U(1) at weak coupling, would be a better negative control. I did not attempt it.

## 5. Lean

| Name | Content |
|---|---|
| `settles_iff_phasesGap` | One limit: settling is a gap in every phase |
| `phasesGap_iff_of_one_phase` | With one phase this is the gap of the selected theory |
| `Strong.Realizes.pairDecay_iff` | The equivalence for a published family |
| `Strong.Realizes.pairDecayAlong_iff`, `withMassGap_of_pairDecayAlong` | The weaker clause |
| `PairReferee.exists_not_pairDecay` | Negative control |
| `PairReferee.window_pairDecay`, `window_moves` | Positive control that moves |
| `PairReferee.sector_pairDecay`, `sector_not_localDecay` | Two sectors |

The first four rows are in `PairReferee.lean`, the negative control in `PairRefereeControl.lean`, the rest in `PairRefereePositive.lean`.

**Checks.** Each file compiles. The headline theorems use only `propext`, `Classical.choice` and `Quot.sound`. Not run: `check.sh`, a full build.
The published existence theorem is a hypothesis here (`Strong.Realizes`), and I did not review it.

**For the integrator.** Import the three files in `MassGap.lean`. Two texts are now out of date: the header of `FiniteAll.lean` and the entry on `PairDecay` in
`STATUS.md`, both on `LocalDecay`.
