# Track VC: the vacuum constant, and a way around it

**The mass gap is not proved.** Labels: **[Lean]** compiled here; **[read]** stated in the published source (path from `repo/lean/YM/`, read, not run);
**[paper]** argued, not formalized; **[guess]**.

## Verdict

1. The theorem "one strict inequality for one Wilson weight on one finite lattice" stays conditional. The comparison of two tori is not in the source.
2. There is a way around the vacuum constant, but it changes the test. Decay of the limit's own words needs one torus, one fixed scale, and densities up to a factor.
   The new test is a box condition for *blocked* fields. It is sufficient only; it does not follow from `D <= 0.0385`.
3. One ultraviolet estimate is missing on that route too (`Readout`). It is local, and it is closer to the source than the vacuum constant.

## 1. What the source proves [read]

| Subject | Statement | Where |
| --- | --- | --- |
| Normalizing constant | the integral of level `m` is `Z` of the same torus at its own tuned bare coupling, exactly | `RG/History.lean:233` |
| | without the scalar it is at least `c(m,p) > 0` for all `N`; the scalar tends to minus infinity | `FullVolume/Scalar.lean:97`, `:130` |
| | "v cannot have a finite UV limit"; `v` is excluded from the UV claims | `FullVolume/Finale/Program.lean:16`, `UVExtension/Upland/Plinth.lean:28` |
| | one step of the scalar against its prediction, on the same torus, summable from some level on | `LocalTaylorR2/Strange/Lore.lean:74`, `Attain.lean:55` |
| Couplings | level 0 has coupling `bar` for every cutoff and period, exactly | `RG/History.lean:230` |
| | one step of the coupling is `alpha N m`, free of the period, up to `hatBeta^(-0.08)` | `MatchingLedger/Compass/Sail.lean:27` |
| Convergence | activities at fixed level and period are Cauchy in the cutoff; "This does not include the scalar" | `FullVolume/Finale/Program.lean:282` |
| | the same with all derivatives in the coupling; no rate | `FullVolume/Glide/Vac.lean:50` |
| Two tori | equal local terms after one step, small fields, given equal inputs | `RGComparison01/Library.lean:70` |

The three gaps of `FK.md`:

- **Vacuum constant: real.** I found no statement that compares `Z` or `v` of two periods.
- **Match of couplings: real for `D`**, which wants equal *bare* couplings. The source matches the *renormalized* ones, and its step errors do not sum.
- **Rate: absent, but not needed for a limiting inequality.** It is needed only to name an explicit reference spacing.

## 2. Around the vacuum constant

**The test `D` itself does not go through [paper].** `D` is the domination constant of a law of *fine* slices. Blocking can only lower it, so a bound for
blocked slices says nothing about `D`. The way back is the one-step domination of `UltraFixed.md`, which is not published. The step to larger boxes compares tori again.

**Decay of words does go through.** For words `W1`, `W2` and the blocked field `V`,

    Cov(W1, W2) = Cov(E[W1|V], E[W2|V]) + E[Cov(W1, W2 | V)].

The source has this identity for its own tower and bounded observables (`Integration/WilsonOriginalConditionalCovarianceReturn.lean:55`) [read]. Fine slices never appear.
Decay at half the period is enough, on the family's own torus (`localDecay_of_halfDecay`) [Lean]. So no second torus, no scalar, no match of couplings, no rate.

## 3. What is proved [Lean]

`VacuumConstantMix.lean` and `VacuumConstant.lean`: no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound` only.

- `tilt_decay`: a weighted influence condition (`TiltBox`) gives exponential decay for a positive density **without a finite range**. Blocked laws need this.
- `TiltBox.near`: the condition passes from a density to every near one, with half the margin. Near means: logarithms equal up to a constant and a small error. **The constant is free.**
- `halfDecay_of_blocked`, `su2_massGapStrong_of_blocked`: published theorem + the clauses below give the strong goal for SU(2).

| Hypothesis | Kind | Status |
| --- | --- | --- |
| `BlockedLaws.near`: at fixed level and period the log densities converge uniformly, up to a constant | UV | convergence of activities is published. A positive lower bound for the limit density at large fields was not found |
| `Readout`: at half the period the correlation of a word is the covariance of two local functions of the blocked field, error `exp(-cP)`, moments `exp(o(P))` | UV | **open** |
| `LimitBox`: the *limit* laws at one level satisfy `TiltBox` in boxes of one size | IR | **open** |

**Limits of this theorem.**

- `LimitBox` is asked at every large period. One finite check would need the same conditional laws on two periods, up to winding. That comparison has no scalar.
- It asks for every boundary field. The lattice of the blocked field is fixed, so the reasons against `BoxCondition` at spacing 0 do not apply [paper]. Whether it holds is not known.
- **Lean does not tie `BlockedLaws` to the published tower**, because the published theorem does not export it. With independent links as "blocked laws", `LimitBox` is
  trivial and `Readout` is the decay itself. `Readout` is purely ultraviolet only for the real blocked laws.

## 4. The one estimate to add

In the source's terms: for a fixed level `r`, uniformly in `N` and `p`, with `V` distributed by `scene N p r` (`OPE/Therm/Law.lean:34`):

1. the mean over `V` of `|Cov(W1, W2 | V)|` is at most `C exp(-c distance)` for two spaced insertions;
2. `density / eval` of an insertion (`Source/Insertion.lean:89`) has bounded fourth moments, and is local up to `exp(-c distance)` in mean square.

Closest published pieces: `Based.cap` (coefficients, uniform in `N` and `p`), the joint densities of spaced marks (`Next/MULTISOURCE/Journey.lean:76`), the cost `exp(-separation/(256 B))` of a
link between marks (`Spacing.lean:26`). They bound numerators. The gap is the division by `eval`, which may be tiny at large fields. The moments in 2 do **not** follow from those
of the fine words, which may diverge. Size: 1,000 to 4,000 lines inside the source [guess]. For the original `D` form one needs instead `VacuumDifference` and
`CouplingMatch` (`ReferenceSource.lean`), with errors per site below `den(m)^(-4)`: 2,000 to 10,000 lines or more [guess].

**Kill tests [paper].** U(1), 5D, the conformal window, the adjoint Higgs theory and the field W must fail at `LimitBox`. Z2 at large beta fails there too, through its flux
sectors on the whole measure. Stacked theories and very nonlinear actions are not excluded by the ultraviolet part; they too are decided at `LimitBox`. The ultraviolet clauses carry no evidence for a gap.
