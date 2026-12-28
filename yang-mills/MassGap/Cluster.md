# Track SB: can the ultraviolet clause be dropped?

**The mass gap is not proved.** The goal was `LocalDecay` from `GapCondition` alone, for one sector. The planned proof does not
work, and section 2 gives a model that shows why. What is proved instead: `SmoothInBoxes` can be replaced by a much weaker clause.

Labels: **[Lean]**, **[paper]**, **[guess]**. Files, in import order: `ClusterConvex`, `ClusterSlab`, `Cluster`; `ClusterChain`
stands alone. Axioms: `propext`, `Classical.choice`, `Quot.sound`. No code was copied.

## 1. What is proved [Lean]

Let `P` be the period and `W` a smeared word. `SlabGrowth C κ ε` says: averaged over some cells of the slab of half thickness
`κ P`, with the other links fixed, `W` and its mirror image have mean square at most `exp(ε P)`.

| Theorem | Content |
| --- | --- |
| `localDecay_of_slabGrowth` | `Relaxing R δ`, `0 < κ < 1/4`, `SlabGrowth C κ ε` and `ε < λ(1/2 - 2κ)` give `LocalDecay` at the rate `λ(1/2 - 2κ) - ε`, where `λ = boxRate R δ` |
| `localDecay_of_gap_slabs` | `GapCondition` and `SlabGrowth C κ ε` for one `κ` and every `ε > 0` give `LocalDecay` |
| `slabGrowth_of_smooth` | `SmoothInBoxes` implies the new clause |
| `su2_massGapStrong_of_excursion_slabs` | SU(2) from the published theorem, `ExcursionCondition` and the new clause |
| `refl2_convex` | The correlation of a word with its mirror image is log-convex in the distance |
| `whole_connected_le` | Decay between averages over any cells of two disjoint slabs. The constant is the number of cells |
| `chain_correlation` | The counterexample ring of section 2 |

**Proof.** Let `c(s)` be the connected correlation of `W` and its mirror image at distance `s`.

1. `c(s) ≥ 0` and `c(s+1)² ≤ c(s) c(s+2)`, by the transfer operator.
2. `c(1) ≤ B`, by the published theorem, uniformly in the spacing and the period.
3. At half the period the two slabs are about `(1/2 - 2κ)P` apart. So `c(P/2) ≤ const · P⁴ · exp(εP - λ(1/2 - 2κ)P)`.
4. By 1, `c` lies below the geometric sequence through the two ends. The factor `P⁴` disappears for large `P`.

The published bound is used at distance 1 only. The gap is used at distance `P/2` only.

**The detectability lemma is not needed.** `Relaxing` does give its hypothesis [paper]: the heat baths are orthogonal projections
in L²(μ), their mean is a symmetric contraction, so decay with any constant is an operator gap (`norm_pow_le_of_decay`). Blocks
commute if neither meets the other or its neighbours. It would remove the factor `P⁴`, which step 4 removes anyway.

## 2. Why the clause cannot be dropped this way

**The step that fails.** Reflection positivity bounds the average over a half torus (`κ = 1/4`) [paper]. Two disjoint slabs with a
gap between them are both thinner than that. For a thinner slab the mean square is not a correlation on the torus, and it can be
exponentially large in `P`. Using only `W` and its own image, or the transfer operator, meets the same obstacle.

**The model** [paper, except where marked]. Put independent rings of two-state spins along the time axis, one for each spatial lattice site.
Neighbouring spins have weight `(1 + q s s')/2` with `q = exp(-ma)`. Let `F = q s s'/(1 + q s s')` and `d = exp(-mP)`. The
insertion is `a^(-3/2) d^(-1/2) (F - mean)`.

- **It has the gap, uniformly in `a` and `P`.** One ring satisfies the block condition for `R` large against `1/m`. For
  independent rings, a block projection is at most the projection of any one ring in it. So the gap passes to the product. In
  exact computations with 6 to 11 spins, period times gap was between 1.91 and 1.92 (`m = R = 1`, one spin per cell).
- **It is reflection positive.** The transfer matrix has eigenvalues `1` and `q`.
- **Moments at separated points are bounded.** There are `a^(-3)` rings per unit volume. At fixed `P` they become Gaussian as
  `a → 0`, with a bounded covariance.
- **`LocalDecay` fails.** The covariance of `F` is `d/(1+d)²` at every distance [Lean: `chain_correlation`]. After
  normalization it does not decay and does not vanish as `P` grows.
- **`SlabGrowth` fails, as it must.** The slab average has mean square about `exp(m(1 - 4κ)P)`. The computations agree.

So the gap, reflection positivity and bounds for separated moments do not imply `LocalDecay`. The same holds with one family of
rings along each axis, which has the symmetry of the lattice.

**What the model does not show.** It is not a Wilson theory, and `GapCondition` may still imply `LocalDecay` for SU(2). It has
three features that a better proof could exclude:

1. The insertion depends on the period. `WilsonFamily` allows this. With one insertion for all periods, boundedness at one large
   period makes the constant vanish at larger ones.
2. Its limit is not invariant under rotations.
3. Its point values are not continuous at fixed period. `Strong.Realizes` requires that; `Upstream.Realizes` does not.

I have no proof from any of the three.

## 3. Sanity checks [paper]

- **Massive free field.** Averages of `φ(f)` over a slab are bounded, so the new clause holds and the theorem gives the known decay.
- **U(1) at weak coupling.** For the free photon the clause also holds for the field strength, and decay fails. So
  `GapCondition` must fail, as expected.
- **The model above.** The gap holds, decay fails and the clause fails. The theorem is consistent with all three.

## 4. Is the new clause easier? [guess]

It is much weaker: exponential growth in the period is allowed if the rate is small, and the slab may be almost a half torus. But
it is still open for SU(2). It says that a word is not mostly made of excitations that wind around the period. I expect it to
hold for the usual fields.

## 5. Several flux sectors [paper]

`CoreSmooth` can be weakened in the same way, but another clause must become stronger. A single sector need not be reflection
positive, so log-convexity holds only for the full Wilson law. The bound at half the period is then a sum over sectors plus the
error of `SectorsInvisible`. That error must be at most `exp(-cP)`. An error `η` that only tends to zero is not enough: the
interpolation raises it to a power of order `s/P`, which tends to `1`.

Configurations outside the sectors are harmless if their share vanishes as `a → 0` at fixed `P`. The differences of local means
between sectors would have to be exponentially small in `P`. I expect this from the gap in each sector, but did not prove it.

## 6. To add elsewhere

- `MassGap.lean`: `import MassGap.Cluster` and `import MassGap.ClusterChain`.
- `Audit.lean`: `YangMills.LocalBox.localDecay_of_slabGrowth`, `YangMills.LocalBox.localDecay_of_gap_slabs`,
  `YangMills.LocalBox.slabGrowth_of_smooth`, `YangMills.LocalBox.su2_massGapStrong_of_excursion_slabs`.
