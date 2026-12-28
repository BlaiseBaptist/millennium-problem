# Can the boundary condition be averaged?

**The mass gap is not proved.** Track AV. Every criterion below is open for the Wilson family at weak coupling.
Labels: [Lean] checked, [paper] argued here, [guess].

## 1. Verdict

1. **Partly yes.** Boundary conditions may be excluded if their total Gibbs probability on the torus of period `P` is at most `exp(-θP)`.
   Nothing is asked of them: no contraction and no healing. The rest still gives `LocalDecay`, and the SU(2) goal from the published
   existence theorem [Lean].
2. **It is enough that this probability tends to 0 with the spacing**, at any speed, at each fixed large period [Lean].
3. **No** for boundaries whose probability does not vanish. Inside the good set the bounds are still uniform.
4. **`Heals` cannot be replaced by `E h ≤ B/(1-c₀)`**, however small the mean is [Lean, counterexample].

The criterion is a statement about boxes and one probability. It is not the mass gap restated. The intermediate target is: closeness of
the slices at times `0` and `P/2` to a product, in total variation, is equivalent up to a square root to a small thermal excess at
length `P` [paper; one direction is `partition_le_of_near_product`, Lean, by track UV].

## 2. The criterion

`AveragedCondition C` (`Averaged.lean:201`), one sector. There are `R, δ, c₀, B, φ₀, M, θ` with `0 < δ`, `0 ≤ c₀ < 1`, `0 < B`,
`0 ≤ φ₀`, `0 ≤ M`, `0 < θ` and `amplify R c₀ * B * φ₀ ≤ δ`. For all large `p`, for infinitely many `N`, there are a roughness `h` and a
measurable set `G` of configurations such that

- `E h_y ≤ M` for every cell `y`, and `P(Gᶜ) ≤ exp(-θP)`, both under the Gibbs measure;
- the coupling inequality of `GradedContracts` holds for boundary conditions `U, V` in `G`;
- the inequality of `Heals` holds for boundary conditions `U` in `G`.

| result | Lean name | place |
|---|---|---|
| Bound for all pairs, with a drift that does not depend on the observable | `rare_osc` | `AveragedCore.lean:425` |
| The mean of the drift after `m` updates is `2 m P(Gᶜ)` | `meanR_drift` | `AveragedCore.lean:386` |
| Two far slabs are independent in total variation, for a general finite-volume Gibbs measure | `joint_rare` | `Averaged.lean:34` |
| Thermal excess at length `P` | `physicalPeriodGap_of_averaged` | `Averaged.lean:289` |
| `LocalDecay` | `localDecay_of_averaged` | `Averaged.lean:359` |
| SU(2) goal | `su2_massGapStrong_of_averaged` | `Averaged.lean:365` |
| Probability tending to 0 is enough | `averaged_of_vanishing` | `Averaged.lean:373` |
| `GradedCondition` is the case `G = univ` | `averaged_of_graded` | `Averaged.lean:379` |
| No roughness and no healing: contraction on `G` only | `averagedOn_of_contraction` | `Averaged.lean:399` |
| Union bound over the cells | `averaged_of_cells` | `Averaged.lean:419` |

The steps from the slices to `LocalDecay` are by track UV (`UltraJoint`, `UltraAffinity`, `UltraThermal`, `UltraClustering`).

**Error.** At distance `d` it is `2P⁴(e^ε(1 + 2P⁴M/B) + 1) e^(-λd) + 4P⁴ sweeps(R,d) P(Gᶜ)`, with `ε = healRate δ c₀`, `λ = boxRate R ε`.
**Rate.** `min(λ/4, θ/2)`.

## 3. Where one copy is enough and where the joint law is needed

Start two copies `U_t, V_t` from independent equilibrium configurations. Each stays in equilibrium.

| term | what it needs |
|---|---|
| Probability that a boundary lies outside `G`, at each update | one copy; `2P(Gᶜ)` for each update |
| Roughness of the two starting configurations, in the last average | one copy; `E h ≤ M` |
| `Σ k(y,z) P(disagree at y)` | linear in the disagreement, closes by itself |
| `φ E[h_j(U_t) ; disagreement near the block at time t]` | **the joint law** |

The last term is where `Heals` is used. Stationarity bounds `E h_j(U_t)`, not the part of it on the event of disagreement.

**Two alternatives to `Heals`.**

- *Mean term small.* It does not decay, so the disagreement settles near `φ₀ E h / δ` for each cell. A small constant is not enough. It
  would have to be of order `exp(-θP)`.
- *Roughness multiplied by the disagreement.* The Lean form already has this: `GradedContracts` asks for the bound only if the boundaries
  differ next to the block. **That is not enough either.**

**Counterexample** `mean_bound_not_enough` (`AveragedModel.lean:212`) [Lean]. All cells of the torus agree on one bit, which is `true` with
probability `ε`. Take `h_y = 1` if the bit at `y` is `true`. For `P ≥ 2R + 2`, at **every** boundary condition, `GradedContracts` holds with
`δ = φ₀ = 1`, the weights are local, and `E h_y = ε`. So `amplify * E h * φ₀ ≤ δ` holds for small `ε`. But the slices keep the
correlation `ε(1-ε)` at every distance. Only `Heals` fails, since the roughness is conserved.
The same holds with independent bits on the lines along time, each constant in time [paper].

**What does replace `Heals`.**

- *The tail of `h`.* Split `h = h 1{h ≤ L} + h 1{h > L}`. The first part joins `k` if `φ₀ L` times the number of cells in the block is
  below `δ/2`. The second costs `P(h > L)`. So no healing is needed if `P(h > L somewhere) ≤ exp(-θP)`. That is
  `averagedOn_of_contraction` with `G = {h ≤ L}`. If `h` has an exponential tail with a scale independent of the spacing, then `L` is of
  order `P`, and a block of fixed size must contract at roughness of order `P`. This is a real demand.
- *Healing on `G` only.* Healing is then asked for roughness up to about `P`, not for the maximum on the lattice. This is the main gain.
- *Persistence in equilibrium* [paper sketch, not carried out]. Expand the disagreement in paths. By Cauchy-Schwarz the products of
  `h(U_s)` and `h(V_s)` along a path need only one-copy moments in space-time, `E Π φ h(U_s) ≤ ε^n`. The step still open is that `h(U_s)`
  and the disagreement come from the same update. Static bounds, such as chessboard estimates, do not suffice, because roughness can
  persist in time. In the counterexample the product stays of order `ε` for all `n`.

## 4. Where the bound for every boundary returns

1. **Mean square.** An inequality for all `f` in `L²(μ)` contains `f` times the indicator of any set of boundaries. So its constant is the
   essential supremum over boundaries. This applies to `Relaxes`, to maximal correlation between a block and its outside, and to
   factorization of variance [paper]. `Relaxes` fails for a conserved event of any positive probability.
2. **Iterating a one-block bound.** Let `π` be the indicator of roughness and `E_i` the heat bath. On functions of the boundary, `E_i π E_i`
   is multiplication by the conditional probability of roughness, so its norm is the essential supremum [paper].
   Additive estimates stay averaged, but leave a source that does not decay.
3. **One fixed scale with a constant threshold.** The same model shows that this fails. `rare_set_is_charged` (`AveragedModel.lean:246`):
   contraction and healing hold on `G`, `P(Gᶜ) = ε`, and the correlation `ε(1-ε)` stays [Lean]. So an error linear in `P(Gᶜ)` is needed;
   the factor `P⁴ sweeps` may not be optimal.
4. **Averaged correlations of a ball with the far outside** can vanish while a winding parity is conserved, as for uniformly random even
   subgraphs [paper].

**Union bound.** A bad event with probability `q` for each cell needs `P⁴ q ≤ exp(-θP)`. If `q` does not depend on the spacing, bad cells
appear somewhere on a large torus with probability near 1. So events at physical scale cannot go into `Gᶜ`. Excluding only their
percolation is not enough in this proof: the dynamics needs a bound in space-time (section 3).

## 5. Kill tests [paper]

| model | result |
|---|---|
| Free photon, U(1) at weak coupling | the slices are not nearly independent at `P/2`, so the criterion must fail |
| Z2 at `β ≥ 1`, SO(3), one sector for all fluxes | several nearly degenerate fluxes, so it must fail |
| Independent rings along time | about `P³/a³` species, so the total variation distance tends to 1 as `a → 0`; it must fail |
| SU(2) in 5D | Coulomb phase; the analogous criterion must fail |
| Massive free field | the target holds uniformly in the spacing; it meets the graded clause (`FreeField.md`), hence this one |

The first four use that the criterion implies a conclusion that is false there. They are not checked inside Lean.

## 6. Open

1. The criterion itself for SU(2): contraction and healing for boundaries in `G`, with constants uniform in the spacing.
2. A set `G` that excludes the ordering patterns at the lattice scale (`RefereeBox.md`) and has `P(Gᶜ) → 0` at fixed `P`. Expected, since
   their energy grows like `β` times a power of `1/a` [guess].
3. Strong fields at physical scale. Their probability does not vanish, so they remain in `G`.

## 7. Literature

I read excerpts only, not whole papers. I found no criterion that averages over boundary conditions.

- Caputo and Parisi, [block factorization of the relative entropy](https://arxiv.org/pdf/2004.10574): Definition 2.1, condition
  `C(Λ, K, a)`, takes a supremum that includes the boundary condition.
- van den Berg and Maes, Ann. Probab. 1994, as restated in Theorem 4 of [this paper](https://arxiv.org/pdf/0810.2182): disagreement
  percolation with the maximum over pairs of boundary conditions.
- van den Berg, CMP 1993, as restated in Theorem 2.1 of [this paper](https://ir.cwi.nl/pub/1496/1496D.pdf): two independent copies with no
  infinite path of disagreement give uniqueness. This is averaged, but it is a condition in infinite volume and gives no rate.
- [Häggström](https://www.researchgate.net/publication/220345321_A_note_on_disagreement_percolation): the corresponding statement fails
  for arbitrary couplings. This matches section 3: the joint law matters.

## 8. For the integrator

Add `MassGap.AveragedCore`, `MassGap.Averaged`, `MassGap.AveragedModel` to `MassGap.lean`, and to `Audit.lean` the names `joint_rare`,
`localDecay_of_averaged`, `su2_massGapStrong_of_averaged`, `mean_bound_not_enough`, `rare_set_is_charged`. I checked each file alone, not
with a full `lake build`.
