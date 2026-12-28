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

## 6. Calm configurations

**Result.** The open clause can be asked for *calm* boundary conditions only (`CoreCondition`, `AveragedCoreSetGap.lean:173`). It gives
`LocalDecay` and the SU(2) goal [Lean]. It contains no probability and no mean of the roughness.

**Definition** (`calm`, `AveragedCoreSet.lean:32`). `D` is the inverse spacing. In every window of radius `r`, for every `n`, the `n`-th
largest plaquette action `1 - Re tr / N` is below

    (K log D / n + c (1 + log β + log(2r+1))) / β .

`c = noise C` depends on the group only. `K = a + 6` if the roughness is at most `D ^ a` on calm configurations.

| result [Lean] | name | place |
|---|---|---|
| The complement has probability at most `6 l^5 / D^K`, `l` the side. Only `large_field` and `β ≥ 1` are used | `calm_compl_le` | `AveragedCoreSet.lean:54` |
| At a fixed threshold `t`, a window of radius about `log² D` has fewer than `m(t)` large plaquettes. `m` does not grow with `D` | `few_large` | `:220` |
| Threshold tending to 0: at most about `log D` plaquettes of a window exceed `2c(1 + log β + log(2r+1))/β` | `exceptions_le` | `:157` |
| Total action of a window | `action_le` | `:136` |
| For large `D`, calm configurations lie in the flux core of every round cover, with every constant | `calm_subset_fluxCore` | `:284` |
| A `-1` pattern with one piece of a sheet, of a side that does not depend on `D`, is not calm | `pattern_not_calm` | `:386` |
| The criterion on calm configurations gives the averaged one | `averaged_of_core` | `AveragedCoreSetGap.lean:176` |
| `LocalDecay`; the SU(2) goal | `localDecay_of_coreCondition`, `su2_massGapStrong_of_core` | `:203`, `:207` |
| The same criterion on a flux core implies `CoreCondition` | `core_of_fluxCore` | `:228` |

**Why not `C log D / β` as threshold.** `log D / β` tends to a constant, so "every plaquette below `C log D / β`" says little. The set above has the
threshold `C log log D / log D` for windows of radius a power of `log D`, with about `log D` exceptions.

**The old counterexample.** `FaceOrder` is a hypothesis about influences and stays as it is. It refutes a bound for *every* boundary
condition, and its proposed witness is the `-1` pattern. That pattern is not calm. By `few_large`, neither is any other configuration with
`m` plaquettes equal to `-1` in one window. I did not prove that no calm boundary orders a face.

**The mean of `h`.** Only values of `h` on `G` matter [Lean, `averagedOn_of_bounded`, `AveragedCoreSetGap.lean:145`]. Replace `h` by `min(h, H)`,
`H` a bound for `h` on `G`. Contraction and healing on `G` survive. Healing on `G` then gives `E min(h, H) ≤ (B + H P(Gᶜ)) / (1 - c₀)`.
So `h ≤ D^a` on `G` is enough. This does not contradict section 3: healing on `G` is still needed.

**Other groups.** `calm` and its bounds hold for every gauge group. `CoreCondition` uses the measure as a whole, so it can only hold for groups
with one flux sector. The version in the sectors meets an obstruction, section 11.

### What is missing at larger scales

`action_le` bounds the average action of a block by about `c(1 + log β + log r)/β` per plaquette. The typical value is of order `1/β`. So the
bound does not see a smooth field whose plaquette angles are as large as `sqrt(log β / β)`. In physical units such a field is very strong.
Its true probability is tiny [guess], but the union bound over sets of plaquettes does not show it.

Needed: for a block of side `ρD`, a bound `exp(-c β s)` for the probability that its action exceeds the mean by `s`, or the same for block
averaged plaquettes or loops of side `ρD`. The chessboard bound loses a factor `β^k` for each plaquette. `large_field_sharp` in
`YangMills/TrackBI/Sharp.lean` removes it for SU(2), but a constant for each plaquette remains. For a block of `n` plaquettes the ratio of
partition functions has to be known up to `O(1)`, not `O(n)`. That is a renormalization statement.

## 7. The likely final clause, and what can go wrong

Contraction and healing for fields that are smooth at the lattice scale up to noise and few defects. Remaining dangers [paper]:

1. **Strong smooth fields between the lattice scale and the physical scale.** Calm does not exclude them, see above. A constant abelian field is
   the test case. The roughness must see them, and they must heal.
2. **Physical-scale fields.** Action of order 1 to `P` in a block has a probability that does not vanish. Contraction must degrade at most
   linearly, with `amplify * B * φ₀ ≤ δ`.
3. **Flat fields and small holonomies.** They cost no action. Contraction must hold although the block sees different holonomies around it.
4. **Few defects.** Up to `m(t)` large plaquettes for each window remain. In a cell there are about `D^4 / log^8 D` windows, so calm alone allows
   many defects in total. The roughness has to count them.
5. **Exact agreement.** `dis` asks for equal links. Two calm boundaries differ in their noise almost everywhere. The influence at distance `R`
   cells must be small in total variation, uniformly in the spacing. This is where the mass gap itself sits.

## 8. Open

1. `CoreCondition` for SU(2).
2. The large-deviation bound for blocks above. It would make `G` smaller.
3. A sector clause that survives section 11, for groups that are not simply connected.

## 9. Literature

I read excerpts only, not whole papers. I found no criterion that averages over boundary conditions.

- Caputo and Parisi, [block factorization of the relative entropy](https://arxiv.org/pdf/2004.10574): Definition 2.1, condition
  `C(Λ, K, a)`, takes a supremum that includes the boundary condition.
- van den Berg and Maes, Ann. Probab. 1994, as restated in Theorem 4 of [this paper](https://arxiv.org/pdf/0810.2182): disagreement
  percolation with the maximum over pairs of boundary conditions.
- van den Berg, CMP 1993, as restated in Theorem 2.1 of [this paper](https://ir.cwi.nl/pub/1496/1496D.pdf): two independent copies with no
  infinite path of disagreement give uniqueness. This is averaged, but it is a condition in infinite volume and gives no rate.
- [Häggström](https://www.researchgate.net/publication/220345321_A_note_on_disagreement_percolation): the corresponding statement fails
  for arbitrary couplings. This matches section 3: the joint law matters.

## 10. For the integrator

Add `MassGap.AveragedCore`, `MassGap.Averaged`, `MassGap.AveragedModel`, `MassGap.AveragedCoreSet`, `MassGap.AveragedCoreSetGap` to `MassGap.lean`, and to `Audit.lean` the names `joint_rare`,
`localDecay_of_averaged`, `su2_massGapStrong_of_averaged`, `mean_bound_not_enough`, `rare_set_is_charged`,
`calmSet_compl_le`, `pattern_not_calm`, `localDecay_of_coreCondition`, `su2_massGapStrong_of_core`. I checked each file alone, not
with a full `lake build`.

## 11. Flux sectors: the calm form is obstructed

**The mass gap is neither proved nor refuted here.** This concerns only the form of the open clause for groups that are not simply connected.
SU(2) and `CoreCondition` for simply connected groups are not affected. Files: `AveragedSector.lean`, `AveragedSectorGlue.lean`.

### Verdict

The weights of the sectors are not the problem. The problem is topological: **contraction for arbitrary pairs of boundary conditions merges the
flux classes, and no box update can change the class.**

1. `RuleGradedCore C κ` is **false** for every double cover, `SO(3)` included, and so is `RuleRoughCondition C κ`
   [Lean: `not_ruleGradedCore`, `not_ruleRoughCondition`, no extra hypothesis]. Theorems that assume them (`exists_localDecay_of_rule`,
   `ruleGradedCore_of_rough`) are correct but vacuous. `RefereeGraded.md` recommends this clause; that advice should be withdrawn.
2. The calm clause in each sector (`GradedCoreCalm`) is false under two hypotheses, `Reglues` and `TwoWeights` [Lean: `not_gradedCoreCalm`].
   Neither is proved. I expect both.
3. `GradedCore` itself has the same defect: with local influences and regluing for all allowed configurations, only one class is left
   [Lean: `one_class_of_sector`]. I have **not** refuted `GradedCore` without those hypotheses.

### The argument

- An update in a box that does not wind keeps the class. So the indicator of a class is fixed by the averaged heat bath.
- Contraction and healing for all pairs make every fixed observable constant [Lean: `fixed_const`]. With exceptions of probability `q` the share `s`
  of a class obeys `s(1-s) ≤ E_m + 4 m q'`, where `E_m → 0` and `q'` is the probability under the rule [Lean: `share_le`]. This is linear in `q'`.
- `RuleGradedCore` admits pairs from different classes, so it is refuted at once.
- A sector clause admits only pairs in one class. But a box reads the boundary only near itself. If near any cell every configuration looks like one of the
  given class (`Reglue`), the clause holds for all pairs (`contracts_all`, `heals_all`), and the same conclusion follows.
- With `G` rare faster than every power of the spacing, `share_i * share_j` gets arbitrarily small at each large period [Lean: `shares_trivial`].

In pictures: two configurations of different flux can agree outside a tube around a closed surface. An update moves the surface but cannot cut it. So
the expected number of differing cells cannot tend to zero, while the clause says that it does.

### The hypotheses

- `Reglues` [paper sketch, not proved]: insert one unit of flux in a tube far from the given cell, after smoothing the field there. Weak point: the
  smoothing must not leave `G`.
- `TwoWeights` [guess]: at a fixed period the shares of two flux sectors have positive limits as the spacing tends to zero.
- `ContractsNear`: the influences `k i y z` vanish unless `y` is a cell the box reads. `GradedCore` allows any `k`. I expect no gain from that: the
  flux can be closed along about `log(P/R)` disjoint surfaces, and a distant `k` would have to charge all of them [paper sketch].

### What survives

- `CoreBox` (`BlockContracts`) compares configurations that differ in **one cell**, and links others by a path inside the class. The indicator of a class has
  oscillation zero there, so this argument says nothing against it.
- **Suggested repair** [paper, not proved]: a graded and calm version of `CoreBox`. Ask contraction only for pairs that differ in one cell, and measure distance by
  paths of allowed configurations. The roughness along the path then has to be controlled. That is the new work.
- `CoreGrowth` plays no role in the obstruction. Removing it does not help.

I did not write the theorem for all groups in calm form: its sector hypothesis would be one I expect to be false.

**For the integrator.** Add `MassGap.AveragedSector`, `MassGap.AveragedSectorGlue`; audit `not_ruleGradedCore`, `not_ruleRoughCondition`, `one_class_of_sector`,
`shares_trivial`, `not_gradedCoreCalm`. The headers of `GradedAll.lean`, `RefereeGraded.lean` and `Rough.lean` should mention section 11.
