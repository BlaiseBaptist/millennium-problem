# Track DP: the graded criterion for several flux sectors

**The mass gap is not proved.** For groups doubly covered by SU(2), such as SO(3), `CoreBox` is replaced by the graded criterion
`GradedCore`. The argument closes [Lean]. It is simpler than the one with a core: no truncation of `h` and no maximum of `h` is needed.
For SO(3) three clauses are left: `GradedCore` (**open**), an ultraviolet clause (**open**), and `PowerInsertions`, which is
proved for the published family.

Labels: **[Lean]** proved in Lean, **[paper]** proved on paper, **[guess]** neither.

Files, in import order: `GradedFluxMix`, `GradedFluxCore`, `GradedFlux`. Axioms: `propext`, `Classical.choice`, `Quot.sound`. Some proofs
repeat steps from our own `GradedCore`, `GradedTorus`, `FluxSectorsCore`, `FluxSectorsDecay`, `ClusterSlab` and `Cluster`. Nothing else is copied.

## 1. The three ways out

| Idea | Result |
| --- | --- |
| Truncate: use `min(h, H)` | **Fails in general** [paper]. Jensen gives `E min(h', H) ≤ min(B + ∑ c h, H)`. `Heals` would need `B + ∑ c min(h, H)`. Take one neighbour with `h = 10H`, `c = 1/2`, and new roughness `5H`: the left side is `H`, the right side `B + H/2` |
| A weighted mean-square start | Not needed |
| Only the mean of `h` enters | **Works** [Lean] |

**Why it works.** The graded bound compares any **pair** `U, V` in a sector. After `m` sweeps of the block heat baths, for a bounded observable `f`,

`|f_m(U) - f_m(V)| ≤ ∑ a_z + ∑ β_y (h_y(U) + h_y(V))`,

with `∑ a` and `B ∑ β` at most `2 ‖f‖ P⁴ e^(-δ'm)` [Lean: `graded_osc`]. Here `P` is the period and `δ' = healRate δ c₀`. Fix `U = o` and average `V` over the sector.
The mean of `h_y` is at most `B/(1-c₀)` [Lean: `Heals.mean_le`, referee]. So

`|mean f - f_m(o)| ≤ 2 ‖f‖ P⁴ e^(-δ'm) (1 + L/B + 1/(1-c₀))`, if `h_y(o) ≤ L` for all `y` [Lean: `graded_center`].

The maximum of `h` is gone. Only the roughness at **one** configuration `o` enters.

**What the core still does.**

- *Decay in each sector* needs no core. `graded_torus` gives relaxation with some constant, and log-convexity removes the constant.
- *Agreement of local means between sectors* needs one configuration `o_j` in each sector, of moderate roughness, equal near the origin.
- *The weight left out* by the sectors. Its error is `b² · P(outside the core)`, with `b` the sup norm of the word. It vanishes as the spacing tends to zero,
  by `PowerRare` and `PowerInsertions`. Only the second power of `b` is used.

## 2. The clauses

**`GradedCore`** (**open**). With constants uniform in period and spacing, in every sector `j` there is a roughness `h_j` such that:

1. `GradedContracts` and `Heals` hold, with `amplify R c₀ · B · φ₀ ≤ δ`, as in [Graded.md](Graded.md);
2. **`Calm`**: any two sectors contain configurations that agree within a quarter period of the origin, with roughness at most `K P^K`.

`Calm` is new. Its bound alone is automatic: every sector has a configuration with all `h_y ≤ 2 P⁴ B/(1-c₀)` [Lean: `LocalSector.exists_calm`]. New is that two such
configurations agree near the origin. For one sector there is nothing to show.

**`Calm` holds for the flux sectors, for every `h` that is bounded on flat configurations** [Lean: `calm_of_flat` in `RefereeGraded.lean`]. The references spread the flux smoothly over a
cell; those of `FluxReachRef` have it in a thin sheet and do not serve. So `h` must not contain the bare action or the bare coupling: a flat field has bare action of order `β` per cell,
which is unbounded as the spacing tends to zero.

**The sectors can be dropped from the open clause.** `GradedCore` follows from `RuleGradedCore`: the graded criterion for the one density `rule * Boltzmann`, with `h` bounded on flat
configurations [Lean: `exists_localDecay_of_rule`]. It may be strictly stronger. See [RefereeGraded.md](RefereeGraded.md).

**`CoreCovered`**: at large periods and small spacings the core lies in the sectors. Of `RuleReached` only this is used. The number of changes and
the bound for the number of sectors do not matter here. It is **proved** for the flux sectors, by `ruleReached`.

**`CorePositive`**: every box has positive partition function. **Proved** for the sectors of any rule [Lean: `corePositive_rule`].

## 3. The ultraviolet clause can be weakened

Yes [Lean]. `CoreSlow C S κ ε` allows mean squares up to `e^(εP)`, for averages over cubes of radius at most `κP`, with `κ < 1/4`.
`localDecay_of_gradedCore_slow` needs it for one `κ` and every `ε > 0`.

- `Cluster.md` section 5 asked for an error between sectors that is exponentially small in the period. This now **follows from `GradedCore`**: it is at most
  `const · P^(K+4) · e^(-λ q')`, where `λ` is `boxRate R δ'` and `q'` is the distance from the averaged cube to the edge of the quarter period [Lean: `agree_error`].
- A single sector is not reflection positive. Log-convexity is used for the full Wilson law only, and the sum over sectors at half the period only.
- At half the period the late word is outside the region where the configurations of `Calm` agree. This does no harm: in
  `∑ s_i s_j (a_i - a_j)(b_i - b_j)` it is enough that the differences `a_i - a_j` of the early means are small [Lean: `mixture_error_pair`].
- The averages are over cubes, not over slabs as in `SlabGrowth`. A slab winds around the torus, and the sectors are not known to agree there.

**`CoreSlow` is not literally weaker than `CoreSmooth`.** `CoreSmooth` fixes the distance before the period; `CoreSlow` looks at half the period. For one sector
translation invariance closes this gap. For the flux sectors a translation permutes the sectors, so it should close it too [paper, not in Lean]. The final theorems accept
either clause (`CoreGrowth`).

## 4. In Lean

| Theorem | Content |
| --- | --- |
| `graded_osc`, `graded_center` | The bound for a pair, and the mean against one configuration |
| `graded_means_agree`, `LocalSectors.graded_agree` | Local means agree between sectors |
| `ball_mixing`, `LocalSector.relaxed_le` | Decay in one sector, constant of the size of the cube's volume |
| `LocalSectors.graded_estimate` | The estimate on one torus |
| `localDecay_of_gradedCore` | `LocalDecay` from `GradedCore` and `CoreSmooth`, for any sectors with a common rule and a core |
| `localDecay_of_gradedCore_slow` | The same with `CoreSlow` |
| `exists_localDecay_of_gradedFlux` | For every group doubly covered by SU(2), in `reachSectors C d δ c` |
| `massGapStrongFor_of_gradedFlux` | The strong goal for such a group, from one family that realizes the published statement |
| `SO3_massGapStrong_of_graded` | The strong goal for SO(3) from the published theorem (not verified here) and the clauses below |

**Clauses of the SO(3) theorem.** `δ` and `c` are those of `ruleReached`.

| Clause | Status |
| --- | --- |
| `GradedCore` | **Open** |
| `CoreGrowth` (`CoreSmooth` or `CoreSlow`) | **Open** |
| `PowerInsertions` | Proved for the published family |
| `CoreBox`, `RuleReached`, `PowerRare` | No longer needed, or proved |

## 5. Kill tests

- **U(1) at weak coupling.** The general theorem allows any sectors with a common rule. So if the photon is massless and the other clauses hold, `GradedCore` fails, as it should [paper].
- **The referee's patterns.** They concern one box in one sector. Everything in `Graded.md` sections 5 and 6 applies unchanged: `h` must see the patterns, and the window is not
  shown to be nonempty.
- **SO(3) with one sector only.** The flux does not change under updates of cubes, except through long monopole lines, which are rare. So relaxation at a uniform rate should fail, and with it
  the graded criterion [guess]. The sectors are needed.

## 6. Open

1. `GradedCore` for SO(3) at weak coupling, with some `h`; `RuleGradedCore` suffices. This includes the graded criterion for SU(2)-like boxes.
2. `CoreGrowth`.
3. Nothing for `Calm` if `h` is bounded on flat configurations: it is proved. For other `h` it could be weakened to the roughness near the origin only, by finite speed [paper, not in Lean].

## 7. To add elsewhere

- `MassGap.lean`: `import MassGap.GradedFlux`
- `Audit.lean`: `#print axioms` for `YangMills.LocalBox.localDecay_of_gradedCore`, `YangMills.LocalBox.localDecay_of_gradedCore_slow`,
  `YangMills.LocalBox.exists_localDecay_of_gradedFlux`, `YangMills.LocalBox.SO3_massGapStrong_of_graded`.
- For the published family, in `translation/`: apply `massGapStrongFor_of_gradedFlux` to `realizes` and `family_powerInsertions` of `InsertionsWitness.lean`. I have not
  compiled this.
