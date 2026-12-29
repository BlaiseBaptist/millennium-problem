# Referee's report: the graded criterion in several flux sectors

**Correction.** `RuleGradedCore` is false for every double cover (`AveragedSector.lean`, `not_ruleGradedCore`). The advice below to use it is withdrawn.

**The mass gap is not proved.** Labels: [Lean] is in `RefereeGraded.lean`, [paper] is an argument I did not formalize, [guess] is neither.

## Summary

| Question | Verdict |
| --- | --- |
| 1. All sectors, uniform constants | The sectors add nothing: one statement about the rule gives all of them [Lean]. That statement is open. Its new danger, forced lines, is seen by a suitable `h` [paper] |
| 2. `Calm` | Holds for the flux sectors if `h` is bounded on flat fields [Lean]. The thin sheets do not serve, smooth references do |
| 3. Same `B`, `c₀`, `δ` in all sectors | Consistent; reduces to 1 [Lean] |
| 4. Vacuity, U(1) | No cheap way found. No sectors contradicts `CoreRare` [Lean]; the flux theorem excludes U(1) [Lean] |
| 5. Cubes against slabs | Harmless: the cube clause is the stronger one for one sector [Lean] |

I found no contradiction in the clauses. I did not show that they can be satisfied.

## 1. Every sector, uniform constants

**The sectors are not a separate difficulty** [Lean: `density_eq_rule`, `heat_eq_rule`, `sectors_graded_of_rule`]. A change in a box with `2R + 4 ≤ P` cannot leave the class without
breaking the rule. So at a configuration of a class, the conditional law in the box is that of `rule * Boltzmann`, whatever the class. If the graded criterion holds for this
one density with a roughness `h` (`RuleGraded`), it holds in every class with the same `h`, `k`, `φ`, `c` and constants.

So `GradedCore` follows from `RuleGradedCore`, a statement without sectors [Lean: `exists_localDecay_of_rule`, which goes on to `LocalDecay` with `CoreGrowth` and `PowerInsertions`].

`RuleGradedCore` may be strictly stronger. It speaks about all allowed configurations, also those in classes that miss the core. If such a class were frozen under box updates it
could fail there while `GradedCore` holds. I expect no frozen classes [guess].

**Just-allowed boundaries** [paper, a sketch].

- *What the rule can force.* Let two pieces of line outside the box have extent just below `D/2`, with ends `A, B` and `C, D` on the face, `A` next to `C` and `B` next to `D`. Joining `A` to `C`
  and `B` to `D` is cheap, but it makes a connected set of extent at least `D/2`. The rule forbids it, so the interior must contain two long lines `A-B` and `C-D`. This is an odd interior, and the
  Wilson law without the rule would avoid it.
- *It is bounded by what is outside.* Each outer piece can be closed by itself, by a line inside its bounding box, so its extent does not grow. The forced length is at most a constant
  times the outer length, and the outer piece lies within a cell of the box, where `h` is read. I did not treat dense arrays, where the closing lines must avoid each other.
- *Does `h` see it?* A line of length `s` costs about `β D s` in lattice action. A field of strength 1 at scale `s` costs about `β s⁴`. So a roughness with a threshold at every scale sees
  such lines easily. A roughness averaged over slabs at scale 1 need not. This is the same repair as in `RefereeExcursion.md`.
- *`Heals` under the rule.* The heat bath always has an allowed interior, `U` itself, and positive weight there [Lean, not mine: `corePositive_rule`]. A box that contains the whole
  line removes it. Boxes that cut it keep an `h` of the size it had. Whether the average over positions gives `c₀ < 1`, with `amplify R c₀ * B * φ₀ ≤ δ`, is the same open question as for `SU(2)`. The
  rule changes the constants, and I see no new mechanism.

I have not refuted `RuleGradedCore`, and I have no evidence from simulation for it at weak coupling.

## 2. `Calm`

**The thin sheets do not serve.** In `FluxReachRef.lean:135-136` the twist sits in one lattice layer, with plaquettes of angle `π / D`. The field strength is `π D` in physical units, so a roughness that
measures field strength is unbounded on them as the spacing tends to zero, while `Calm` asks for `K P^K` uniformly in `N` [paper].

**Smooth references exist** [Lean]. For a plane `(a, b)` with flux 1 let `f` be the ramp from 0 to 1 across the cell at half the period.

- Direction `a`: angle `π (f(x_a + 1) - f(x_a)) f(x_b)`, without the jump at the end of the period.
- Direction `b`, on the last layer `x_b = PD - 1` only: angle `-π f(x_a)`.
- The plaquette is `-π Δf(x_a) Δf(x_b)`, at most `π / D²`, except a sign `-1` at one corner of the plane [`plaq_sref`, `sref_small`]. Several planes add up, since all rotations are about one axis.
- Within a quarter period of the origin the angles are `0` or `-π`, so every link is `1` in the group [`sref_agree`].
- The flux is `φ`, and every core configuration is in the class of one of these references [`sref_flux`, `exists_smooth_class`].

**`Calm` from an assumption on `h` alone** [Lean: `calm_of_flat`]. `Flat U`: in some lift all plaquettes are within `π / D²` of a sign. If `h_j y U ≤ L` for all flat `U`, then `Calm h (P/4) L`
holds for `reachSectors C κ δ c`, at large period and small spacing. This closes item 3 of `GradedFlux.md:109` for such `h`, and turns the guess at `GradedFlux.md:49` into a theorem.

**What the assumption excludes** [paper]. It must hold uniformly in `N`.

- A flat field of strength 1 has bare action about `β(a)` per unit cell, which tends to infinity. So `h = exp(bare action / constant)` is not bounded on flat fields. Spreading the flux over the whole period does
  not help, because `p` is fixed before `N`.
- `h` has to measure the field strength, or the action smoothed at scale `r` with the coupling of that scale, against a threshold with a term `b' log(1/r)`. Then flat fields give a bound.
- The ramps have corners. If `h` reads derivatives of the field strength, replace `f` by a smooth step. I did not formalize that.

## 3. Same constants with nontrivial flux

Consistent. By section 1 the local laws are literally the same, so if the constants serve for the rule they serve in all 64 sectors [Lean].

- A flux `π` over an area `P²` has field strength about `π / P²`, below every fixed threshold at large `P` [paper].
- `Heals` bounds the mean of `h` in each sector by the same `B / (1 - c₀)` [Lean: `Heals.mean_le` in `RefereeExcursion.lean`].
- If the criterion holds, local means agree between sectors up to an exponentially small error (`agree_error`). That is what a theory with a gap should do. In a small torus the sectors differ, but the clause speaks only
  of large `p`.

## 4. Vacuity and U(1)

- *No sectors.* With `J` empty, `GradedCore` and `CoreGrowth` are vacuous. Then `CoreCovered` forces the core to be empty, and `CoreRare` fails [Lean: `not_coreRare_of_empty`]. The same holds for a rule that allows
  nothing, and for the case of infinitely many classes, where `CellRule.Flux` is empty by definition (`FluxSectorsRule.lean:270`).
- *For `reachSectors`* the covering and the rarity are theorems, so neither can be used to cheat.
- *Trivial `h`.* A constant `h = H` satisfies `Heals` only for `H ≤ B / (1 - c₀)`, and then `amplify * B * φ₀ ≤ δ` keeps the error term small. So it gives plain contraction, not more [paper].
- *U(1), flux theorem.* An abelian group has no double cover by `SU(2)` [Lean: `no_doubleCover_of_comm`], so `exists_localDecay_of_gradedFlux` does not apply.
- *U(1), general theorem.* `localDecay_of_gradedCore` allows any group and sectors. If the photon is massless there is no `LocalDecay`, so for every choice of sectors some clause must fail. With the covering group
  `ℝ` I expect it to be `GradedContracts`: the influence of a boundary on a massless Gaussian box does not decrease with the scale, and smooth boundary changes have small `h` [guess].

## 5. `CoreSlow` against `SlabGrowth`

Harmless.

- A cube of radius `r ≤ κP` lies in the slab, and a translation takes the late cube to the origin. So if one sector is the whole law, `CoreSlow` implies `SlabGrowth` [Lean: `slabGrowth_of_coreSlow`]. The cube clause asks for
  more; it is not a hidden weakening.
- The price is real. Averaging over more cells lowers the mean square, so a proof of `SlabGrowth` does not give `CoreSlow`. The bound from reflection positivity on a half torus uses slabs [paper].
- Slabs cannot simply be used for the flux sectors. A slab winds around the torus, so a change inside it can change the flux, and `density_eq_rule` fails there [paper].

## 6. Suggested changes

1. State the open clause as `RuleGradedCore`: one density, one roughness, a bound on flat fields. `Calm`, the classes, `δ` and `c` disappear from it. Keep `GradedCore` as the weaker form.
2. In `GradedFlux.md`, say that `h` must not contain the bare coupling (section 2).
3. In `GradedFlux.md:109`, mark `Calm` as proved for `h` bounded on flat fields.

## 7. Check

`LEAN_NUM_THREADS=2 lake env lean -j2 MassGap/RefereeGraded.lean`. Nine theorems are audited in the file; they use only `propext`, `Classical.choice` and `Quot.sound`. I did not run the full build or `check.sh`.
The file is not imported in `MassGap.lean`.
