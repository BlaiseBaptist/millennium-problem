# Status, 2026-12-28

**Final state. Work stopped on 28 December 2026 without a proof of the mass gap.**

`MassGap/...` and `translation/...` are under [`yang-mills/`](../yang-mills). `YangMills/...` and `docs/...` are at the top of the repository. "Lean" means machine checked; "paper" means argued but not formalized.

## 1. What is proved and what is not

**The mass gap is not proved**, neither on the lattice at all couplings nor in the continuum. Existence of the four-dimensional
theory is a published theorem (OpenAI-YM-20261104). We did not prove it; we rebuilt it, Lean's kernel accepts it, and the
independent checker `nanoda` accepts it too, after one change to the order in which it compares terms
(`translation/independent/README.md`). Nobody here reviewed that mathematics by hand. On top of it we have, in Lean, a list of
implications of the form "if these open statements hold, then the goal holds". The goal is `YangMillsMassGapStrong`
(`MassGap/GoalStrong.lean:105`): the published properties and a mass gap in the selected phase, for every compact connected
simple group. It is not identical to Jaffe and Witten's text (`MassGap/GoalStrong.md`, section D). A weakness that an outside
paper reports for the published specification does not touch it (`yangMillsMassGapStrong_iff_ohta`, `MassGap/GoalOhta.lean`). The strongest gap proved
without hypotheses is for SU(2) lattice theory at strong coupling, `0 <= beta <= 16/25`, on every periodic spatial slice
(`su2_uniform_gap_sixteen_twentyfifths`, `YangMills/TrackMM/SeedM.lean`). That says nothing about the continuum limit, and no
priority is claimed: unchecked preprints claim larger ranges (`docs/tracks/CA.md`).

## 2. The current main theorem

`YangMills.LocalClause.Referee.yangMillsMassGapStrong_split` (`MassGap/LocalClauseReferee.lean`): the whole goal from one box of fixed physical size for each group. Hypotheses:

1. The published existence theorem (`UpstreamFullExistence`), restated by hand in our definitions. For groups that are not simply connected, also the property `PowerInsertions` of the published families.
2. **Open.** For each simply connected group: `TwistSeed Z C` for every family `C` that realizes the published statement and some group `Z` in the centre.
3. **Open.** For each other connected simple group: `TwistSeed Z C`, or `ClassNeutralSeed κ C` for some finite cover `κ`.

Conclusion: `YangMillsMassGapStrong`. Nothing else is assumed.

- **`TwistSeed`** (`MassGap/LocalClauseMain.lean`): the box test `2 log X(2L; 4L) - log X(4L; 4L) <= 0.05` on one box of bounded physical size, for large `p` and infinitely many `N`, where `X` is the partition function averaged over the twists by some subgroup `B` of the centre. `B = 0` is the old test on the periodic partition function.
- **`ClassNeutralSeed`** (`MassGap/NeutralCover.lean`): the same inequality for the fluxes of a finite cover. `ClassSeed` below is one case.
- **The older theorem** `yangMillsMassGapStrong_of_box` (`MassGap/CoverSeedMain.lean:56`), with `ClassSeed` for a simply connected cover, follows: its clause implies the new one for every group (`new_of_old`, Lean). 

- **For the named published families only the open clauses 2 and 3 are left** (`translation/Translation/TwistWitness.lean`; compiled against the published proof and replayed with `leanchecker`). `nanoda`, unchanged, accepts the main theorem and its SU(2) case at 6cad50f (`translation/independent/OWN.md`).

**Does it ask for confinement?** Not for SU(2) and SU(3), if the centre fluxes account for all light states of the torus (paper). A phase with a gap and further hidden order still fails, and so do some phases that confine only in part, for SU(4) or SU(6)/Z3 (paper; `MassGap/LocalClauseReferee.md`).
**It is open and contains the whole infrared problem.** If SU(2) confines, only `B = 0`, the old test, can pass on a large box (paper, `docs/tracks/TZ.md`).

Two earlier hypotheses are now theorems in Lean:

- **`ClassBridge`** (`BridgeOp.classBridge`, `MassGap/BridgeOperatorProof.lean`): each flux class comes from a positive operator in every direction, up to very rare
  long monopole lines. For every finite central cover.
- **The covers** (`Covers.exists_simplyConnected_cover`, `MassGap/CoversFundamental.lean:25`): every connected simple group has a finite central cover by a simply
  connected matrix group. This includes Weyl's theorem that the fundamental group is finite, without the classification.

## 3. The open clause

### `ClassSeed` (every group; `MassGap/CoverSeedGap.lean`)

**Says.** Write `A` for the kernel of the cover and `Z0(T; S)` for the partition function of the class without flux on a torus of time length `T`
and cross-section `S^3`. For all large `p` and infinitely many `N` there is a size `L`, between one and `K` physical units, with
`3 log |A| + 2 log Z0(2L; 4L) - log Z0(4L; 4L) <= 0.05`.

**Why it might hold.** The left side is 0 if one state dominates, for every `A` (`seed_const`, Lean). A theory with a gap, one vacuum and a string
tension should pass on a large enough box (paper).

**Why doubt it.** It contains the whole infrared problem, and nothing proves it at weak coupling. It asks for more than a gap: one vacuum, and confinement if the
covering group has a centre. Equal energies in all electric sectors give `3 log |A|` and fail (`not_seed_free`, Lean).

**For simply connected groups it is `OnePair`** (`classSeed_iff_onePair`, `MassGap/UniformReferee.lean`). `OnePair C Q 0.01 0.001` (`MassGap/ConversePair.lean`): take the torus with time
length `2Q` and cross-section `(4Q)^3` in physical units and hold the first time slice fixed. Any two choices of that slice, outside a set of probability at most 0.001, give laws
of the opposite slice that differ by at most 0.01.

**Sufficient for it: `FiniteCriterion`** (`MassGap/FiniteCriterion.lean:214`): blocks of radius `R` cells contract between any two boundaries outside an event of fixed small
probability. It is **stronger than a gap**: a spin model with exactly independent cells at distance 3 fails its block condition for every `R` and
`delta` (`independent_not_blocksGood`, Lean). A simulation could not decide whether SU(2) meets it (`docs/tracks/CP.md`).

**Hostile readings** found no refutation (`MassGap/CoverSeedReferee.md`, `MassGap/UniformReferee.md`).

**What it replaces.** `PairDecayAlong` (`MassGap/PairReferee.lean`) holds for a published family exactly if every sequence of volumes has a
refinement with a published limit in which every phase has a gap (`Strong.Realizes.pairDecayAlong_iff`, Lean). So it reduces nothing. The routes
through `RuleGradedCore` and `FluxPaths` are vacuous, and the one through `LabelledCore` uses a clause expected to be false.

## 4. Refuted or doubtful clauses

The implications that assume these remain correct theorems, but may be vacuous.

| Clause | Status | Reason | Lean name |
|---|---|---|---|
| **Refuted in Lean** | | | |
| `RuleGradedCore` (groups with a double cover, e.g. SO(3)) | false | a box update cannot change the flux class | `not_ruleGradedCore` |
| `RuleRoughCondition` (same groups) | false | same | `not_ruleRoughCondition` |
| `FluxPaths`, `PathCore`, `CoverPaths` (one-cell clause for flux groups) | false for the published families | a path of boundedly many one-cell steps cannot move a link far at small spacing | `not_fluxPaths`, `not_pathCore`, `not_coverPaths` |
| Seed at every coupling for every gauge group | false | Z2 has no seed for `beta >= 1` | `not_forall_group_allCouplings` |
| **Refuted in Lean under a hypothesis** | | | |
| `GradedCondition` (one sector) | false if `LayerOrder` | ordered boundary layers, if cells are much shorter than the correlation length | `not_gradedCondition_of_layerOrder` |
| `AveragedTight` (averaged criterion with `M <= B/(1-c0)`) | false if `LayerOrder` | same | `not_averagedTight_of_layerOrder` |
| `GradedCoreCalm` (flux sectors) | false if `Reglues` and `TwoWeights` | local updates would merge the flux classes | `not_gradedCoreCalm` |
| `BoxCondition`, one sector | false if `FaceOrder` | a rough boundary orders the layer behind a face | `not_boxCondition_of_faceOrder` |
| `PhysicalGap` for SO(3)-type groups | false if `FluxSplitting` | light magnetic flux sectors | `not_physicalGap_of_fluxSplitting` |
| **Expected false (paper, numerics)** | | | |
| `GradedCore`, `LabelledCore`, `CoreAnyUnit`, `FluxAnyUnit` | expected false | same class-merging obstruction | none |
| `BoxCriterion` for SU(2) | probably false | contains `BoxCondition`; `FaceOrder` rests on paper and a small simulation | none |
| `CoreBox` | doubtful | rough boundaries; the flux-class argument does not apply to it | none |
| `OneStep` at `L0 = 8`, `delta = 0.02`, `A > 4` | indicated false | indirect numerics only | none |

`LayerOrder`, `FaceOrder`, `Reglues` and `TwoWeights` are unproved. A simulation (`docs/tracks/AF.md`) found that a strong
abelian layer does order, but thermal noise on the face stops one cell from steering it (one noise sample; weak evidence).

## 5. The infrared part: what was tried

- **NW** (new mechanism): none found. Concavity of the defect in the scale passes the tests made, with no idea for a proof.
  Very nonlinear actions and stacked theories rule out arguments from dimension, group and positivity alone.
- **IR** (ten classical tools on the criterion with typical boundaries): none proves it. None uses the fact that the SU(2) flow
  does not stop at coupling of order one. Testing one observable against one shell cannot work, because every theory has a quiet
  shell (`wilson_exists_quiet`, Lean).
- **CAP** (computer-assisted proof through the crossover): hopeless with known methods. It would need a certified error of about
  `7 * 10^-6` per site for one coarse step, for every coarse field, about 31 times; cost is exponential in the variables.

- **UB** (short-distance half plus a coarse start, `MassGap/SplitStart.md`): the implication is proved. The published construction does not supply
  its hypotheses, because it has hypercubic tori only and no expansion with two slabs held.

- **RM** (rotation mechanism behind the 2026 proof of decay in the 2D O(n) model, `docs/tracks/RM.md`): no version tried works in 4D. A fixed colour frame is ruled out in Lean
  (`score_sq_ge`, `YangMills/TrackRM/Contact.lean`); frames that follow the field fail numerically. SU(2) with one adjoint Higgs field has every property the 2D proof uses and should have a massless
  photon phase (paper), so a 4D proof needs an input that fails there. No general no-go is proved.

- **TH** (a larger number in place of 0.05, `MassGap/Threshold.md`): at most about 0.166 with the properties the argument uses, and 0.19 is excluded in Lean (`descent_false`,
  `MassGap/ThresholdLimit.lean`): a massless free field has all these properties, passes at 0.19 and never decays. So the number stays.

- **AN** (exact identities from the trace anomaly, `docs/tracks/AN.md`): dead. The identity splits the drop of the defect into coupling shift times action excess, and a sign on the excess does not bound the shift. U(1)
  has a plateau with a positive excess (paper). A one-parameter model with all these properties never decays (`identity_and_sign_not_enough`, `MassGap/AnomalyModel.lean`).

- **EN** (entropy and information in space, `docs/tracks/EN.md`): dead. SU(2) with an adjoint Higgs field is itself a pure SU(2) gauge theory with one extra loop at each site, and on a fixed box its defect tends to the U(1) defect
  as the hopping grows (`su2_defect_tendsto`, `higgs_fails`, `YangMills/TrackEN/HiggsGauge.lean`). So no inequality that holds for every SU(2) theory on every graph can give the clause; a proof must name the step where these
  loops are excluded.

- **WG** (a witness for the gap: trial vacuum, coupling or certificate, `docs/tracks/WG.md`): dead (paper). The best witness has the value of the defect itself, so finding one restates the clause. O(2) and O(3) rings have equally good simple witnesses (computed).

- **CL** (limit at large scale and contradiction, `docs/tracks/CL.md`): dead, with a strong no-go in Lean. `closed_class` (`YangMills/TrackCL/Embed.lean:454`): a property of partition functions that is closed under limits box by box and holds for all pure SU(2) theories with loops of at most
  18 links on the periodic hypercubic lattice also holds for U(1). So a proof must use numbers of the one-plaquette Wilson weight, or weak coupling. Plateau values are not discrete (computed).

- **HM, FH, FR, OD, SI** (many-body methods; a path from a Higgs phase; 14 fresh mechanisms; colour orientation; a computer search over 177,976 inequalities): all dead, see `docs/tracks/`.

- **T3D** (three dimensions, `docs/tracks/T3D.md`): dead for the box test. 3D U(1) at side O(β) has heavy flux and a light photon. An open lemma on twist costs is left, for 3D only.

- **PB, PP, LA, AD, DS, GF** (small extra loops; positivity plus asymptotic freedom; a ladder from 2D; twist costs in 3D; dual spin foams; gradient flow): all dead, see `docs/tracks/`. PP shows that the clause asks for more than the goal: SU(2) times a flat Z2 gauge field has the same local gap and fails the test.

- **FK** (`docs/tracks/FK.md`): given one ultraviolet statement, the SU(2) seed is equivalent to one strict inequality for one Wilson weight on one finite box (`seed_iff_check`, Lean). A restatement, not a mechanism, and the box is far beyond any certified computation (about 3·10⁶ variables at β = 2.5, computed from guessed inputs).

- **VC** (`MassGap/VacuumConstant.md`): a way around comparing two tori. The strong goal for SU(2) follows from the published theorem and two open clauses on the blocked field at one fixed scale: `Readout` (ultraviolet) and `LimitBox` (infrared; asked for every boundary field), `su2_massGapStrong_of_blocked`, Lean.
  Not a gain in the infrared part. Lean does not tie the blocked laws to the published construction; with a poor choice of them `Readout` would be the decay itself.

- **QG** (SU(2) at a root of unity, `docs/tracks/QG.md`): dead (paper). The two gapped ends are different phases.

- **What survives: the step inequality** (`TunedStep`, `docs/tracks/TD.md`, `RT.md`, `TN.md`; or scale factor 3, `NB.md`). It is open and at least as hard as the seed. Numerics support it at the sizes measured, and for SU(2) it gives the goal with the published theorem alone (`su2_massGapStrong_of_tunedStepAlong`, Lean).
  Proved so far at weak coupling: the untuned step on boxes up to a small power of `β`, with no hypothesis (`step_beta_two`, `step_beta_three`, `YangMills/TrackVW/Main.lean`, Lean; `docs/tracks/VW.md`). That is far below the correlation length, which grows like `e^(cβ)`.

- **ES** (`docs/tracks/ES.md`): the strong-coupling end of the step inequality is a theorem. It is needed only for weights wider than 1/14 (`TunedStepAbove`, `su2ScalingSeed_of_tunedStepAbove_14`, `YangMills/TrackCN/Main.lean`, Lean; ES had 1/50). The crossover and weak coupling are untouched.
- **LN** (`docs/tracks/LN.md`): in the N = ∞ limit of the 2D O(N) model, which is asymptotically free, the plain step holds for all boxes `L ≥ 2` tested (computed) and is proved in infinite volume and in the continuum limit (paper, core in Lean, one interval check). The proof works because at N = ∞ every weight can be replaced by one coupling at no cost. SU(2) has no such reduction.
- **IS** (the step in the 2D Ising model, `docs/tracks/IS.md`): it holds there below the transition, but the only proof found first proves decay of correlations at the fine coupling, which for SU(2) is the open problem (paper; Lean only for `K ≤ 1/400`, `step`). With plain bond moving it fails near the critical point for every `L` (computed).
- **TZ** (the step inequality for the sum over centre twists, `docs/tracks/TZ.md`): dead. At strong coupling all twisted functions are equal, so that defect ends at `3 log 2` and the chain cannot pass (`chain_end_X`, Lean). So the second alternative of `MassGap/LocalClause.md` can only be met by a proof that gives a gap **without** confinement.
- **OL, SP** (the cost of the best lift; the step one direction at a time, or through purity): dead, see `docs/tracks/`. OL's cost separates pure SU(2) from the Higgs theory (computed, `N ≤ 12`), but to prove that at all scales is again infrared control, and it would concern flux only.

- **CB** (certified computation beyond `β = 16/25`, `docs/tracks/CB.md`): no extension. No route compared has a method that reaches `β = 0.9`. Estimates that hold for every boundary field cannot pass about 0.94 (paper, with a critical coupling from memory), so a proof further up must average over the boundary.
  Kept: which finite certificates would give the gap in every volume (`uniform_gap_of_box`, `uniform_gap_of_bracket4`, `uniform_gap_of_pressure`, `YangMills/TrackCB/Certificate.lean`, Lean); none is supplied.

- **S3** (the step in 3D SU(2), `docs/tracks/S3.md`): dead as a rehearsal. The untuned step is false there (computed, repeated with new seeds; one loop on paper agrees). With tuning slack `M = 1` nothing refuted it, but some points are undecided. The finite part left over is far beyond certified computation: more than 40 powers of ten too large at `κ = 4.8` (estimate).
  Box and width shrink together, so a weak-coupling theorem for boxes `L ≤ ε κ` covers no step of an orbit that ends in a seed (`no_step_covered`, `YangMills/TrackS3/Line.lean`, Lean; about sequences of numbers only).

- **GS** (the tuned step for other groups, `docs/tracks/GS.md`): alive. With `M = 5` a proxy for the length supports it for SU(2), SU(3) and SU(4) on boxes up to `8 × 16³` (computed); the untuned step fails for all three at the largest box pair. At weak coupling the step is the same for every simple group (paper).
  The slack needed grows with the box size and these boxes do not bound it. SU(N) for `N ≥ 6` and the other groups are untested through the crossover; a first-order bulk transition there could defeat the step.
  Correction: the older theorem for all groups also asked groups that are not simply connected for a second open statement (`LocalDecay`). `yangMillsMassGapStrong_of_tunedSteps` (`MassGap/TunedCover.lean`, Lean) replaces it by the same step on the covering group plus one new first step, which is untested.

- **TR** (tensor renormalization with error bounds, `docs/tracks/TR.md`): works in 2D, dead in 4D near `β = 2`. In the 2D O(4) model the box test passes up to correlation length about 2.4, and the untuned step from side 4 to 8 holds for every `β` in [1.2, 1.325] (computed in double precision with rounding bounds derived by hand; not interval arithmetic, not checked by Lean).
  That `D(L) ≤ 0.223` at one `L` gives a gap on all rings of `2^(k+1) L` sites is Lean (`uniform_gap_of_certificate`, `YangMills/TrackTR/Certificate.lean`); that the spin models fit its structure is paper. In 4D the cheapest known scheme misses by about 23 powers of ten in memory (estimate).

- **RS** (the step in 2D O(3) and O(4), `docs/tracks/RS.md`): holds through the crossover for the defect itself, with no slack needed (computed). Put on the O(3) schedule, O(2) breaks it clearly; for the plain step O(2) was no working control. Weak support for 4D: in 2D the crossover helps the inequality, in 4D it hurts.

- **MR** (the blocked SU(2) action, `docs/tracks/MR.md`): a computer-assisted chain through the crossover has no design. At `β = 2.5` a list of 33 couplings leaves 5.5% of the force undescribed in typical fields, and over the whole range of one coarse link the error in the log density is about 0.8, over 5,000 times too large (computed on one machine, provisional; the factor is a paper estimate).
  The step does contract in an average norm, except for the coupling, whose error grows 1.5 to 3 times per step in the crossover. Reopening this needs a lemma that a box tolerates a 10% remainder in an average norm; none is known.

- **SX** (a certified box of side 2, `docs/tracks/SX.md`): no certificate; the proved range stays `β ≤ 16/25`. A new design doubles the box one side at a time and needs an upper bound for `Z(2⁴)` only (paper; without the sectors `defect_two_le`, `YangMills/TrackSX/Chain.lean`, Lean). It is forecast to reach about `β = 0.84` in a day of computing (estimate with one guessed factor); most of the 4D code is not written. At 0.94 it misses.

- **SB** (the search for a separating inequality, on real 4D data, `docs/tracks/SB.md`): dead (computed). Of 167,496 fixed forms and 200 genetic runs none is a candidate; the 23 left by the kill tests mostly restate how the coupling runs inside one box. Not simulated: 5D, conformal window, stacked theories, field `W`.
  Near its transition, SU(2) with an adjoint Higgs field looks like pure SU(2) in a small box and stops descending in a larger one, so no strict inequality at a single scale can promise the next steps (paper). Kept: the data table `YangMills/TrackSB/num/features.csv`, with `D` for SU(2) integrated up to the box `8 × 16³` against `16⁴`.

- **NM** (an attempt to refute the step on larger boxes, `docs/tracks/NM.md`): not refuted (computed). `TunedStep` with `M = 5`: supported at width 2.75 and undecided at 4.5 by the flow coupling (sides 12 and 24). By the defect itself (sides 4 and 8) supported at 2.25, after an extension chosen when the first data were undecided, and undecided at 2.75, where U(1) would pass too. Scale factor 3 (12 and 36) supported.
  The fits behind the large-box limits are poor, so their errors are too small. A direct test at sides 8 and 16, where U(1) has to fail, is missing.

- **MS** (rules over two or more scales, `docs/tracks/MS.md`): dead as a route. Adding one state with energy proportional to the volume hardly changes the defects at any finite number of scales and stops the descent later. So no rule over finitely many scales follows from the spectral form and the symmetry of the box alone (`no_rule`, `YangMills/TrackMS/Shadow.lean`, Lean; that SU(2) itself meets its hypothesis is not proved).
  Concavity of the defect in the scale, as a statement about SU(2), is not refuted (computed; one break at `β = 3.0`, probably a lattice effect).

- **HK** (the chain inside the heat-kernel family, `docs/tracks/HK.md`): a second form of the open problem for SU(2), proved in Lean (`su2ScalingSeed_of_heatStep`, `YangMills/TrackHK/Main.lean`). T3 follows from `HeatStep` (`F(t, 2L) ≤ max(F(t', L), δ)`, one function of one coupling and the box, no `β`) and `FirstStep` (Wilson against the heat kernel on one box).
  `FirstStep` is not small: given `HeatStep` it is equivalent to T3. The exact structure of the heat kernel gives no sign, because it holds for U(1) too, where the step is false at weak coupling (paper, closed form). SU(2) differs by one term, the vacuum polarization.

- **VW** (`docs/tracks/VW.md`): the weak-coupling end of the step inequality, boxes up to a power of `β` (Lean, see above). It replaces the hypothesis `ValleyLaw` of VL, which stays open and is no longer needed.
- **HE** (`docs/tracks/HE.md`): the strong-coupling end moved. The step inequality is now needed only for weights wider than 1/8 (`su2ScalingSeed_of_tunedStepAbove_8`, `YangMills/TrackHE/Width.lean`, Lean; CN had 1/14), and inside the heat-kernel family only for `t < 2` (`su2ScalingSeed_of_heatStepTo`, `YangMills/TrackHE/Main.lean`, Lean; HK had 2.7), on boxes from side 4096 on.
- **BX** (`docs/tracks/BX.md`): SX's certified box was started and stopped early. Nothing is certified. It found a gap in SX's design: lower bounds for twisted traces are needed as well.
- **GD** (`docs/tracks/GD.md`): the direct test of the step at sides 8 and 16 was stopped after four minutes. Nothing is decided. The program, the plan and the resume steps are kept.

## 6. Where to resume

Nothing is running. In order of value:

1. **An idea for the middle range.** The step inequality at coupling of order one, on boxes up to the correlation length, is the whole problem. A proof has to name the step that fails for each theory in the kill tests (U(1) at weak coupling, Z2, SU(2) with an adjoint Higgs field near its transition, a second vacuum), and it cannot rest on finitely many scales and general structure alone (`no_rule`).
2. **The direct test at sides 8 and 16** (`docs/tracks/GD.md`), about 12 hours on a graphics card. It is the cheapest way to refute the main lemma.
3. **A lattice gap past `β = 16/25`**: check and formalize the polymer expansion that a preprint claims to 0.8123 (`docs/tracks/CB.md`). Strong coupling only.

`nanoda`, unchanged, accepts the main theorem and its SU(2) case at commit 6cad50f (`translation/independent/OWN.md`).
