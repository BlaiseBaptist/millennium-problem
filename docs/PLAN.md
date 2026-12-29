# Attack plan and working log

**Closed on 28 December 2026.** This is the raw log, kept for the record: early entries may be out of date. Read `STATUS.md` first.

Target: `YangMills/Target.lean`. T1 (`SeedUpTo`), T2 (`SU2AllCouplings`) and T3 (`SU2ScalingSeed`)
are the lattice targets. T3 covers only large β, so it does not give T2. T2 and T3 are open problems.

## Rules for every track

1. Work only in `YangMills/Track<X>/` and `docs/tracks/<X>.md`. Never edit `Target.lean`,
   `YangMills.lean`, `lakefile.toml`, `vendor/` or another track. No git commands that write.
2. No `sorry`, `axiom`, `native_decide`, `opaque`, `unsafe`, `implemented_by`, or `debug.*` options
   in anything reported as done. Unfinished work goes in the notes, not in a `.lean` file.
3. An unproved mathematical input must be an explicit hypothesis of the theorem, named, and listed
   in the notes under "Assumes". Never hide it in a structure field, instance or definition.
4. Do not restate a target to make it easier. If a target or a hypothesis is false or vacuous,
   prove that and report it: that is a result.
5. Every check goes through the slot wrapper, one Lean process at a time per track:
   `scripts/lean-slot lake env lean -j2 <file>`; to import your own file elsewhere,
   `scripts/lean-slot lake build YangMills.Track<X>.<File>`. Never run a bare `lake build`,
   `lake update`, `lake clean` or `lake exe cache`.
   Keep files under about 400 lines and import only what is needed, so checks finish in about a minute.
6. End each main file with `#print axioms` for its headline theorems. Only `propext`,
   `Classical.choice` and `Quot.sound` are allowed.
7. Reference repositories in `/tmp/ym-ref/{openai,jose,lgt}/repo` are read-only and untrusted.
   Do not build or execute anything from them. Credit any argument taken from them.
8. Notes: what is proved (exact statement), what it assumes, what failed and why, and the single
   next lemma that matters most.

## Tracks

| Track | Goal |
|---|---|
| A Purity | Seed at one `L` gives exponential decay of the defect and a uniform transfer gap on larger tori, for `ZqG` with Mathlib-only imports |
| B Openness | The seeded couplings form an open set; reduce T2 to a closedness (no critical point) statement |
| C Strong coupling | Push T1 for every gauge group well past `β = 1/100` by sharper Dobrushin constants |
| D SU(2) range | Push T1 for SU(2) further, using SU(2)-specific single-link estimates |
| E Controls | Prove where the seed fails: ℤ₂, fixed `L` as `β → ∞`; so no proof may ignore the group or keep `L` bounded |
| F Decimation | Migdal–Kadanoff/Tomboulis: the SU(2) recursion, its flow, and the exact missing comparison |
| G Blocking | Port the OpenAI 2D O(4) argument (reference box plus blocked densities at equal terminal coupling) to T3 |
| H Flux sectors | Twisted partition functions and the exact split of the defect into neutral and electric parts |
| I Derivative | The defect as an integral over `β` of a finite-size plaquette difference; test monotonicity |
| J Obstructions | Which hypotheses cannot suffice: abstract families meeting `SymSpec` and strong coupling but violating T2/T3 |
| U Crossover | A blocking step and norm that contract toward strong coupling, or proof that natural candidates cannot |
| V Existence proof | What OpenAI's construction controls at its terminal scale, and the estimate missing from it |
| W Functional inequalities | Log-Sobolev and Poincaré routes: multiscale, gauge-quotient, averaged curvature, two-scale |
| X Reflection positivity | Raise the purity threshold 0.058 using all four axes |
| Y Complex coupling | A zero-free strip for the partition function carries the seed from strong coupling along the real axis |
| Z Critical point | What must hold at a first critical coupling, and which inequality would exclude it |
| AA Vortices | The exact SO(3) and ℤ₂ split of SU(2), and comparison inequalities |

`scripts/audit TrackA TrackB` rebuilds the named tracks and checks every declaration in them.
Tracks K-T (the continuum side) run as cloud sessions against branch `t3/yang-mills-mass-gap`.

## Round 2

All seventeen local tracks of round 1 (A-J, U-Z, AA) passed `scripts/audit`. Round 2 tracks may import
them read-only. Best range so far: `TrackCA.seedUpTo_su2_third` (every β₁ < 1/3; before that `TrackD.seedUpTo_su2`, β₁ < 1/(2√3)); for every group,
`TrackC.seedUpTo_of_lt_artanh`. Read the notes of the tracks you build on first.

| Track | Goal |
|---|---|
| BA Blocks | Multi-link block Dobrushin for SU(2), past the single-link limit 1/3 |
| BB Characters | Strong-coupling polymer expansion for SU(2) with a verified convergence radius |
| BC Zero-free | An unconditional zero-free neighbourhood of an interval; failure of the hypothesis for ℤ₂ |
| BD Scale bound | Prove Track Z's `PlaquetteBound` where possible; test it at larger L; refute it if false |
| BE Hierarchical | The decimation model with the true asymptotic-freedom rate, separating SU(2) from U(1) |
| BF Peierls | A coupling at which ℤ₂ has no seed at any L |
| BG Infinite volume | A unique infinite-volume state with exponential clustering in the proved range |
| BH Step scaling | T3 from ultraviolet control plus absence of a fixed point |
| BI Averaging kernel | A block-averaging kernel for Track G's H2, and its small-field half |
| BJ Fidelity | Independent check of the definitions, and the exact distance from T3 to the continuum input |

## Lead since 2026-12-28 00:37: step scaling

Blaise asked for 5 concurrent agents on one lead. Use the defect D(β, L) as a running
coupling. Two inputs give T3 (`SU2ScalingSeed`); neither is proved:

- **UV**: for every large β the defect is at most a fixed U at some L ≤ K'·twoLoopLength β.
- **NFP**: while it lies in [0.058, U], the defect drops by a fixed amount when L doubles.

| Track | Role |
|---|---|
| BH | the reduction UV + NFP ⇒ T3, and weaker forms of NFP |
| BI | towards UV: large-field bound, weak-coupling bound on the defect |
| BE | the same mechanism proved in the hierarchical model, SU(2) against U(1) |
| BD | Monte Carlo of D(β, L) against D(β, 2L); infinitesimal form |
| BF | control: ℤ₂ must violate NFP |

Stopped, partial files kept and unaudited: BA, BB, BC, BG, BJ.

Update, 2026-12-28 00:42 (Blaise: all five on the positive statement): BH attacks NFP for
SU(2) directly; BF parks the ℤ₂ control (unfinished, not proved) and takes the SU(2) twist
ratio as a second running coupling; BD keeps numerics short and proves the infinitesimal
form. BI and BE are unchanged.

2026-12-28, about 00:50: BH finished and audited (145 declarations): `UV` and `Descent` give T3;
both open for SU(2). Its slot goes to CT, the lattice-to-continuum step, in the worktree
`ym-cloud` (`yang-mills/MassGap/Transfer*.lean`).

2026-12-28, about 00:57: BF finished and audited (258 declarations). The ℤ₂ control **is
proved** (the "unfinished, not proved" note above is out of date): no seed at any L for
β ≥ 1. For SU(2), `TwistOnset` and `NeutralGap` give T2; both open. Its slot goes to CS, the
field-theory half of the continuum step (`yang-mills/MassGap/Spectrum*.lean` in `ym-cloud`).
Running: BD, BE, BI, CT, CS.

2026-12-28, about 01:03: BI (507 declarations) and BE (310) finished and audited.
BI: large-field bound for SU(2), D ≤ C L³ + 36 L² log β, UV from `SplitH2` (open).
BE: the hierarchical SU(2) flow is strongly coupled after about 147 β + 200 steps (b = 2, d = 4);
U(1) is not before e^{β/5} (β ≥ 2·10¹⁰). A model, not the real theory.
Their slots go to CE (published existence proof against `ConstructionLaws`; `Existence.lean` in
`ym-cloud`) and CA (literature, then an attack on the open core; `YangMills/TrackCA`).
Running: BD, CT, CS, CE, CA.

2026-12-28, about 01:10: CT finished and audited (570 declarations): interfaces N, O, P are
theorems, R and L come from CS. `BoxTransferWithLaws` now needs only `EuclideanToHamiltonian`
(CS is on it). The slot goes to CR, an adversarial review of `YangMillsMassGap`.
Running: BD, CS, CE, CA, CR.

2026-12-28, about 01:17: CE finished and audited (194 declarations). The published existence
theorem (OpenAI-YM-20261104, not built or checked by us) gives the whole construction input
except the box test. New gap: its couplings are only pinned to leading order, so T3 does not
yet apply to them (`Calibrated`). The slot goes to CG: calibration and the SU(2) chain end to end.
Running: BD, CS, CA, CR, CG.

2026-12-28, about 01:28: CA finished and audited (141 declarations): T1 for SU(2) for every
β₁ < 1/3. Its literature search found no known method that closes the open core. CR finished
(`Review.md`; `ReviewTrivial.lean` audited, 90): the goal is not shown false or hollow, but it is
weaker than Jaffe-Witten. Slots: CP drafts a stronger goal as a proposal (`GoalStrong*.lean`,
adoption needs Blaise), BJ resumes (definitions from scratch, `docs/RESULTS.md`).
Running: BD, CS, CG, CP, BJ.

## Roster, 2026-12-28 (six slots: four Opus/Sonnet 5.6, two Fable 5.2)

| Track | Model, effort | Job |
|---|---|---|
| BD | Opus 5.6, medium | rate of change of the defect, corrected plaquette bound for SU(2) |
| CS | Opus 5.6, medium | interface M (`EuclideanToHamiltonian`), `Spectrum*.lean` |
| CG | Opus 5.6, medium | calibration and the end-to-end SU(2) theorem, `Assembly*.lean` |
| BJ | Opus 5.6, medium | independent definitions check, readable theorem for β < 1/3, `docs/RESULTS.md` |
| CP | Fable 5.2, medium | stronger goal, as a proposal only; adoption needs Blaise's approval |
| FA | Fable 5.2, high | the open step: Descent, TwistOnset or NeutralGap at weak coupling |

The theorem is not proved. Nothing is published.

### Update, later the same night

- CS and CG finished (audits recorded separately once they pass). In the cloud project, `su2_massGap`
  (`MassGap/AssemblySU2.lean`) gives the SU(2) goal from two hypotheses: `UpstreamExistence`
  (published, not verified by us) and `SeedAlongCouplings` (**open**).
- `SeedAlongCouplings` is weaker than T3: only the construction's own couplings, any constant K,
  infinitely many N. Calibration is not needed on this route.
- `MassGap/AssemblyAll.lean` states the same for every connected simple group.
- Slots refilled (Opus 5.6, medium): UC asks whether the published construction already gives the UV
  half along its couplings; HY checks that `UpstreamExistence` says no more than the published theorem.
- Running: BD, BJ, UC, HY (Opus 5.6); CP, FA (Fable 5.2).

Standing order from Blaise: keep going until the positive answer is proved. Refill every slot as it
frees, with most of the effort on `SeedAlongCouplings`. A slot goes to an attack only if its brief
names a mechanism that has not already failed. The bar for "proved" does not move.

- Audits passed: Spectrum* and Assembly* (347 declarations), AssemblyAll (2), Limit after a rename (123).
  All cloud modules are now imported and `./check.sh` passes; `--final` fails, as it should: NOT PROVED.

- BJ finished (79 declarations, audit PASS): independent definitions match; `docs/RESULTS.md` written.
- UC finished (81, PASS): the published source does not contain the UV half as it stands; UV is expected
  for U(1) and Z_2 too, so **descent carries all the difficulty** (`MassGap/UVAlong.md`).
- HY finished (320, PASS): `UpstreamExistence` says no more than the published theorem at c1bb5a55. Building
  the published proof (9,997 modules) would remove that hypothesis; it runs their code, so ask Blaise first.
- Slots refilled (Opus 5.6): PF multiscale curvature route (high), CV is the seed equivalent to a uniform
  gap (medium), ME mechanism survey with kill tests (medium).
- Extra kill tests for every attack: SU(2) in 5D, SU(2) at short time extent, SU(2) in the conformal window.
- Running: BD, PF, CV, ME (Opus 5.6); CP, FA (Fable 5.2).

- CP finished (471 declarations, audit PASS): `GoalStrong*.lean`, a stronger goal that fixes review findings
  1, 2, 4, 5 and the slope half of 3. **Not adopted**: needs Blaise's approval, and first a Lean proof that the
  published theorem implies our hand copy (track TR).
- CV finished (91, PASS): at fixed β the seed is exactly a uniform gap plus the UV bound `SubUV`; T3 is exactly
  `ScalingGap` plus `ScalingUV`.
- ME finished (40, PASS): survivors are "one passing reference box plus `TwoSpacing`" and rate-limited
  decimation (`OneStep`, `SharpFlow`). All three inputs are open.
- Blaise approved building the published proof on the fleet (not archlinux). bigarch: statement files built.
  littlearch: full build running in a sandbox without network (`~/agent-work/ym-build`, unit `ym-build`).
- Running: BD, PF, TR, GU, OS (Opus 5.6); FA (Fable 5.2, finishing; its slot then goes to Opus).

Standing order from Blaise: start no new Fable agents. Use Opus 5.6 at medium or high (hard work included)
and Sonnet 5.6 at low.

Standing order from Blaise: commit each finished, audited track and push it (`yang-mills-lean`,
`yang-mills-continuum`). Announcing a proof still needs `./check.sh --final` to pass.

- PF finished (293 declarations): **the curvature route is dead as proposed.** With frozen links there is no
  uniform constant at weak coupling (`TrackPF/Conditional.lean:240`, β ≥ 27/2). Don't refund it without a
  separate argument for strong coupling at a physical scale.
- Slot refilled: RB (Opus 5.6, high), one reference box along the construction's couplings.
- Running: BD, TR, GU, OS, RB (Opus 5.6); FA (Fable 5.2, finishing).

- GU finished (124 declarations): a uniform gap gives the seed exactly when the vacuum energy per volume has no
  finite-size part (`VacAdd`). Whether that follows from the gap is undecided.
- Doubt raised by the lead: `openGap` in `MassGap/AssemblyAll.lean` may be FALSE for groups like SO(3), because
  magnetic flux sectors can be nearly degenerate on a torus. Track OG (Opus 5.6, medium) checks and repairs it.
- Running: BD, TR, OS, RB, OG (Opus 5.6); FA (Fable 5.2, finishing).

- RB finished (95 declarations): the SU(2) goal follows from one reference box plus `Carries` (both open). The
  published coupling is at least about 9·10⁵, so the box would be astronomically large: **don't fund a
  computer-assisted box.**
- OG finished (34): `PhysicalGap` is expected false for SO(3)-type groups. Replaced by `LocalDecay` (open).
- TR finished: the published statement is proved to imply both `UpstreamExistence` and `UpstreamFullExistence`
  (`translation/` in the continuum project). When the full build ends, `SOLUTION=1` plugs in the real theorem.
- FA finished (105): SU(2) and abelian groups are separated by the cost of a twist at a fixed box, but no bound
  is uniform in the volume. Vortex route not worth more funding against descent.
- Slots (seven now, all Opus 5.6): BD, OS, SF, NB, VD, SG, SC. NB tests `OneStep` on bigarch; VD closes the UV
  comparison; SG carries the reductions to the stronger goal; SC pushes the SU(2) range past 1/3.

- **Goal changed, approved by Blaise:** `existenceAndMassGap` now states `YangMillsMassGapStrong`. The former
  goal follows from it. The coupling's drift with the volume stays as in the published theorem.

- **SF finished (97 declarations): `SharpFlow` is proved** for every A > 4 (`TrackSF/Flow.lean:136`); on paper 4 is
  optimal. T3 now follows from `OneStep` and `TwoSpacing` alone (`TrackSF/Flow.lean:156`). Both are open.
- Slot refilled: TS (Opus 5.6, high) examines, weakens or refutes `TwoSpacing`.

- VD finished (215 declarations): `CouplingMatch` and `VacuumDifference` follow from one-step locality on two tori
  (`MassGap/Winding.lean`), which the source does not prove. Track WL (Opus 5.6, high) tests the first case.
- SG finished (10): the present goal follows from the published theorem and the open lattice hypotheses
  (`MassGap/StrongAssembly.lean`); translation tested on bigarch.
- RW (Sonnet 5.6, low) updated `docs/RESULTS.md`.
- Running: BD, OS, NB, SC, TS, CC, WL (all Opus 5.6).

- TS finished (72 declarations): `TwoSpacing` is probably true and does not hide the infrared problem. The weaker
  `Carry` is enough: `OneStep` + `Carry` ⇒ T3 (`TrackTS/Weak.lean:44`). A decimation whose box stays below K ξ would
  need no comparison at all (`Cells.lean:114`). Track TD (Opus 5.6, high) builds such a tuned decimation.
- Don't fund a proof of `TwoSpacing`/`Carry` before `OneStep` is settled.

- CC finished (59 declarations): `OneStep` leads straight to the SU(2) goal, without calibration
  (`MassGap/DecimationSU2.lean`, `DecimationStrong.lean`).
- RV (internal referee) finished: no wrong theorem, but two hypotheses of that theorem were too strong and expected
  to be false. **Corrected**: `CarriesUpTo σ 0.05` instead of a power error, and `L₀ ≥ 2`. See `MassGap/Referee.md`.
- WL finished (56 local declarations): the locality estimate is in the published source; missing is one exact
  identity (`copy`). Size left: a guess of 10,000-17,000 lines. Paused until the step inequality is settled.
- Slots: WC (Opus 5.6, high) proves the step inequality at a fixed box and weak coupling; TA (Opus 5.6, medium) tunes
  the flow to the construction itself, so that one inequality is left.
- Running: BD, OS, NB, SC, TD, WC, TA (all Opus 5.6).

- **SC finished (441 declarations): the SU(2) uniform gap is proved for 0 ≤ β ≤ 2/5** (`TrackSC/Seed.lean:91`),
  before β < 1/3. Strong coupling only. The method stops at about 0.42.
- Slot: IP (Opus 5.6, high) tries to prove the step inequality by interpolating the plaquette moving.

- **TA finished (112 declarations): the SU(2) goal follows from the published theorem and one open inequality**,
  `TunedStepAlong` (`MassGap/TunedAlong.lean:529`). Believable only for families that follow the two-loop length.
- **TD finished (128 declarations): T3 follows from `TunedStep` alone** (`TrackTD/Main.lean:248`). It is about as
  plausible as `OneStep` with `Carry`, but harder to prove: it needs two-loop accuracy with bounded total error.
  `OneStep` stays the first target. Z₂ and (given its Coulomb phase) U(1) violate `TunedStep`, as they must.
- NB: interim only; its large-coupling, 5D, U(1) and L = 8 runs are queued on bigarch.
- Slots: SD (Opus 5.6, medium) extends the SU(2) range past 2/5; RT (Opus 5.6, high) tries to break the two
  one-inequality theorems.
- Running: BD, OS, NB, WC, IP, SD, RT (all Opus 5.6).

- **OS finished (46 declarations): `OneStep` is probably false at `L₀ = 8`** (crossover, κ ≈ 2; indirect numerics, not
  proved). It survives at larger `L₀`. T3 needs only a bounded total loss (`StepLoss`, `TrackOS/Loss.lean:59`) or scale
  factor 3 (`TrackOS/Boxes.lean:108`), where the one-loop margin is about 25% instead of 3%.
- U(1) satisfies `OneStep` at weak coupling on paper, so a weak-coupling proof says nothing about confinement. The
  content sits at κ between 1 and 3.
- **Decision: the target is now `StepLoss`, first at scale factor 3.** `OneStep` at `L₀ = 8` is dropped. WC, IP, NB and RT
  are redirected. Track LB (Opus 5.6, medium) carries the new form to the continuum goal and compares scale factors.
- Running: BD, NB, WC, IP, SD, RT, LB (all Opus 5.6).

- **The published proof is built** (OpenAI-YM-20261104 at c1bb5a55, all 18,654 jobs, no errors, sandboxed on littlearch).
  Read without running its code: `YangMills.jointExistence` has the challenge's statement, and its proof uses 182,104
  constants, none missing, with axioms `propext`, `Classical.choice`, `Quot.sound` only. Still running: the kernel replay
  of all 9,997 modules, and the plug-in into our reduction. Until both pass it counts as not verified by us.

- **LB finished: `StepLoss` reaches the strong SU(2) goal for every scale factor b ≥ 2** (`MassGap/StepLoss.lean:156`), and
  the tuned form with a bounded loss does too (`MassGap/StepLossTuned.lean:101`). Recommended: b = 3, margin 27%, which needs
  the comparison of spacings with exponent above 1.51. b ≥ 4 needs more than a² lattice errors allow.
- Track CR (Opus 5.6, high) splits the problem: stop the flow at a fixed weak coupling and treat the crossover by compactness.
- NB: its old queue had stalled on useless 2D jobs; the b = 3 runs are going.
- Running: BD, NB, WC, IP, SD, RT, CR (all Opus 5.6).

- **IP finished (182 declarations): proving the step inequality by interpolating the plaquette moving does not work**, for b = 2
  or 3, also with bounded losses (numerics and a paper argument, not a Lean refutation). The coupling dips halfway for every
  group, by far more than the margin. Kept: the exact identities and `oneStep_iff` (`TrackIP/Main.lean:71`). The step inequality
  itself stays open.
- Track FB (Opus 5.6, high) looks for a finite-box test that works for every gauge group, SO(3)-type groups included.
- Running: BD, NB, WC, SD, RT, CR, FB (all Opus 5.6).

- **BD finished: `PlaquetteBound` for SU(2) is equivalent to T2** (`TrackBD/Main.lean:128`), and so is its logarithmic window form.
  No shortcut. Kept: the local bound `abs_deriv_defect_le` (`TrackBD/Local.lean:180`), every group. The Monte Carlo test up to
  L = 8 is inconclusive.
- Track KL (Opus 5.6, high) looks inside the compiled published proof: do its SU(2) couplings follow the two-loop law? The
  published statement does not say so, and the step inequality is believable only if they do.
- Running: NB, WC, SD, RT, CR, FB, KL (all Opus 5.6).

- **The real published theorem is plugged in** (`translation/translate-strong.sh` with `SOLUTION=1`, on littlearch, exit 0).
  `su2_strongGoal_of_openSeed`: the strong SU(2) goal follows from `SeedAlongCouplings` for the published constructions, which
  is open, and nothing else. `strongGoal_of_openSeed_or_openDecay` does the same for all connected simple groups. Axioms:
  `propext`, `Classical.choice`, `Quot.sound`. Definitions compared: 440 constants, 0 different. Our modules were replayed in
  the kernel; the replay of the 9,997 published modules is still running (800 passed, none failed). The mass gap is not proved.

- **RT (referee) finished (25 declarations): the one-inequality theorems have no fault for δ > 0 and M ≥ 5.** False on paper for
  δ ≤ 0; probably false for M ≤ 1 at L₀ = 8. They ask for more than T3, since every tuned weight must pass. Notes corrected.
- NB, interim: **at b = 3 the step inequality holds clearly in the crossover** (proxy from the gradient-flow coupling, 18⁴ against 6⁴,
  all six steps from κ = 3.15 to 1.64, 12σ or more). 24⁴ against 8⁴ is running.
- Track TN (Opus 5.6, medium) runs the same test on a fully tuned orbit.
- Running: NB, WC, SD, CR, FB, KL, TN (all Opus 5.6).

- **CR finished (146 declarations): the split is proved** (`TrackCR/Split.lean:236`): T3 from `Carry`, `LimitGap` and `TwoSpacing`.
  Compactness removes the uniformity from the crossover. It does not make the problem easier in kind: `Carry` is still a uniform
  infrared statement (`diag_iff`), and `LimitGap` is a gap at intermediate coupling (Wilson β about 3.3), beyond proved ranges.
- Assessment: every reduction ends at the same uniform infrared statement. Track NW (Opus 5.6, high) looks for a new
  mechanism, with the dead ends and kill tests as constraints.
- Running: NB, WC, SD, FB, KL, TN, NW (all Opus 5.6).

- **KL finished: calibration of the published SU(2) family is undetermined.** Its proof has the one-loop slope only, with errors that do
  not sum, and no two-loop coefficient. Proving it is a project of its own (at least 30,000 lines, a guess), so it is not funded.
  Gained: the family has a name in Lean (`witness_realizes`), checked against the compiled proof.
- Track CO (Opus 5.6, high) resumes the comparison of spacings, now for that one family. With it the SU(2) goal would follow from one
  inequality for one box at one coupling (`MassGap/ReferenceSU2.lean:45`). First target: `copy` for stores, the largest missing part.
- Running: NB, WC, SD, FB, TN, NW, CO (all Opus 5.6).

- **SD finished (454 declarations): the SU(2) uniform gap is proved for 0 ≤ β ≤ 9/20** (`TrackSD/Seed.lean:91`), before 2/5. Strong
  coupling only. This method stops at 0.453 as it is, and at 0.492 at best.
- TN: the tuned-orbit test is running on bigarch, criterion fixed beforehand.
- Track BK (Opus 5.6, medium) studies a computer-certified finite-block criterion for couplings beyond 0.5.
- Running: NB, WC, FB, TN, NW, CO, BK (all Opus 5.6).

- **WC finished its first part (914 declarations): the step inequality is proved for SU(2) in 4D at weak coupling for bounded n and m**,
  strict, no open hypothesis (`TrackWC/Main.lean:115` for b = 2, `:121` for b = 3, `L₀ ≥ 8`). The threshold in β depends on the bound.
  U(1) is expected to satisfy the same, so it carries no confinement. WC continues with explicit errors, to let the bound grow with β.
- Running: NB, WC, FB, TN, NW, CO, BK (all Opus 5.6).

- **FB finished: a finite-box criterion implies `LocalDecay`, for every group** (`MassGap/LocalBox.lean:362`), and with it the strong goal
  (`:369`). The criterion is open for every group. For SO(3)-type groups its clause about flux sectors is not finite-box. No method
  is known for the influence condition at weak coupling.
- Track FX (Opus 5.6, medium) tries to prove the sector clause for SO(3)-type groups, so that only finite-box conditions remain.
- Running: NB, WC, TN, NW, CO, BK, FX (all Opus 5.6).

- **NW finished (17 declarations): no new mechanism found.** One statement survives, without a proof route: scale concavity,
  D(L)·D(4L) ≤ D(2L)² above the threshold. New kill tests: very nonlinear plaquette weights are reported to have first-order
  transitions (van Enter-Shlosman), so an argument for all weights with positive characters is wrong; and two decoupled
  theories stacked together break concavity but keep the gap. No more people on it.
- Track SL (Opus 5.6, high) works beside CO on the comparison of spacings: the parts of `step_local` that do not need `copy`.
- Running: NB, WC, TN, CO, BK, FX, SL (all Opus 5.6).

- **FX finished its first part: for SO(3)-type groups the sector clause is replaced** by one statement about configurations and two
  ultraviolet ones at fixed period (`MassGap/FluxSectors.lean:375`). All are open but have paper arguments. The torus has 64 flux
  classes, not eight; corrected. FX continues with `PowerRare` and a real SO(3) gauge group.
- NB, interim: **b = 3 holds at all six crossover steps on 24⁴ against 8⁴ too.** Tightest step -0.203(8) at κ = 2.25, down from about -0.28
  on the smaller box, so part of the margin is lattice error; 30⁴ is running there.
- Running: NB, WC, TN, CO, BK, SL, FX (all Opus 5.6).

- **CO finished: `copy` is proved** (14 files, 3,820 lines, checked against the compiled source and replayed), for every polymer type and
  every coarse field, on a torus and its covers, given matching inputs. Left for `cost_local`: 750 to 1,600 lines (a guess).
- **Correction:** the route does not give `Carries R 0 e`. The comparison holds only from a non-explicit spacing on, so it would reduce the
  SU(2) goal to "the box passes at some physical size in the continuum limit", not to one explicit box. `step_local` must be restated,
  since the source chooses its step data separately for each period. SL settles the restatement first; no long proof of it until then.
- CO continues with `cost_local`.

- **WC finished (1143 declarations): the weak-coupling step inequality with a bound that grows**, `K(β) = ⌊log log β / 500⌋`
  (`TrackWC/Growth.lean`), b = 2 and 3. Boxes up to a power of β look reachable without a multiscale argument. Not continued: by
  `diag_iff` the gap uses boxes near the correlation length, which this regime never reaches.
- Track RQ (Opus 5.6, medium) reviews the finite-box criterion of FB and FX: satisfiable, false or vacuous?
- Running: NB, TN, CO, SL, BK, FX, RQ (all Opus 5.6).

- **SL finished its first part** (8 files, 2,462 lines, replayed): `step_local` cannot be proved as stated for the source's own states and step
  data. Restated version in `MassGap/LocalityStep.md`; the glue is proved (`translation/locality/StepGlue.lean:190`, `:260`), and so are the cuts
  by size and the transplant bounds. Left: 3,500 to 9,000 lines (a guess), without `cost_local`.
- Decision: continue, one risk at a time. It would reduce the SU(2) goal to "the box passes in the continuum limit at some large physical
  size", with no question about spacings left. That statement stays open. SL proves the change of `order` next; if it fails, the route stops.

- **CO: `cost_local` is proved for the published trajectories** (`translation/locality/CostLocal.lean:235`; 8 files, 2,000 lines, replayed), with the
  source's own hypotheses and divisible periods assumed. Left before it fills the field in `Winding.lean`: slow growth of the constants, one
  common transplant with SL, and the flow built from the published levels. CO continues with these.

- **FX, second part: `PowerRare` is proved for the published families** (`MassGap/FluxSectorsRare.lean:314`), by chessboard estimates with the
  entropy included, and SO(3) is now a real gauge group in Lean, simple, connected and doubly covered by SU(2). Open for SO(3): the two
  finite-box clauses, `RuleReached` (weaker with a core of small fields) and `PowerInsertions` (true for the published family on paper).
- **bigarch is out of use.** It reset itself at 04:31 with an uncorrected CPU error (core 5) while NB and TN used all 12 threads. Both
  tracks move: NB to littlearch, TN to the Mac. Numbers measured on bigarch count as provisional until points are repeated elsewhere;
  this includes the b = 3 results of NB. No Lean result depends on that machine.

- **FX, third part: `PowerInsertions` is proved for the published family of every simple group**, from inside the compiled proof
  (`translation/Translation/InsertionsWitness.lean`). The strong goal for SO(3) now needs three open clauses about one named family and no
  other hypothesis: `CoreBox`, `CoreSmooth`, `RuleReached`. `RuleReached` waits for the referee RQ.
- RW (Sonnet 5.6, low) checks every reference in `docs/RESULTS.md` and tidies it.
- Running: NB, TN, CO, SL, BK, RQ (Opus 5.6), RW (Sonnet 5.6).

- **RW finished:** two references and several incomplete hypotheses in `docs/RESULTS.md` corrected; the conditional table is now in groups.
- **RQ, draft verdict: `BoxCondition` is probably false for SU(2) at weak coupling**, for every box size, since it takes the worst boundary. A
  rough boundary (alternating centre elements on a face) seems to order the layer behind it (`FaceOrder`, not proved; small simulation).
  `CoreBox` is doubtful for the same reason. The proved implications stand. The repair in Lean, `GapCondition`, is about the whole torus.
- Track DP (Opus 5.6, high) tries a finite-box repair in the manner of Dobrushin and Pechersky: contraction only for boundaries of bounded
  roughness, plus a drift bound that makes rough boundaries heal. `RuleReached` waits for it.
- Running: NB, TN, CO, SL, BK, RQ, DP (all Opus 5.6).

- **BK finished (594 declarations): the SU(2) lattice gap now holds for 0 ≤ β ≤ 11/20** (`TrackBK/Seed.lean:73`, `:90`; before: 9/20). The influence of
  each link is taken from its marginal law, and the kernel checks the certificate (`Cert.lean`, about 6 minutes, 11 GB). Fixed spacing only.
  Not continued: the method ends near 0.6 and the gain does not bear on the continuum.
- FX resumes with `RuleReached` for SO(3): configurations only, and RQ's draft found nothing against it.
- Running: NB, TN, CO, SL, RQ, DP, FX (all Opus 5.6).

- **The kernel replay of the published proof passed**: all 9,997 modules that the theorem imports, 500 of 500 parts, no failure, sources
  unchanged. The publication has 37,657 Lean files; the others are not used by the theorem and were not checked. With the build, the statement
  and axiom checks and the plug-in, `published` now counts as checked by us, trusting Lean and Mathlib. The mass gap itself is not proved.
- **RQ finished:** verdict as in its draft; `MassGap/RefereeBox.lean` landed. `BoxCondition` for SU(2) is probably false (not proved).
- Track HT (Opus 5.6, medium) tests numerically whether rough boundaries heal, for DP's repair.

- **CO, third part** (6 files, 1,488 lines, axioms printed and replayed): the source's own run does not record how fast its constants grow, so CO
  built another run with slow growth. The published existence theorem holds for it (`translation/locality/CostExists.lean:70`), and `cost_local`
  has error `e q / den m ^ P` for every P (`CostOwn.lean:200`). `raise` serves as the one transplant (`CostState.lean:244`). The sums over flagged
  polymers agree on a torus and its cover (`FlagCopy.lean:200`).
- CO continues with `lift_live` for `raise`, then the flow. That completes `cost_local`. `step_local` still depends on SL's change of `order`.
- Running: NB, TN, CO, SL, DP, FX, HT (all Opus 5.6).

- **SL, second part: the change of `order` is solved, with no error** (`translation/locality/StepOrder.lean:179`; 5 files, 1,353 lines, axioms printed and
  replayed). Above a bound free of the period, the order does not affect the output. Renumbering of labels is avoided: a weaker statement,
  `Carry` (`StepRun.lean:26`), gives the same SU(2) conclusion (`StepRun.lean:536`). The gate is passed and the route goes on; left: 2,000 to 6,000 lines (a guess).
- Next gates: `cost_near` and `cost_cauchy`, which the source does not state, and the path letters (SL); one pairing for all fields and states (CO).
- Unchanged: the finished route gives SU(2) only if the box passes at some large physical size in the continuum limit, which is open.
- Running: NB, TN, CO, SL, DP, FX, HT (all Opus 5.6).

- **NB: the b = 3 numbers at the tightest step (n = 19, κ = 2.25) are confirmed on littlearch** with new seeds: s = -0.288(15) at N = 6 and -0.196(10) at N = 8
  (plaquette flow), against -0.287(10) and -0.203(8) on bigarch. The other five b = 3 steps and the b = 2 defects have still run on bigarch only.
  The margin shrinks with N; N = 10 (30⁴) is running, then the direct b = 3 defects.

- **CO: pairing the labels one to one fails** (`translation/locality/LiftFail.lean:132`, replayed). The source averages its output over all translations of the torus and
  keeps every summand as its own label, so a larger torus has more and smaller labels. A transplant that keeps label sizes stays far from every such
  state. That this breaks `step_copy` is a paper step, and assumes that the averaged part is not zero.
- Possible repair: add up the labels at each address after every step. It works only if the couplings do not notice, that is, if the output totals, `delta` and
  the vacuum constant depend on input totals only. **New gate:** CO checks this on paper against the source first. If it fails, the route stops.

- **DP finished: a finite-box criterion that allows rough boundaries is proved to give `LocalDecay`** (5 files, 211 declarations; `MassGap/Excursion.lean:73`, `:105`).
  Contraction is asked only below a roughness level K, and roughness must heal on average. U(1) fails it, as it should. Open for SU(2), and
  the two demands pull against each other: K must exceed about R^48 times the typical roughness, yet stay below the level at which a face orders.
- RQ referees it, first the constant abelian field on a face. HT's results on healing and on moderate roughness feed into this.
- Running: NB, TN, CO, SL, FX, HT, RQ (all Opus 5.6).

- **The spacing-comparison route is stopped** (CO, SL). CO's paper check: density and vacuum constant depend on totals only, but the outputs `E` and `K` per address do
  not, and output sites are chosen separately on each torus. Continuing needs a stability bound over many steps and a rebuilt step, thousands of
  lines, for a reduction that leaves the infrared statement open. Kept: `copy`, `cost_local`, the change of `order`, `Carry` and the failure of the pairing.
- **Track SB (Opus 5.6, high): remove `SmoothInBoxes`.** Idea: the detectability lemma gives decay of correlations from the block gap with no dependence on the size
  of the regions, so whole time slices may be used, whose norms reflection positivity bounds by published correlations. Not checked yet.
- DP (Opus 5.6, high) tries to lower or remove the threshold for K.
- Running: NB, TN, FX, HT, RQ, DP, SB (all Opus 5.6). SL is wrapping up.

- SL wrapped up: `cost_near` is proved (`translation/locality/StepCost.lean:452`, `:516`, replayed). `cost_cauchy` has a plan on paper only; path letters not started.
  What a restart needs is in `MassGap/LocalityStep.md`, "Where it stopped". No agent works on this route now.

- **NB: b = 3 at the tightest step, N = 10: s = -0.168(8) (plaquette), -0.172(9) (clover)** at c = 0.3, all data; littlearch alone -0.167(12), -0.171(11). The predicted
  value was -0.16. Limit N → ∞ from N = 6, 8, 10 with errors falling as 1/N²: about -0.10 to -0.13 (c from 0.30 to 0.40, statistical errors only). With 1/N the limit
  would be between -0.07 and +0.02, so its sign rests on the expected 1/N² form. At c = 0.25 the plaquette fit is poor and is not used.
  The direct b = 3 defects are running.
- HT: part A showed that a pin can also push the layer away from the pinned axis, so its criterion now uses the size of the influence (changed before B and C ran).

- **RQ on `ExcursionCondition`: no refutation, not vacuous (Lean), but the proposed roughness fails.** Resampling can multiply the action at a seam by a factor above 1,
  so an exponential h cannot heal; h may grow at most like a power of the action. With the threshold R^48 the allowed action is then about A^48 times
  typical. A sparse network of -1 walls also escapes the proposed h; a sup over smaller cubes should see it.
- Undecided: whether a constant abelian field on a face orders its layer within the allowed range (layer coupling about 3 to 7). Track AF (Opus 5.6, medium)
  simulates it to the referee's specification. DP works on a graded form without the hard level K.
- Running: NB, TN, FX, HT, DP, SB, AF (all Opus 5.6).

- **DP: the threshold falls from R^48 to R^12, and a graded form needs no level at all** (`MassGap/Graded*.lean`, 1,209 lines). The old criterion implies the
  new ones. What is left is `amplify · B · φ₀ ≤ δ` with `amplify` of order R^4 and a large constant. Only the first moment of the roughness is used, so h may be a
  power of the action. The roughness must still see the sparse pattern found by RQ.
- Track MF (Opus 5.6, medium): does the massive free field satisfy `GradedCondition` uniformly in the spacing? If not, the criterion is wrong.
- Running: NB, TN, FX, HT, SB, AF, MF (all Opus 5.6).

- **SB finished: `SmoothInBoxes` cannot be dropped by this argument, but it can be weakened a lot.** `SlabGrowth` (`MassGap/Cluster.lean:34`) lets the mean squares grow
  with the period, slower than any exponential. My idea failed in general: independent rings along time have a uniform gap and reflection positivity
  but no decay. They are not a Wilson theory. `MassGap/BoxRoute.lean` joins this with `GradedCondition`: the weakest form of the box route.
- DP (Opus 5.6, high) next: the graded criterion for flux sectors, to replace the doubtful `CoreBox` for SO(3).
- Running: NB, TN, FX, HT, AF, MF, DP (all Opus 5.6).

- **FX: `RuleReached` is proved for SO(3) and every group doubly covered by SU(2)** (9 files, 634 declarations; `MassGap/FluxReachMain.lean:519`, `:559`). The constant 100
  of the core becomes a larger c, which makes the core smaller and the other clauses easier. `PowerRare` holds for it too. SO(3) is left with `CoreBox`
  (doubtful, to be replaced by DP's graded form) and `CoreSmooth`; `PowerInsertions` is proved for the published family.
- FX next: the named published family with these constants, then on paper all other groups with several flux sectors.
- **NB finished:** b = 3 holds on every box measured; tightest step -0.168(8) at N = 10, limit about -0.10 to -0.13 with 1/N² errors. N = 12 is not run: the two error laws
  would differ there by about 0.012, close to the error. A clear answer needs N = 16, many hours. Five of the six steps at N = 6 and 8 come from bigarch only.
- Track IK (Opus 5.6, medium): check the published theorem, with the Mathlib part it uses, by a checker independent of Lean's kernel, on littlearch.
- Running: TN, HT, AF, MF, DP, FX, IK (all Opus 5.6).

- FX: the theorem for the named published family of SO(3) is written (`translation/Translation/ReachWitness.lean`) but not yet built against the compiled proof. On paper, all
  other groups with several flux sectors need about 4,000 to 4,500 lines and one structure of classical facts per group (a simply connected compact
  cover, its finite centre in a torus, π₂ = 0). Approved, riskiest part first.
- littlearch: the temperature limit is now 90 °C (the CPU is rated to 95 °C and runs near 83 °C with one boosted thread).

- **MF finished: the massive free field satisfies `GradedCondition` uniformly in the spacing** (paper; one energy bound in Lean, `MassGap/FreeFieldEnergy.lean`). The roughness is a sum
  over the 8 boundary layers of a cell of a negative-order norm with product weights; the usual isotropic norm fails. At m = 0 the criterion fails, as it
  should. The box is huge (about 10^18 at m = 1). For SU(2) the missing step is the decay of boundary data beyond the confinement scale, which is the mass gap itself.
- Track UV (Opus 5.6, medium): which of the short-distance clauses (`SlabGrowth`, `SmoothInBoxes`, `CoreSmooth`, `Heals`) follow from the published proof?
- Running: TN, HT, AF, DP, FX, IK, UV (all Opus 5.6).

- **DP: SO(3) no longer needs `CoreBox`** (`MassGap/GradedFlux.lean:384`; 3 files, 1,276 lines). Left for SO(3): `GradedCore` (the graded criterion in each of the 64 flux
  sectors, with a new condition `Calm` that compares sectors) and `CoreGrowth` (short distance); `PowerInsertions` is proved for the published family.
- RQ referees `GradedCore`, `Calm` first.
- IK, interim: nanoda_lib 0.4.33 passes its small tests and rejects false proofs; the full check of the published theorem is running on littlearch.
- Running: TN, HT, AF, FX, IK, UV, RQ (all Opus 5.6).

- **FX: the SO(3) theorem for the published family is built and replayed against the compiled proof** (`translation/Translation/ReachWitness.lean`): two open clauses, no published hypothesis.
  It still names `CoreBox`; FX adds the version with `GradedCore`.
- FX, other groups: the filling with uniform constants and the flux with signed cochains are proved (`MassGap/FluxCover*.lean`, 1,687 lines). The assumed facts sit in one
  structure, `FluxCover` (`FluxCoverGroup.lean`), which SU(2) → SO(3) satisfies with nothing assumed. `RuleReached` for these groups is not proved yet.

- **RQ: no flaw found in the graded criterion for SO(3), and `Calm` is proved** for every roughness bounded on flat fields (`MassGap/RefereeGraded.lean:448`). The 64 sectors are no
  separate difficulty: `RuleGradedCore`, one criterion for one density, gives all of them (`:490`). It is open. The roughness must not contain the bare action.
- Track RH (Opus 5.6, medium): replace "there is a roughness" by one named function, prove its easy clauses in Lean, and leave two explicit inequalities.
- Running: TN, HT, AF, FX, IK, UV, RH (all Opus 5.6).

- **UV: no short-distance clause follows from the published proof** (pattern search of the source), but for one sector they can all be avoided: the gap clause and `HalfDefect`
  give `LocalDecay` (`MassGap/Ultra.lean:304`, `:314`). `HalfDefect` compares log Z on two tori at one coupling and allows an error `ε P`. It excludes the independent-rings counterexample.
  For SU(2) two open clauses remain: `GradedCondition` and `HalfDefect`.
- **TN finished: the tuned step at scale factor 2 is not refuted** at any width. Supported for boxes 8 against 16 at M = 5 (widths 4.5 to 1) and M = 10 (6 to 1). For larger boxes the sign
  is open at M = 5; M = 10 stays negative. U(1) fails the test, as it should. I recomputed the table from the raw rows. No N = 24 run: M is free in the theorem and M = 10 has the room.
- UV next: does the growth in the period of `HalfDefect` follow from the gap clause and its fixed-period form?
- DP next: a form of `HalfDefect` for the flux sectors, to replace `CoreGrowth` for SO(3).
- Running: HT, AF, FX, IK, UV, RH, DP (all Opus 5.6).

- **HT finished: no verdict on the repair.** No simple roughness passes both tests (healing and threshold), and nothing refutes the repair (`docs/tracks/HT.md`).
  - The plain action heals within one cell, but its thermal mean grows like D⁴, so it must be subtracted. The flow energy has a uniform mean but fails the ratio test; a bounded constant could absorb that.
  - Typical thermal faces show no order at β = 20. A regularly thinned `-1` pattern still orders at an action of 200 per cell; the thermal 99% quantile is 91. The window is a factor of about 2,
    while the form with a level K needs about R^48. So only the graded form is worth pursuing. One coupling and D = 2 only.
  - The side-3 pin does respond (the layer avoids the axis). At β from 2.5 to 4 the full pattern shows no order.
- RQ next: referee `HalfDefect`, and look for the weakest infrared statement that suffices beside it.
- Running: AF, FX, IK, UV, RH, DP, RQ (all Opus 5.6).

- **RQ: `HalfDefect` passes the referee, and a condition without boundaries is proved sufficient** (`MassGap/RefereeDefect.lean`). `OneBox` (:175): one torus of fixed physical size, one decay
  number for slice observables, one defect bound. It gives the strong goal for SU(2) from the published theorem (:204). It is stronger than `SeedAlongCouplings`, so this is a gain in method only:
  the ultraviolet bound may be large, and rough boundaries do not matter. No method for the decay is known. `HalfDecay` (:219) needs no defect clause and works for any group.
- **IK: an independent checker (nanoda 0.4.33) accepts the published proof**, all 184,936 declarations with their Mathlib part, after a change in the order of two comparisons. I read the change:
  it does not alter what counts as equal. `full.sh run` could reuse an old list of accepted declarations; fixed, and the chain is being run again from an empty start before this is recorded elsewhere.
- Track AV (Opus 5.6, high): can the sup over boundaries be replaced by an average under the Gibbs measure?

- **FX: the flux result holds for every group with a `FluxCover`** (`MassGap/FluxCoverMain.lean:348`), and so does the reduction to `GradedCore` and `CoreGrowth` (`FluxCoverGraded.lean:49`),
  also for the named published family (`translation/Translation/GradedWitness.lean`). The cover is proved for SO(3) and assumed for the others, now in textbook form (`TextbookCover`).
- FX next: SU(3)/Z3 as a second proved case, and the references for the general case.

- **IK finished and rerun by me from an empty start:** nanoda accepts all 184,936 declarations behind the published theorem, the export has the same checksum, the statement matches `Challenge`.
- Track UB (Opus 5.6, high): bound the defect at one fixed physical size, uniformly in the spacing (the short-distance half of `OneBox`). With it SU(2) would be left with one infrared clause.
- Running: AF, FX, UV, RH, DP, AV, UB (all Opus 5.6).

- **UV: SU(2) is down to one open clause.** `GradedCondition` alone gives the strong goal from the published theorem (`MassGap/UltraGraded.lean`, `su2_massGapStrong_of_graded_only`).
  Two opposite slices are independent up to η in total variation; the joint density is K²/Z, so the overlap with the product gives (1-η)² Z ≤ ‖T‖^P. No two tori are compared. I read the
  whole proof. The clause holds the long-distance problem and is open.
- The proof uses the closeness to equilibrium only on average over the starting configuration. AV is told: an averaged criterion in total variation would be enough.
- UV next: the one-number form. On a torus of time h and cross-section 2h, slices at distance h/2 independent up to about 0.014 should give the box test, with no other clause.
- UB: reduced to a paper verdict, since SU(2) no longer needs a short-distance clause.

- **RH: the roughness is now one explicit function** (`MassGap/RoughCore.lean`, `Roughness.md`). SU(2) follows from two inequalities about it, `Contracts` and `HealsUp` (`MassGap/Rough.lean`), and
  nothing else beside the published theorem. A subtracted threshold cannot work: a seam lifts fields just below it by about log D, so the threshold must divide. This also rules out "action minus thermal mean".
  Both inequalities are open. The most likely failure is a pattern at fixed physical scale, such as the abelian layer (AF is simulating it).
- Track CP (Opus 5.6, medium): first direct simulation of the contraction clause: couple two copies with different typical boundaries and count the cells that disagree.
- Running: AF, FX, UV, DP, AV, UB, CP (all Opus 5.6).

- **UB finished (paper only): the bound at one fixed size is out of reach for now** (one-step lemma for every coarse field, 5,000 to 15,000 lines, not found in the literature). By-product, checked by me:
  on one torus of side 2h, `defectAt h` is exactly the least log B with (joint law of two opposite slices) ≤ B · (product of two laws). So the box test is one number on one hypercubic torus. UV formalizes it.
- Track SK (Opus 5.6, high): an independent sceptic tries to refute `GradedCondition` and `RoughCondition`, since SU(2) now rests on them alone.
- Running: AF, FX, UV, DP, AV, CP, SK (all Opus 5.6).

- **FX: SU(N)/Z_N is a proved case of `FluxCover` for every N ≥ 2** (`MassGap/FluxCoverSU.lean:361`, 1,194 lines): the cover, the filling property for SU(N), simple and connected. Left for these
  groups: `GradedCore` and `CoreGrowth`. References for the general case are in `FluxCover.md`.
- FX next: one theorem for the whole strong goal (all groups) from the graded clauses and the covers, then SU(N)/Z_d.

- **AV: improbable boundaries can be dropped completely** (`MassGap/Averaged.lean`). The graded criterion is needed only for boundaries in a set G, if the probability of the rest is at most e^(-θP), and
  it is enough that it tends to 0 with the spacing (:373). Nothing is asked of the rest, not even healing. A bound on the mean roughness cannot replace healing (counterexample, `AveragedModel.lean:212`).
- This answers the doubt about `-1` patterns at the lattice scale: `powerRare_fluxCoreBy` already proves that dense clusters of bad plaquettes are improbable. AV next: put this in, so that the
  clause for SU(2) speaks only of configurations with sparse bad plaquettes. Strong fields at physical scale (AF) stay in the clause.

- **UV: the box test is one number, proved in both directions** (`MassGap/UltraSlabDom.lean:343`, `:412`, `UltraSlab.lean:398`): two opposite slices of one torus dominated by e^0.058 times a product, or
  independent up to 0.0142 in total variation. This restates the gap and loses nothing.
- UV next, my idea: join this with AV's result. At ONE fixed size the excluded boundaries need only a small fixed probability, also at physical scale, and then no healing is needed. Goal: a finite
  criterion: boxes contract between typical boundaries, with an explicit failure probability.
- Running: AF, FX, UV, DP, AV, CP, SK (all Opus 5.6).

- **FX finished: the whole strong goal, all connected simple groups, is one theorem from the graded clauses** (`MassGap/GradedAll.lean`; for the named published families
  `translation/Translation/GradedAllWitness.lean`, compiled and replayed on littlearch, standard axioms only). Open: `GradedCondition` for simply connected groups, `GradedCore` and `CoreGrowth`
  for the others. Assumed: classical covers for groups that are neither simply connected nor quotients of SU(N). Covers for all SU(N)/Z_d are proved (`FluxCoverSUZd.lean:324`).
- CP, first result: coupling link by link is useless above β of about 0.3, so it uses another estimate at the couplings of interest. Main runs are going on littlearch.
- Track IR (Opus 5.6, high) takes FX's slot: attack the one open clause itself in its weakest form (typical boundaries, one physical size), with the dead ends and kill tests as constraints.
- Running: AF, UV, DP, AV, CP, SK, IR (all Opus 5.6).

- **AV: the SU(2) clause now speaks only of calm boundaries** (`MassGap/AveragedCoreSetGap.lean:207`). Calm: only a bounded number of large plaquettes in any window, small ones otherwise. That other
  boundaries are rare is proved for every group (`AveragedCoreSet.lean:54`), and the bound on the mean roughness is no longer assumed. A dense sheet of `-1` plaquettes is not calm (:386).
  Still inside the clause: smooth strong fields between the lattice and the physical scale, fields at the physical scale, flat holonomies. **Open.**
- AV next: the same for the flux sectors, so that every group gets the calm form.

- **SK (sceptic): strong obstruction to the clause as stated, and a repair** (`MassGap/Sceptic.md`). The criteria see improbability only cell by cell (Lean). A cell is one unit of the published family, and nothing
  ties that unit to the correlation length. If it is much shorter, abelian layers should order at typical cost per cell, and then `GradedCondition` is false (`Sceptic.lean`, from the hypothesis `LayerOrder`;
  that the layers order is only a paper sketch). Repair: cells of any fixed number of units, `AnyUnit` (`ScepticUnit.lean`), which still gives SU(2). **Main form of the clause from now on.**
  For now this needs 2ℓ to divide the periods. SK next: remove that, and do the same for the other groups. UV keeps the cell size free. AF also measures the action per cell and noise.
- Running: AF, UV, DP, AV, CP, SK, IR (all Opus 5.6).

- **IR: ten classical tools against the clause, none proves it** (`MassGap/Infrared.md`). With typical boundaries and large cells the lattice-scale obstructions go, the infrared one stays: in a massless theory the typical
  boundaries are the obstruction. No tool uses that the SU(2) flow does not stop at a coupling of order one. This agrees with NW. Two Lean results: a limit on methods (one observable against one shell is always
  quiet somewhere), and near independence passes down the scales with typical coarse fields only. The clause then splits into a short-distance part (`Split`) and `Start` at one fixed level, which is still the gap.
- Warning for CP: its test is close to that limit. Its result counts only if U(1) at weak coupling fails the same test.
- Track CAP (Opus 5.6, high): the only known way to use the missing fact is a finite certified computation through the crossover. Find the cheapest complete chain, cost it, test the weakest link.
- Running: AF, UV, DP, AV, CP, SK, CAP (all Opus 5.6).

- **UV: the finite criterion works** (`MassGap/FiniteCriterion.lean`, `Finite.md`). SU(2) follows from contraction of blocks between typical boundaries on **one** torus of fixed physical size, uniformly in the spacing.
  Exceptional boundaries may have a fixed probability per block, about 10^-22. The cell size is free, so the sceptic's short-unit problem and the divisibility of periods do not arise. Jointly improbable layers may be
  excluded, since the good set is any event of the torus. **This is now the main form of the clause. Open.**
- Track RF (Opus 5.6, medium): second reader of this criterion: quantifiers, non-vacuity at strong coupling, a negative control, the massive free field with constants.
- Running: AF, DP, AV, CP, SK, CAP, RF (all Opus 5.6).

- **DP: SO(3) now rests on one open clause too** (`MassGap/GradedDefect.lean`, 3,084 lines in ten files). `CoreGrowth` is gone. Slices are labelled by their magnetic flux; inside one label two opposite slices are nearly
  independent, so there is one light state for each flux, at most 8. This gives `PairDecay`, which is enough because each phase has one vacuum. Open: `RuleGradedCore`.
- DP next: is there a box test for SO(3), so that contraction at one fixed size is enough there as well?

- **CORRECTION (AV): the SO(3) clause is false.** `RuleGradedCore` fails for every double cover (`MassGap/AveragedSector.lean`, `not_ruleGradedCore`, checked again by me). A box update cannot change the flux class, but
  contraction for all pairs would make the class constant. So the one-clause SO(3) theorem of track DP is correct but vacuous. The per-sector clauses (`GradedCore`, `LabelledCore`, `CoreAnyUnit`) are expected to be
  false for the same reason (Lean under two unproved hypotheses, `AveragedSectorGlue.lean`). **Groups that are not simply connected have no usable criterion at present**; `PairDecay` and `LocalDecay` stay plausible.
  SU(2) and the finite criterion are not affected: there is one class.
- **SK: cells of any size, with no divisibility** (`MassGap/AnyUnit*.lean`): `FreeUnit` gives SU(2). The published periods are 4(M+i+1), so unequal cells were needed. Also for the named families
  (`translation/Translation/AnyUnitWitness.lean`, compiled and replayed on littlearch).
- DP now: repair for flux groups, by lifting each flux class to SU(2) with a fixed background of signs, or by comparing pairs that differ in one cell only.
- AV next: a clause for flux groups that compares only pairs differing in one cell. SK next: is the finite criterion implied by the gap, or stronger in a dangerous way? If so, find the weakest box criterion that is implied.
- Running: AF, DP, AV, CP, SK, CAP, RF (all Opus 5.6).

- **RF: the finite criterion passes a second reading** (`MassGap/FiniteReferee.md`). Quantifiers and constants are right. Lean: it holds at tiny coupling for every group and fails for ℤ₂ at large β. On paper the massive free
  field meets it, with cells of 15 correlation lengths and R = 220 (the reason in `Finite.md` was wrong and is corrected). A steering pattern breaks it only if patterns of range r have probability of order r^-12 or more.
  Warning for any proof: changing boundary cells one by one gives wild gauge fields in between, so the clause should be stated up to gauge.
- RF next: a form of the criterion that compares boundaries up to gauge transformations (weaker, and what a proof would give).

- **AF finished: the strong abelian layer orders, but thermal noise stops it from steering** (`docs/tracks/AF.md`; all 89 table lines and the noise table recomputed from the raw data by me). At θ = π/2, the most
  lattice-like field, the layer orders from β = 3.02(3), just inside the "between" range of the fixed criterion. For smoother fields only ranges were found (about 5 for 3π/8, 8 to 14 for π/4, above 10 for π/8); by the
  strict criterion they are undecided. With thermal noise on the face the order is destroyed at β = 3.4 and 4. At 6 it survives, but the noise holds it and one cell does not steer it at L = 32.
  This weakens the sceptic's attack: its step 6 (one patch steers the layer) fails in the noisy runs. One noise sample, short runs, so it is weak evidence. It says nothing about units much shorter than
  the correlation length, which the free cell size avoids.
- Track AS (Sonnet 5.6, low) takes the slot: assemble the best honest theorem for all groups (finite criterion for simply connected groups, `PairDecay` for the others), also for the named families.
- Running: DP, AV, CP, SK, CAP, RF (Opus 5.6), AS (Sonnet 5.6).

- **CAP: a computer-assisted proof through the crossover is hopeless with known methods** (`docs/tracks/CAP.md`). The chain exists on paper, and it is the only one we know where "the flow does not stop" really enters.
  The number that decides: a certified error of about 7·10^-6 per site for one coarse step at coupling of order one, for every coarse field, about 31 times. Nothing certified is known between β = 0.81 (claimed) and the
  published start at 9·10^5. The cost is exponential in the number of variables, so a cluster does not help. Lean by-product: what a certificate would have to deliver (`MassGap/Certificate.lean`).
- **UB again (Opus 5.6): prove the short-distance half (`Split`) with typical coarse fields only**, now that IR removed "every coarse field". If it works, the only open statement for SU(2) is `Start`: near independence of
  two coarse slabs on one fixed finite lattice. That is still the infrared problem.
- Running: DP, AV, CP, SK, RF, UB (Opus 5.6), AS (Sonnet 5.6).

- **AS: the whole goal in one theorem with clauses that may be true** (`MassGap/FiniteAll.lean:27`, `:38`; named families in `translation/Translation/FiniteAllWitness.lean`, compiled and replayed on littlearch):
  `FiniteCriterion` for simply connected groups, `PairDecay` for the others. No assumed covers. `LocalDecay` does not give `PairDecay` directly, since the good spacings may differ at two distances.
- Track ST (Sonnet 5.6, low): a one-page status report, `docs/STATUS.md`, and a list of outdated lines in RESULTS.md.

- The assembled theorem is landed (`105893f` on `yang-mills-continuum`, `./check.sh` ok; the main theorem is still open).
- **ST: status page** `docs/STATUS.md`, read by me. Its list of outdated lines in RESULTS.md is applied: the two current clauses now come first under "Open", and clauses expected to be false are marked.
- Track PD (Opus 5.6) takes the slot: second reading and negative control for `PairDecay`, the clause the non-simply-connected groups rest on. It has had neither.
- Running: DP, AV, CP, SK, RF, UB, PD (all Opus 5.6).

- **AV: a clause for groups with flux that the regluing argument does not touch** (`MassGap/OneCell*.lean`, `OneCell.md`; statements read by me). It compares only allowed configurations that differ in one cell, joined after an update by a
  random path of allowed one-cell changes. A class indicator does not change along such a path. Lean: it gives `PairDecay` and the goal for SO(3) and every group with a double cover by SU(2), with the labels proved.
  For general covers the labels are part of the clause. **Open:** the contraction (`StepsDown`) and a gluing estimate (`Joins`, with a density bound). Nothing shows yet that the Wilson family satisfies it, and
  the only model proved to satisfy it is trivial.
- AV next: the same on one finite torus with fixed constants, and a positive control with real contraction.

- **RF: the finite criterion up to gauge works, with the same numbers** (`MassGap/FiniteGauge*.lean`, `FiniteGauge.md`; statements read by me). `FiniteCriterionGauge` follows from `FiniteCriterion` and gives the seed and the SU(2) goal.
  Testing the two slices with gauge invariant functions only is equivalent to testing with all functions, with the same number. Boundary cells may now be changed one at a time, and only the two ends must be typical.
  The gain is in the shape of a proof; the infrared problem is unchanged. For ℤ₂ at large β the new criterion fails too, as it should.
  Missing for a proof: an estimate for each step at interpolated fields, which are not typical, so no probability bound helps.
- RF next: hostile second reading of the one-cell clause for flux groups (`FluxPaths`).
- Running: DP, AV, CP, SK, RF, UB, PD (all Opus 5.6).

- One-cell clause landed (`d5b2197`). The gauge version and Split + Start are queued behind it.
- **UB: Split + Start gives SU(2) in Lean, but the published construction cannot supply it as hoped** (`MassGap/SplitStart.lean`, `SplitStart.md`; statements read by me). `OneSlab` lives on a torus 2Q × (4Q)³ and the
  construction has hypercubic tori only. On hypercubic tori the chain works too, but `Start` is then a gap at fixed spacing for every large period, not a statement about one finite lattice. The estimates in the source
  do not give `Split` either: a new expansion with two slabs held is needed (7,000 to 21,000 lines, a guess). Not funded. The best SU(2) clause stays `FiniteCriterion`.
- Track LT (Opus 5.6) takes the slot: what others published from September to December 2026 that bears on the infrared, judged with our kill tests.
- Running: DP, AV, CP, SK, RF, PD, LT (all Opus 5.6).

- **DP: SO(3) from one box in one flux class** (`MassGap/FluxSeed*.lean`, `FluxSeed.md`; statements read by me). Lift each flux class to SU(2) with a fixed sheet of signs. Both configurations of a comparison carry the same sheet,
  so regluing gives nothing. Lean: a small defect of the class zero on one box of fixed physical size passes down the scales, then all 64 classes agree on the large torus, then `PairDecay` and the goal, for every group with a
  double cover by SU(2). Two inputs: **`ClassSeed`** (open, one inequality on one box, no contraction or gluing) and **`ClassBridge`** (structure: a positive operator that carries the electric flux; a sketch on paper only).
  This is the best form so far for these groups, if `ClassBridge` can be proved.
- DP next: prove `ClassBridge`, after trying to break its statement.
- Running: DP, AV, CP, SK, RF, PD, LT (all Opus 5.6).

- **SK: `FiniteCriterion` is stronger than a gap; an equivalent clause exists** (`MassGap/Converse*.lean`, `Converse.md`; statements read by me). A spin model whose cells are exactly independent at distance 3 fails the condition of
  `FiniteCriterion` for every R and δ, because one unusual sign on a face steers a whole line (Lean). So the criterion may fail even in a theory with a gap; for SU(2) this is open. `OnePair`: on the torus of the box test, two typical first
  slices give laws of the opposite slice within 0.01, exceptional slices 0.001. It is **equivalent to the seed** (Lean), so it is the weakest clause that works through the seed.
  I assembled the whole goal from it: `MassGap/OnePairAll.lean`, `yangMillsMassGapStrong_of_onePair_or_pairDecay`. **This is the main theorem now.**
- **RF: the one-cell clause for flux groups is false** (`MassGap/OneCellReferee*.lean`; statements read by me). `Joins` fails at small spacing: a corner link moves only a little in one step while its plaquette stays small, and the number of
  steps was fixed before the spacing. So `FluxPaths`, `PathCore` and `CoverPaths` are false for the published families, and `SO3_massGapStrong_of_paths` is vacuous. My entry above on AV is withdrawn. It had been landed as open in `d5b2197`.
  Lesson: a new clause gets a hostile reading before it enters the status page.
- Next: RF attacks `ClassSeed` and `ClassBridge`; SK extends the one-box reduction to all finite covers; AV decides whether steps of a whole block are worth it.
- Running: DP, AV, CP, SK, RF, PD, LT (all Opus 5.6).

- The refutation of the one-cell clause is landed (`1aba182`).
- **PD: `PairDecay` is sound, and it is the gap itself** (`MassGap/PairReferee*.lean`, `PairReferee.md`; statements read by me). Lean: for a published family `PairDecay m` holds exactly if every sequence of volumes has a refinement with a
  published limit in which **every** phase has the gap m. So for groups that are not simply connected the main theorem only restated the gap, in a slightly stronger form. The clause can fail and can hold (real definition, families at coupling 0
  with nonlocal insertions, not published ones). `LocalDecay` implies it for published families. A weaker form, `PairDecayAlong`, lets the rate depend on the sequence of volumes and still gives the goal; the main theorem in `OnePairAll.lean` now uses it.
- So for these groups the one-box route (`ClassSeed` and `ClassBridge`) is the only one that reduces anything. DP, RF and SK are on it.
- CP: the 34 SU(2) runs are done. Early sign, not a verdict: two U(1) boxes at β = 2 look like SU(2) at 2.3 to 2.5, so the test may not discriminate. Its remaining U(1) runs are going.
- Track IK again: independent check (`nanoda`) of the new headline theorems once this lands.

- **LT: a mechanism we did not have** (`docs/tracks/LT.md`; read by me, sources not checked line by line). The 2D O(n) model, n ≥ 3, has exponential decay at every temperature: a proof by OpenAI with Lean (September 2026) and another one
  (2611.04908). Rotations about two axes combine to one about a third, with waves on all scales, and the price of a boundary twist falls like 1/log N. No small parameter, so no plateau. In 4D the scale count also works on a trivial background, but
  the gradient estimate fails: a link shift is carried around the plaquette by the other links. Even repaired it would give flux decay only, not the full gap. Nothing found helps `OnePair` or `FiniteCriterion` directly.
  The 2D O(4) proof of the full gap uses the one-box test, so the seed is the right target.
- **Track RM (Opus 5.6, high): the rotation mechanism in 4D**, or a precise reason why it cannot work. The most concrete lead on the infrared so far.
- LT again: an outside paper (2612.40437) says that the published specification has clauses that force less than they seem to. Check our goal for the same.
- Running: DP, AV, CP, SK, RF, RM, LT (all Opus 5.6). IK (independent kernel) waits for a free slot and for littlearch.

- PD's work and the weaker main theorem are landed (`533fd46`).
- **RF: no refutation of `ClassSeed` or `ClassBridge`** (`MassGap/FluxSeedReferee.lean`, `.md`; read by me). The argument that killed the one-cell clause does not apply. The factor 8 and the signs are right. The seed fails where it must: eight equal electric
  states give defect log 8 (Lean, a model). `ClassSeed` asks for confinement, not only for a gap. `ClassBridge` survives on paper only and is still unproved.
- IK runs: independent check of seven headline theorems on littlearch.
- Running: DP, AV, CP, SK, RM, LT, IK (all Opus 5.6).

- **AV: the path route for flux groups is closed** (`MassGap/OneCellFinite.md`). One-cell steps fail also for the massive free field on a fine lattice (paper). Steps of a whole block are not refuted, but they are not better than `ClassSeed`: they cannot see the
  relative weight of the flux classes, and gluing stays global. Kept: a model with two classes and real contraction that satisfies the abstract clause (`OneCellFiniteControl.lean`); its spins are independent, so it says little.
- AV next: the analytic half of `ClassBridge`, rarity of long monopole lines on tori with unequal sides. DP does the topology of the strips.
- Running: DP, AV, CP, SK, RM, LT, IK (all Opus 5.6).

- **SK: one box for every group** (`MassGap/CoverSeed*.lean`, `CoverSeed.md`; statements read by me). `yangMillsMassGapStrong_of_boxes`: the whole strong goal from the published theorem with `PowerInsertions`, the classical covers (assumed),
  `OnePair` for simply connected groups (open), and for the others `ClassSeed` (open) and `ClassBridge` (structure, not proved). None of the constants depends on the kernel. For kernels larger than ℤ/2 signs must become characters, all multiples of a
  flux are needed, and the rule for a strip must be odd under reflection. It becomes the main theorem on the status page after a hostile reading (RF, running).
- IK, interim: the negative tests still reject false proofs; our own theorems are being compiled in the sandbox.
- Running: DP, AV, CP, RF, RM, LT, IK (all Opus 5.6).

- **LT: our goal does not have the weakness reported for the published specification** (`docs/tracks/LT.md` section 7, `MassGap/GoalOhta.lean`). An outside paper (2612.40437, not refereed) says that the earlier release does not force correlations to be linear in an
  inserted field, and that its boundary clause can hold for no reason, since Lean's integral of a non-integrable function is 0. Our strong goal states both missing clauses, and adding the repairs gives an equivalent goal (Lean). No change to the goal is needed.
- Track AS (Sonnet 5.6, low): the one-box theorem for the named published families, without an existence hypothesis.
- Running: DP, AV, CP, RF, RM, IK (Opus 5.6), AS (Sonnet 5.6).

- Landed: the one-box reduction for every group (`52105a9`), the goal check (`84c3541`).
- **RF: no refutation of the one-box theorem or of its five hypotheses together** (`MassGap/CoverSeedReferee.lean`, `.md`; read by me). Signs, sheets, characters and branching lines are right for every cover. Both one-box tests ask for more than a gap: one vacuum, and
  confinement when the covering group has a centre. So **`yangMillsMassGapStrong_of_boxes` is the main theorem now.** Open: `OnePair` and `ClassSeed`. Unproved structure: `ClassBridge`. Assumed: the classical covers.
- `ClassBridge` is split in three: DP the topology of the strips, AV the rarity of long lines, SK the operator with shifts and the assembly, for general covers.
- Running: DP, AV, CP, SK, RM, IK (Opus 5.6), AS (Sonnet 5.6).

- **AV: long monopole lines are rare on every torus with even, unequal sides, in Lean** (`MassGap/FluxRare.lean`, `good_rare`; `FluxRareDivide.lean`, `twisted_of_abs`; statements read by me). It is the clause DP asked for, word for word: at fixed period the bad weight is below
  every power of the spacing, uniformly in the sides. Also the step from absolute errors to `Twisted` for ℤ/2. This closes one of the two weak points of `ClassBridge` on paper. DP reports the other one closed in Lean too (additivity of the strip
  flux when lines cross slices, `FluxBridgeSlice.lean`, `exists_flux`), not yet read by me. Both land when DP's files are final.
- AV next: `PowerRare` for the core of the bridge, then the same for general covers.
- AS finished: `translation/Translation/BoxesWitness.lean` states the one-box theorem for the named published families; the published theorem is not a hypothesis there. Built and replayed on littlearch, standard axioms, same hash on both machines (26dd89f).
- DP: the strip rule for ℤ/2 is in Lean (`class_of_good`, `sele_refl`, measurability; seven `FluxBridge*` files; statements read by me). Landing with `FluxRare`. Split of the general case: AV does signed cochains, slices and lifts, `PowerRare` and
  the division with characters; DP does the signed strip rule on top of it; SK does the operator and the assembly.
- New track CV (Opus, high; the slot of AS): prove `CoversAssumed`, the only classical assumption left in the main theorem. Files `MassGap/Covers*`.
- Landed: strip rule and rarity (f9a0f50; 573 declarations audited, `check.sh` ok).
- IK finished: nanoda 0.4.33, unchanged, accepts seven of our theorems at 533fd46, among them the older main form and the refutations (ec5ce14, `translation/independent/OWN.md`; log read by me). `yangMillsMassGapStrong_of_boxes` is newer and not yet checked this way.
- CP finished: **undecided**. U(1) at β = 2 does not clearly fail on the same boxes, so by the rule fixed before the runs SU(2) at β ≥ 2.2 is no evidence for contraction. The tables were recomputed from the raw data and match (`docs/tracks/CP.md`).
- New track PW (Opus, medium; the slot of IK): matrix form of the finite covers (weak Peter-Weyl), files `MassGap/PeterWeyl*`. CV does the topology.
- AV finished: for every finite central cover, signed cochains, additive flux and `mem_class_iff` on tori with unequal sides, `PowerRare` for the slices with one magnetic flux, and the division with characters (`FluxRareMore*.lean`; statements read by me; landing). Even periods are no extra assumption (`even_of_realizes`).
- **The covers assumption is larger than needed.** The main theorem uses the group, the projection and the finite central kernel only, never the torus or the filling of spheres. New track FC (Opus, medium): split `FiniteCover` from `FluxCover`, and prove three forms of the main theorem:
  A with a finite simply connected cover assumed; B without any cover hypothesis (the cover is then part of the open clause); C the same clause for all groups, also the simply connected ones, with the identity cover.
- The proof of A's assumption is split: CV proves that the fundamental group is finite, UC (new, Opus, medium) builds the universal cover as a topological group, PW makes it a matrix group.
- Landed: the general rarity, flux and division files (9b8dd3c). DP and AV finished: with `FluxBridgeSigned.lean` (strip rule) and `FluxRareMoreSigned.lean` (`PowerRare`), both queued to land, every topological and probabilistic input of `ClassBridge` is in Lean for every finite central cover.
  What is left of `ClassBridge` is the operator part and the assembly (SK).
- RF resumed: hostile reading of form C before it is adopted.
- Landed: the signed strip rule (5b19eac). Queued: `FluxRareMoreSigned`, `PeterWeyl*`, `UnivCover*`.
- PW finished: a finite cover of a matrix group is a matrix group (`exists_gaugeGroup`), and every closed subgroup of a unitary group is a `GaugeGroup` (`ofClosed`). UC finished: the universal covering group of every connected `g.image`, compact with finite central kernel if the
  fundamental group is finite (`exists_univCover_image`, `exists_compact_univCover_image`). Statements read by me. Missing for the covers: Weyl's theorem, the fundamental group is finite (CV).
- New track TH (Opus, high): the best threshold and the best shape for the box test, `MassGap/Threshold*`. A larger threshold makes the open clause weaker.
- Landed: `PowerRare` for every finite central cover (39c595f).
- RF: **form C survives the hostile reading.** For a trivial kernel `ClassSeed` is equivalent to the old box test and to `OnePair` (`classSeed_iff_onePair`, Lean). So the two open clauses are one clause. Warnings that go into the docstrings: a cover hidden in `∃ κ` is still an assumption; the clause asks for one
  vacuum, and for confinement if the covering group has a centre; the bridge needs realizing families (even periods).
- Aim (form D): every group with its simply connected cover, one clause `ClassSeed` for all, covers proved. Missing for it: Weyl's theorem (CV) and the assembly of `ClassBridge` (SK).
- Landed: the matrix form of finite covers (`PeterWeyl*`).
- **SK: `ClassBridge κ C` is proved in Lean for every finite central cover** (`classBridge`, `MassGap/BridgeOperatorProof.lean:116`; it assumes only `WilsonRegularity` and even periods, which every realizing family has). The statement is word for word the clause of the main theorem (read by me).
  `yangMillsMassGapStrong_of_two_boxes` has no `bridge` any more. Queued to land after `UnivCover`.
- FC now builds form D as the main theorem: every group with its simply connected cover, one open clause `ClassSeed`.
- New track TW (Opus, high): a box test that does not ask for confinement, `MassGap/Neutral*` (idea 3 of `docs/tracks/LT.md`).
- **CV: Weyl's theorem is proved in Lean** for every connected simple `g` (`Covers.finite_fundamentalGroup`), and with UC and PW the simply connected finite central cover as a `GaugeGroup` (`Covers.exists_simplyConnected_cover`, `MassGap/CoversFundamental.lean:25`). No classification, nothing assumed; read by me; queued to land after the bridge.
  So the covers assumption leaves the main theorem. (`CoversAssumed` as written, with the torus and the spheres, is not proved and not needed.)
- **Expected main theorem after the merge (FC): the published theorem and one open clause, `ClassSeed` for the simply connected cover of each group. Nothing else.** For the named published families the clause alone.
- RM, interim: the fixed frame is ruled out by a theorem. For covariant frames most of the contact term goes away on small boxes if the fast modes rotate along; no proof that the mechanism works in 4D. Its last run continues.
- **RM finished: the rotation mechanism does not carry over to 4D in any version tried** (`docs/tracks/RM.md`, Lean files `YangMills/TrackRM/`). Fixed frame: ruled out by a theorem. Covariant frames, plain or lifted: fail the criteria fixed before the runs, the lifted one by about one standard error. A better lift is not excluded, but it would price the flux
  only. New kill test: SU(2) with one adjoint Higgs field. With this the last live idea for the infrared part is closed; nothing known proves `ClassSeed`.
- FC finished: `FiniteCover` split from `FluxCover`; main theorem `yangMillsMassGapStrong_of_box` with two hypotheses, the published theorem and `ClassSeed` (4cac0b8, merged; the second full check runs before the push). Diff read by me.
- AS resumed: compile `BoxesWitness` in its new form against the published proof, and nanoda on the new main theorem, `classBridge`, the covers and `classSeed_iff_onePair`.
- Pushed: the new main theorem (4cac0b8), second full check ok.
- **TH finished: no useful gain in the threshold.** The best number for the present argument is between 0.0594 (paper) and about 0.166 (numerics); 0.19 is excluded in Lean by a massless free field that has every property the argument uses (`no_threshold`, `descent_false`). `L × (2L)³` was the best of six shapes. Files landing.
- Two short infrared tracks with lenses that no earlier track used, both told to stop at the first fatal kill test: **EN** (Opus, high): information in space, edge modes, approximate Markov properties; **AN** (Opus, high): exact identities from the trace anomaly.
- Landed: the threshold no-go (f8b77af).
- **AN finished: dead.** Exact action identities plus one sign do not exclude a plateau (`docs/tracks/AN.md`, `YangMills/TrackAN/Drop.lean`; the no-go model `MassGap/AnomalyModel.lean` is landing). What is left of the idea is the step inequality of Tracks OS and TD.
- Landed: the no-go model of AN (0986f29).
- AS, part 2: nanoda, unchanged, accepts `yangMillsMassGapStrong_of_box`, `classBridge`, `exists_simplyConnected_cover` and `classSeed_iff_onePair` at 4cac0b8 (log read by me). Part 1, `BoxesWitness` against the published proof, is running again after a script error.
- **EN finished: dead**, with a sharper kill test in Lean: SU(2) with an adjoint Higgs field at large hopping has the U(1) defect on every fixed box (`docs/tracks/EN.md`, `YangMills/TrackEN/`).
- **TW finished: the box test does not have to ask for confinement.** `ClassNeutralSeed` takes the classes in any subgroup `B` of the fluxes; it follows from `ClassSeed` (`B = 0`) and still gives the whole goal (`yangMillsMassGapStrong_of_neutral`, Lean, for some finite cover of each group; generalized by me from the
  universal cover). Several equal vacua and an impure neutral sector fail for every `B` (`copies_fail`, `neutral_le`). It does not make the infrared step easier. Landed (93f7395); RF reads the clause with hostile eyes before it is adopted as the main form.
- **RF corrects the last entry but one: the clause is sound, but it does not avoid confinement for SU(2) or SU(3).** A simply connected group has a trivial kernel, and there `ClassNeutralSeed` is the old box test (`trivial_iff_boxTest`, Lean; read by me). For the other groups it is `ClassSeed` with any finite cover, in disguise. Texts corrected.
  A version for SU(2) would need the sum over twisted tori and a new bridge; not started, since it would not make the infrared step easier.
- The kill list is split. *Must fail every gap test:* massless photon, several local vacua, coexistence. *Must fail only confinement tests:* Z2 at β ≥ 1 and other gapped phases without confinement.
- Landed: the corrected box test and its second reading (d0a85cc).
- **AS finished: the main theorem for the named published families compiles against the published proof and is replayed by `leanchecker`** (0ee6984; log and hashes checked by me). Its only hypothesis is `ClassSeed`.
- Blaise: keep searching, with a new attack. Orbit-space curvature and small twisted boxes were considered and not started: `docs/tracks/ME.md` had already closed both (5D; adjoint matter in the conformal window). Four tracks started (Opus, high): **WG** witnesses for the gap, **CL** compactness and rigidity,
  **SI** computer search for a separating inequality, **FR** fresh mechanisms before reading the old list.
- Three more, seven in all (Opus, high): **FH** walk from the Higgs phase of SU(2) with a doublet to the pure theory at fixed physical scale; **T3D** rehearsal in three dimensions, where U(1) has a proved gap; **HM** gap proofs from quantum many-body theory, with a trial vacuum. A finite certified computation was considered and not started:
  `docs/tracks/V.md` puts the published terminal coupling above 8.9e5, and only on hypercubic tori.
- **WG finished: dead.** The best witness for the box test has the value of the defect itself (`D = -log tr ρ²`), so searching for one restates the clause; and at weak coupling each step needs a gain, which no rule shared with U(1) can give (`docs/tracks/WG.md`, note read by me). Do not fund searches for trial vacua, distances, couplings or sum-of-squares certificates.
- New track **OD** in its slot (Opus, high): the hierarchical gain needs independent colour orientations of neighbouring cells; is the drop bounded below by a gauge invariant measure of misalignment?
- **Five more long shots are dead, one Lean no-go is strong** (all audits pass; notes read by me):
  - **HM** (many-body methods): a trial vacuum must be right to `exp(-bβ)` per cell (`not_useful_eventually`, Lean, given a defect per cell).
  - **FH** (from the Higgs phase of a doublet): in the continuum limit the path has no interior, since the quartic coupling is not asymptotically free (paper); a jump kills every box (`coexistence`, Lean).
  - **FR** (14 fresh mechanisms, written before the old list was read): ten were already closed, four killed. The abelian projection fails on one plaquette: its angles are frustrated (`not_aligned`, Lean).
  - **OD** (colour orientation): disorder does not bound the drop; false in 5D and at weak coupling in 4D.
  - **CL** (compactness): **`closed_class` (Lean): any property of partition functions that is closed under limits box by box and holds for pure SU(2) theories with loops of at most 18 links on the hypercubic lattice also holds for U(1).** This closes the escape that EN left. A proof must use numbers of the one-plaquette Wilson weight, or weak coupling.
- **T3D** (rehearsal in 3D): dead for the box test, since 3D U(1) at side O(β) has heavy flux and a light photon. One open lemma is left, `AbelianDomination`: a centre twist costs SU(2) at most what it costs U(1). It would bound the vortex cost of 3D SU(2) by `π²β/(4L)`. No area law by itself, and nothing in 4D.
- Six new tracks: **OL** the cost of the best lift in RM's rotation inequality, pure SU(2) against the Higgs theory; **LA** a ladder of models from the 2D O(n) proof to 4D gauge theory; **PB** weights with small extra loops, a class that may exclude all kill tests; **PP** positive weight together with the short-distance
  expansion, the one combination no kill test covers; **AD** the 3D twist comparison; **LS** (Sonnet, low) newest literature. SI continues.
- **SI finished: a clean negative.** 177,976 inequalities tried on the exact hierarchical recursion, tubes and small tori. The only kind that separates and says something about descent is the known one: each doubling shifts the coupling by a fixed amount (NFP of BH). Small systems cannot decide it: U(1) passes up to the step L = 4 to 8 through lattice effects,
  and a working U(1) control needs a 64⁴ torus (`docs/tracks/SI.md`).
- New track **DS** (Opus, high) in its slot: the dual spin-foam form, where the numbers of the Wilson weight stand in the open. First question: are the weights nonnegative?
- **LS finished** (`docs/tracks/LS.md`): nothing new that touches the clause. One 2D result for a locally Z2-invariant observable (RP^2 models, not refereed) was passed to LA.
- New track **GF** (Opus, high): the gradient flow of the Wilson action used for a proof. At flow time 0 the dissipation is an exact number of the one-plaquette weight.
- **Second round, seven results, no lead from the new ideas** (all audits pass; notes read by me):
  - **PB** (small extra loops): keeps the must-fail SU(2) theories out, but nothing in it forces a drop, and the same class around U(1) is massless.
  - **PP** (positive weight plus asymptotic freedom): two new kill tests that have both and fail the box test: SU(2) times a flat Z2 gauge field (T1), and SU(2) with instanton number a multiple of p (T2; `exists_all_fail`, Lean, abstract form). They keep their local gap, so they show that **our clause asks for more than the goal**.
  - **LA** (ladder from 2D): the 4D spin model orders (computed); with no charge left the 2D proof gives nothing (Lean).
  - **AD**: the 3D twist comparison is **false as stated** (computed, `2×32×4`, β = 8). My earlier remark that it would give 3D confinement was wrong twice: false, and too weak.
  - **DS** (dual spin foams): weights with fixed plaquette spins are negative in 3D and 4D (exact computation).
  - **GF** (gradient flow): dead; a large flow coupling does not give a gap (stacking).
  - **OL** (best lift): interim, runs going. Best cost = r²/Var (Lean); probably the lemma holds in every theory and separates nothing.
- **Change of priority.** The step inequality (`TunedStep`; or `StepTo` with b = 3) was never refuted: numerics support it, U(1) does not contradict it, and with the published theorem it gives SU(2). It is at least as hard as the seed, but it has parts that can be proved. New tracks:
  **VL** (extend the weak-coupling theorem to boxes of side a power of β), **FK** (reduce the clause to one ultraviolet statement plus finitely many inequalities on finite lattices), **NM** (try to refute the step on larger boxes, on littlearch), **LC** (a clause that asks only for a local gap),
  **MM** (extend the proved range beyond 11/20), **QG** (SU(2) at a root of unity, gapped at both ends).
- **FK finished: the finite check exists and is mostly a restatement.** Given one ultraviolet statement (U), at a fixed number of cells and with any vanishing error, the SU(2) seed is equivalent to one strict inequality for one Wilson weight on one box (`seed_iff_check`, Lean). Track RB had it along the published couplings. The box has about 3·10⁶ variables at β = 2.5,
  and (U) is far from proved there; no certified method comes near. The decimation steps are not needed for it.
- **QG finished: dead.** SU(2) at a root of unity has a gap at both ends, but the braiding adds a θ term, and the ends are different phases (paper). Rule: a gap at both ends of a path means nothing unless both ends respond alike to 't Hooft flux.
- New tracks (Opus, high): **VC** the ultraviolet half (U), or a way around the vacuum constant through blocked fields; **SP** the step inequality one direction at a time, and as a statement about the purity of the slice state.
- **OL, interim: the best lift separates pure SU(2) from the Higgs theory** (computed, criteria fixed first). Its cost for the slow curl on smeared links falls with N for SU(2) (0.81, 0.64, 0.55, 0.46 at N = 4, 6, 8, 12, β = 2.6) and grows for the Higgs theory (1.25, 1.49, 2.05, 3.69). Not yet a lead: on bare links with local frames it may stay bounded in both, no explicit lift is good
  enough, and it concerns flux only.
- **LC: a weaker clause for SU(2) exists that does not ask for confinement** (`MassGap/LocalClause.md`; statements read by me): the box test for the periodic torus **or** for the normalized sum over all centre twists. Proved: if the twisted sum passes, each electric sector has one light state on all larger boxes (`electric_light_of_box`), and pair moments then settle sector by
  sector (`sector_settle`). Missing: three pieces of lattice structure, no gap hidden in them [paper]. LC is resumed to prove them. Dead: tests that allow `m` unnamed light states (`log_clause_massless`, Lean). The infrared problem is unchanged.
- **Three tracks finished, no lead** (audits pass; notes and headline statements read by me):
  - **OL** (best lift): the cost separates pure SU(2) from the Higgs theory (computed, `N ≤ 12`), but proving it at all scales means excluding a gluon mass, which is infrared control again. The conformal window should pass it (paper). Flux only. Two of its own criteria failed: no explicit lift is near the optimum, and the local-frame cost falls instead of staying constant.
  - **VL** (weak coupling): twisted determinants on a box and its enlargements agree up to `O(1/L²)` for all holonomies (`rho_compare`, `valley_compare`, Lean, no hypothesis). The step inequality up to a small power of `β` then follows from `ValleyLaw`, which is open. Proving it is long (5,000 to 8,000 lines, a guess) and does not touch the infrared part, so it is not funded now.
  - **SP** (one direction at a time; purity): dead. At one loop every time sub-step has the wrong sign, and majorization is impossible because the finer slice has more states (`not_majorizes`, Lean, finite spectra). The step inequality itself is not refuted.
- New tracks: **IS** (Opus, high) prove the step inequality in the 2D Ising model below the Migdal-Kadanoff fixed point, where correlation inequalities exist, and name the input that SU(2) lacks; **RS** (Opus, medium) precise test of the step in 2D O(3) and O(4), with O(2) as control;
  **TZ** (Opus, high) the step inequality and the box test for the normalized sum over centre twists, the second alternative of LC's clause.
- **VC finished** (`MassGap/VacuumConstant.md`; statements read by me): the source has no comparison of `Z` for two periods [read], so FK's finite check stays conditional. A route without it compiles: decay of words from blocked fields at one fixed scale (`su2_massGapStrong_of_blocked`), with an ultraviolet clause `Readout` and an infrared clause `LimitBox`, both open.
  `LimitBox` is a contraction condition for every boundary field and does not follow from the box test. Kept as a side route, not funded further.
- New track **GS** (Opus, high): hostile reading of the step inequality for groups other than SU(2). The goal needs every group, and all tests were for SU(2).
- **TZ finished: dead** (41 declarations, audit passes; note and statements read by me). For the sum over centre twists the flow ends at `3 log 2`, not at 0 (`orbit_end_X`, `chain_end_X`, Lean), and at weak coupling the step is the same inequality as before (paper). If SU(2) confines, this sum passes on no box with `L ≥ 256` (paper). It counts eight magnetic classes in place of the electric ones.
  The main line stays with the periodic defect. LC's second alternative stays correct, but helps only a proof that gives a gap without confinement.
- New track **LN** (Opus, high): prove or refute the step inequality in the large-N limit of the 2D O(N) model, solvable and asymptotically free, with the 3D model at its critical point as the control.
- **LC finished: the weaker clause gives the strong goal, in Lean, for every group** (seven files, full check passes; main statements read by me): `pairDecay_of_twist`, `SU2_massGapStrong_of_two`, `yangMillsMassGapStrong_of_twist_or_neutral`. No confinement is asked for centres of prime order (paper); for SU(4) and similar centres some partly confined phases stay excluded (paper).
  The infrared problem is unchanged, and by TZ the new alternative cannot pass if SU(2) confines. **RF** reads it as an opponent before it replaces the main theorem.
- **RF: the clause of LC stands, and its sharpened form is now the main theorem** (`yangMillsMassGapStrong_split`; file read by me; full check passes). The old clause implies the new one for every group (`new_of_old`, Lean). Simply connected groups need only the plain published theorem, without `PowerInsertions`.
  **Correction:** "no confinement is asked for centres of prime order" holds only if the centre fluxes name all light torus states (paper). Groups that are not simply connected can fail in a partly confined phase, for example SU(6)/Z3 (paper).
- AS resumes: the new main theorem for the named published families, compiled against the published proof, and an independent check.
- **IS finished** (241 declarations, audit passes; note and headline statements read by me). In the 2D Ising model the step can be proved, but only as a consequence of decay at the fine coupling [paper; Lean for `K ≤ 1/400`]. Near the critical point the plain step fails for every `L` [computed], so tools that hold at every coupling cannot prove it alone.
  A warning for the main line: the step may be true through a whole massive phase and still have no proof easier than the gap. Its one lead, a comparison of two-point functions at scale 2, holds at every coupling tested, but U(1) has the same inequalities and must fail its gauge version, so it is not followed for SU(2).
- New track **ES** (Opus, medium): prove the strong-coupling end of the tuned flow, so that the step inequality is needed only for widths above a fixed number.
- **ES finished** (149 declarations, audit passes; statements read by me): below width 1/50 the step inequality is a theorem, so it is asked only above (`TunedStepAbove`). It does not touch the crossover. `δ > 0` stays necessary.
- **LN finished: the first asymptotically free model where the step holds** (41 declarations, audit passes; note read by me). 2D O(N) at N = ∞: true for `L ≥ 2` at every coupling tested, slack at least 0.156 in log length, tightest at weak coupling; false at `L = 1` by 2·10⁻⁵. Proved in infinite volume and in the continuum limit [paper, core in Lean, middle range by an interval check]. The finite-lattice inequality is computed only.
  What carries it: a cone that the decimation keeps, and the reduction to one coupling at N = ∞. SU(2) lacks the second. Cutting the margin to the SU(2) value does not break the model, so the failure of the plain SU(2) step near width 2.25 has another cause.
- New tracks: **CN** (Opus, high) an invariant for the decimated SU(2) weights, so that the orbit stays near one curve with explicit errors; **S3** (Opus, high) the step in 3D SU(2), where only a bounded number of steps is at strong coupling, as a rehearsal with a finite remainder.
- **MM finished: the SU(2) lattice gap now holds for 0 ≤ β ≤ 16/25**, with no hypothesis (`su2_uniform_gap_sixteen_twentyfifths`, `YangMills/TrackMM/SeedM.lean`; before: 11/20). Audit passes (692 declarations, compiler-made ones included); theorem statements and note read by me. Same frame as BK with three sharper estimates and a table checked by the kernel. The method diverges near 0.68 [computed].
  Strong coupling at fixed spacing only. No priority is claimed: unchecked preprints claim up to 0.8123.
- VL resumes with V5 and V6 of its plan, the weak-coupling end of the step inequality.
- **Blaise: use the machines more.** Compute rules are in the shared brief: bigarch only through its graphics card and at most 3 CPU threads (it crashed under full CPU load this morning; its results are provisional until repeated elsewhere), littlearch for NM and AS, at most 3 threads per track on the Mac, archlinux never.
- VL stopped to free a slot; the first half of V5 is proved and kept (`rho_expand`, `YangMills/TrackVL/Expand.lean`; audit passes, 344 declarations).
- New track **MR** (Opus, high): measure the two numbers that CAP named and nobody has measured: the remainder of the true blocked action per coarse link, and the contraction of the block step beyond the marginal coupling, near `β = 2.5`, with U(1) as control.
- Next compute tracks, when slots are free: **CB**, certified extension of the SU(2) gap beyond 16/25 by larger blocks or transfer matrices (CAP estimates that desktops may reach `β` of 1 to 1.3); **SB**, the inequality search of SI on true 4D data, with the 64⁴ U(1) control that it lacked.
- **CN finished** (104 declarations, audit passes; note and main statements read by me): nonnegative character coefficients bound a weight from below, so the step inequality is needed only above width 1/14 in place of 1/50 (`su2ScalingSeed_of_tunedStepAbove_14`, Lean). A small gain: one of 13 computed orbits has a weight between the two.
  No two-sided cone like the one of LN is kept by the SU(2) step [computed]. Closeness of the weights cannot replace the reduction to one coupling: an error `ε` per plaquette costs up to `192 L⁴ ε` in the defect [paper].
- **CB** started (Opus, high): certified computation beyond `β = 16/25`.
- **AS finished: the new main theorem holds for the named published families with only the open seeds left** (`translation/Translation/TwistWitness.lean`; build and replay exit 0; source hashes compared by me). `nanoda`, unchanged, accepts `yangMillsMassGapStrong_split` (79,417 declarations) and `SU2_massGapStrong_of_two` (76,839). The machine touched 95 °C once, with another job running; one heavy CPU job at a time there from now on.
- **SB** started (Opus, high), on littlearch's graphics card.
- **CB finished: no extension of the proved range.** Limits: 0.68 (MM's system), 0.822 (walk bounds and the polymer expansion claimed to 0.8123 by Rajabu), about 0.94 for anything uniform in the boundary fields. Formalizing Rajabu's preprint could give about 0.8; not done, because it is strong coupling and does not touch the continuum.
- **TR** started (Opus, high): certified tensor renormalization in 2D O(4), how its cost grows with the correlation length, and the price in 4D. It sums the boundary exactly, which is what CB says is needed.
- **SB** and **NM**: production running, no results yet.
- **Blaise asked to go down to 4 agents smoothly**: the next three to finish are not replaced.
- **S3 finished: dead as a rehearsal** (first of the three; 6 agents left). The untuned step is false in 3D SU(2); the tuned one is not refuted. The remainder has no certified method. Lesson for 4D: the order `1/κ` of the step is a lattice number and need not favour SU(2) over U(1), and small boxes are passed by U(1) too. A certified upper bound on a slice whose cost is not exponential in its area would reopen this.
- **GS finished: the tuned step stays alive for other groups** (second of three slots not refilled; 5 agents left). Next question from it: SU(3) from side 6 to 12, which decides whether the slack needed keeps growing with the box. NM answers the same for SU(2) first.
- **TR finished: alive in 2D, dead in 4D near `β = 2`** (third of three slots not refilled; **4 agents now: NM, RS, MR, SB**). From here one new track for each one that ends.
  With CB, CAP and S3 this closes certified computation on the plain 4D box by every method we know. Only a much smaller problem could reopen it: a blocked action with few couplings and a small remainder, which MR measures.
- **RS finished: the step holds in 2D O(3) and O(4)** with 20 to 24% to spare, against 3 to 5% in 4D. It gives no reason to leave the inequality and none to trust `M = 5` in 4D.
- **NM, interim**: scale factor 3 from side 12 to 36 supported; direct defect from side 4 to 8 undecided, extended once; `TunedStep` at `M = 5` on larger boxes void (unstable flow step) and being repeated. Older flow data checked: no verdict changes, small corrections to TN.
- **SX** started (Opus, high): a certified box of side 2 near `β = 1`. It is strong coupling, not the continuum. Reason: it would be a theorem past the point (about 0.94) where every estimate uniform in the boundary stops, and it tests the one technique we have for averaging over the boundary in 4D.
- **Stop rule from Blaise (28 Dec): if both NM and MR fail, give up and commit the work.** Fixed before either result is in:
  - NM fails if its own criteria refute the tuned step at `M = 5` on the larger boxes. "Undecided" is not a failure; it is reported to Blaise as undecided.
  - MR fails if the remainder of the blocked action is too large, or does not shrink under blocking, so that no computer-assisted chain has a design.
  - If both fail: stop the other tracks after saving what they have, audit, write the final state into STATUS and RESULTS, commit and push both branches, start nothing new. The repository stays private.
  - No new tracks until both verdicts are in.
- **MR finished: it fails** by the stop rule above and by its own criteria (error over one coarse link about 0.8, limit 0.3; more couplings do not help). **Now only NM decides.** 3 agents left: NM, SB, SX. Nothing new is started.
- **SX finished: no certificate.** The design would reach about `β = 0.84` in a day, which would extend the proved lattice range but not touch the continuum. Not started, because nothing new starts before NM's verdict. 2 agents left: NM, SB.
- **SB finished: dead**, with a reusable data table and a cheap new kill test (Higgs, `β = 2.7`, hopping 0.68, box 16). Only NM is left.
- **NM, Test B finished**: `TunedStep` at `M = 5` on larger boxes supported at width 2.75, undecided at 4.5; scale factor 3 supported; nothing refuted. The direct test (side 4 to 8) is still running and is the last thing that can trigger the stop rule.
- **NM finished: not refuted, so the stop rule does not apply** (MR failed, NM did not). Work goes on with 4 agents.
- Started: **VW** (`ValleyLaw`, Lean), **GD** (defect at sides 8 and 16 on the graphics card), **HK** (one-coupling chain with heat-kernel weights; GS found the orbit equal to it within 0.3%), **MS** (two-scale rules that reproduce themselves). All Opus, high.
- **MS finished: dead as a route.** With SB and CL this leaves only proofs that use numbers of the SU(2) weight or of its weak-coupling expansion. New filter: an argument from finitely many scales must name the step that fails for `Z + λ^V` and for `2 Z`.
- **BX** started (Opus, high): carry out SX's certified side-2 box near `β = 0.83`. It uses idle machine time for a definite result at strong coupling; it is not on the main line.
- **HK finished: the reduction to one coupling works, its structure gives no proof.** The open part is now also stated as `HeatStep` plus `FirstStep`. To the leading order at weak coupling the whole difference between SU(2) and U(1) is the term `-0.386 t`; a proof has to produce it at `t` of order one.
- **HE** started (Opus, medium): the strong-coupling end of `HeatStep` with MM's comparison, expected to reach about `t = 1.25` (the coupling that matches `β = 16/25`).
- **Blaise ended the project on 28 December, without a proof, and asked to publish the work as it is.** The four running tracks were stopped: **VW** had just proved its goal, **HE** moved the strong-coupling end to width 1/8 (heat kernel: `t = 2`), **BX** and **GD** saved what they had, without a result.
