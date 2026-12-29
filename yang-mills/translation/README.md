# From the published theorem to our hypotheses, in Lean

Our results assume `UpstreamExistence` (`MassGap/Existence.lean`) or `UpstreamFullExistence`
(`MassGap/GoalStrong.lean`). Both restate `YangMills.jointExistence` of
`yang-mills-group/OpenAI-YM-20261104` at `c1bb5a55` by hand. Here Lean proves, against the published
definitions themselves, that the published statement implies both:

```
theorem upstreamExistence_of_published     (h : PublishedStatement) : UpstreamExistence      -- (a)
theorem upstreamFullExistence_of_published (h : PublishedStatement) : UpstreamFullExistence  -- (b)
```

`PublishedStatement` is the type of `jointExistence`; `PlugIn.lean` checks that by using the theorem
itself. The default run leaves the published proof out. The proof was built and checked separately; see
[Checking the published proof](#checking-the-published-proof).

```
'YangMills.upstreamExistence_of_published' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.upstreamFullExistence_of_published' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.su2_massGap_of_publishedStatement' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Run it

On `bigarch`, with this project copied to `~/agent-work/ym-translate/project`:

```
B=~/agent-work/ym-build
PUBLISHED=$B/src/lean PACKAGES=$B/trusted/.lake/packages \
TOOLCHAIN=$B/tools/elan/toolchains/leanprover--lean4---v4.32.0 \
WORK=~/agent-work/ym-translate/work THREADS=10 \
bash ~/agent-work/ym-translate/project/translation/translate.sh
```

It must end with `OK: (a) and (b) are proved`. Published code runs in a sandbox: no network, no home
folder, no writes outside `WORK`. This folder is not part of the normal `lake build`.

## How it works

Both projects declare the same names. The script works on a copy of ours and makes these changes:

1. In all our Lean files, the words `Hierarchy`, `WilsonRegularity` and `JointExistence` become
   `OurHierarchy`, `OurWilsonRegularity` and `OurJointExistence`.
2. `PublicTheory.lean` and `PublicWilson.lean` are replaced by the two files in `shims/`, which import
   the published modules with the same definitions.
3. `convert this` becomes `convert this <;> rfl` at two places in one proof in
   `MassGap/Euclidean.lean`. No definition is touched.

`JointExistence` is renamed because a module inside the published proof declares that name too. A
search of the sources finds no other shared name; only the real import can confirm it.

## Does this change what our definitions mean?

No, and Lean checks it. `Compare.lean` loads our unmodified project and the changed copy, both
compiled. It takes every project definition that `UpstreamExistence`, `UpstreamFullExistence`, the
three goals, `SeedAlongCouplings` and the statement of `su2_massGap` depend on, and compares the two
versions in full, after undoing the renaming:

```
435 constants: 372 identical, 63 equal by definition, 0 different
```

The 63 are listed in the output. The kernel accepts each pair as equal. They differ because our files
import all of Mathlib and the published ones a small part, so Lean finds some standard structures
(such as the inner product) by another route, and because of `WilsonFamily.separated` below.

To check this yourself: read `Compare.lean`, the `sed` lines in `translate.sh` and the two shims.
As a test, changing `3 ≤ block C m` to `4 ≤ block C m` in the copy made the comparison fail.

## Where our text differs from the published text

Vendored files (`PublicTheory`, `PublicWilson`, `ChallengeSpec`):

* `Hierarchy`: `centeredTrace` is a field; published, it is computed from the fields `stress` and
  `unitAtFour`, which ours lacks (`Upstream.StressData` adds them). `actor` is `channelField`.
* `TraceTest` lacks `linearInsertion`, `unitInsertion`, `unitOperator`.
* `WilsonFamily.separated` and `SeparatedTest` are defined in place; published, they are short names
  for `YangMills.separated` and `YangMills.SeparatedTest`.
* The operator product expansion writes out the sum that is published as `truncatedWithSpectators`.
* `OPEPoint`, `OPEPoints`, `OPEComplexTimes`, `OPESpacePoints` are other names for `Spacetime`,
  `Points`, `ComplexTimes`, `SpatialPoints`.
* `Hierarchy.Properties` and `JointExistence` are not in the published statement.
* Imports, comments, and the split into files.

`Existence.lean` (partial, so weaker):

* Only the color frame of `Maxwell.Reference` is kept.
* Left out: `FixedPointReturns` and the point table; `WilsonData.raw`; `AdjointOn.quotient`,
  `.unitProjects`; `Phases.continuedStress`; in `ContinuumLimit` the fields `pointwise`, `fieldSpace`,
  `phaseCorrelations`, `coefficients`, `fusionTrees`, `ward`, `ultraviolet`.
* The function `refine` from volume sequences to limits became "for every sequence there is a limit".
* `physicalLabel` and `stressTrace` are written out. Definitions have shorter names (`oneLoop`,
  `block`, `logStep`, `bareCenter`, `Trajectory`, `LatticeData`).

`GoalStrong*.lean` (nothing left out):

* A published hierarchy is a pair `T`, `S : StressData T`, so `T.stress` is `S.stress`, and so on.
* The three missing fields of `TraceTest` are a separate clause, `UnitLaws`.
* `WilsonData`, `AdjointOn`, `Phases` extend the partial versions instead of repeating their fields.
* `refine` as above. `RealizesWith` has a slot for an extra condition, filled with `True` here.
* `Coordinates.frame` is added. Two theorems of `OPECoefficientLaws.lean` are not copied.
* Namespaces, explicit or implicit arguments, and the bound variables `S` renamed to `R'` or `X`.

`HypothesisReview.md` and the file headers miss some of the harmless ones; they miss none that
changes the meaning.

## Using the real theorem

When `Comparators.Existence.Solution` is built in `PUBLISHED/.lake`, run the same command with
`SOLUTION=1` in front. `PlugIn.lean` then imports the proof in place of the `sorry`, and the script
fails if `sorryAx` is left. The result is `su2_massGap_of_openSeed`, whose one hypothesis is the open
lattice problem. `translate-strong.sh` does the same for the strong goal. It passed with the real proof on 2026-12-28: 435 and
440 constants compared, 0 different, and only the three standard axioms.

The published proof runs its own code while compiling, so `#print axioms` after importing it is not
enough: also replay the finished build with `leanchecker`, in the sandbox.

## Checking the published proof

Done on 2026-12-28 on one machine, in a sandbox without network. It covers `YangMills.jointExistence` of
`OpenAI-YM-20261104` at `c1bb5a55`, with Lean 4.32.0.

* **Build.** The full build passed. The 37,673 source files still match their checksums from before the build.
* **Statement.** Read from the compiled files without running their code, the theorem in `Solution` has the same statement as in
  `Challenge`. The 40,280 constants behind the statement agree.
* **Axioms.** The proof uses 182,104 constants in 8,575 modules. None is missing or unsafe, and the axioms are `propext`,
  `Classical.choice` and `Quot.sound`.
* **Kernel.** `leanchecker` replayed all 9,997 modules that `Solution` imports from the publication, with no failure. The same command
  rejects a deliberately false theorem. The other source files of the publication are not used by the theorem and were not checked.

What this does not cover:

* `leanchecker` uses Lean's own kernel, so it is not an independent checker, and Mathlib was not replayed with it. The next section covers both points.
* Nobody here has reviewed the mathematics by hand. The check says the proof proves the formal statement.
* The theorem gives existence. It contains no mass gap.

### Independent checker

`nanoda`, a type checker in Rust that shares no code with Lean's kernel, accepted the theorem and all it uses, including the Mathlib part:
184,936 declarations, 0 rejected, the same three axioms, the same statement as `Challenge`. **nanoda needed one change**: the order in which it compares the parts of two
applications. Without it one lemma ran out of memory with no verdict. The change does not alter what counts as equal. Trusted: nanoda, the exporter, and Lean's
reading of compiled files. Details and scripts: [independent/](independent/README.md).

## Files

| File | Content |
|---|---|
| `translate.sh` | The whole procedure |
| `Translation/Basic.lean`, `Full.lean` | Proofs of (a) and (b) |
| `Translation/SU2.lean` | `su2_massGap` from the published statement |
| `Translation/Calibration.lean`, `CalibrationWitness.lean` | The couplings of the published SU(2) family; needs the built proof and is not run by `translate.sh`. See `MassGap/Calibration.md` |
| `Translation/Insertions.lean`, `InsertionsWitness.lean` | The published insertions are at most a power of the inverse spacing, and the strong goal for `SO(3)` from three open clauses about one named family; needs the built proof and is not run by `translate.sh`. See `MassGap/FluxSectors.md` |
| `Translation/ReachWitness.lean` | The strong goal for `SO(3)` from two open clauses about that family; needs the built proof and is not run by `translate.sh`. See `MassGap/FluxReach.md` |
| `Translation/GradedWitness.lean` | The same with the graded criterion, for every group with a `FluxCover`; for `SO(3)` the cover is proved. Needs the built proof. See `MassGap/FluxCover.md` |
| `Translation/GradedAllWitness.lean` | The strong goal for all connected simple groups from the open graded clauses about one named family per group, with covers assumed outside the quotients of `SU(N)`. Needs the built proof. See `MassGap/GradedAll.lean` |
| `Translation/AnyUnitWitness.lean` | The same with cells of any size (`FreeUnit`), for named families. The clause for groups that are not simply connected is expected to be false. Needs the built proof. See `MassGap/AnyUnit.md` |
| `Translation/FiniteAllWitness.lean` | The strong goal for all connected simple groups, for named families: `FiniteCriterion` for simply connected groups and `PairDecay` for the others, both open. No published hypothesis, no assumed covers. Needs the built proof. See `MassGap/FiniteAll.lean` |
| `Translation/BoxesWitness.lean` | The earlier main form. The strong goal for all connected simple groups from one open clause about each named family: `ClassSeed` for a simply connected cover. No published hypothesis, no assumed covers. Needs the built proof. See `MassGap/CoverSeedMain.lean` |
| `Translation/TwistWitness.lean` | **Current main form.** The strong goal for all connected simple groups for named families, with only open seeds left: `TwistSeed` for simply connected groups, `TwistSeed` or `ClassNeutralSeed` for the others, `TwoSeed` for `SU(2)`. No published hypothesis. Needs the built proof. Checked at `6cad50f`, below |
| `independent/` | The check with `nanoda` |
| `PlugIn.lean` | The results applied to `YangMills.jointExistence` |
| `Compare.lean` | The comparison of definitions |
| `shims/`, `lakefile.toml` | Used in the copy only |

`Translation/*.lean` name published definitions (Apache-2.0) and copy no published proofs.

## `TwistWitness.lean` at `6cad50f`

Compiled against the compiled published proof in the sandbox on `littlearch`, then replayed. **The mass gap is not proved**: every seed is open.

* Build (147 modules) exit 0; `leanchecker MassGap.LocalClauseReferee` exit 0; `leanchecker Translation.TwistWitness` exit 0.
* `yangMillsMassGapStrong_of_twist` and `SU2.massGapStrong_of_two` (namespace `YangMills.PublishedInsertions`): axioms `propext`,
  `Classical.choice`, `Quot.sound`.
* SHA-256, sources as compiled:

```
86840bfe104091da98c2e961dfbaf69ca09695ff199f641d15afd63b1e787954  Translation/TwistWitness.lean
06d186c02617810cc8e8e496c15dcbc0b1a1fef94b818d495766d9d451a2013c  MassGap/LocalClauseReferee.lean
228077b41d79460304d48d95bb6da27a9ec6a4ec97c3a9ce2e922209bbe4a57b  MassGap/LocalClauseMain.lean
```
