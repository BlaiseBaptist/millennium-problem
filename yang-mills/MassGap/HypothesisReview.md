# Track HY: is `UpstreamExistence` faithful to the published theorem?

**Yes.** `UpstreamExistence` follows from the published statement. No clause is stronger. This
says nothing about whether the published proof is correct: it was not built here.

Published: `yang-mills-group/OpenAI-YM-20261104` at `c1bb5a55` ("new"), paths below are in
`lean/YangMills/`. An earlier version (`3456e5e`, imported as "October 28", "old") states less.

## 1. Fidelity

`HypothesisReview.lean` transcribes the published definitions and proves
`upstreamExistence_of_published : Published.JointExistence → UpstreamExistence`. Every retained
clause is passed across unchanged, so Lean accepts them as equal by definition. The transcription
was generated from the source text, and each of its lines was compared with the source. What is left
to trust is that comparison, the `diff` of the shared files, and the list of dropped fields.

| Clause | Ours | Published (new) | Verdict | In old? |
| --- | --- | --- | --- | --- |
| Outer form: every simple `g`, then family, then every volume sequence `p`, then subsequence `q`, then limit | `Existence.lean:394`, `:402` | `Existence.lean:41`, `Comparators/Existence/Challenge.lean:5` | same order; a chosen function `refine` became `∃ q T` (weaker) | yes |
| Groups: closed matrix groups, simple Lie algebra, disconnected ones included | `PublicTheory.lean:39` | `Geometry.lean:39` | same | yes |
| Action `exp(-β Σ(1 - Re tr U/(n+1)))`, normalized; Haar probability measure | `PublicWilson.lean:25`, `:29`, `:35` | `WilsonLattice.lean:25`, `:29`, `:35` | same | yes |
| Mesh limit at fixed period, then volumes along `p ∘ q` | `PublicWilson.lean:85` | `WilsonLattice.lean:72` | same | yes |
| `WilsonRegularity` | `ChallengeSpec.lean:12` | `CorrelationHierarchy.lean:12` | same | yes |
| Color frame, trace form `(n+1)⟨c,e⟩` | `Existence.lean:244` | `FreeFields.lean:30` | weaker: rest of `Maxwell.Reference` dropped | no |
| One-loop coefficient | `Existence.lean:252` | `LatticeFields.lean:13` | same | no |
| Trajectory: spacings, periods, couplings | `Existence.lean:270` | `CutoffTrajectory.lean:30` | same | no |
| `LatticeData` | `Existence.lean:282` | `LatticeFields.lean:50` | weaker: `raw` dropped | no |
| `Hierarchy`: `centeredTrace` a field, tied by `StressData.centered` | `ChallengeSpec.lean:24`, `Existence.lean:304` | `CorrelationHierarchy.lean:24`, `:150` | same content | partly: old has the field without the equation |
| `Reconstructed`; average over phases (`none`), phase (`some χ`), selected phase | `ChallengeSpec.lean:117` | `CorrelationHierarchy.lean:117` | same | yes |
| Operator product expansion | `ChallengeSpec.lean:70` | `CorrelationHierarchy.lean:80` | same | yes |
| `TraceTest` | `ChallengeSpec.lean:168` | `CorrelationHierarchy.lean:177` | weaker: 3 fields dropped | yes |
| `AdjointOn` | `Existence.lean:316` | `LatticeFields.lean:77` | weaker: 2 fields dropped | no |
| `PhaseSource`, for every phase | `Existence.lean:325` | `VacuumReconstruction.lean:92` | same | no |
| `Phases` | `Existence.lean:371` | `VacuumReconstruction.lean:139` | weaker: `continuedStress` dropped | no |
| `ContinuumLimit` | `Existence.lean:383` | `Existence.lean:20` | weaker: 7 fields dropped | no |
| `FixedPointReturns` | absent | `FiniteVolume.lean:33`, `Existence.lean:44` | weaker | no |

The list of omissions in the header of `Existence.lean` is complete. `Type` universes, `Option`
phase index and implicit arguments agree. The old version does **not** give `UpstreamExistence`;
only the new one does.

**A side effect of dropping clauses.** It weakens `published` but enlarges the class of families
over which `openSeed` in `su2_massGap` ranges, so `openSeed` becomes stronger. The statement "which
only makes the hypothesis weaker" is right for `UpstreamExistence`, not for the pair.
`su2_massGap_of_published` asks for the seed only on families that satisfy the transcription;
`su2_massGap_of_family` asks it of one family.

## 2. Consistency

No defect found. Proved in `HypothesisReviewLattice.lean`, for every simple `g`:

* `exists_colorFrame`: a color frame exists;
* `oneLoop_pos`: its one-loop coefficient is positive, in every frame;
* `exists_lattice_half`: the clauses on spacings, periods, couplings and insertions hold together
  for an explicit family. Its insertion is constant, so this does not touch the continuum clauses.

Checked by reading only: `log 1 = 0` at level 0 (the ratio is the junk value 0, harmless), empty and
one-point clusters in the operator product expansion, zero-point functions, coincident points,
disconnected groups, and the abelian case `n = 0` (excluded by `IsSimple`).

`openSeed` is vacuous exactly when no family for `SU(2)` satisfies `Realizes`. Then `published` is
false, and `su2_massGap` has a false hypothesis. This cannot be excluded without the published
proof. The consistency of the continuum clauses is as hard as the published theorem.

## 3. Provenance

The published files claim (`NOTES.md`, `ComparatorChallenges/Existence.json`): Lean 4.32.0, Mathlib
`81a5d257`, and only `propext`, `Quot.sound`, `Classical.choice`. The repository has no build log:
`NOTES.md` refers to a separate verification record that is not in it. The old version has logs.
All 37,673 files match `SOURCES.sha256`; that shows integrity, not origin.

Static search, comments and strings removed. The existence proof imports 9,997 of 37,657 modules.

| Pattern | Uses in the existence proof |
| --- | --- |
| `sorry` | none. The two in the repository are the two `Challenge.lean` files, as intended |
| `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `csimp`, `ofReduceBool` | none, also none in the whole repository |
| `debug.skipKernelTC`, `addDeclWithoutChecking`, `run_cmd`, `#eval`, `IO` | none, also none in the whole repository |
| code run at compile time | one file, `YM/UVExtension/Orchard/Barrel.lean`: command `vintage` copies a theorem with constants renamed and adds it through `addDecl`, which calls the kernel. 6 modules use it |

Other custom elaborators exist only in files that the matching theorem needs. Many `set_option`s
appear; none skips the kernel.

A static search cannot rule out: a file that does not compile; an axiom entering through a
dependency; names built at run time; a pattern hidden by notation; a fault in the kernel or in
Mathlib; compiled files that differ from the source. Only a build with an axiom check and a replay
settles these.

Someone else reports doing that: `jose/repo/docs/STATUS.md` says the official comparator accepted
`jointExistence` at `c1bb5a5` on 2026-12-20. That is their report. We did not reproduce it.

## 4. Removing the hypothesis

| | Published | Ours |
| --- | --- | --- |
| Lean | 4.32.0 | 4.32.0 |
| Mathlib and the 8 other packages | same revisions | same revisions |
| Existence proof | 9,997 modules, 66.7 MB, 1.02 million lines, longest import chain 516 | |
| Whole repository | 37,657 modules, 223 MB, 384 MB on disk with `.git` | |
| Build cache | Mathlib only; none for the project's own modules | |

* **Build.** Only the target `ExistenceSolution` is needed. The same third party reports clean builds
  of about 10,160 modules on GitHub runners in 8 h 24 min and 5 h 39 min (`bridge/VERIFICATION.md`).
  It runs code at compile time, so it belongs in a sandbox without network.
* **Name clash.** Both projects declare `YangMills.GaugeGroup`, `YangMills.Hierarchy` and so on, so
  they cannot be imported together. Either our three vendored files are replaced by the published
  ones, or one side is renamed.
* **Translation if replaced.** Gauge groups, Wightman theories and Wilson families need no proof.
  `Hierarchy` does: `ours`, `stressData` and the lemmas after them in `HypothesisReview.lean` are
  that proof, against the transcription. Our `Hierarchy` would have to live under another name.
* **Translation if renamed.** Also `GaugeGroup`, `HilbertSpace`, `FieldLabels`, `WightmanTheory` with
  its parts, and `WilsonFamily`, since structures with equal text are still different types.

The mathematics of the translation is done. What remains is the build and the renaming.

## Not checked

The published proof; whether it compiles; the authorship of the repository; whether the published
statement is the right physics.
