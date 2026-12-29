# Yang–Mills existence and mass gap in Lean 4: an attempt

**This is not a proof. The mass gap is not proved here**, neither in the continuum nor on the lattice
at all couplings. Work stopped on 28 December 2026.

What is here: a machine-checked reduction of the problem to a few precise open statements, a proved gap for
SU(2) lattice gauge theory at strong coupling, and a record of the approaches that do not work and why.
No independent expert has reviewed any of it.

By Blaise Baptist.

## What is proved in Lean

| Result | Where |
|---|---|
| **Reduction.** Given a published existence theorem ([OpenAI-YM-20261104](yang-mills/translation/README.md)), existence and mass gap for every compact connected simple group follow from box tests on partition functions, one box of bounded physical size per family. The box tests are open | [`yangMillsMassGapStrong_split`](yang-mills/MassGap/LocalClauseReferee.lean) |
| **SU(2) from one inequality.** Given the same theorem, the SU(2) case follows from the "step inequality" below, which is open | [`su2_massGapStrong_of_tunedStepAlong`](yang-mills/MassGap/TunedAlong.lean) |
| **A lattice gap.** For SU(2) with the Wilson action, `β = 4/g²` and `0 ≤ β ≤ 16/25`, one `m > 0` is a gap of the transfer operator on every periodic spatial slice. This is strong coupling and says nothing about the continuum, where `β → ∞`. No priority is claimed; unrefereed preprints claim larger ranges | [`su2_uniform_gap_sixteen_twentyfifths`](YangMills/TrackMM/SeedM.lean) |
| **Both ends of the step inequality** for SU(2): for very narrow weights (strong coupling), and at weak coupling without tuning on boxes up to a small power of `β`. The boxes that matter grow like `e^(cβ)` | [`TrackHE`](YangMills/TrackHE/Width.lean), [`TrackVW`](YangMills/TrackVW/Main.lean) |
| **Limits on possible proofs**, for example: no rule that looks at finitely many scales follows from the general structure of the partition functions | [`no_rule`](YangMills/TrackMS/Shadow.lean), [`closed_class`](YangMills/TrackCL/Embed.lean) |

These theorems use only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The final statement,
[`YangMills.existenceAndMassGap`](yang-mills/MassGap/Main.lean), still contains a deliberate `sorry`: it marks
what is missing.

## What is open

Let `D(f, L) = 2 log Z(L × (2L)³) - log Z((2L)⁴)` for a plaquette weight `f`. It is close to 0 once the box is much larger
than the correlation length of a theory with a gap and one vacuum. The step inequality says that doubling the box is matched by
one tuned coarse-graining step `f_n → f_(n+1)` towards stronger coupling:

`D(f_n, 2L) ≤ max(D(f_(n+1), L), δ)`.

- It fails for theories without a gap, such as U(1) at weak coupling, so a proof must use something special to
  non-abelian groups.
- Simulations did not refute it for SU(2), SU(3) or SU(4), but the boxes are small and several tests are undecided.
- The middle range, where the coupling is neither weak nor strong, is untouched. That is the heart of the problem.

## Where to start reading

- [docs/STATUS.md](docs/STATUS.md): the state of the work, the open statements, and every approach that was tried.
- [docs/RESULTS.md](docs/RESULTS.md): the list of theorems, with their exact hypotheses.
- [docs/tracks/](docs/tracks): one note for each line of attack. Labels say what is Lean, what is argued on paper, and what is only computed.
- [yang-mills/README.md](yang-mills/README.md): the continuum project and its goal statement.
- [docs/PLAN.md](docs/PLAN.md): the raw working log, kept for the record.

The simulations are evidence, not proof. Some were run on one machine only; the notes say so.

## Check it yourself

There are two Lean projects, both on Lean 4.32.0 with a pinned Mathlib. You need [elan](https://github.com/leanprover/elan).

```sh
lake exe cache get
scripts/audit TrackMM TrackVW   # builds the named tracks and checks their axioms

cd yang-mills
lake exe cache get
./check.sh                      # passes, and reports that the goal is not proved
```

`./check.sh --final` fails, as it must while the gap is open.

## Credits and licences

- The published specification is from [OpenAI-YM-20261028](https://github.com/yang-mills-group/OpenAI-YM-20261028),
  Apache-2.0: [licence and notice](yang-mills/third_party/openai-ym).
- `vendor/seed-bridge`, `yang-mills/third_party/ym-corridor` and `yang-mills/MassGap/Purity` contain code by José Cláudio da Silva Junior, from
  [yang-mills-mass-gap-lean](https://github.com/JoseClaudioSJr/yang-mills-mass-gap-lean), MIT.
- Other sources are credited in the notes and file headers that use them.

No licence has been chosen yet for the rest of the repository.
