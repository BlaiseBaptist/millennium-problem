# Yang–Mills mass gap in Lean

The goal is a Lean proof of `YangMills.existenceAndMassGap` that compiles and passes
`./check.sh --final`. Read `README.md` first.

- It is not proved. Never say it is unless `./check.sh --final` passes.
- Don't weaken the goal to make it provable. The goal is `YangMillsMassGapStrong`.
  Changes to it, to `GoalStrong*.lean` definitions, `Goal.lean`, `Gap.lean` or `Existence.lean`
  need Blaise's approval.
- Never edit `PublicTheory.lean`, `PublicWilson.lean` or `ChallengeSpec.lean`.
- No `axiom`, `native_decide` or `unsafe`. The only `sorry` is in `MassGap/Main.lean`;
  state unproved steps as `Prop` hypotheses.
- Import new modules from `MassGap.lean`, and add headline theorems to `Audit.lean`.
- Run `./check.sh` before committing.
- Check a source's license before copying code, and record where it came from.
