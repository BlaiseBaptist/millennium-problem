# Independent check of our own theorems

Checked on 2026-12-28: commit `533fd469c9d4a42e209b45a92781a025ec3782d7`, Lean 4.32.0, with everything the theorems depend on,
including Mathlib. **All seven were accepted by nanoda 0.4.33 with its checking code unchanged.** The comparison-order change
(`order.py`) was not needed for any declaration. Tools, tests and what is trusted: see `README.md`.

**This does not prove the mass gap.** The first and fourth theorems have open hypotheses, visible in their statements below.
`YangMills.existenceAndMassGap` still contains `sorry`.

| Theorem | Declarations | Verdict | Check |
|---|---|---|---|
| `YangMills.OnePairAll.yangMillsMassGapStrong_of_onePair_or_pairDecay` | 71,999 | accepted | 24 s |
| `YangMills.Converse.seedAlongCouplings_iff_onePair` | 58,509 | accepted | 12 s |
| `YangMills.Strong.Realizes.pairDecayAlong_iff` | 68,342 | accepted | 17 s |
| `YangMills.FluxSeed.SO3_massGapStrong_of_seed` | 72,282 | accepted | 19 s |
| `YangMills.OneCell.Referee.not_fluxPaths` | 54,966 | accepted | 11 s |
| `YangMills.FluxReach.not_ruleGradedCore` | 49,063 | accepted | 8 s |
| `YangMills.Converse.independent_not_blocksGood` | 31,259 | accepted | 3 s |

In each case no declaration was rejected or left out, and the axioms are exactly `propext`, `Classical.choice`, `Quot.sound`.

## Statements

Each statement printed by nanoda was read against the source by eye, not by a program. All seven agree: same hypotheses, same
conclusion, same numbers. In short form (nanoda prints notation and implicit arguments written out):

1. **Main theorem.** From `UpstreamFullExistence`; `openPair` (for every simple `g` with simply connected image and all `B`, `C` with
   `Strong.Realizes B C`, there is `Q` with `OnePair C Q 0.01 0.001`); and `openDecay` (for every simple connected `g` whose image is
   not simply connected and all such `B`, `C`, `C.PairDecayAlong`) follows `YangMillsMassGapStrong`.
2. **One pair.** If `WilsonRegularity C`, `0 < ε`, `0 < θ`, `ε + 4 θ ≤ 0.0142`: `C.SeedAlongCouplings ↔ ∃ Q, OnePair C Q ε θ`.
3. **Pair decay.** If `Strong.Realizes B C`: `C.PairDecayAlong ↔ Strong.RealizesWith B C (fun T => ∃ m, 0 < m ∧ T.PhasesGap m)`.
4. **SO(3).** From `published` (some `B`, `C` with `Strong.Realizes B C ∧ PowerInsertions C`), `seed` (`ClassSeed SO3.cover C` for all realizing
   `B`, `C`) and `bridge` (`ClassBridge SO3.cover C` for the same) follows `YangMillsMassGapStrongFor SO3.group`.
5. **`FluxPaths`.** For every double cover `κ` of `g`, if `Upstream.Realizes C`: `¬ OneCell.FluxPaths C κ`.
6. **`RuleGradedCore`.** For every `C` and every double cover `κ`: `¬ RuleGradedCore C κ`.
7. **Planted example.** If `0 < δ ≤ 1`, with `P = 2 * cellsP R δ`: the two time slabs of `planted P` are independent for all `H`, and no `G` has
   both the `badBlock R δ` bound and `ContractsAt`.

The checker does not say whether the definitions named here mean what they should.

## Controls

* Before the run, `tests.sh`: false proofs of `False` and `5 = 2 + 2`, an extra axiom, and a Mathlib proof attached to another
  statement were all rejected, with and without the order change.
* The proof of `not_fluxPaths` attached to the statement of `propext`: that declaration was rejected, the other 54,965 accepted.
* `YangMills.existenceAndMassGap`: refused with `export file declares unpermitted axiom "sorryAx"`.

## Run it again

On `littlearch`, with Mathlib in `~/agent-work/ym-build` (only read). From the repository root on the other machine:

```
rsync -a yang-mills/translation/independent/ littlearch:agent-work/ym-kernel/scripts/
ssh littlearch 'rm -rf ~/agent-work/ym-kernel/own-src ~/agent-work/ym-kernel/out/own-lib; mkdir -p ~/agent-work/ym-kernel/own-src'
git archive 533fd46 yang-mills | ssh littlearch 'tar -x -C ~/agent-work/ym-kernel/own-src'
ssh littlearch 'bash ~/agent-work/ym-kernel/scripts/tools.sh'     # only if ~/agent-work/ym-kernel/bin is missing
ssh littlearch 'systemd-run --user --unit=ym-kernel-own -p MemoryMax=24G bash ~/agent-work/ym-kernel/scripts/own.sh 3'
ssh littlearch 'cat ~/agent-work/ym-kernel/out/own.log'           # when out/own.end exists; must end with OWN OK
```

The run took 14 minutes, 9 of them to compile our 213 modules. At least 24 GB of memory stayed available. The CPU peaked at 95 °C while
another job used five cores; the watchdog reads the limit once a minute and never saw two readings in a row above 90 °C.

| File | Content |
|---|---|
| `own.txt`, `own2.txt` | The theorems of each commit: short name, module, full name |
| `own.sh` | The whole run |
| `own-build.py` | Compiles our modules inside the sandbox |
| `own-box.sh` | The sandbox without the published build, which has modules with the same names as ours |

SHA-256 of the exports (deleted after the check), in the order of the table:

```
8b41015af8430ff33271bf3e483b0cdcc122068da35502c282a58ac2d44ae771  out/own_main.ndjson
6549095c146a9895c005711f4951f1b893100be3bae0e69ac52e3e80d75848cf  out/own_onePair.ndjson
01e9bc76a08a3d7b8a80692d2460c89735450e5dc53e060c6b3896acea613929  out/own_pairDecay.ndjson
89d46b66ae0fcb9797506ce7fde65adfb2f5699c0bdb09addd5f1c084b563188  out/own_so3.ndjson
7a9715b847f0f9c3bcff59c6171f8bd5d037013eeded5ec3681b8fe896317228  out/own_fluxPaths.ndjson
145add542254a1662fa84dd2fc1215980e0f7ef5c1e6992b9616c9dc83bbdc88  out/own_graded.ndjson
8fe5d6badb579a6c013c8c399e77b275f14a69cbc0f0153ba5688b24b7129349  out/own_planted.ndjson
```

## Commit `4cac0b8`: the one-box theorem

Checked on 2026-12-28: commit `4cac0b8`, same tools and controls. **All four were accepted by nanoda 0.4.33 with its checking code
unchanged**; `order.py` was not needed. In each case no declaration was rejected or left out, and the axioms are exactly `propext`,
`Classical.choice`, `Quot.sound`.

**This does not prove the mass gap.** `seed`, the hypothesis of the first theorem, is **open**.

| Theorem | Declarations | Verdict | Check |
|---|---|---|---|
| `YangMills.CoverSeed.yangMillsMassGapStrong_of_box` | 78,932 | accepted | 20 s |
| `YangMills.BridgeOp.classBridge` | 60,254 | accepted | 10 s |
| `YangMills.Covers.exists_simplyConnected_cover` | 56,150 | accepted | 8 s |
| `YangMills.CoverSeed.Uniform.classSeed_iff_onePair` | 61,086 | accepted | 13 s |

The statement of the first theorem, as nanoda prints it, was read against `MassGap/CoverSeedMain.lean` by eye and agrees: `published :
PublishedWithPowers`; `seed`, which for every simple connected `g` and all `B`, `C` with `Strong.Realizes B C` and `PowerInsertions C`
gives a `FiniteCover` `κ` of `g` with `SimplyConnectedSpace κ.H.image` and `ClassSeed κ C`; conclusion `YangMillsMassGapStrong`.

Controls: `tests.sh` passed; the proof of `classSeed_iff_onePair` attached to the statement of `propext` was rejected (that declaration,
the other 61,085 accepted); the goal with `sorry` was refused for the axiom `sorryAx`.

The list is `own2.txt`. To run it, follow "Run it again" with `4cac0b8` in place of `533fd46` and `own.sh 3 own2.txt`. The run compiled
227 modules and took 11 minutes; the CPU peaked at 88 °C and at least 24 GB of memory stayed available.

SHA-256 of the exports (deleted after the check), in the order of the table:

```
f89add69e37317575c1374e8066af491c5e361d9d9048b926cd6db051d3d5914  out/own_main.ndjson
3e2acb58857a10fb0b328597d26b027b757049d57a6622b4c4d0bdb90cd5f520  out/own_bridge.ndjson
e53d1b7cbfd4313c7a80cbd45dc2a0e25e391e9a5101553b19324164a7a530c6  out/own_cover.ndjson
ab7af9cda387d3ed74f6ac0585db867fbda09811d13a6d325779881a8b3e5f0d  out/own_iff.ndjson
```

## `BoxesWitness` at `4cac0b8`, against the published proof

Checked on 2026-12-28 with Lean's own kernel, not with nanoda: `MassGap.CoverSeedMain` and `Translation.BoxesWitness` were compiled against the translated published proof and replayed with `leanchecker`, both with exit code 0.
`YangMills.PublishedInsertions.yangMillsMassGapStrong_of_box` and its SU(2) and SO(3) versions use only `propext`, `Classical.choice`, `Quot.sound`. The only hypothesis left is `seed`, which is **open**.
SHA-256: `Translation/BoxesWitness.lean` `a79569b62e1c0950220fa8fbd47fd10d1fc2b560001b43ef987932884642c4a8`, `MassGap/CoverSeedMain.lean` `de750b34417d4fcb240e6ee708f1204afb57f1b01da1ecb6fb403599b46d6d0e`.

## Commit `6cad50f`: the box test with light centre fluxes

Checked on 2026-12-28: commit `6cad50fdeb7d43c63cf3d54ba532bfbda9abe5cf`, same tools. **Both were accepted by nanoda 0.4.33 with its
checking code unchanged**; `order.py` was not needed. No declaration was rejected or left out, and the axioms are exactly `propext`,
`Classical.choice`, `Quot.sound`.

**This does not prove the mass gap.** `seed` and `seed'` are **open**.

| Theorem | Declarations | Verdict | Check |
|---|---|---|---|
| `YangMills.LocalClause.Referee.yangMillsMassGapStrong_split` | 79,417 | accepted | 82 s |
| `YangMills.LocalClause.SU2_massGapStrong_of_two` | 76,839 | accepted | 79 s |

Both statements, as nanoda prints them, were read against the source by eye and agree. The first: from `UpstreamFullExistence`,
`powers` (for groups that are not simply connected), `seed` (simply connected: `TwistSeed` for some centre) and `seed'` (the others:
`TwistSeed` or `ClassNeutralSeed`) follows `YangMillsMassGapStrong`. The second: `Strong.Realizes B C` and `TwoSeed centreSU2 C` give
`YangMillsMassGapStrongFor Sanity.SU2`.

Controls: `tests.sh` passed, and the goal with `sorry` was refused for the axiom `sorryAx`. The extra control of the earlier runs,
a proof attached to another statement inside one of these exports, was not run.

The list was `split MassGap.LocalClauseReferee …` and `two MassGap.LocalClauseMain …` with the two theorems above, given to
`own.sh` as `own3.txt` (not kept in the repository).

A first run was stopped by the watchdog during the build (91 °C) while another job used six threads. The second run, with one thread,
resumed that build and passed: 245 modules, 29 minutes, CPU peak 95 °C without two readings a minute apart above 90 °C.

SHA-256 of the exports (deleted after the check), in the order of the table:

```
f5de39766bb0a3c7879bb8d628ff4862e9845016a97af4beffadf198ab1f80b0  out/own_split.ndjson
6efa1ede7feb7b68eaf044ec114afa7c90756442c6e9a4ae5b947bc119c545ae  out/own_two.ndjson
```
