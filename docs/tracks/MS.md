# Track MS: rules over two or more scales

2026-12-28. Labels: [Lean], [paper] (argued here), [computed], [read] (in our notes), [guess]. **The mass gap is not proved.**

## 1. Verdict: dead as a route, alive as a statement

- **Statement.** Concavity in the scale, cut off at the end point, is not refuted for SU(2) once lattice effects are taken out. The near-critical Higgs theory breaks it in the flow coupling exactly where it leaves SU(2).
- **Route.** No rule that looks at finitely many scales follows from the spectral form and the symmetry of the sides [Lean, `no_rule`]. This is the first filter of the task, and it is fatal for every rule, not just concavity.
- **No smaller extra statement was found.** For a theory with one coupling a two-scale rule is a property of the one-scale step function. The history adds nothing for SU(2) itself (section 4).

**The rule** (`CutConcave`): `D(4L) ≤ max(2 D(2L) - D(L), δ)`. One drop by `η` then gives `D ≤ δ` after about `D/η` doublings [Lean, `exists_le_of_cut`]. The cut is needed: a concave sequence that stays above 0 can never fall [paper].

## 2. Data on concavity [computed]

`S` is the side of the full box. Criteria: `num/plan.txt`, fixed before the run, **but the tables of SB and RS had been read before**, so this is not a blind test. "Broken" means by more than 2σ.

| Theory | `log u3` convex (the coupling speeds up) | `D` concave, with the cut |
|---|---|---|
| SU(2) Wilson, `S` = 8, 16, 32 | holds, 6σ or more, at `β` = 2.5 to 3.0 | raw: holds at 2.7, 2.8; **broken at 3.0**, -1.24(41) |
| SU(2), `D` at `S = 16` only, step taken from `u3` | - | holds: +3.8(6), +4.1(6), +1.9(7) for starts at `u3` = 1.18, 1.35, 1.54; undecided later, where the cut decides |
| SU(2) heat kernel | holds at 2.3 to 2.7 | holds at 2.5, undecided at 2.7 |
| SU(2) twist cost, `S` = 4, 8, 16 | - | holds at 2.6 to 3.0, undecided at 2.4, 2.5 (added afterwards) |
| Higgs, `β = 2.7`, hopping 0.60 to 0.66 | holds | no data |
| **hopping 0.68** | starts like SU(2) (`log u3` +0.149), then **broken at S = 32**: -0.207(13) | **not determined**, see below |
| hopping 0.70, 0.8 | no start: `u3` already falls from 8 to 16. Also broken | no data |
| hopping 0.9 and 2 | no start; convexity itself holds | hopping 2: broken |
| U(1), three photons | no start; convexity holds or is undecided | broken everywhere, by lattice effects only |
| O(3), O(4) in 2D, from `L = 8` | length ratio: never broken | 7 hold, 1 undecided, 1 broken (O(3), `k = 1.0`, 2.3σ, in the tail) |
| O(2) in 2D | never broken | 4 broken from `L = 4`, none from `L = 8` |

- **The failure at `β = 3.0` is a lattice effect, I believe.** NW's weak-coupling expansion predicts it at this size. The matched row avoids it, but it interpolates the same data, and its error on the step (5%) was assigned by hand.
- **`D` for hopping 0.68.** Read from `u3` with the SU(2) curve: 8.6, 8.8 at `S` = 16, 32. With the photon formula: 6.6, 6.5. If the theory passes from the first to the second between 16 and 32, `D` breaks the rule only at 64.
- **A photon does not break concavity in the continuum.** Its coupling is constant, which is equality. What fails for it is the start, the drop.
- Log-concavity gives the same verdicts for SU(2) and holds in every spin case from `L = 8` that has power. It is the better form in the tail.

## 3. The search [computed]

Rules "drop at `(2S, 4S)` at least `ρ` times the drop at `(S, 2S)`" and "drop above a line in the value", for `u2, u3, u4`, two Creutz ratios, two Polyakov moments, `D`, seven coordinates each, and pairs of logarithms.

| tried | hold on all SU(2) data | and bounded doublings | and stop every control tested | with data for every control |
|---|---|---|---|---|
| 2,464 | 1,765 | 977 | 548 | 288 |

Placebo (Wilson against heat kernel): 0. Permuted labels: 0.00 on average in 20 trials.

**This selects nothing.** All controls but one never start to descend, so any measure of descent rejects them. Only hopping 0.68 has a start. 204 rules stop it at the step, 225 already at the start, and for 119 (those with `D`) it has no data. They are one rule in many coordinates: the running does not slow down.
The simplest are `log u3` convex and `log` of either Creutz ratio convex.

## 4. Why there is no proof of this kind

**Filter.** `Syl.SymSpec`: symmetric in the four sides, and in each direction a sum of powers. Three models, each built from SU(2)'s own partition function `Z`:

| Model | What it does | Status |
|---|---|---|
| `Z + λ^V`: one more state with energy proportional to the volume | while `Z ≥ K λ^V` all defects agree with SU(2) up to `2/K`. Once `Z ≈ λ^V`, `D` stops at `log 2` | [Lean] `shadow_window`, `shadow_limit` |
| `2 Z`: two vacua | the **same drops at every scale**, `D` never below `log 2` | [Lean] `double_window` |
| `Z` times the field `W` | drops shifted slightly, `D` never below 0.166; no second vacuum | [paper], from `permitted_add` and `Threshold.md` |

So if a rule accepts SU(2) with a margin at `k` scales, it accepts a theory that stops, for every `k` [Lean, `no_rule`]. Its hypothesis, that `Z/λ^V` is large at the scales seen and tends to 1 later, is what SU(2) satisfies if it has a gap [paper]; it is not proved for SU(2).
An explicit family without any hypothesis violates the cut rule [Lean, `cut_concave_not_spectral`]. No linear program was needed.

**Which box inequality would give it?** Without the cut, the rule is one linear inequality between six values of `log Z`, with sides `L` to `8L`:
`2z(L,2L,2L,2L) - z((2L)⁴) - 4z(2L,4L,4L,4L) + 2z((4L)⁴) + 2z(4L,8L,8L,8L) - z((8L)⁴) ≤ 0`. It is kept by products. But alone it forbids descent (section 1). The content is in the cut, and that is what products and extra vacua break.

**The extra statement.** In a continuum limit with one coupling, `D(2L) = σ(D(L))` for one function `σ` (if `D` falls with `L`). Then the rule says exactly: *the drop `D - σ(D)` does not shrink as `D` falls* [paper].
- This is a statement at one scale, on the running of the coupling. The rule does not carry information upward; it assumes the monotonicity that would.
- Second derivatives in the coupling give the same. By `drop_eq` (`AN.md`) a drop is coupling shift times action excess, and nothing fixes the sign of the change of the shift.
- Unique vacuum as extra input removes the first two models, but not `Z` times `W`, nor the Higgs theory.

## 5. Kill tests

For the statement "one drop, and cut-off concavity from there on". It passes, as in `NW.md`. For a **proof** the last column decides.

| Theory | Step that fails | Could a structural proof see it? |
|---|---|---|
| U(1) | the start (no drop in the continuum) | - |
| Z2, large `β` | the drop, or concavity [read] | - |
| SU(2) in 5D | the start: `D` grows [read] | - |
| Conformal window | concavity: the drop shrinks to 0 [paper] | no |
| **Higgs near its transition** | concavity, `S = 32` in `u3` [computed] | **no**: it is a pure SU(2) theory with extra loops [read, `EN.md`, `CL.md`] |
| **Stacked theories** | concavity, when the first one ends: `β` = 2.5 with 3.0 gives 19.7, 10.0, 7.8 [computed] | **no**: `concave_not_add` |
| Nonlinear actions | concavity, at the bulk transition [paper]; not in the data at three scales | no |
| Field `W` | concavity: 0.376, 0.245, 0.180, 0.169 [read] | no |

A bound `D ≤ U` at the start makes stacks harmless as long as the second theory is still weakly coupled, since then its own `D` is above `U` [paper]. That is weaker than concavity, but it is `Descent` of `BH.md` again.

## 6. Limits

- Few triples: seven couplings of SU(2) Wilson and five of the heat kernel reach `S = 32`, and three of these have already ended at `S = 16`. All SU(2) starts have `u3 ≥ 0.9`; nothing tests weaker coupling at three scales.
- `D` at `S = 32` is read off a curve, not measured. `D` at `S = 16`, `β = 2.35` is set to 0 in SB, so the tail below 0.05 is input.
- Errors are treated as independent. No new Monte Carlo was run. No literature was searched.

**Do not fund this lens further.** Reusable: `no_rule`. *A proposed argument from finitely many scales must name the step that fails for `Z + λ^V` and for `2 Z`.*

**Files.** `YangMills/TrackMS/Shadow.lean` (checked alone with `lake env lean`: no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`; no full build).
`YangMills/TrackMS/num/`: `plan.txt`, `ms.rs`, `ms.txt` (all results), `extra.py`, `extra.txt`.
