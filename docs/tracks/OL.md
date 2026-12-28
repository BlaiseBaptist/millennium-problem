# Track OL: what does the best lift cost?

2026-12-28. Labels: [Lean], [paper] argued here, [computed] Monte Carlo, [guess]. The mass gap is not proved.

## 1. Verdict

1. **Part (i) of the lemma in `RM.md`, read with mean responses, is the wrong place to look.** With local frames it costs nothing at large `N` in pure SU(2) and in the Higgs theory alike [computed; a paper argument says why]. It cannot be the step that fails for a Higgs field.
2. **A sharper version, (i'), does separate the two.** It asks the same of the slow curl on *smeared* links. The best cost falls with `N` for pure SU(2) and grows like `m²N²` across the Higgs direction [computed]. So the Higgs test has a named failing step.
3. **This is not progress towards the clause.** (i') says that slow coloured gluons have no mass term. That is the open question ("pure SU(2) does not make its own Higgs phase"), measured only where asymptotic freedom already predicts it. The conformal window should pass (i') too [paper].
4. Parts (ii) to (iv) are untouched. Even all four parts price centre flux only, not neutral states, so they would not give `ClassSeed`.

## 2. The best lift is a variance [Lean]

`S(V)` is the score of a vector field `V`, `g` a slow observable with mean zero. Integration by parts [paper] gives mean response of `g` to `V` = `⟨S(V) g⟩`. Hence

`inf { ⟨S(V)²⟩ : mean response r } = r² / Var(g)`.

| Theorem (`YangMills/TrackOL/`) | Content |
|---|---|
| `best_lift` (`BestLift.lean`) | the formula, if only constants have zero response to every field |
| `bounded_cost_iff` | cost at most `C F` (up to any `δ > 0`) exactly if `r² ≤ C F Var(g)` |
| `cost_ge_dual` | every test function bounds the cost from below |
| `lifts_of_variance` (`AllLifts.lean`) | all slow fields at once: if `Var(∑ u_p O_p) ≥ c‖u‖²`, any prescribed `w` is a response at cost at most `‖w‖²/c`, up to any `δ > 0` |

These are statements about a Hilbert space and a linear map `S`. That gauge theory satisfies the hypotheses is [paper].
So the question becomes: **is the variance of the slow curl at least a constant times its free value?**

**Why the bare version is empty** [paper]. Take `O_p = a·vec U_p` with a frame made from nearby plaquettes. Given the other links, one link keeps a density bounded above and below, by numbers that depend on `β` (and `κ`) only. So
`Var(∑ u_p O_p) ≥ c(β, κ)‖u‖²` in every such theory. The bound counts short-distance noise, not slow rotations, and says nothing about the commutators needed in (ii).

## 3. Set-up and criteria

- `K1` = smallest cost with tree-level response, in units of the flat cost. `g` = covariant curl at momentum `2π/N`, links flowed to radius `N/4`, frame = three lowest modes of the adjoint Laplacian.
- Colour directions 1 to 3 are sorted the same way in every theory, on half of the waves, and measured on the other half. No use of the Higgs field.
- Six chains, 24 jackknife blocks. Criteria A to F were written after smoke tests at `N = 4`; G and H later, as marked in `num/criteria.txt`.

## 4. Results [computed]

`K1`, costliest colour direction:

| Theory | `N = 4` | 6 | 8 | 12 |
|---|---|---|---|---|
| SU(2), `β = 2.4` | 0.789(5) | | 0.494(8) | 0.394(9) |
| SU(2), `β = 2.6` | 0.806(6) | 0.636(8) | 0.548(9) | 0.458(12) |
| SU(2), `β = 3.0` | 0.817(6) | 0.691(8) | 0.620(10) | 0.567(10) |
| Higgs, `β = 2.6`, `κ = 1.5` | 1.245(13) | 1.488(21) | 2.052(40) | 3.688(97) |
| Higgs, `β = 3.0`, `κ = 1.5` | 1.251(12) | 1.506(16) | 1.962(34) | 3.522(95) |
| U(1), `β = 2.0` | 0.871(5) | 0.862(8) | 0.845(12) | 0.834(20) |

In the Higgs theory two of the three directions grow and one falls (0.65 at `N = 12`, `β = 2.6`). A commutator needs two directions, so one always pays. Measured across the Higgs field, `K1` at `β = 2.6` is
1.39, 1.70, 2.28, 3.94 and, in a separate run, 6.37(15) at `N = 16`. A line in `1/p²` through `N = 6, 8, 12` gives 6.26 there. The line was chosen after seeing the data; including `N = 4` it fits badly.

| Criterion | Result | Verdict |
|---|---|---|
| A pure SU(2) bounded: `K1(12)/K1(4) ≤ 1.25` | 0.57 and 0.69 | pass |
| B Higgs grows: ratio 12/4 `≥ 2`, 12/8 `≥ 1.4` | 2.96 and 1.80 | pass |
| C U(1) bounded, all `≤ 1.1` | at most 0.87 | pass |
| D autocorrelation of the slow variance `≤ 1.5` measurements | at most 1.00 | pass |
| E explicit lift within 1.25 of the best, `N = 8` | 2.13 (`β = 2.4`), 1.76 (2.6) | **fail** |
| F one-loop drop of `K1` from 4 to 12 (not a criterion) | expected 0.16, 0.14; found 0.35, 0.26 | right sign, about twice as large |
| G second-order cost forced: `R4(12) ≥ 1.2` and rising | 1.02(2) at 2.6, 0.96(2) at 3.0; flat | none forced |
| H local frames, no smearing: change `≤ 10%` from 6 to 12, bounded | bounded, but falls by 3.7 in both theories | **fails as written** |

- **E.** Five trial types (plain shift, first-order lift, the same with a mass, two variants), fitted on half of the chains and measured on the other half. Cost at `N = 8`: 1.06(4), 0.96(2), 0.94(2) at `β = 2.4, 2.6, 3.0`. The plain shift costs 1.40, 1.28, 1.21.
  So explicit lifts near the flat cost exist at `N = 8`; the exact optimum (0.50, 0.55, 0.62) was not reached. Larger `N` was not tried.
- **H.** I expected a constant. `K1` for `a × b` falls like `1/N²`: 0.360, 0.213, 0.097, 0.052 (Higgs, `N = 6` to 16) and 0.330, 0.193, 0.090 (SU(2), to 12). The noise grows with `‖f‖²`, the flat cost only with `‖curl f‖²`.
  This is stronger than the claim in section 2 and confirms its point: no separation.
- **G** is a lower bound from one family of test functions, at most three momentum shells, pure SU(2) only. It does not show the `(log N)²` growth that `RM.md` expects, and it does not exclude it.

## 5. The sharpened lemma and the kill tests

**(i') [open].** For every `β` there is `c(β) > 0` such that for all `N` and all scales up to `N`, the slow curl on links smeared to that scale has variance at least `c(β)` times its free value, in **every** colour direction.

| Test | Step that fails |
|---|---|
| SU(2) with an adjoint Higgs field | (i'), across the Higgs direction [computed at one `κ`, `N ≤ 16`] |
| U(1) | (i') holds; the commutator in (ii) is zero |
| Z₂ | no vector fields |
| SU(2) in 5D | the gain in (ii) has no logarithm [paper] |
| Stacked theories | none; flux decays in each factor. Not a kill for a flux statement |
| Nonlinear actions | none known; `c` may depend on the action. Not a kill for flux |
| Conformal window | **(i') should hold**, since the coupling stops at a finite value. (iii) must fail there, and nobody has shown how [paper] |
| `W` of `Threshold.md` | it has no links, so nothing applies |

**Why I would stop here.** `K1` behaves like the ratio of the coupling at scale `N` to the bare one, so its fall is asymptotic freedom. Proving (i') for all `N` at fixed `β` means excluding a dynamical gluon mass in this frame: infrared control again.
And the whole weight of the conformal window rests on (iii), for which there is no idea.

## 6. Not checked

- The integration by parts, the density bound and the kill tests marked [paper] are not formalized.
- Boxes well beyond the confinement length. From memory, `N = 12` is near it at `β = 2.6` and below it only at `β = 3.0`.
- One `κ`. That this is a true photon phase on all boxes is still [guess], as in `RM.md`.
- Only axis momenta and one wave per box for `K1`; mixed scales were not tested. The frame moves with the field, and the mean response was measured (0.97 to 1.09 times tree level, Higgs across included), except in test H, where tree level was assumed.
- Lean: both files with `lake env lean`; axioms `propext`, `Classical.choice`, `Quot.sound`. `scripts/audit` and a full build were not run.

Code and outputs: `YangMills/TrackOL/num/` (`ol.rs`, `criteria.txt`, `out.txt`, `lifts.txt`, `local.txt`). The modes `4` and `5` were added to `ol.rs` after the main runs had started; the rest was not changed.

Credit: rotation inequality, OpenAI and D. Z. Liu; lemma and first lift, Track RM; Higgs test as a gauge theory, Track EN.
