# Track GS: is the tuned step believable for every group?

2026-12-28. **The mass gap is not proved, and no case of the inequality is proved here.** Labels: [Lean], [paper] (argued here), [computed], [read], [guess].

## 1. Verdict

- **No group was found where the inequality fails.** Supported by a proxy, on small boxes, for SU(2), SU(3), SU(4) at `M = 5`. Without slack (`ζ = 4`) the proxy is against it for all three.
- **Groups that are not simply connected:** the old theorem does not ask them the periodic box test. It asks a second open statement, `LocalDecay`. That is now replaced by the tuned step on the simply connected cover [Lean].
- **Weak coupling is the same for every simple group**, once the width is measured in units of `lam` (section 3).
- **Open risk: SU(N), N ≥ 6.** A first-order bulk transition on the orbit would defeat every slack `M` at one step. A larger `L₀` can hide it. SU(5) shows none. N ≥ 6, G₂ and the other groups were not simulated.

## 2. What the theorem assumes

`yangMillsMassGapStrong_of_tunedStepAlong` (`TunedAlongGroups.lean:272`), per group **and per family**: `k₀, k₁, L₀ ≥ 2, R > 0, M > 0, δ ≤ 0.058`. `lam = c₀ · 2 oneLoop` is fixed (`N²/4` for SU(N)).

| Point | Finding |
|---|---|
| Which groups | The step is asked only if `g.image` is simply connected. Nothing false is asked of SO(3) |
| Other groups | `openDecay` is a second open hypothesis. So "the goal from the tuned step alone" was not true as stated |
| Faithful representations | All are included, for example spin 3/2. Side maxima of the weight are suppressed like `e^(-cβ)`, and `β → ∞`. No fault found [paper] |
| `R` | Too small an `R` makes the oscillation bound bind and the weight fall too fast. The squared diameter is enough [paper]. `R` is free, so harmless |
| Constants per group | Right: the goal is one gap for each group. Nothing uniform in `N` is needed |
| Widths tested | `drop → log 2` by the published slope, so the last widths converge to a fixed sequence, set by `R`, `L₀`, `M` [paper, checked numerically]. `RT.md` section 2 ("every offset") holds for `TunedStep`, not for `TunedStepAlong(G)` |

**Repair** [Lean], `MassGap/TunedCover.lean`: `yangMillsMassGapStrong_of_tunedSteps`. Hypotheses: `PublishedWithPowers` (as in `CoverSeedMain.lean`), the old step for simply connected groups, and `TunedStepCover` for the others.
- `TunedStepCover` has the same inequality for the weights on the cover, plus one first step: the defect of the flux class zero of the family, with its `3 log |A|`, against the first tuned weight on the cover. It gives `ClassSeed` (`seed_of_tunedStepCover`).
- The cover starts at the coupling `ρβ + c`. Take `c` large and positive: it pays for the different lattice action (order `1/κ`) and for other flux classes in small boxes (order `κ^(-3/2)` or less) [paper].
- The first step compares two lattice actions. It is a new demand, not tested here.

## 3. Weak coupling

Let `k = κ/lam`.
- **Isotropy.** The Hessian of `log f` at 1 is an invariant form, so it is isotropic for a simple group (Schur) [paper]. The width over all points and all directions tried is attained at 1, for SU(2), SU(3), SU(4) [computed]. So `Wide` stays sharp in rank 2 and 3.
- **Drop.** For the heat kernel `log f = -|X|²/4t + Σ_(α>0) α(X)²/24 + …`, and `Σ α(X)²` is proportional to the one-loop coefficient. So `κ = κ_∞ - lam/3` and the plain drop is `1/4` in `k` for **every** simple group,
  against `0.2575` in the true theory [paper].
- **Exact orbits** (`orbit.rs`, Fourier transform on the torus): from `k = 1.6` to 2.4 the plain step gives the same `k'` for SU(2), SU(3), SU(4) to `3·10⁻⁵`, and the power `ζ` agrees. SU(5) agrees at `k = 1.6` to 1.8.
- **The orbit is the heat kernel** of the same width, up to 0.3% of the fluctuation of `log f`, already at `k = 1.3` (N = 2, 3, 4; `hk.txt`). So the inequality is in effect a statement about heat-kernel lattice gauge theory.
- **Fixed box, `β → ∞`:** `D = (dim G/2) log κ + h(L)`; the lattice errors are `dim G / 3` times those of SU(2), with the good sign [paper, from `TD.md`].

So the margin is the same function of `k` for all groups. The group enters only through the true length, from three loops on.

## 4. Crossover

**Proxy.** `Q = <|P|²>²/<|P|⁴>` on the box `L × (2L)³`, `P` the Polyakov loop along `L`. `Q = 0.75` fixes `k_L`; `k_2L - k_L` is the true change for one doubling. Criteria: `num/CRITERIA.txt`, written first; its changes are logged there.
Error = `2σ + sys`. "Least M" is the slack at which the tuned step lands on `k_L`.

| Group | L → 2L | `k_2L` | true change of `k` | least M | plain step | M = 5 |
|---|---|---|---|---|---|---|
| SU(2) | 2 → 4 | 1.825 | 0.378(33) | -2.2(5) | supported | supported |
| SU(2) | 3 → 6 | 1.969 | 0.264(46) | 0.3(16) | undecided | supported |
| SU(2) | 4 → 8 | 2.045 | 0.220(25) | 2.4(14) | refuted | supported |
| SU(3) | 2 → 4 | 1.791 | 0.305(16) | -0.8(4) | supported | supported |
| SU(3) | 3 → 6 | 1.925 | 0.229(24) | 1.8(11) | refuted, just | supported |
| SU(3) | 4 → 8 | 2.007 | 0.216(21) | 2.5(13) | refuted | supported |
| SU(4) | 2 → 4 | 1.772 | 0.261(15) | 0.4(5) | undecided | supported |
| SU(4) | 3 → 6 | 1.911 | 0.217(15) | 2.3(8) | refuted | supported |

Two loops predict 0.272 to 0.274. The SU(2) control agrees with `RT.md` (1.2 to 1.7 at `κ = 2.25`).

- **Least M against N.** It grows, and more slowly at larger N. A line in `1/N²` gives about 3 at `N = ∞` for 3 → 6 [guess].
- **Least M against L.** It grows too, for every group. These boxes do not bound it; larger ones are the open question of `TN.md`. `M` is free and costs a factor `e^(3M)` in the box.

**Bulk transition.**
- With the Wilson weight it is first order from N = 5 (weakly) and strong from N = 6. For SU(8) its hysteresis covers the couplings where the deconfinement length is 5 and 6 spacings [read, [hep-lat/0502003](https://arxiv.org/abs/hep-lat/0502003), section 10, table 16].
- SU(5) on `6⁴`, hot against cold start [computed]: Wilson at `β = 16.655` differs by 0.039 in the plaquette. The orbit weight differs by at most 0.0014 (under 3σ) at `k = 1.6` to 1.8. **The orbit avoids the transition at N = 5.**
- Reason [paper]: against Wilson at equal width, the heat kernel has a negative adjoint coupling, which leads away from the transition.
- **If there is one at larger N:** the length jumps by a factor `J` at a fixed width. If `J > 2`, no slack helps at the step that crosses it. The inequality then survives only if `D(f, 2L₀) ≤ δ` just above the jump, so `L₀` must be some
  multiple of the length there. At coexistence `D` is about `log 2` in a window of relative size `1/L⁴`; `R` moves the widths off it [paper].

## 5. Which groups

| Group | Tuned step |
|---|---|
| SU(2), SU(3), SU(4) | plausible, `M ≥ 5` |
| SU(5) | plausible; no bulk transition seen, lengths not measured |
| SU(N), N ≥ 6 | plausible at weak coupling; crossover untested; `L₀` may have to grow |
| Sp(n), Spin(n), exceptional | plausible at weak coupling; crossover untested. For G₂, F₄, E₈ no flux states enter |
| Not simply connected | false for the periodic torus (expected, `OtherGroups.md`); use the cover |

## 6. Faults, limits, files

- **Void runs.** The first weights for N = 4, 5, 6 had false maxima, since the fit saw only points near 1. All those rows are in `num/discarded/`; the prediction that used them is marked void in `CRITERIA.txt`. The table uses weights checked by `fitcheck.py`.
- **The estimator was changed after most SU(2) and SU(3) rows were seen**, because the first fit failed (χ²/dof up to 7.6). The old fit gives the same verdict at `M = 5` wherever it works.
- Boxes up to `8 × 16³`; a proxy for the length, not the defect; slack in the limit `β → ∞`; SU(5) uses the heat kernel for the orbit.
- Lean: `lake env lean` on the one file, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`. Not imported in `MassGap.lean`. No full build, no commit.
- `YangMills/TrackGS/num/`: `orbit.rs`, `mc.rs`, `hkfit.rs`, `an.py`, `fitcheck.py`; rows `rowsB,C,D,F,G.csv`, `rowsBulk5.csv`; `result.txt`.

**Next.** SU(3) at 6 → 12, which decides the trend in `L`; then SU(6) and SU(8) with a third trace in the action, for the bulk transition.
