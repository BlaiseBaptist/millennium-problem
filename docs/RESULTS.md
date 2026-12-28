# What is proved, what is conditional, what is open

As of 2026-12-28. **The mass gap is not proved**, neither on the lattice at all couplings nor in the
continuum.

Paths `Track…` are under `YangMills/`. Paths `MassGap/…` are under
`/Users/blaise/.t3/worktrees/millennium-problem/ym-cloud/yang-mills/`, where `Main.lean:7` still has a
deliberate `sorry` for the final goal. Coupling: `β = 4/g²`, action `β Σ_p (1 - ½ Re tr U_p)`. "Strong
coupling" is small `β`; the continuum limit is `β → ∞`.

The **defect** is `D(β,L) = 2 log Z(L × (2L)³) - log Z((2L)⁴)`. A **seed** is `D(β,L) ≤ 0.058` at one
`L ≥ 256` (`Target.lean:30`).

- **T2**: a seed at every `β ≥ 0` for SU(2) (`Target.lean:38`).
- **T3**: for large `β`, a seed at a length bounded in physical units (`Target.lean:48`).

T3 speaks only of large `β`, so it does not give T2.

## 1. Proved with no hypothesis

"No hypothesis" means Lean reports only `propext`, `Classical.choice` and `Quot.sound`.

**The main lattice result**
- For SU(2) and `0 ≤ β < 1/3`, one `m > 0` is a gap of the transfer operator on every periodic slice
  `(ℤ/n)³`: `TrackBJ/Match.lean:209`. All definitions in the statement are written from Mathlib in
  `TrackBJ/Defs.lean`. No value of `m` is given. The lattice spacing is fixed; no infinite-volume or
  continuum limit is taken.
- The seed behind it: `TrackCA/Seed.lean:51`. For every gauge group, `β < artanh(1/12) ≈ 0.0835`:
  `TrackC/StrongCoupling.lean:69`.
- The vendored partition function is the usual SU(2) one: `TrackBJ/Match.lean:83`.

**From one box to all volumes, every gauge group, every `β ≥ 0`** (the seed is a hypothesis)
- A seed at `L` makes the defect decay exponentially at larger scales: `TrackA/Purity.lean:58`.
- It gives the gap `1/(200 L)` for `n ≥ 2200 L`, and one positive gap for all `n`:
  `TrackA/Gap.lean:131`, `:161`.

**Limits on possible proofs**
- At fixed `L ≥ 2` the SU(2) defect tends to infinity with `β`, so `L` must grow: `TrackE/SU2.lean:129`.
- ℤ₂ has no seed at any `L` for `β ≥ 1`: `TrackBF/Seed.lean:244`. So T2 is false for general groups
  (`TrackBF/Control.lean:26`), and a proof must use a property that ℤ₂ lacks.
- The structural facts collected in `WilsonLike` do not imply T2, nor T3 from T2: `TrackJ/Main.lean:20`, `:31`.

**Other**
- Large plaquettes are exponentially rare for `β ≥ 1` on even tori: `TrackBI/LargeField.lean:120`.
- `D ≤ C L³ + 36 L² log β` for SU(2), `β ≥ 1`: `TrackBI/Defect.lean:135`. Far from what T3 needs.
- In the hierarchical model, not the real theory, SU(2) reaches strong coupling in a number of steps
  linear in `β`, and U(1) does not: `TrackBE/Linear.lean:104`, `TrackBE/Slow.lean:242`.

**Continuum side**
- If a box of fixed physical size passes along a Wilson family with `ConstructionLaws`, the continuum
  theory has a mass gap: `boxTransferWithLaws` in `MassGap/AssemblyAll.lean`. The passing box is a
  hypothesis.
- Euclidean correlations are matrix elements of `exp(-sH)`: `MassGap/SpectrumM.lean:293`. It was an
  assumption in `TransferMain.lean` and is now a theorem.
- The box test there is `D ≤ 0.058` here: `MassGap/AssemblySU2.lean:45`.

## 2. Conditional

Each line is a proved implication. The hypotheses are not proved.

| Conclusion | Hypotheses | Where |
|---|---|---|
| Gap uniform in volume at every `β` | T2 | `TrackA/Gap.lean:185` |
| Gap at least `c / twoLoopLength β` on large slices | T3 | `TrackA/Gap.lean:192` |
| T3 | `UV` (the defect falls to some bound `U` by the physical scale) and `Descent` (from `U`, the seed is boundedly many doublings away) | `TrackBH/Ladder.lean:135` |
| T2 | `TwistOnset` and `NeutralGap` | `TrackBF/VortexDouble.lean:240` |
| T2 | complex zeros of `Z` stay away from each real interval | `TrackY/Propagation.lean:174` |
| T2 | a comparison with the decimation model | `TrackF/Comparison.lean:201` |
| T3 | a reference box, and closeness of blocked densities | `TrackG/Reduction.lean:127` |
| `UV` | `SplitH2`, about the averaging kernel | `TrackBI/UV.lean:86` |
| The continuum construction, without a gap | the published existence theorem, restated | `MassGap/Existence.lean:507` |
| Existence and mass gap for SU(2), in the form of `Goal.lean` | the published existence theorem, and `SeedAlongCouplings` for its families | `MassGap/AssemblySU2.lean:280` |
| The same | the published theorem, T3, and calibration of its couplings | `MassGap/AssemblySU2.lean:296` |
| The full goal, all connected simple groups | the published theorem; `SeedAlongCouplings` for simply connected groups; the lattice gap itself for the others | `yangMillsMassGap_of_seed` in `MassGap/AssemblyAll.lean` |
| `SeedAlongCouplings` | `UVAlong` and descent along the same couplings; the published source does not contain `UVAlong` as it stands (`MassGap/UVAlong.md`) | `seedAlongCouplings_of_uv_descent` in `MassGap/UVAlong.lean` |

Notes:
- The published existence theorem (OpenAI-YM-20261104) is a hypothesis. We have not built or checked it.
- `PlaquetteBound` (`TrackZ/Plaquette.lean:63`) is not progress towards T2: it is equivalent to T2
  (`TrackBD/Main.lean:128`).

## 3. Open

- T2 and T3 for SU(2), and the seed at any `β ≥ 1/3` in this project.
- `UV`, `Descent` (`TrackBH/Ladder.lean:40`, `:35`), `TwistOnset`, `NeutralGap`
  (`TrackBF/VortexDouble.lean:174`, `:178`), `SplitH2` (`TrackBI/UV.lean:53`).
- `SeedAlongCouplings` (`MassGap/AssemblyGap.lean:77`): boxes of bounded physical size pass at the
  construction's own couplings. This is the lattice problem that remains for SU(2).
- Calibration: the published clauses about the couplings do not give two-loop accuracy
  (`MassGap/Existence.lean:656`), so T3 alone does not reach the construction.
- Groups that are not simply connected (`MassGap/Goal.lean:60`), and the box test for other simple groups.
- The final goal itself (`MassGap/Goal.lean:31`).

The formal goal is weaker than Jaffe and Witten's text (`MassGap/Review.md`). The fields need not be all
local gauge-invariant ones, the trace field is not tied to `Tr F²`, the slope of the coupling is free
(`MassGap/ReviewTrivial.lean:36`), and there is no stress tensor.

## 4. Priority and credit

**No priority is claimed for the range `β < 1/3`.** Outside preprints claim more for SU(2): `β ≤ 0.8123`
and `0.419` (Rajabu), `0.6725` (Yan), `0.6246` (da Silva Junior), `0.56` (Kang). We have not checked them.
Links and status: `docs/tracks/CA.md`.

- One-box purity theorem: SYLforge.
- Lean transfer operator, Dobrushin comparison, purity proof and the vendored files in `vendor/seed-bridge`:
  José Cláudio da Silva Junior (MIT).
- The constant `1/4` behind `β < 1/3`, and the flow through the ball: H. T. Rajabu. The proof here differs.
- Continuum definitions, and the existence theorem used as a hypothesis: the OpenAI construction (Apache-2.0).
- Step scaling: Lüscher, Weisz and Wolff. Flux criterion: 't Hooft. Decimation: Migdal, Kadanoff, Tomboulis.
- Others are credited in `docs/tracks/`.

## 5. How this was checked

- On 2026-12-28 `scripts/audit` passed for TrackBJ (79 declarations), TrackCA (141), TrackA (52) and
  TrackBD (134). For other tracks this file relies on the audits recorded in `docs/PLAN.md`.
- On the continuum side the axioms of the theorems cited from `TransferMain`, `SpectrumM`, `Existence:507`,
  `Existence:656`, `AssemblySU2` and `Goal:84` were printed again: only the three standard ones.
- Tracks BB, BC and BG are partial and unaudited, and nothing here uses them.
