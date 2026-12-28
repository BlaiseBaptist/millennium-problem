# Track SB: the search of Track SI on real 4D lattices

2026-12-28. Labels: [computed], [paper] argued here, [read], [guess]. Evidence only. **The mass gap is not proved.** No Lean was written, because nothing survived that needs it.

## 1. Verdict: no new inequality; a reusable data table

- **167,496 fixed forms and 200 genetic runs give no candidate.** Rules that separate SU(2) from the photon theories are common (4,407 on the training half). After the kill tests, what is left is the running of the coupling inside one box, that is, descent in other words, plus five rules that fail on closer inspection (section 4).
- **The reason is visible in the data.** SU(2) with an adjoint Higgs field close to its transition looks like pure SU(2) in a small box and is a photon theory in a larger one [computed]:

| flow coupling `u3` at S = | 8 | 16 | 32 |
|---|---|---|---|
| pure SU(2), `β = 2.8` | 1.113(2) | 1.623(7) | 3.73(6) |
| Higgs, `β = 2.7`, hopping 0.66 | 1.200(1) | 1.858(9) | 4.98(8) |
| Higgs, `β = 2.7`, hopping 0.68 | 1.105(1) | 1.283(5) | **1.211(13)** |
| Higgs, `β = 2.7`, hopping 0.70 | 0.992(2) | 0.924(3) | 0.659(8) |

At S = 8 the first and third rows differ by 5% (rms over seven observables). This is the swap of `SI.md` on a real lattice, and the SU(2) action that `closed_class` says must exist (`EN.md`: this theory is pure SU(2) with extra loops). The third row at S = 32 is one lattice; the fall is 5 errors.

## 2. The data

`S` is the side of the full box `S⁴` (`S = 4L` of the clause); the half box is `(S/2) × S³`. `D = 2 log Z(half) - log Z(full)`, integrated in `β`.

| System | Couplings | S | D |
|---|---|---|---|
| SU(2) Wilson | 1.0 to 3.0; 4 to 24 for weak coupling | 4, 8, 16, 32 | direct at 4, 8, 16; twist cost too |
| SU(2) heat kernel | 0.8 to 2.7 | 4, 8, 16, 32 | direct at 4, 8 |
| U(1) | 0.6 to 3; 6 to 24 | 4 to 32; 64 at three couplings | direct at 4, 8; from the flow coupling above |
| SU(2) + adjoint Higgs | hopping 2, and a scan 0.4 to 1.2 | 4 to 32 | direct at 4; from the flow coupling above |
| Z2; `exp(β((1+t)/2)⁸)` | both sides of the transition | 4, 8, 16 | derivative only |

Also: flow coupling at five scales, Creutz ratios, Polyakov moments, charge, action variance, plaquettes. `features.csv` has one row per system, coupling and S. Column `D_derived` = 1 marks a D that was not integrated. In the names, `hig0.68` is hopping 0.68, `higgs` is hopping 2, `u1^3` is three photons, computed from U(1).

| SU(2) Wilson, `β` | 2.3 | 2.4 | 2.5 | 2.6 | 2.7 | 2.8 | 3.0 |
|---|---|---|---|---|---|---|---|
| D, S = 8 | 1.70(4) | 6.39(4) | 8.70(4) | 9.53(4) | 10.03(4) | 10.42(4) | 11.03(4) |
| D, S = 16 | 0 (input) | 0.05(5) | 1.24(9) | 5.34(11) | 7.31(12) | 8.05(12) | 8.80(13) |

- **U(1) becomes a working control at S = 16 → 32.** From 8 to 16 its D falls by 0.5 to 1.1, a lattice effect, as `SI.md` predicted. From 16 to 32 its `u3` is flat within 3% for `β ≥ 1.3`, while SU(2) at `β = 3` rises by 49%. So 64⁴ is not needed if one uses the flow coupling.
- **Not affordable:** D by integration at S = 32. The pilot gave an error about 8 times that at S = 16 for the same time. Plaquette correlators at S/2 had no signal.

**Checks** [computed]. Exact 2D tori for the five pure gauge weights, within 2 errors. An independent scalar code in double precision on `4⁴` (all six theories) and `4³ × 2` (four). U(1) at `β = 3`: D integrated through the transition is 11.93(1) and 9.66(7) at S = 4, 8; the weak-coupling formula gives 11.94 and 9.57.

## 3. The search

Features at one scale: `u2, u3, u4` (flow coupling at `√(8t)/S` = 0.2, 0.3, 0.4), Creutz ratios `X, Y`, Polyakov moments `L, B`, charge, a correlator ratio, `u3` of the half box over the full box, D, plaquette, action variance `C`, `β`. The twist cost and `β ∂D/∂β` dropped out: they are missing at some training points.

| Stage | fixed forms | genetic |
|---|---|---|
| tried | 167,496 | 200 runs of 20,000 |
| separate on the training half | 4,407 | 194 kept |
| of these, hold on the other half (heat kernel, other couplings, S = 32 and 64) | 3,236 | 182 |
| of these, reject three photons | 535 | 23 |
| of these, reject the Higgs scan where the next doubling does not descend | 99 | 9 |
| pass both, and reject U(1) at `β` up to 24 | **23** | **0** |

**Chance.** Wilson against heat kernel: 2 in each direction. Labels permuted over curves: mean 3.6 of 167,496 in 20 trials. So the separation is real. It just says nothing about descent; most rules count generators.

**What was changed after seeing data** (all in `plan.txt`, dated):
1. My test "implies descent" was empty: a rule that separates the labels accepts only SU(2) points, and those descend. All 3,236 passed. Tests with new theories replaced it.
2. My first Higgs test was too strict and left no survivor. It rejected rules for being right about the next step. The corrected test revived some.
3. As a control, descent itself (`log u3(2S)/u3(S) ≥ c`) went through the same stages. It passes all but SU(2) at `β ≥ 4`, where the running is slow. So that test is not used to kill.

## 4. The 23 that remain

- **18 contain two flow couplings.** The simplest is `u4/u3 ≥ 1.15`: the coupling grows between two scales inside one box. Over all theories `log(u4/u3)` follows the change of `log u3` per doubling with R² = 0.93. By criterion (4) this is the shift of the coupling in disguise. It can be written at one scale, but no step of a proof is behind it.
- **1 is noise:** `-X - 2 log L - 2B ≥ -1.16` accepts two points that do not descend, at its central value.
- **4 contain the action variance `C`,** a bare quantity. They reject the Higgs theory near its transition only because `C` is raised there (1.29(4)). In a continuum limit `C` tends to 3/4 [paper; 0.75 measured at `β = 24`]. With that value all four accept hopping 0.68 at S = 16, where descent has stopped. They also fail for SU(2) at `β ≥ 6`, S = 8.

**General reason** [paper]. In a fixed box every observable is continuous in the hopping. So a strict inequality that holds just below the transition also holds just above it. Applied at one scale only, it cannot promise the next steps. It would have to hold at every scale, and showing that is the problem itself.

## 5. Kill tests

| Test | Status |
|---|---|
| U(1); SU(2) with Higgs field; three photons | in the data; used |
| Z2, nonlinear action | in the data, not used to judge rules: Z2 has no flow, and the nonlinear action was run far from its transition |
| SU(2) in 5D, conformal window, stacked theories, field `W` | **not simulated** |

## 6. Limits

- Power: a rule had to have a gap of 5% of its spread; features have errors of 0.1% to a few percent, `q` and the correlator much more. A rule with other features (Hessian of a blocked action, vortex densities) was not tested.
- D at S = 16 is set to 0(0.03) at `β = 2.35`, supported by D = 0.04(2) at S = 8 at about the same physical size. D of SU(2) at S = 32 is read off the S = 16 curve.
- The Higgs D at S = 8 crosses a first-order jump and is not used. Its flow-based D assumes one free photon.
- Single precision on the GPU; the comparison with exact values bounds the effect at about 10⁻⁵ in the plaquette.
- About 6.0 hours of GPU jobs, including 24 minutes paused because the CPU was above 90 C. A bug in my loop kernel hung the compute queue of the card once at 12:12; the driver reset it and the desktop session went on. An error in the heat-kernel derivative was found and those jobs were repeated.
- No literature was searched.

**Do not fund this lens further.** Reusable: the table, the simulator, and the near-critical Higgs theory as a cheap numerical kill test: *a proposed one-scale criterion must reject hopping 0.68, `β = 2.7`, S = 16.*

**Files**, `YangMills/TrackSB/num/` (2.9 MB): `plan.txt`; `sb.comp`, `src/`, `mkjobs.sh`, `jobs*.txt`, `go.sh` (simulation); `data.csv` (all averages), `defects.csv`, `features.csv`; `ana.rs`, `search.txt`, `search1.txt` (first full search), `five.py`; checks `ref.rs`, `ref.txt`, `check.csv`, `exact2d.py`.
