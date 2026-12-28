# Track GF: the gradient flow as an exact dynamical system

2026-12-28. Labels: [Lean], [paper] (argued here, not formalized), [computed], [read] (in our notes), [memory], [guess]. **The mass gap is not proved.** No Lean was written, because nothing survived that needs it.

## 1. Verdict: dead, at both ends

1. **A large flow coupling does not imply the clause or its flux half** (section 2). `G` adds over independent parts, so it is large if *one* part is strong. The defect adds too, but it is small only if *all* parts are gapped.
2. **The flow identities do not give `G' > 0`** (sections 3, 4). They hold for every starting law. The commutator term does have a good sign in the runs, but it has the same sign in the Higgs phase, where the inequality fails.

One correction to the brief: the dissipation at `t = 0` is an exact *relation* to the mean plaquette `E(0)`. In 4D `E(0)` is not a number of the one-plaquette weight.

**Setting.** `S = Σ (1 - ½tr U_p)`, `dU/dt = -∇S`, unit quaternion metric, weight `exp(-βS)`, `β = 4/g²`, `V` sites, `E = ⟨S(U_t)⟩/V`, `G = t²E`. Then `d log G/d log t = 2 - R` with `R = t⟨|∇S|²⟩/⟨S⟩`. For the free field `R = 2` and
`G = 9/(128π²β)`. One loop: `2 - R = (22/3) g²/(16π²) = 0.0464 g²`.

## 2. From `G` to the clause: fatal

| Theory | `G` | Box test |
|---|---|---|
| **SU(2) times a free photon**, or two SU(2) factors with far apart scales, flow of the total action | `G = G₁ + G₂`. It passes any level, and grows, because of the first factor | `D = D₁ + D₂`: fails, both halves, at the scale where `G` is large [paper, exact] |
| **SU(2) with one adjoint Higgs field, photon phase** | small instantons give a topological susceptibility `χ > 0`. The flow keeps `χ`, and `\|q\| ≤` action density`/8π²`. So `t² ⟨(action density)²⟩^(1/2) ≥ c √χ t`, which has no bound | fails: massless photon, finite flux cost [paper, rough; the phase at finite hopping is a guess, as in `EN.md`] |
| N = 2 supersymmetric SU(2) near its monopole point | the photon's own plateau is as high as one likes | fails [memory: Seiberg, Witten] |
| 3D U(1), side `O(β)` | the dimensionless coupling is large | photon light [read, `T3D.md`] |

- The first row kills every argument that does not use a simple group. The second is the version inside one simple group. It shows that a large `G` can come from leftover instantons, as the brief feared.
- **What is not killed.** "`G ≥ g₀` at `√(8t) = cL` implies `D ≤ 0.05`" for the pure Wilson theory alone. The 4D U(1) theory does not refute it for large `g₀`: its photon phase has a ceiling, about the value of SU(2) at `g² ≈ 0.9` [memory for the critical charge].
  But this says "strong coupling at one scale gives a gap". It is the infrared question again (`Start` in `Infrared.md`), now from the mean of one local quantity. I found no argument for it.

## 3. The exact hierarchy [paper]

`P` is the number of plaquettes, `ρ_t` the density of `U_t` for Haar measure, `W_t = -log ρ_t`, `g = ∇S`, `H` the Hessian.

| Identity | Remark |
|---|---|
| `V E' = -⟨\|g\|²⟩`, `V E'' = 2⟨g·Hg⟩` | every law |
| `ΔS = 12 (P - S)` | for U(1): `4 (P - S)`. The group enters only by counting generators |
| `⟨∇F·∇W_t⟩ = ⟨ΔF⟩`, and `∂_t W = ∇S·∇W - ΔS` | does not close for `t > 0` |
| `β ⟨\|g\|²⟩ = 12 (P - ⟨S⟩)` at `t = 0` | only here does the Wilson weight enter. It fixes `R ≈ 16 t` for `t ≪ 1`, the cutoff scale |
| `d/dt ∫ρ log ρ = 12 (P - ⟨S⟩)` | exact at all `t`. It gives only `E ≥ c·e^(-16t)`, since the shortest modes dominate |
| continuum: `\|D·F\|² = ½\|DF\|² + K`, `K = ⟨F_μν, [F_αμ, F_αν]⟩`, integrated | **the commutator enters already in `E'`**. For U(1), `K = 0` |
| continuum: `g·Hg = \|Dg\|² + 2⟨F_μν, [g_μ, g_ν]⟩` | same structure one order higher |

**No pointwise inequality** `t|g|² ≤ (2 - c) S` can hold. Every configuration is `U_t` of some start, since the flow can be run backwards on a finite torus. A plane wave of momentum `k` in a Cartan subgroup has `K = 0` and `R = 2k²t`, as large as one likes. So
the inequality must come from the law, and there the only Wilson input sits at the cutoff.

What is needed is `½ t⟨|DF|²⟩/⟨S⟩ ≤ 2 + (less than the gain from K)`. This is an upper bound on how much of the field sits at momentum above `1/√t`. **Nothing here bounds it.** The diamagnetic inequality has the wrong direction.

## 4. Check against one loop [computed]

`16⁴`, 48 configurations per run, criteria fixed first (`num/plan.txt`; box and times were changed once, after a smoke test on `6⁴`). `g²` is the flow coupling, `δ = R_free - R` on the same torus; `G' > 0` up to lattice errors means `δ > 0`.

| | `β = 10`, `t` = 2, 4 | `β = 6`, `t` = 2, 4 | `β = 2.5`, `t` = 2, 4 | **Higgs**, `β = 6`, hopping 3, `t` = 1, 2, 4 |
|---|---|---|---|---|
| `δ` | 0.064(9), 0.245(23) | 0.102(11), 0.275(24) | 0.884(15), 1.376(24) | **-0.281(6), -0.222(12), -0.135(20)** |
| `tK/E` | -0.0405(7), -0.0383(12) | -0.0853(14), -0.0847(25) | -1.29(3), -2.41(7) | **-0.0257(2), -0.0181(3), -0.0117(4)** |
| `-tK/(E g²)` | 0.081, 0.070 | 0.084, 0.074 | 0.082, 0.071 | 0.056, 0.047, 0.034 |

- **The sign is visible.** `K < 0` in all runs at all times, far beyond 4 sigma.
- **It is not the 8 of `8 - 2/3`.** That would be 0.0507. The run gives 0.070 to 0.084, about 12 in place of 8, and fails the test fixed first (20%). So the other term takes back roughly a third to a half of the gain. It is not a small correction.
- **The sign does not decide.** In the Higgs phase `K < 0` as well, but `δ < 0`: heavy modes die out faster than the free law and the other term wins.
- The relation at `t = 0` holds within 2 sigma in all four runs. With the Higgs field it needs the extra term `κ⟨∇S·∇S_H⟩`, 12% of the total.
- Limits: `δ` at `t ≥ 2` is raised by the constant modes of the small box, so it does not test 0.0464. The clover identity for `K` is off by 13% at `t = 2` and 7% at `t = 4` (`β = 10`). Statistical errors only.

## 5. Kill tests

| Test | `G' ≥ c` (step A) | `G` large implies the clause (step B) |
|---|---|---|
| U(1), weak coupling | fails, as it should: `K = 0`, `R = 2` | not reached |
| Z2 | no flow | - |
| SU(2), 5D | fails, as it should: the free value is `R = 5/2` | not reached |
| **Conformal window** | fails, but at no step of the identities: they are the same, and at a fixed point the two terms cancel exactly whatever the sign of `K` [paper]. **Fatal for a proof of A from the identities** | not settled |
| **Stacking** | holds for the sum | **fatal** |
| **Adjoint Higgs** | fails at the mass of the heavy modes [computed], through the `\|DF\|²` term | **fatal** [paper, rough] |
| Nonlinear actions | only the `t = 0` relation changes | not settled |
| Field `W` | no links. As a decoupled factor it leaves `G` unchanged | **fatal**, as for stacking |

## 6. What is left

- Step A is the running of the coupling in one more scheme. In terms of `β` it is shift times excess, as in `AN.md`, with the same unknown shift.
- Outside `closed_class`: the argument would use the flow of the Wilson action, so `CL.md` does not forbid it. That gave no handle.
- Reusable: the table of section 3, and the measured fact that the commutator term has a sign but not enough size. A proof that `K < 0` in the mean would be a small result of its own; it gives nothing for the clause.

**Do not fund this lens further.**

## 7. Files and checks

`YangMills/TrackGF/num/`: `plan.txt`, `gf.rs`, `pure_higgs.txt` (all four runs, 140 seconds together). No literature was searched. No Lean, no full build, no commit.
