# Track PP: a positive weight plus the short-distance expansion

2026-12-28. Labels: [Lean], [paper] (argued here, not formalized), [computed], [read] (in our notes or a source opened), [memory], [guess]. **The mass gap is not proved.**

(P) = positive Euclidean weight, with all inequalities for measures. (A) = the exact short-distance expansion of pure SU(2), only gluons.

## 1. Verdict: dead for the clause

**There are theories with (P) and (A) that fail the box test.** They are also local and reflection positive. (P) and (A) do not see topological sectors, and the test counts them.

- **First fatal kill, T1:** SU(2) times a flat Z2 gauge field. The defect is that of SU(2) plus `log 8`, on every box [paper].
- **Second, T2, not a product:** SU(2) with instanton number restricted to multiples of `p`. On any finite list of boxes every large `p` fails [Lean, for the abstract form].
- **Limit of the kill.** Both have the same local gluon physics as SU(2), so a gap there if SU(2) has one. They kill the lens for `ClassSeed`, not for a bare gap. **I found no massless theory with (P) and (A), and also no lemma.** Section 4 says why
  I expect neither.

## 2. The theory T2

Weight: the SU(2) weight times 1 if `p` divides `Q`, else 0.

| Property | Why |
|---|---|
| (P) | a positive weight times 0 or 1 |
| (A) | near the trivial field `Q = 0`, so the expansion in the coupling is the same to all orders. In a large volume the sector with angle 0 dominates, so local correlators are those of SU(2) [paper] |
| Local | one `ZMod p` variable `c` on each cube, and the weight `1[n_x = (div c)_x]` at each site, with `n_x` a local integer charge. Summing over `c` gives exactly `p^(1-V) · 1[p divides Q]`: `flow_count` [Lean], for every finite connected graph |
| Reflection positive | it is the direct sum of the SU(2) theories with angles `2πk/p`: `universes` [Lean] for the sum; positivity for each angle is [paper] |

Continuum version: Seiberg, and Tanizaki and Ünsal, who say that it keeps locality, unitarity and the local dynamics [read, abstracts]. Its use against the box test is ours. A local integer `n_x` on the lattice exists for almost every field [memory: Lüscher; Phillips, Stone].

**The kill** [Lean, `defect_zp_ge`]: `D_p ≥ D + log p + 2 log P(Q = 0)`, with `P` the SU(2) law on the short box. So `exists_all_fail`: for finitely many boxes and any `M`, all large `p` have `D_p > M` on each of them. If `p` grows as the spacing falls,
the family fails on every box of fixed physical size [paper].

Smallest `L` that passes, in units `χ^(-1/4)`, with the defect of SU(2) set to 0 [computed]:

| `p` | 4 | 16 | 64 | 256 | 1024 |
|---|---|---|---|---|---|
| Gaussian charge | 0.41 | 0.82 | 1.64 | 3.26 | 6.55 |
| dilute gas | 0.43 | 0.82 | 1.64 | 3.26 | 6.55 |

So `L` grows like `0.205 √p`. A theory with **fixed** `p` passes in the end. As with stacking, what fails is a bound on `L` that depends on (P) and (A) only. T1 never passes.

**The premise about θ = π is weaker than it looks.** For `p = 2`, `Z = Z(0) + Z(π)` (`zp_two` [Lean]). So θ = π sits, as an exact sector, inside a theory with a positive weight. Positivity only says that its energy is not lower than at 0.

**Other candidates** [paper]

| Candidate | Outcome |
|---|---|
| Imaginary θ, weight `exp(αQ)`, `α` real | has (P) and (A), but not reflection positive. Its infrared behaviour is not known to me, so no kill |
| SO(3) sum over twists | (P), (A), simple group; plain box test fails by about `log 8`. `ClassSeed` avoids this by its cover |
| Axion with scale `f`, integrated out | the gluon weight stays positive, and gluon correlators change only by powers of `E/f`. The charge correlator gets a state with `m² = χ/f²`. With `f` at the cutoff, `m` tends to 0 in physical units, and so does its residue. **So a decay rate uniform in the spacing does not follow from (P) and (A) for gluon correlators.** The full theory has an extra free scalar at short distance, so (A) for *all* fields fails |
| Irrelevant couplings, weak at the cutoff | expected to flow to the same theory. Not weak at the cutoff: (A) is lost |
| Matter heavier than any fixed scale | decouples, same theory |

## 3. What the inequalities say about distance

**A cheap test for this whole section: SU(2) plus a decoupled free photon.** It is massless and has (P). Every correlator of the SU(2) fields `F²` and `F F̃` is exact at every distance. So no inequality that uses only these correlators can bound the partition function.
A proof must use (A) for the total content, for example the count of three gluons. One photon is fewer than three, so a count from above allows it.

| Inequality | Why it does not help |
|---|---|
| `⟨q(x) q(0)⟩ ≤ 0` for `x ≠ 0`, with the susceptibility `≥ 0` | the tail is `-c g⁴/x⁸`. A free photon has `-c/x⁸`, the same sign. The contact term absorbs the rest |
| `⟨F² F²⟩ ≥ 0` with a known tail | the spectral density at high energy is fixed, at low energy it is only `≥ 0`. Two photons add a positive part |
| `\|Z(θ)\| ≤ Z(0)` | compares angles on the *same* box. The clause compares *two* boxes. It holds in every phase |

**Does a photon phase contradict positivity?** No. For Maxwell theory with a θ term, on the box of the clause and on the cube, `Z(θ)/Z(0)` lies between 0.025 and 1 for all 7 couplings and 8 angles run [computed; a value outside [0, 1] would have been a contradiction].
The flux sum is an average of phases with positive weights, so this is automatic. `Z(θ)/Z(0)` depends on the coupling and the shape but not on the size, so the plateau stays at each θ.
The adjoint Higgs theory adds instantons with a positive weight and passes too [paper]. The step where (A) should enter does not exist: the test sees only the final `g²` of the photon, and every value is allowed.

## 4. Why no kill test was on the list [paper, a heuristic]

(A) fixes a local theory up to data that the expansion cannot see: the angle, the global form, and topological sectors. Clustering gives the sectors the weight `exp(iθQ)`, up to constructions like T2. Positivity and reflection positivity then force θ = 0. So for one vacuum
without extra sectors, **(P) and (A) together just name the pure SU(2) theory**. That is why no massless example is known. It is a statement of uniqueness, not a mechanism: it says nothing about large distance.

## 5. Kill tests

No lemma survived, so there is no failing step to name. Where the lens itself stands:

| Test | (P) | (A) |
|---|---|---|
| U(1), Z2, `W` | yes (`W` is not a gauge theory) | no |
| SU(2) in 5D, conformal window, adjoint Higgs | yes | no |
| Stacked theories | yes | no for two gluon sectors, by the count. **Yes for T1** |
| Nonlinear actions | yes | yes at weak coupling [guess]; their transition is not there |
| θ = π | no | yes |
| **T1, T2 (new)** | **yes** | **yes. Fatal for the clause** |

**For the common list:** *any proof of `ClassSeed` must name the step that fails for T1, and for T2 with large `p`.* For pure SU(2) the true difference is that the links are integrated freely, with no extra variable, so the trace has a single θ sector. An argument from local gluon
correlators to the clause must use this. T1 and T2 are not objections to a proof of a bare gap.

**Do not fund this lens further.**

## 6. Files, checks, limits

- `YangMills/TrackPP/Sectors.lean`, alone with `lake env lean`, 5 seconds: no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`. The two boxes are abstract finite measures with an integer charge. The link to SU(2), to the project's `Lattice4D` and to
  `ClassSeed` is by reading.
- `YangMills/TrackPP/num/sectors.py`, output `sectors.txt`, 2 seconds, criteria in the file header. The model of the charge is an assumption. No SU(2) simulation was run.
- The formula for T1 uses `|H¹|/|H⁰| = 16/2 = 8` for flat Z2 fields on a four-torus.
- Sources, abstracts only: [Seiberg, 1005.0002](https://arxiv.org/abs/1005.0002), [Tanizaki and Ünsal, 1912.01033](https://arxiv.org/abs/1912.01033). The sign of `⟨q q⟩` and the bound on `Z(θ)` (Seiler; Vafa, Witten) are from memory.
