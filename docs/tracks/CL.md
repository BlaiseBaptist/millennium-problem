# Track CL: compactness and rigidity

2026-12-28. Labels: [Lean], [paper] (argued here, not formalized), [computed], [read] (in our notes), [guess]. **The mass gap is not proved.**

## 1. Verdict: dead

The limit at infinite scale exists if the partition functions stay bounded, and it keeps a lot of structure. **The structure does not exclude Maxwell theory, and no property of this kind can.**
The first fatal kill is SU(2) with an adjoint Higgs field, in a sharper form than in `EN.md`: it is now a pure SU(2) theory on the periodic hypercubic lattice, with no extra loops.

**No-go** [Lean, `closed_class`]. Let `P` be a set of functions of the box that is closed under limits box by box. If `P` contains the normalized partition functions of all theories `ZFine β n m` below, it contains
those of U(1) Wilson theory at the same `β`. If `P` is also kept by a change of scale, it contains every large-scale limit of U(1), so Maxwell theory [paper].

## 2. What the limit gives for free

Write `F(s) = Z(ℓ s) e^{-f V}` for the box with sides `ℓ s`, `f` the bulk free energy density. Then `F ≥ 1` [read, `GU.md`].

| Statement | Status |
|---|---|
| Let `D_tot(L) = 16 log Z(L⁴) - log Z((2L)⁴)`, the sum of the four defects with weights 8, 4, 2, 1. The `F` of cubes `2^k L` is bounded in `k` exactly when `D_tot` is | [Lean] `bounded_iff` |
| Bounds on cubes give bounds on all boxes | [paper], from `log_Z_le_volume` of Track X |
| With such bounds, every sequence of scales has a subsequence that converges on all boxes | [Lean] `exists_limit` |
| The limit is symmetric in the axes and, **in each direction, a sum of powers `∑ μ_k^t` with integer multiplicities** | [Lean] `tr_limit`, `exists_limit` |
| If the defect is at least 0.05 along the sequence, it is in the limit | [Lean] `defect_limit` |
| Electric sectors keep nonnegative integer multiplicities; 't Hooft's duality is a finite linear relation, so it survives | [paper], same proof sector by sector |

**Boundedness is a hypothesis.** The failure of the clause bounds the defect from below only. In 5D it grows like `log L` [read], and then `F` has no finite limit. For SU(2) in 4D it is open (`SubUV` in `CV.md`, `UVAlong`).
Ratios of partition functions could still have a limit, but the multiplicities are then lost.

## 3. Scale invariance

- **Pigeonhole does not work.** A bounded sequence need not be nearly constant over many doublings. That needs a monotone quantity, and the defect is not monotone on small boxes for Z2 and U(1) [read, `Z.md`]. If the defect of one shape
  were monotone, the limit would have a constant defect for that shape only [paper].
- **Averages work** [Lean, `exists_invariant_average`]. Averages of `F` over scales have a limit that is exactly invariant under doubling. The price: it is a mixture, and the multiplicities need not be integers. So one gets integers or invariance, not both.
- I have no example that shows that a limit cycle is possible, and no proof that it is not.

## 4. Rigidity: is the list of plateau values discrete?

**No.** Maxwell theory with its flux sums has all the properties of section 2 at every coupling. On the box of the clause [computed, `num/maxwell.py`; criteria fixed before the run, passed]:

| `g²` | 10⁻⁴ | 0.1 | 1 | 3.37 (minimum) | 2π (self-dual) |
|---|---|---|---|---|---|
| `D` | 20.60 | 10.23 | 6.78 | 5.533 | 5.650 |

`D` is continuous and unbounded, so **every value from 5.533 up is a plateau value**. Checks: duality `g → 2π/g` to 10⁻¹⁵, photon part 1.943, slope 3/2 in `log(1/g²)`, `W` gives 0.1661.

- Integer multiplicities do not help: they fix the weights of the states, not the energies, and the energy of a flux moves with `g`.
- Below 5.533 I know single values only: 0.1661 (`W`) and its multiples, `log n` for `n` vacua (`log 8` for Z2) [paper].
- **One gap in the list is real**: no plateau in `(0, 0.0594)`. This is the descent [read, `Threshold.md`], the analogue of small-data theory in the dispersive proofs.
- **Continuity gives nothing.** `D(L, β)` is continuous at each `L`, but the limit `L → ∞` need not be. U(1) jumps from 0 to a plateau at its transition, and at weak coupling it reaches its plateau from above [read, `NW.md`]. Both are allowed.

## 5. The decisive question

**The theory `ZFine β n m`** [Lean, `Embed.lean`]. Take a periodic hypercubic lattice with sides `3N`, SU(2) links and Haar measure. The weight is a product of functions of traces of closed loops:

1. Wilson's weight at coupling `β` for squares of side 3 (12 links);
2. `exp(-m (tr/2)²)` for one plaquette in each block of side 3;
3. Wilson's weight at coupling `n` for `h_x U h_y⁻¹ U⁻¹` (18 links), where `h_x` is that plaquette with a tail to the corner `x` of its block.

| Theorem | Content |
|---|---|
| `word_integral` | words that each contain a link of their own are independent and Haar distributed |
| `fine_eq` | so `ZFine` equals the theory with one free loop per coarse site, exactly |
| `freeze` | as `m → ∞` it tends to SU(2) with a unit adjoint Higgs field at hopping `n` |
| `closed_class` | with `EN.md`, as `n → ∞`: the no-go of section 1 |
| `fine_fails` | on each box where U(1) fails the test, some `ZFine β n m` fails it |

`EN.md` left one escape: "an argument that uses the hypercubic graph itself". **That escape is closed**, for finite-range actions that repeat with period 3. What is left is the Wilson action itself: one plaquette, and symmetry under
translations by one site. Blocking destroys both. So such an argument must use numbers of the Wilson weight on the way through the crossover.

**Candidates, one by one** [paper]

| Property | Survives the limit? | Excludes Maxwell? | Fails for the Higgs field? |
|---|---|---|---|
| Positivity, symmetry, integers, flux duality, centre symmetry | yes | no | no |
| Fewer degrees of freedom at long than at short distance | as a bound | no: one photon against three; it could exclude more than three | no |
| Running at short distance | no | - | - |
| No adjustable coupling: a Maxwell limit of SU(2) would have one fixed `g²` | as a statement on the set of limits | no: a single number is consistent with everything above | **yes** |
| Unbroken centre symmetry | yes | yes | yes. But it is confinement, the statement to be proved |

The fourth row is the only real difference I found, and it contradicts nothing. An equation that fixes `g²` and has no solution would be needed. I know none.

## 6. Kill tests

The lens needs a step "the limit cannot be X". Only the Higgs row is backed by Lean.

| Test | Outcome |
|---|---|
| **SU(2) with adjoint Higgs field** | **fatal**, section 5 |
| U(1), weak coupling | fatal for structure alone: its limit is Maxwell theory, with every property of section 2 |
| Z2, large `β` | same: limit with `log 8`, integers and duality |
| SU(2), 5D | stops at boundedness, a named step, but that step is also unproved for SU(2) in 4D |
| Conformal window | fatal: scale invariant limit [paper] |
| Two stacked theories | harmless: the limit sees the longer scale only |
| Nonlinear plaquette actions | fatal at the bulk transition: several vacua, `log n` |
| Field `W` | fatal: it satisfies section 2 |

## 7. Limits

- The U(1) limit is taken at a fixed box, `m` first, then `n`. That a massless photon survives at fixed `n` and `m` on all boxes is still a [guess]. The no-go does not need it.
- That U(1) at weak coupling has Maxwell theory as its limit is used from general knowledge, not proved here. Reflection positivity of `ZFine` in steps of 3 is [paper].
- The no-go covers properties of partition functions that are closed under limits. It does not cover a property that holds for the Wilson weight only.
- In `exists_limit` a box with a side 0 is a dummy, to be given the value 1. The bound `H` is the trace at half the unit of time, so the scales must be even.
- No literature was searched.

**Do not fund this lens further.** Reusable: `exists_limit`, and `ZFine` as a kill test: *any proof must name the step that fails for it.*

## 8. Files and checks

`YangMills/TrackCL/Compact.lean`, `YangMills/TrackCL/Embed.lean` (imports Track EN), `YangMills/TrackCL/num/maxwell.{py,txt}`. Each Lean file alone with `lake env lean`, under 25 seconds: no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
No full build, no `check.sh`, no commit.
