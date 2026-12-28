# Track LA: a ladder from the 2D O(n) proof to SU(2) in 4D

2026-12-28. Labels: [Lean], [paper] (argued here), [computed], [read] (in a source or project note I opened), [memory], [guess]. **The mass gap is not proved.**

## 1. Verdict: dead for `ClassSeed`

1. **Rung A fails, and there the statement itself is false at large `β`.** Four-derivative spins in 4D make their own two-derivative stiffness and order [computed, one-loop on paper; not a proof].
2. **Rung C is the first rung in 2D where the proof gives nothing.** Without a global charge the twist price is exactly zero, and averaging removes nothing [Lean].
3. **Rung D gives one real 4D statement, at every coupling, but only for flat 1-2 planes** (section 4). It rests on Liu's preprint, which is not refereed.
4. **Nothing transfers.** Every step that survives also holds for SU(2) with an adjoint Higgs field.

**The lesson.** In 4D a global rotation symmetry always allows the term `|∇σ|²`, which orders the spins. Gauge invariance forbids that term. The same gauge invariance removes the common frame and the charged observable.
So the property that makes 4D marginal is the one that breaks the proof. The Higgs theory has it too.

## 2. The ladder

| Step of `RM.md` section 2 | A: 4D, four derivatives | B: 2D, gauged subgroup | C: 2D, nothing charged | D: flat planes |
|---|---|---|---|---|
| Change of variables | holds | holds | holds | holds |
| One frame for all sites | holds | holds | only as a gauge transformation | holds in each plane |
| Gradient estimate | **fails first**: cost `~N²` | holds | empty | holds, constant independent of the transverse size |
| Gain `log N` | same count | holds | **fails first**: response is 0 | holds |
| Price to decay | not reached | holds, charged only | no charged observable | holds, charged only |
| Result | false at large `β` | proved by Liu [read] | nothing | Wilson loops, section 4 |

**B.** Liu's Example 2.8 covers 2D gauge fields with any gauge-invariant weight and a Higgs field in SU(N), because right multiplication stays global. CP^(N-1) and Grassmannian models are Example 2.5 [read].

## 3. Rung A

Weight `exp(-β/2 ∑|Δσ|² + J ∑ σ·σ')`, spins on `S²`, lattice `Z⁴`.

- **Exact** [Lean, `contact_axes`, `contact_sum`]. The second variation for a uniform twist, summed over axes and directions, is `β` times `2∑|σ₊-σ₋|² + 8∑|σ_y-σ_x|² - 2|Δσ|²` at each site. This is an energy of the spins, not a second difference of the angle.
- **One loop** [paper]. The stiffness is positive and does not vanish: `∫ (4 sin²p₁ + 2 cos p₁ E)/E²`, `E = ∑ 2(1 - cos p)`. A twist over distance `N` then costs `~N²`.
- **Computed.** `Y` is the stiffness averaged over the three axes, `Y₀` its one-loop value on the same box. Criteria fixed before the run.

| `Y` at `J = 0` | `L` = 4 | 6 | 8 | 12 | `Y(12)/Y(6)` |
|---|---|---|---|---|---|
| `β = 2` | 0.0577(5) | 0.0678(6) | 0.0729(9) | 0.0733(14) | 1.08 |
| `β = 4` | 0.0596(5) | 0.0687(6) | 0.0727(13) | 0.0747(29) | 1.09 |
| `β = 8` | 0.0610(6) | 0.0685(7) | 0.0733(14) | 0.0767(27) | 1.12 |
| `Y₀` | 0.0624 | 0.0721 | 0.0755 | 0.0779 | |

| Criterion | Verdict |
|---|---|
| R0 code against finite differences | pass |
| R1 `Y/Y₀` in [0.8, 1.2] at `β = 8` | pass: 0.95 to 0.98 |
| R2 dead if `Y(12) ≥ 0.75 Y(6)`; a marginal theory gives about 0.25 | **dead** at all three `β` |
| R3 `Y` reaches 0 for some `J < 0` | it changes sign between `J = -0.1` and `-0.15` (`β = 2`, `L = 8`). No sampled `J` is within 3σ of zero, so not passed by the letter |

- Decay at weak coupling needs a tuned `J(β)`. "The stiffness vanishes" is then the assumption, not the result. A `(∇σ)⁴` term does not change this: no symmetry forbids `|∇σ|²` [paper].
- Known: one-loop flows of these models find asymptotically free four-derivative couplings, but a two-derivative coupling with a nonzero limit ([0910.0851](https://arxiv.org/abs/0910.0851) [read, abstract]).
- Trap: at `n = ∞` with `J = 0` the model is disordered at every `β`. The stiffness is a `1/n` effect [paper].

## 4. Rung D: flat planes

Take 4D SU(2) with `β₁₂ = ∞`: the links in directions 1 and 2 are flat on each 1-2 plane, with free boundary in the plane. Gauge them to 1. What is left is a 2D model whose spin at `x` is the set of all links in directions 3 and 4 over `x`.

- **Symmetry** [Lean]. Each transverse site `o` has its own SU(2), constant in the plane. Plaquettes between points of the plane are invariant (`bond_rot`), and transverse plaquettes also under rotations that vary in the plane (`loop_rot`). Only links at `o` move (`bond_far`), at most four.
- **Statement** [paper, given Liu's Theorems 2.1 and 2.2 and Corollary 2.3]. For all finite couplings `β_{1μ}, β_{2μ}` and any `β₃₄`, a Wilson loop of length `R` in the plane and any transverse extent `T` satisfies `|W| ≤ C exp(-c log R log log R)`. `C, c` do not depend on `β₃₄`, `T` or the transverse size.
  *Why:* the transverse line is charged at its end `o` (`line_rot`), the `β₃₄` term goes into the invariant site measure, and the derivative bounds see four links only.
- **At `β₃₄ = 0`** these are separate 2D chiral models. There even the neutral gap is claimed, by the O(4) paper [read in `LT.md`]. Orland's anisotropic theory expands around this corner in 2+1 dimensions ([hep-th/0607013](https://arxiv.org/abs/hep-th/0607013) [read, introduction]).
- **First step that fails off the face.** For `β₁₂ < ∞` the rotation at `o` is a gauge transformation, so the rung becomes C. Flatness lasts up to `R ~ √β₁₂`, as in `LT.md`; the needed scale is exponential in `β` [paper, rough].
- **It separates nothing.** The same proof works with three transverse directions (5D) and with an adjoint Higgs field. It fails for U(1), as it should.

## 5. No charge left: is there a substitute for the average?

The RP² and RP³ paper ([2610.41256](https://arxiv.org/abs/2610.41256) [read: statements, Appendices D, E]) splits each annulus kernel `K = ½ AK + ½ (rest ≥ 0)`, with `AK` the rotation average. The local group there is `Z₂`. The observable is charged under a global SO(3), and `AK` kills it.

**Make the local group SU(2), with no global charge.**
- The links absorb a rotation of the inner boundary. So `K = AK` exactly: the comparison holds with error 0, in every phase and for every gauge group [Lean, `average_eq`; the gauge step is paper]. This is Elitzur's theorem and no more.
- The paper says it itself: "A rotation-invariant energy insertion is not annihilated".
- **No repair from the same hypotheses** [Lean, `neutral_blind`]. Add a factor on which the group does not act. All charged averages still vanish, and the neutral correlations are those of the added factor. Liu's class allows such factors [read]. With a critical 2D Ising
  model as the factor, the energy correlation falls only like `1/r²` [memory].

**What a substitute must be** [paper]: a lower bound `AK(σ, τ) ≥ ε a(σ) b(τ)` on gauge orbits, uniform or for typical boundaries. That is contraction between boundaries, the older clause `FiniteCriterion`. No symmetry acts on the orbits, so it needs dynamics. I found no substitute.

## 6. Kill tests

| Test | Outcome |
|---|---|
| **SU(2) with adjoint Higgs field** | **fatal**: passes every step of B, C and D that SU(2) passes |
| U(1), weak coupling | B and D fail at the commutator, as they should. C holds and is empty |
| Z₂, large `β` | no rotations |
| SU(2), 5D | D still holds, so D cannot reach the isotropic theory by itself |
| Stacked theories | C: this is `neutral_blind` |
| Nonlinear actions, conformal window, `W` | not needed after the first line |

## 7. Limits and files

- Order in rung A is not proved: positive stiffness on boxes up to `12⁴`, and one loop. Statistical errors only, autocorrelation not measured.
- Liu's proof and the RP² proof were not checked, and their Lean files were not opened. The limit `β₁₂ → ∞` was not formalized. I did not search for the statement of section 4 beyond one query on symmetries of planes.
- `YangMills/TrackLA/Rungs.lean`: no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound` at most. No full build. Its links and paths are its own definitions, not `Lattice4D`.
- `YangMills/TrackLA/num/`: `stiff.rs`, `criteria.txt`, `run.sh`, output `stiff.txt`.

**Do not fund further for the clause.** Section 4 is a self-contained result if someone wants to check Liu's preprint.

Credit: rotation inequality, OpenAI; general groups and extra variables, D. Z. Liu; kernel splitting, M. Oshikawa.
