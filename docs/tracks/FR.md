# Track FR: fresh mechanisms

2026-12-28. Labels: [Lean], [paper] argued here, [computed], [read] in a source or project note I opened, [guess]. **The mass gap is not proved.**

## 1. Verdict

**None of the 14 mechanisms is alive.** Ten were already closed by earlier tracks, four are killed here. No part of `ClassSeed` follows.

- **Closest: M1**, the noncommuting twist. What is missing is in section 4.
- **New, small, a no-go:** M3 fails at its first step. At fixed amplitudes the angles of one SU(2) plaquette are frustrated [Lean]. This also closes one way to port the step from twist price to decay.

**How fresh.** The mechanisms and lemmas were written before any project file was opened. I had seen recent commit titles (entropy, action identity) and had searched the web. M1 to M3 come from two 2026
papers on the 2D O(n) model found there. Earlier tracks knew both papers, and `RM.md` had already treated M1 in depth.

## 2. The mechanisms

`b(l)` is the effective inverse coupling at scale `l`. Lemmas as in stage 1, some shortened.

| # | Mechanism | Key lemma | Status, and the step that fails |
|---|---|---|---|
| M1 | Noncommuting twists: log N scales of rotations about `a`, `b` give a twist about `[a,b]` at price O(1/log N) | On D² × T² of side N with holonomy `exp(tc)` pinned on the boundary: `Z''/Z ≥ -C(β)/log N` | **Closed, `RM.md`.** Gradient estimate: false in a fixed colour frame [Lean there]; every covariant frame tried fails; adjoint Higgs has all the properties used. A better lift is not excluded |
| M2 | M1 started at the scale where `b = B` is fixed, so that log N ~ C(B) is a physical size | The M1 bound with one constant for all effective actions at `b = B` | **Closed, `RM.md`, `EN.md`.** Same step. Blocking also makes the extra loops of `EN.md`, so the class is no better than Wilson |
| M3 | Abelian projection: the charged part of the links dilutes a U(1) theory (after Ding, Huang, Yang) | Given the abelian field outside a dyadic shell, charged loops cut the flux with probability ≥ p, all scales | **Killed here**, section 3: the loops have no positive weight |
| M4 | Thick centre vortices on all scales, price against entropy | Given the outside of one physical shell, both centre fluxes have probability ≥ p | **Closed, `ME.md`, `Infrared.md` tool 4.** Also: in a photon phase a flux has a bounded price at every scale, so a fixed chance per scale is no decay [paper] |
| M5 | Orbit-space curvature with a Polchinski flow | `Ric + Hess V_l ≥ k_l`, negative parts summable | **Closed, `PF.md`.** The bound must hold for every background, and some backgrounds order |
| M6 | One certified computation in the continuum limit | Enclose both `Z` to relative error 0.01 at one `l` | **Closed, `CAP.md`.** One coarse step at coupling of order one; no method |
| M7 | Monotone quantity, a plateau is a fixed point | A monotone function of `l` that drops by ≥ c per octave while D > 0.05 | **Closed, `NW.md`** (entropy inequalities). Free photons and the conformal window: monotone, no drop |
| M8 | Rigidity: no conformal theory fits a plateau | No scale-invariant reflection-positive theory without relevant singlet scalar has D in [0.05, D_free] | **Killed here.** The lemma is false: the free photon has D about 1.94 [read, `NeutralReferee.md`] and no relevant gauge-invariant scalar [paper] |
| M9 | Fourfold torus symmetry, log-convexity and the small-volume expansion | These, with the asymptotically free logarithm, force D ≤ 0.05 at some L ≤ C | **Killed here.** θ = π: same expansion in the coupling, symmetric, reflection positive, D ≥ 1.15 [read, `ME.md`; public notes, unrefereed]. Without the logarithm: `W` of `Threshold.md` |
| M10 | Trace anomaly and the spectral measure of F² | Its high-energy tail and the low-energy theorem exclude mass below cΛ | **Closed, `AN.md`.** Identity plus sign holds for U(1), which has a plateau |
| M11 | Twisted box, continued from small to large size | `Z_twisted/Z ≥ 1 - ε` for all fluxes implies D ≤ Cε | **Closed, `ME.md`, `BF.md`.** This is `NeutralGap`, open. As a general statement it is false: stack a massless theory that does not see the centre [paper] |
| M12 | Two-sided decimation | One interpolating parameter for both `Z` | **Closed, `ME.md`.** It would confine U(1) |
| M13 | Loop equations with positivity, as semidefinite programs | A level that depends only on B proves D ≤ 0.05 | **Closed, `ME.md`, `CAP.md`.** The equations are the same in every phase; accuracy far too low |
| M14 | Replica rotation: D is the price of a swap of two copies; embed swaps in a continuous group | A local noncommutative action on the copies, containing the swap, symmetric up to O(1/b) | **Killed here** [paper]. Three copies of a free massless field have this symmetry exactly, O(3), and D does not decay. The count fails too: a rotation of copies is a global twist, with price ~N² in 4D, so there is no logarithm to gain |

## 3. Stage 3: M3, the only one no file had judged

**Why it looked good.** Ding, Huang and Yang prove decay in 2D for every real `n > 2` and do not need the rotation symmetry of the sphere [read, introduction only]. Frames are the problem in M1, and M3 has none.
Their start: fix the size of the third spin component. The other two form a plane rotator with nonnegative couplings. All later steps (loops, signs of clusters, Ginibre) use that.

**The first step for SU(2).** Write a link as `[[a, b], [-b̄, ā]]` and fix `|a|`, `|b|`. Half the trace of a plaquette is a sum of eight cosines of the angles, two of them with a minus sign. Name four of the terms:

- `t₀ = a₁a₂ā₃ā₄`, `t₁ = -a₁a₂b₃b̄₄`, `t₄ = a₁b₂b̄₃ā₄`, `t₅ = a₁b₂a₃b̄₄`.
- Then `|a₃|² t₁t₄ = -|b₃|² t₀t₅`. No choice of the angles removes this sign.

| `YangMills/TrackFR/Frustration.lean` | Content |
|---|---|
| `halfTrace_eq` | the expansion in eight terms |
| `frustration` | the identity above |
| `not_aligned` | if no entry of the four links is zero, the eight terms are never all nonnegative |

So a shift of the angles never gives nonnegative couplings, in any gauge. In the 2D model with values in SU(2) an edge has only `a₁ā₂` and `b₁b̄₂`, and there is no such sign. The obstruction comes from the plaquette, not from the group.

**Is the sign harmless at large β?** No, on one plaquette [computed]. `P = E[t₁]E[t₄] · conj(E[t₀]E[t₅])`, with each term replaced by its phase, does not change under shifts, and a shifted ferromagnet has `P ≥ 0`. Criterion fixed before the run: `P < -10⁻⁹` refutes.

| Weight | `P`, for `\|a\|²` = 0.5, 0.8, 0.95 and β = 0.5 to 16 |
|---|---|
| SU(2) | negative at all 18 points, from -3.6·10⁻⁷ to -4.4·10⁻² |
| control, both minus signs made plus | positive at all 18 points |

The control is also a different theory: its largest half trace is 2.0, 1.64 and 1.19 in the three cases, not 1. So dropping the signs is not a small change.

**A second failure** [paper]. The lemma asks for one chance `p` at all scales. At short distance one octave changes `b(l)` only by a constant, a fraction O(1/b). So `p` can be uniform only from the scale where `b` is of order one, and there the lemma is the open problem.

**Limits.** This kills proofs that need a positive weight for the angles at fixed amplitudes. It does not exclude a signed version, or fixing other variables. The computation is for one plaquette with equal amplitudes.

**Kill tests for M3.** They were not needed for the verdict. U(1) and Z₂: no charged part. Adjoint Higgs: the charged part is massive, so the chance per scale falls. 5D: `b(l)` grows, so it falls too. Conformal window: not settled.

## 4. What is missing for the closest one

M1 needs three things, and I have none:

1. **A frame that follows the field** (a lift, `RM.md` section 4) with total cost, contact and Jacobian terms included, of order log N. The proof must name a step that fails when a trace-zero loop is added at each site.
2. **Local third and fourth order terms after the lift.** `RM.md` expects them to grow like (log N)², the order of the gain.
3. **From flux to neutral states.** The 2D proofs use Ising signs or two circles with positive couplings. For the split of a link into two angles, section 3 now excludes this. A twist price alone never bounds the glueball part of D.

**Pattern.** The kills are of two kinds. Structure alone is shared with the photon, the Higgs theory and `W`. Structure plus perturbation theory is shared with θ = π. This agrees with `NW.md`. I would not fund another list of this kind.

## 5. Checks

- `lake env lean` on the Lean file: no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`. No full build, no commit. The file uses its own matrix definition, not the project's `Lattice4D`.
- `YangMills/TrackFR/num/frustration.rs`, output `frustration.txt`: under a second. The expansion agrees with the matrix product to 10⁻¹⁵.
- [OpenAI, O(n) decay](https://github.com/openai/math/blob/main/preprints/Exponential-decay-in-two-dimensional-classical-On-models-September-23-2026/paper.pdf): sections 1 to 3 and the start of 4 read, not checked.
  [Ding, Huang, Yang](https://arxiv.org/abs/2611.04908): introduction only.
