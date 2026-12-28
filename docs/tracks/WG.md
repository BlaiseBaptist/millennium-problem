# Track WG: a gap as the existence of a witness

**Verdict: dead.** The mass gap is not proved. For the box test the best witness has a closed form, and its value *is* the defect. So finding a witness is the clause again, and a step for witnesses is a step for the defect.
**First fatal kill: U(1) at weak coupling**, and with it SU(2) with a trace-zero loop at each site: there no witness of any form exists.

Labels: [Lean] proved in another track, [paper] argued here, [computed], [read] in our notes, [guess]. No new Lean, since nothing survived.
Files: `YangMills/TrackWG/num/{ring.rs,run.sh,out.txt}`.

## 1. Which formula applies [paper]

Let `T` be the transfer operator on the slice `(4L)³`, `ρ = T^(2L) / tr T^(2L)`, and `D = 2 log Z(2L;4L) - log Z(4L;4L) = -log tr ρ²`.

- **Operator witness.** For every Hilbert-Schmidt `A` with `tr ρA ≠ 0`: `D ≤ log tr A*A - 2 log |tr ρA|`. This is Cauchy-Schwarz, with equality at `A = ρ`.
- **Trial vacuum** (`A` of rank one). For a function `ψ` of the slice put `q(ψ) = <ψ, T^(2L) ψ> / (Z(2L;4L) |ψ|²)`. This is a slab with `ψ` on both ends, divided by the torus. Then

      D ≤ -2 log q(ψ),   and   -log(max q) ≤ D ≤ -2 log(max q).

  **What implies the clause:** one `ψ` with `q(ψ) ≥ e^(-0.025) = 0.9753`, along the couplings. Conversely, the clause gives a `ψ` with `q ≥ e^(-0.05) = 0.9512`.
- **Coupling of the opposite slices**, for `OnePair`. The best coupling gives exactly the total variation distance (Kantorovich). Again a complete witness, with the clause as its value.
- **Chen-Wang and Barta** for `T` itself. Chen-Wang needs the true vacuum first, to make `T` a Markov operator. Any trial distance then gives at most the true gap. In units of the box that is `4L · E₁(L)`, one number per scale.

These avoid the frozen-block problem of `PF.md`, because nothing is conditioned on. But they are complete, so they hold no information beyond `D`.

## 2. Why no family of witnesses can work [paper]

1. **A step with a loss is the wrong kind of step.** Below 0.05 the known descent already goes from `L` to `2L`. Above it the start is bad: on a fixed box `D ≈ (3/2) log β` (`OS.md` [read]), so *every* `ψ` has `q ≤ e^(-D/2) → 0`. The value has to
   climb from near 0 to 0.975. Each step needs a strict **gain**.
2. **The gain cannot come from structure.** Take a rule `D(2L) ≤ Φ(D(L))`, `Φ` continuous, that also holds for U(1). At weak coupling U(1) has a plateau, and its height `(3/2) log β + const` takes every large value as `β` varies. So `Φ(x) ≥ x` at every such `x`: no gain
   anywhere on that part of the window. A trial family does no better, since its value is never better than `D`.
3. **The same for SU(2) weights.** `su2_defect_tendsto` [Lean, `EN.md`]: with trace-zero loops at the sites and large hopping, `D` on a fixed box tends to the U(1) value. A rule for all SU(2) weights on such graphs passes to U(1), and item 2 applies.
4. **The massless field `W`** has `D ≥ 0.12` at every scale (`W_defect_ge` [Lean]). So every trial vacuum has `q ≤ e^(-0.06) = 0.942`, below the 0.951 that the clause needs.

What is left is the gain itself, for the Wilson weight on `Z⁴`, down to couplings of order one. That is the step inequality of Tracks BH, OS and AN (drop = coupling shift times action excess).

## 3. Calibration: O(2) against O(3) [computed]

Rings of `N` rotors, exact diagonalization, time `N/2`, the shape of the box test. Trial vacuum `ψ_a = exp(a Σ n_i·n_(i+1))`, one parameter. `u = 2N E₁/(n-1)` is the running coupling.
Criterion fixed before the run: the lens has content if, at matched `u`, `q(ψ_a)/max q` differs between the groups by more than 0.05.

| Model | `N` | `u` | `D` | `max q` | `q(ψ_a)/max q` |
|---|---|---|---|---|---|
| O(2), `g² = 0.8` | 2, 3, 4, 5 | 0.806, 0.807, 0.807, 0.807 | 2.07, 2.17, 2.16, 2.12 | 0.21, 0.20, 0.20, 0.21 | 0.998, 0.994, 0.980, 0.955 |
| O(2), `g² = 1.4` | 4 | 1.86 | 2.12 | 0.25 | 0.984 |
| O(3), `g² = 1.0` | 2, 3, 4 | 1.30, 1.60, 1.94 | 2.48, 2.50, 2.31 | 0.20, 0.22, 0.26 | 0.999, 0.999, 0.992 |
| O(3), `g² = 2.0` | 2, 3, 4, 5 | 3.4, 5.0, 6.7, 8.4 | 1.28, 0.83, 0.45, 0.22 | 0.50, 0.65, 0.80, 0.90 | 0.999, 1.000, 0.999, 0.999 |

- **The criterion fails.** At `u` near 1.9, `N = 4`, the ratios are 0.984 and 0.992. The good witness has the same form in both: a uniform overall direction times nearest-neighbour alignment.
- **Finding the witness is not the difficulty.** One parameter gives at least 94% of the best value in every run, while the best value itself is about 0.2 at weak coupling.
- **O(2) fails at the change of scale**, not at the witness: `u` stands still, so `max q` does too. For O(3) `u` grows. That is the known running, put in by hand through `N`.

Limits: tiny rings and a cutoff in angular momentum (2 for O(2) at `N = 6` and O(3) at `N ≥ 4`, else 3). For O(2) at `N = 6`, `g² = 0.8` the cutoff visibly shifts `u`, so that row is left out above. The largest O(3) rings are not checked against a higher cutoff.

**Hierarchical model** (`BE.md`). There a real witness with a gain exists: the curvature constant `κ`, with `κ → κ - 3κ/(120 + 80b²κ)` for SU(2) [Lean]. The gain comes from `spread`: the weight cannot sit on a maximal torus. It does not carry over [paper]: a loop attached to
one plaquette integrates to a class function again, so the model removes the loops at no cost and flows to strong coupling with them too. It assumes that neighbouring cells have independent orientations. On the real lattice the loops align exactly those.

## 4. SU(2) with loops

Not simulated. Item 3 of section 2 covers all witnesses at once, which a test of chosen ones could not. The step that breaks is the gain, where it needs independent orientations of neighbouring blocks.

## 5. Kill tests [paper unless marked]

A valid lemma should fail at a named step in each row. Here the witness itself is missing, and no step is available that is true for SU(2) and names the reason.

| Test | Best witness | 
|---|---|
| U(1), weak coupling | plateau, `max q ≤ e^(-D/2)` at all scales. **Fatal** for any structural step |
| SU(2) with loops (adjoint Higgs) | tends to the U(1) value on a fixed box [Lean]. **Fatal** for any step valid for all SU(2) weights |
| Z₂, large `β` | eight equal sectors: `max q` near 1/8 |
| SU(2), 5D | `D` grows with `L` [read], `max q` falls |
| Conformal window | plateau, already excluded only by the numbers of the flow |
| Stacked theories | `max q` multiplies: a plateau between the two scales, then a pass. So a uniform gain is false there |
| Nonlinear actions | coexisting vacua at the transition: `max q` at most about 1/2 |
| Massless field `W` | `max q ≤ 0.942` [Lean bound on `D`] |

## 6. What to keep

- The two-sided bound of section 1. It says how good a trial vacuum must be (0.975), and that no better idea for the *form* of the witness can help where `D` is above 0.05.
- **Do not fund** searches for trial distances, couplings, trial vacua or sum-of-squares certificates of the box test, unless they come with a separate source for the gain.

No literature was searched. Chen-Wang, Barta and Kantorovich are used from general knowledge.
