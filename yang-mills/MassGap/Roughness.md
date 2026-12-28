# Track RH: an explicit roughness

**The mass gap is not proved.** The open clause asked for *some* roughness `h`. It now follows from two inequalities about one named function,
`rough q` [Lean]. Both inequalities are **open**. I found no reason why they must fail, and I have no evidence from simulation for this `h`.

Labels: **[Lean]** proved in Lean, **[paper]** argued on paper, **[guess]** neither. Most paper arguments here are for the free (abelian, weak) field and are sketches.

Files, in import order: `RoughCore`, `RoughSeen`, `Rough`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## 1. The formula

`D` lattice steps per cell, `J = floor(log₂ D)`. A scale is `ρ = 2^j`, `0 ≤ j ≤ J`, and `m = J - j` is the number of scales between `ρ` and the cell.

**`h_y(U) = ( max  (1 + m) / (n + m) · cost_j(U; box) )^q`**

The maximum is over all `j` and all boxes of `n = s₀s₁s₂s₃` blocks of side `ρ` that start in the cell `y` and are at most one cell long.

- **`j = 0`:** `cost` is the plain action `∑ |1 - U_p|²` in the box.
- **`j ≥ 1`:** `cost` is the minimum over all lattice fields `V` of

  `∑_p |1 - V_p|²  +  ∑_blocks  max_B  ρ² (|B|/ρ³)^(3/4) |mean_B(U V⁻¹)|²`.

  - `B` runs over the boxes in the block that are one lattice step thick in at least one direction.
  - `mean_B` is the mean of the antihermitian part of `U V⁻¹` over links of one direction, carried to one corner by `V`.

`V` is the smooth part and `U V⁻¹` the noise. `1 + m` is the one-loop coupling `1/g²` at scale `ρ`, up to constants. The bare coupling does not occur. The only free parameter is
the power `q`, fixed before the period and the spacing. Other weights in `n + m` change `h` only by bounded factors.

## 2. Why this form

Each simpler candidate below fails a test.

| Candidate | Failure |
| --- | --- |
| **Subtract the threshold:** `(action - b n - b' m)₊` | Fails `Heals` [paper]. An old field just below the threshold has `h = 0`. A seam raises its cost by `A > 1`, so afterwards `h ≈ (A-1) b' m`, for a fraction `1/R` of the positions. `m` grows like `log D`, so no `B` serves all spacings. **The threshold must divide.** This also affects the repair in `RefereeExcursion.md` section 2 and "action minus thermal mean" in `HT.md` |
| Action averaged over 4D blocks at each scale | Fails `Heals` [paper]. Put `A cos(k x₁)` on the last lattice layer before the box, zero elsewhere. A block of side `ρ = 1/k` has cost about `A²`. After resampling the field reaches a distance `ρ` into the box and costs `A²ρ²`. The factor `ρ²` is unbounded. So thin layers must be tested |
| Thin layers, but averages of equal side in the layer | Fails by a logarithm [paper]. Add such waves at all scales, in phase at `x₁ = 0`. On the perpendicular layer `x₁ = 0` they add up to a factor of about `(log ρ)²`. So boxes of all shapes are needed |
| Smearing without projection to the group | Links shrink by a factor `1 - O(g²)` per step, so thermal fields are lost after `ρ²` steps [paper] |
| Gradient flow alone | Removes a `-1` pattern under noise (`HT.md`) |
| Cubes of `s⁴` blocks only | Isolated defects on a face may then have distance `J^(1/4)`. Their mutual coupling `J/d⁴` stays of order one. With slabs of `s³` blocks the distance is at least about `J^(1/3)` and the coupling tends to zero [paper, given the fourth power, which is a guess of the referee] |

**The power `3/4`.** For the free field a mean over a box with sides `x₁, x₂, x₃` times `ρ` has variance of about `g² log/(x₁x₂ρ²)`, for the two longest sides. With
weight `(x₁x₂x₃)^θ` this is bounded over all boxes if `θ > 2/3`. The seam needs `θ < 2`: the perpendicular mean is `∑_t (t/x₀) t^(-θ/2)` over dyadic widths `t`, which must converge. So any `θ` between `2/3` and `2` serves [paper].

**Why a minimum over `V`.** No flow, no projection, no choice of gauge. It is continuous, it works for every matrix group, and the bound on flat fields is immediate with `V = U`.

**Why the plain action at `j = 0`.** The antihermitian part vanishes at `U V⁻¹ = -1`. Without this term, `V = 1` would hide every `-1` pattern.

## 3. Which requirements are met

| Requirement | Status |
| --- | --- |
| Measurable, nonnegative, bounded on each torus | [Lean] `rough_rough` |
| Reads only the cell and its neighbours | [Lean] `rough_near` |
| Bounded on flat fields, uniformly in period and spacing | [Lean] `rough_flat`, for every double cover |
| Large on a `-1` wall, however sparse the network | [Lean] `rough_wall`: at least `(4 s²)^q` if a piece of side `s` of one sheet is there and `s² ≤ J` |
| Large on a straight defect line, all plaquettes in one plane | [Lean] `rough_line`: at least `(c s/2)^q` for length `s ≤ J`, defect `c` |
| Large on a bent line | [paper]: use a cube with `s⁴ ≤ J` |
| Large on a constant abelian field of strength `F` on a face | [paper] for smooth fields: cost of order `F²ρ⁴` at `ρ` up to `F^(-1/2)`. No proof that no `V` can hide it |
| Gauge invariant | [paper]: transform `V` along with `U` |
| Seam costs a bounded factor `A` | [paper] for the free field; [guess] for SU(2), where the `V` of neighbouring boxes must be joined |
| Bounded mean on typical fields | see below |
| Dangerous patterns at order one scale separation | **not decided**, section 5 |

**Typical fields.** For the free field with `1/g² ~ 1 + m`: a box of `n` blocks at scale `ρ` costs about `n/(1+m)`, with exponential tails for `(1+m) · cost`. There are about `16^m` places. So `(1+m) · cost` is at most a
constant times `n + m`, at all places and scales, and every moment of `h` is bounded uniformly in the spacing [paper].

For SU(2) this needs asymptotic freedom that is **not proved**:

- the bare coupling must satisfy `β ≥ c log D` along the family;
- at each scale the noise must have the size and the tails that perturbation theory gives, uniformly in the spacing.

The first is necessary, not only convenient. `h` with `q = 1` is at least `(1+J)/(D⁴+J)` times the action of the cell [Lean: `action_le_rough`], and `Heals` bounds the mean of `h` [Lean: `Heals.mean_le`]. So the mean action per site must be `O(1/log D)`
[paper, for `q ≥ 1`]. At fixed `β` `HealsUp` fails as `D → ∞`.

## 4. What remains open

- **`Contracts`** (`Rough.lean:26`): two boundary conditions can be coupled in a box, with relative margin `δ` and an error linear in `h` with mean coefficient `φ₀`.
- **`HealsUp`** (`Rough.lean:32`): after resampling, on average over the positions, `h ≤ B + ∑ c_j h_j` with `∑ c_j ≤ c₀ < 1`.

`RoughCondition` (SU(2)) and `RuleRoughCondition` (doubly covered groups) say that both hold for some `q`, `R` and constants with `amplify R c₀ · B · φ₀ ≤ δ`, for all large periods and infinitely many spacings.

[Lean] `RoughCondition C → GradedCondition C (whole C)`, and `RuleRoughCondition C κ → RuleGradedCore C κ`. The converse is not claimed: another `h` might work where this one fails.
For SU(2) nothing else is needed beside the published theorem [Lean: `su2_massGapStrong_of_rough`, by `UltraGraded.lean`].

## 5. Checks for falsity and vacuity

- **Against the simulation.** `HT.md` finds a window of a factor 2 between thermal and dangerous faces, at `D = 2`. There `J = 1`, so this `h` separates them no better. What it gains is growth: at fixed `R` the roughness of a `-1` sheet tends to infinity with `D`, and that of
  typical fields should not. So patterns at the lattice scale leave the window as `D → ∞`. The excess of 5.6 per cell behind a noisy `-1` pattern is seen by the `j = 0` term.
- **Patterns at a fixed physical scale** (`m` bounded), such as the abelian layer, do not gain from `D → ∞`. Whether they order before `h` is large enough is the referee's undecided question. A large `q` helps `Contracts`, and `HealsUp` limits it to about
  `log R / log A`. **This is the most likely place for a failure** [guess].
- **`q = 0`** gives `h = 1`. That is allowed and useless: the error term is then at most of order `φ₀`, so the box must contract for all boundaries, which `FaceOrder` refutes.
- **Not vacuous.** `Heals` bounds the mean of `h`, so for typical pairs the allowed error is small and the box must really contract (`Graded.md` section 6).
- **U(1).** The Lean theorem would give decay, so in the massless phase the condition must fail. It should fail in `HealsUp`: a constant field survives resampling [paper].
- **Smooth fields below the confinement scale** heal only like powers of the distance. So `R` must exceed the confinement scale, as in `FreeField.md` section 8. Naming `h` does not touch this difficulty.

## 6. Next steps

1. Prove the seam bound for `rough q` in the free field, in full.
2. Simulate `HealsUp` and `Contracts` for the constant abelian face with this `h` (the minimum over `V` can be bounded above by smeared fields).
3. Look for a `V` that hides an abelian face. If one exists, `noise` must be changed.

## 7. To add elsewhere

- `MassGap.lean`: `import MassGap.Rough`
- `Audit.lean`: `#print axioms` for `YangMills.LocalBox.Roughness.gradedCondition_of_rough`, `ruleGradedCore_of_rough`, `rough_flat`, `rough_wall`, `su2_massGapStrong_of_rough` (same namespace).

Check: `LEAN_NUM_THREADS=2 lake env lean -j2 MassGap/Rough.lean`, after the other two with `-o`. I did not run the full build or `check.sh`.
