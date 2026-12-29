# Referee: the criterion that allows rough boundaries

The mass gap is not proved or refuted. Reviewed at `4426549`. Lean file: `RefereeExcursion.lean`, axioms `propext`,
`Classical.choice`, `Quot.sound`. Labels: **[Lean]**, **[paper]** (argued, not formalized), **[guess]**.

## Verdict

1. **I have no refutation of `ExcursionCondition` for every `h`.** It stays open.
2. **The candidate `h` of `Excursion.md` section 4 fails both hypotheses**: `Heals` [paper, for the free field; guess for SU(2)] and
   `PairContracts` [guess, on the same basis as `FaceOrder`].
3. A slower `h` with a sup over smaller regions avoids both faults. Whether its window is empty depends on a critical coupling
   that I cannot estimate well enough. Section 6 specifies the simulation.
4. The hypothesis is not vacuous or cheap [Lean].

## 1. `Heals` fails for `h = exp(λ · sup ...)`

**The step in doubt is false.** "`log h` just inside a face exceeds its largest value nearby by at most a constant" fails by a
*factor*. Let `X` be the largest slab action before resampling. One can choose the old configuration so that after resampling the
slab action at the seam is at least `A X` with a fixed `A > 1`. The old inside is arranged to carry less action near the seam than the
harmonic field that replaces it.

- *Free field* [paper, with a numerical search]. Take a field `φ(x₀) cos(k x₁)`, replaced for `x₀ > 0` by `φ(0) exp(-k x₀) cos(k x₁)`. A
  local search over old profiles, with the sup over dyadic `r` and all slabs parallel to the face, gave `A = 1.07` to `1.08` without smoothing.
  With smoothing `A` was larger, from `1.3` up, but there the value depends on the strength of smoothing and on the grid. These are lower bounds.
- The mean of the new roughness is at least `exp(λ (A X - O(b r⁻³)))`, by Jensen. It happens for a fraction of order `1/R` of the
  positions, which does not depend on `X`. So `Heals` would need `exp(λ (A - 1) X) ≤ const · R` for all `X`.
- `X` is not bounded as `a → 0`. At scale `1/k` a weak field `F = ηk²` has `X` of order `η² k³ / g²(1/k)`, against the subtraction
  `b k³`. For small fixed `η` the nonlinear terms are a small correction, and `1/g²` grows like `log k`. So I expect the same for SU(2) [guess].

**What this forces** [Lean: `Heals.amplify`; the rest paper]. Let `h = G(X)` with `G` increasing. If a seam amplifies by `A` for a
fraction `c/R` of the positions, then `G(A X) ≤ (R/c)(B + c₀ G(X))`. So `G` grows at most like the power `log(R/c) / log A`.
A power `h = X^p` with `p` below that is not excluded.

**Consequence for the window.** `K` is at least `healing · B`, about `R^48 B`. As `G` gains at most a factor of order `R` for each
factor `A` in `X`, the allowed action satisfies

`X_max ≥ A^n · X_typical`, with `n` close to `48` for large `R`.

So a larger `R` neither helps nor hurts much. This replaces the remark that only `log K` enters.

**Mean of a typical `h`.** `Heals` implies a mean of at most `B / (1 - c₀)` [Lean: `Heals.mean_le`]. The proposed `h` probably has
bounded mean if `b` is above the mean action per block and `λ` is small [guess]. This is not where it fails.

## 2. `PairContracts` fails for the same `h`: a sparse pattern

The slabs `Σ` have the area of a cell, so `h` sees only the *average* action at each scale. Use the `-1` pattern of `RefereeBox.md` on a
network of walls: thickness `M` lattice steps, spacing `S`, in the three directions of the face [guess].

- The action per site of the face is about `c β M / S`. It is below the typical value `b` if `S ≥ 3 c β M / b`.
- So the spacing needed is a multiple of `a log(1/a)`, which tends to `0` in physical units. Smoothing at a larger scale removes the pattern.
- Then `h` is at its typical level, whatever `K` is. Each wall is far above the critical stiffness when `β M` is large, and the walls are
  connected in three dimensions. So the network should order across the whole face, and the count of `RefereeBox.md` applies.

**Repair.** Take the sup also over cubes of side `s ≥ r` along the face, with threshold `b (s/r)³ + b' log(1/r)`. Typical fields should pass. A
wall is seen once a cube contains more than a bounded number of its blocks. Isolated pieces remain at density of order `g²`. Their
interaction through a face with fixed links should fall like the fourth power of the distance, so the total coupling should tend to zero [guess].

## 3. The constant abelian field

`F` is the field strength in physical units. The layer has thickness `F^(-1/2)` and stiffness of order `1/g²(F^(-1/2))`. For SU(2) at one loop
`4/g²` grows by `0.19 log F`. The action per unit area is about `F^(3/2)` up to logarithms.

- With section 1, `log F` can exceed its typical value by `(2/3) · 48 · log A`. So `4/g²` rises by about `5.9 log A`:

| `A` | 1.07 | 1.4 | 2 |
| --- | --- | --- | --- |
| Rise of `4/g²` | 0.4 | 2.0 | 4.1 |

- A typical field just below the threshold corresponds to a layer with lattice coupling of very roughly `2.3` to `2.7` [guess]. So the strongest allowed
  layer is at about `3` to `7`.
- **Critical value: not known.** The `-1` pattern gave no response at `β = 2.6` and a weak one at `6` and `10` (`L = 8`). The abelian layer has a
  smaller symmetry and may order sooner. The three-dimensional XY model suggests a critical `β` of about `2` if the charged field has its largest
  size, and more if it is smaller.

The two ranges overlap. **So I cannot decide whether the window is empty.** A sharper proof with a smaller power than 48 would lower the first
range in proportion.

## 4. Other patterns

| Pattern | Result |
| --- | --- |
| Smooth non-abelian fields | They break more of the colour symmetry, so there is less to order. No new danger found [guess] |
| Instantons cut by the face | Action `8π²/g²` each. Local effect at their own size. No order found [guess] |
| Boundary holonomies | A flat field on the boundary of a cube is pure gauge, and `SU(2)` is simply connected. No obstruction [paper] |
| Many scales at once | Each scale costs its own action and is tested on its own. Not studied further |
| Low roughness spread over the face | Section 2. Dangerous for the proposed `h` |

## 5. Vacuity, constants and pairs

- **`h ≤ K` always happens somewhere** [Lean: `exists_not_rough`]. The two hypotheses and the lower bound for `K` give, for every box, an allowed
  configuration with `h ≤ K` near it. The first hypothesis is used, through `δ ≤ (2R+1)⁴`. The proof is Markov's inequality, so it also shows
  that most configurations are of this kind.
- **Constant `h`, or any `h ≤ K`** [Lean: `blockContracts_of_pair`, `not_pairContracts_of_faceOrder`]. Then `PairContracts` implies
  `BlockContracts`, and `FaceOrder` refutes it.
- **U(1).** The Lean theorem holds for U(1) too, so no choice of `h` gives a false conclusion. The hypotheses must fail there, given the
  massless phase and `SmoothInBoxes` [paper].
- **All pairs or one cell?** The pair form is stronger when nothing is rough [Lean]. The one-cell form is **not enough for this proof**: to go from `U`
  to `V` one cell at a time passes through mixtures, and their seams can be rough even if `U` and `V` are not. A gauge transform of `U` is an
  example [paper]. It would be enough if the configurations with `h ≤ K` near the box were joined by one-cell changes among themselves,
  with no cell changed more than a bounded number of times. In the free field the pair form costs nothing extra, since mean shifts add up [paper].
  I see no reason to drop it.

## 6. Simulation for track HT

**A. Constant abelian field (decides section 3).**

- SU(2) Wilson action. Sites `x₀ = 1..T`, `T = 8`; `x₁, x₂, x₃` periodic with side `L`. Links based at `x₀ = 0` are fixed; links at `x₀ = T + 1` are `1`.
- Fixed face: `U₂(0, x) = exp(i θ x₁ σ₃)`, all other links at `x₀ = 0` equal to `1`. `θ = 2πm/L`. Use `θ = π/8, π/4, 3π/8, π/2`.
- `β = 2.4, 3, 4, 5, 6, 8, 10, 14, 20`. `L = 16, 32, 48`; `T = 16` once as a check.
- Pin: on the fixed links in directions 1, 2, 3 of a cube of side 4 at the origin of the face, multiply by `exp(i 0.6 (cos χ σ₁ + sin χ σ₂))`.
- Measure on the links with `x₀ = 1`: write a link as `a₀ + i a·σ` and put `w = a₁ + i a₂`. The fixed links in direction 0 fix the gauge there.
- Run two independent copies with pins `χ` and `χ'`. In a cube of side 4 at distance `L/2` along all three axes take
  `O = mean of w_U · conj(w_V)`. Report `⟨O⟩ / ⟨|w|²⟩` for `χ' - χ = 0`, `π/2` and `π`.
- **Ordered** if `⟨O⟩ / ⟨|w|²⟩` follows `χ - χ'` and does not fall from `L = 16` to `48`. Report the smallest such `β` for each `θ`.
- **Reading.** Critical `β` above 7 for every `θ`: the window is open for this pattern. Below 3 for some `θ`: probably empty with the present power 48.
  Between: a smaller power is needed.
- At least two starts per point, one ordered and one random, with error bars.

**B. Sparse pattern (tests section 2).**

- As A, with the `-1` pattern: `U₂(0, x) = -1` if `x₁` is odd and `x` lies in a wall, else `1`. Walls: `x_j mod S < M` for some `j` in `1, 2, 3`.
- `M = 4`, `S = 8` and `16`; `L = 16, 32, 48`; `β = 20, 40`. Pin of side 2 inside a wall, about axis 1 or 3, as in `RefereeBox.md`. Measure in a wall
  at distance `L/2`.
- Ordered if the response does not fall with `L`. Also report the action per site of the face for `S = 8, 16`, minus that of a trivial face.
