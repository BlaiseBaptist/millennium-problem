# Track MF: the massive free field meets the box criterion

**Verdict.** The massive free field in four dimensions satisfies `GradedContracts`, `Heals` and the smallness condition, with constants
uniform in the spacing [paper]. `dis` need not be changed. The sketch in `Excursion.md` section 5 is right in outline, but its `h` is wrong
if "norm of negative order" means the usual isotropic one: that norm is either infinite on typical fields or amplified without bound at the seam. A norm with
a product weight works.

Two limits of this result:

- The Lean theorem asks for bounded `h`. The field needs a version with second moments instead (section 6) [paper, not done in Lean].
- The mass gap for SU(2) is not touched. The step that uses the mass has no analogue there (section 8).

Labels: **[Lean]**, **[paper]**, **[numerics]**, **[guess]**. Lean file: `FreeFieldEnergy.lean`, axioms `propext`, `Classical.choice`, `Quot.sound`.
Constants are crude on purpose. Only their independence of `a` matters.

## 1. Setting and choice of `h`

- Sites `aZ⁴`, `1/a` an integer, `a ≤ 1/4`, `am ≤ 1`. Cells are unit cubes `[c, c+1)⁴`. `n = 2R + 1`.
- Action `½ ∑ a⁴ (∑_μ ((φ(x+ae_μ) - φ(x))/a)² + m² φ²)`.
- `ω(p)² = m² + ∑ (4/a²) sin²(a p_i/2)` for `p` in three dimensions, and `ω̃ = (2/a) arsinh(aω/2)`. Then `0.72 ω ≤ ω̃ ≤ ω` and `ω ≥ (2/π)|p|`.
- `κ = 0.36 m` is the decay rate used below. The true rate is close to `m`.
- The box sees only the sites next to it. They lie in the first or last layer of the neighbouring cells.

A **wall** of a cell `y` is its first or last layer in one of the four directions. There are 8. Each is a unit three-dimensional cell.

**The norm.** Fix `β = 5/6`. For a wall `W` let `f = 1_W φ` and

`N_W(φ)² = ∫ ∏_{i=1..3} (1 + |p_i|)^(-β) |f̂(p)|² dp/(2π)³`, over `|p_i| ≤ π/a`, with `f̂(p) = ∑ a³ f(x) e^(-ipx)`.

**The roughness is `h_y = ∑_W N_W(φ)`, over the 8 walls of `y`. The power is `p = 1`.** It reads only the cell `y`.

Any `β` with `2/3 < β < 1` works:

- `β > 2/3` makes `N` finite on typical fields (Lemma 2);
- `β < 1` makes sharp cuts harmless (Lemma 1) and keeps the seam bounded (Lemma 4).

**The isotropic norm fails** [paper]. Take the weight `(1 + |p|²)^(-s)` instead.

- A typical field on a hyperplane has spectrum `1/(2ω)`. The mean square is `∫ |p|^(-2s-1) d³p`, so `s > 1` is needed.
- Take boundary data `k^s η(x) cos(k x₁)` with `η` smooth, on one layer. Its norm is of order one. Its harmonic extension is about `k^s η cos(k x₁) e^(-k x₀)`. On
  the perpendicular wall `x₁ = 0` it has norm of order `k^(s-1)`. With `k` near `1/a` this is unbounded for `s > 1`.
- Superposing many `k` gives `a^(-(s-1/2))`.
- So `Heals` fails for every `c₀` as `a → 0`. The old walls do not show the danger, since the data sit on one layer.

## 2. Five lemmas

Put `σ = β/2 = 5/12`.

**Lemma 1 (cuts).** [paper] Multiplication by the indicator of a unit interval has norm at most `M = 1 + π tan(πσ) ≤ 12.8` in the one-dimensional norm with
weight `(1+|p|)^(-β)`, uniformly in `a`.

*Proof.* Let `E` be the operator in Fourier space and `w = (1+|p|)^(-σ)`. `E` has norm at most 1 in `L²`. The kernel of `w E w⁻¹ - E` is at most
`(1/2π) |(P/Q)^σ - 1| · π/|P - Q|`, with `P = 1+|p|`, `Q = 1+|q|`, because `|P - Q|` is at most the periodic distance of `p` and `q`. The factor
`(P/Q)^σ - 1` removes the singularity. Schur's test with `P^(-1/2)` gives `∫₀^∞ |s^(∓σ) - 1|/|s - 1| · s^(-1/2) ds = π tan(πσ)`, finite for `σ < 1/2`. ∎

**Lemma 2 (typical size).** [paper] `E N_W(φ)² ≤ 35` for the field on `aZ⁴`, uniformly in `a` and in `m`. For the field `ζ` in a box with zero boundary
values, `E N_W(ζ) ≤ E N_W(φ) ≤ 6`.

*Proof.*
- The covariance on a hyperplane has symbol `1/(2ω √(1+a²ω²/4)) ≤ π/(4|q|) ≤ (π/(4√3)) ∏ |q_i|^(-1/3)`.
- So `E N² ≤ (π/(4√3)) J³`. Here `J = ∬ (1+|p|)^(-5/6) D(p-q) |q|^(-1/3)`, with measure `dp dq/(2π)²` and `D(p) = min(1, π²/p²)`.
- By rearrangement `J ≤ (∫ D dq/2π) · (∫ (1+|p|)^(-5/6) |p|^(-1/3) dp/2π) = 2 · B(2/3,1/6)/π ≤ 4.26`. This needs `β + 1/3 > 1`.
- `φ = ζ + η` with `η` harmonic in the box, independent and of mean zero. By Jensen `E N(ζ) ≤ E N(ζ + η)`. ∎

**Lemma 3 (far from the boundary).** [paper] Let `u` be the harmonic extension of data `ψ` on one face cell `c`, zero on the rest of the boundary. If `κn ≥ 1` and `x` is at
sup-distance `r ≥ 1` from `c`, then `|u(x)| ≤ C₁ e^(-κr) N_c(ψ)`, with `C₁ = 3·10¹¹`.

*Proof.*
- `u(x) = ∑_t a³ P(x,t) ψ(t)`, where `P` is the normal difference of the Green function of the box.
- By reflection `P` is a sum over images of `2 ×` central differences of the Green function `G` of `aZ⁴`.
- Take the largest coordinate of `x - t` as time. Mixed differences of `G`, at most one in each tangential direction and one normal, are at most
  `∫ ω^(j-1)/2 · e^(-0.72 ω r) dp/(2π)³`, `1 ≤ j ≤ 4`. This is at most `6.3·10⁴ e^(-κr)`. The images add a factor `2820`.
- Summation by parts bounds the transform of `1_c g` by `(sup|g| + sup|Dg|)(1+π)/(1+|p|)` in each direction. The dual norm is finite because `β < 1`. It gives a
  factor `188` for each of the 8 mixed differences. ∎

**Lemma 4 (the seam).** [paper] For `c` as above and any wall `W` inside the box, at any position, `N_W(u) ≤ (8A + C₁ e^(-κ)) N_c(ψ)` with `A = 7400`.

*Proof.* At most 8 images of `c` are closer than 1. The others are bounded by Lemma 3, since `N_W ≤` sup norm. Each near image is the
half-space extension `v̂(p, x₀) = e^(-ω̃(p) x₀) ψ̂(p)`, with `x₀ ≥ a` the distance to the boundary layer.
- *Parallel walls.* The multiplier is at most 1. Then cut: `M³ ≤ 2100`.
- *Perpendicular walls*, `x₁` fixed. In the variables `x₀ → q` and `p₁` the kernel is at most `min(1, 9.7/(|p₁|+|q|)) ≤ 11.7/(P + Q)`. The norm to bound has kernel
  `(P/Q)^σ/(P+Q)`. This is Hilbert's inequality: `∫₀^∞ s^(σ-1/2)/(1+s) ds = π/cos(πσ)`, finite exactly for `β < 1`. So the factor is `11.7/cos(75°) ≤ 45.3`. The two other
  directions are cut: `M² ≤ 162`. ∎

**Lemma 5 (one coupling for a nested family).** [paper] Let `D₁ ⊇ D₂ ⊇ … ⊇ D_l` be sets of cells and `P, P'` two laws on `D₁`. There is one coupling for which, for every `ρ`
at once, the two configurations differ somewhere in `D_ρ` with probability at most the total-variation distance of the laws on `D_ρ`.

*Proof.* Couple the common part `P ∧ P'` on the diagonal. Project what is left to `D₂`, couple the common part there on the diagonal, and extend
it to `D₁` by the conditional laws of the two remainders. Go on. The mass on which they agree on `D_ρ` is then at least the mass of the common part of the laws on
`D_ρ`. ∎ (This is the known maximal exact coupling.)

## 3. `GradedContracts` (question 1)

**Two boundary conditions differ by a shift.** Given the outside, the field is `ζ + Hφ`. `ζ` does not depend on the outside. `Hφ` is the harmonic extension. So the laws for `U` and `V` differ by the
shift `u = H(U - V)`.

**Cells next to a changed cell are lost.** If `u ≈ s` near the boundary, any function equal to `u` on such a cell and `0` on the boundary layer pays `s²/a` in the last bond. For a
shift of order one the Cameron-Martin norm grows like `a^(-1/2)` or faster, and the total-variation distance tends to 1. This is harmless: `dis` never exceeds 1.
Only the number of such cells matters.

**The coupling.** Let `Y` be the set of cells next to the box where `U` and `V` differ, and `ρ(z)` the distance from `z` to `Y` in cells. Let
`D_ρ = {z : ρ(z) ≥ ρ}`. Use Lemma 5 for this family. The coupling depends on the pair, as the definition allows.

**The bound, for `ρ ≥ 3`.**
- Let `χ` be `0` up to distance `ρ - 2` from `Y`, `1` from `ρ - 1` on, and linear between. Then `χu` equals `u` on `D_ρ` and vanishes on the whole boundary. So the distance on `D_ρ` is at most
  `‖χu‖/√(2π)`, with `‖·‖` the energy norm.
- `‖χu‖² = ∑_bonds a² (χ - χ')² u u'`: only bonds where `χ` varies count [Lean: `energy_cutoff_harmonic`, `energy_cutoff_le`].
- So `‖χu‖ ≤ 2 (∑ a⁴ u²)^(1/2)` over distance at least `ρ - 2`. Write `u = ∑_{y∈Y} u_y` and use Lemma 3:

`P(some cell of D_ρ differs) ≤ C₂ e^(-κ(ρ-2)/2) ∑_{y∈Y} (h_y(U) + h_y(V))`, `C₂ = (2/√(2π)) C₁ V`, `V² = 8(1/κ + 6/κ² + 24/κ³ + 48/κ⁴)`.

**The influences.** Choose `r₁ ≥ 3`. Let `y` run over the face cells of the box `i`.
- `k_i(y,z) = 1` if `|y - z| ≤ r₁`, else `0`. If `ρ(z) ≤ r₁` this gives the bound 1.
- `φ_i(y,z) = ε = C₂ e^(-κ(r₁-2)/2)`. If `ρ(z) > r₁` this gives the bound above.

**The averages.** A given `y` is a face cell for at most `8n³` of the positions, and `z` lies in `n⁴` boxes. So

`mean of ∑_y k ≤ 8 (2r₁+1)⁴ / n`, and `φ₀ ≤ 8 n³ ε`.

With `n ≥ 16 (2r₁+1)⁴` the relative margin is `δ = 1/2`. No level `K` is needed, however rough the boundary. **The bound is linear in the number of
differing cells and in `h`.** The total number of far cells is paid for by `ε`.

**Choosing the coupling by distance to the face instead of to `Y` is not enough.** All `8n³` face cells would then count for `z` near the face. The mean of `∑ k` would be of order `n² r₁`.

## 4. `Heals` (question 2)

If `y` is outside the box, `h_y` is unchanged. This is the case for at most a fraction `8/(2R+3)` of the positions that touch `y`. If `y` is inside, Lemmas 2 to 4 give

`E h_y ≤ 8·6 + 8 ∑_c q(y,c) N_c(old)`, with `q ≤ 8A + C₁e^(-κ)` for `|y - c| ≤ 1` and `q ≤ C₁ e^(-κ(|y-c|-1))` beyond.

There is no cut wall: each wall lies in one cell, which is wholly inside or outside. **The seam costs the finite factor `8(8A + C₁e^(-κ))` for each neighbour, at a fraction of
order `1/R` of the positions.** Average over positions:

**`B = 48`, and `c₀ ≤ 8 [1 + 5184 A + C₁(648 e^(-κ) + 8 S)] / (2R+3)`**, with `S = ∑_{j≥2} ((2j+1)⁴ - (2j-1)⁴) e^(-κ(j-1))`, of order `κ^(-4)` for small `κ`.

So `B` does not depend on `a`, `R` or `m`. And `c₀ ≤ 1/2` for `R ≥ C (1 + m^(-4))`.

**Other powers.** For `h^p`, `p ≥ 1`:
- `c₀` becomes at most `(constant)^p / R`. So `p` is at most of order `log R`, in agreement with the referee.
- `B_p ≤ 2^(p-1) (48 √p)^p`, by the Gaussian moments of a Hilbert norm. For fixed `p` it does not depend on `R`. For `p = c log R` it is `R^(O(log log R))`.
- Here `p > 1` gains nothing. `p = 1` is the best choice.

## 5. The smallness condition (question 3)

With `c₀ = δ = 1/2`: `amplify ≤ 24·6000⁴·2·(R+2)⁴ ≈ 6.3·10¹⁶ (R+2)⁴`. The condition is

`6.3·10¹⁶ (R+2)⁴ · 48 · 8(2R+1)³ · C₂ e^(-κ(r₁-2)/2) ≤ 1/2`.

So `r₁ = 2 + (2/κ)(7 log R + constant)` is enough. **`amplify` enters only through its logarithm.** The other conditions are `R ≥ 8(2r₁+1)⁴` and `c₀ ≤ 1/2`. All three hold for

**`R ≥ C (1 + m^(-4)) (log R + C')⁴`.** So the condition can be met.

| `m` (inverse cells) | `r₁` | `R` needed by contraction | `R` needed by healing |
| --- | --- | --- | --- |
| 0.1 | 24020 | `4·10¹⁹` | `5·10²¹` |
| 1 | 2034 | `2·10¹⁵` | `6·10¹⁷` |
| 10 | 174 | `10¹¹` | `4·10¹⁴` |
| 100 | 14 | `6·10⁶` | `3·10⁸` |

- These are proved sizes, not true sizes. `C₁` and `A` are far too large. The column for healing would fall most with better constants [guess].
- The power `m^(-4) log⁴` comes from excluding a changed cell in a ball of radius `r₁`.
- Cells may be made longer in physical units. That raises `m` per cell. The bounds stay uniform as long as `am ≤ 1`.

## 6. Unbounded spins

`Rough` asks that `h` is bounded on each torus. Here it is not.

- **Cutting `h` at a height `H` does not work directly.** `min(h, H)` need not heal: a cell with small weight `c(y,j)` and huge `h_j` can put `h_y` at `H`.
- **Change of the theorem** [paper, read off `GradedCore.lean`]. Replace boundedness by: `h_y` is integrable for each heat bath, and square integrable for the Gibbs measure.
  - `graded_block` and `graded_step` use only integrability of `h` under the couplings.
  - The recursion for `∑ a + λ ∑ b` in `graded_relaxes` does not use the bound.
  - Only the last lines do, and `relaxes_of_osc`, which takes a bound uniform in `U, V`. `Relaxes` itself is a statement in mean square. There `sup h` becomes `1 + ∑_y (h_y(U) + h_y(V))`. Its square has a finite mean, so one gets decay in mean square with some constant. That is all that is
    used, since the constant is removed afterwards by `norm_pow_le_of_decay`.
- The heat bath integrals are finite by Lemmas 2 to 4, and Gaussian moments give the second moment.
- For gauge groups the spins are compact and nothing changes.

The change is small, but it has not been made in Lean.

## 7. The limit `m → 0` (question 4)

**Where the constants fail.** `κ → 0`. Then `S → ∞`, `r₁ → ∞`, and no `R` serves all `m`. `B` and `A` stay finite: only the decay of the harmonic extension is lost.

**For this `h`, a lower bound** [paper]. The extension of the constant `1` is at least `1 - m²(2R+2)²/8`. Put a constant `s` into `Heals` and let `s → ∞`. As `h(1) ≥ 0.75`,

`c₀ ≥ 1 - 1.4 m² (2R+2)²`.

So `c₀ ≤ 1/2` forces `R + 1 ≥ 0.29/m`. The box must be longer than the correlation length. At `m = 0`, `c₀ ≥ 1`.

**At `m = 0`, for every translation invariant `h` that is finite on constants** [paper].
1. Update a random translate of a grid of boxes, 4 cells apart. By `Heals`, the mean of `h` from any constant start falls below `2B/(1-c₀)`.
2. Start from `0` and from a constant `s`. The second law is the first, shifted by `s`. Its variance is at most that of the massless field, which is finite in four dimensions.
3. Take independent copies `U`, `V` of the two. `GradedContracts` and the smallness condition bound the mean chance that `z` differs by
   `1 - δ + 4 φ₀ B/(1-c₀) ≤ 1 - δ/2`.
4. As `s → ∞` the two laws on `z` separate, so this chance tends to 1. Contradiction.

So the criterion fails at `m = 0`, as it must. If `h` sees constants, `Heals` fails. If it does not, contraction fails.

## 8. What carries over to SU(2)

| Step | SU(2) at weak coupling |
| --- | --- |
| Lemma 5 and the family `D_ρ`, chosen by distance to the changed cells | Carries over, for any model |
| Count of positions: cost `r₁⁴/R`, and seam cost `1/R` | Carries over |
| Smallness from `ε` exponentially small in `r₁`, with no level `K` | Carries over, if influences decay exponentially and are at most polynomial in `h` |
| Product weight with `2/3 < β < 1` | Suggested for the gauge field, which has the same dimension [guess]. The norm must be made gauge invariant |
| New field = fixed noise + linear function of the boundary | Only approximately, for weak fields |
| **Lemma 3: boundary data decay at rate `κ > 0`, at every size** | **No analogue** |

**The single missing step is Lemma 3.** For the free field the mass is in the action. For SU(2) the action has no mass term. Below the confinement scale the linearized field is massless, and
section 7 applies: `c₀` tends to 1 and no box works. So the box must be longer than the confinement scale, where the comparison with a free field is lost. Decay of the influence of a
boundary inside such a box is the mass gap in a finite box. The criterion moves the problem there. It does not solve it.

**Consequences for the choice of `h`.**
- Test each candidate on **perpendicular** walls behind a seam, not only on slabs parallel to the face. The isotropic norm passes the parallel test and fails the other.
- The factor `A > 1` of the referee is no obstacle if it is uniform in `a` and `h` grows like a power.
- A small `p` is enough where influences decay exponentially. The high powers discussed in `Graded.md` are needed only for a pattern that orders a layer. The free field has no such pattern, so this test
  says nothing about it.

**What the test shows.** The criterion is not refuted by the continuum limit, by `(1/a)⁴` spins in each cell, or by `dis`. It is no evidence that SU(2) meets it.

## 9. Numerical check

[numerics] Largest ratio of norms, from data on one unit cell to the perpendicular wall. Tangential momenta `p₂ = p₃ = 0`, `m = 1`, weight `(1+|p|)^(-b)`:

| `1/a` | 32 | 64 | 128 | 256 | 512 |
| --- | --- | --- | --- | --- | --- |
| `b = 5/6` (product weight used here) | 0.758 | 0.845 | 0.929 | 1.012 | 1.093 |
| `b = 2.2` (isotropic, `s = 1.1`) | 1.99 | 2.84 | 4.10 | 5.99 | 8.86 |

- The second row grows by a factor close to `2^(0.6) = 1.52` per halving, as section 1 predicts.
- The first row grows slowly and has not converged. It does not show boundedness by itself. That rests on Lemma 4, whose bound for this ratio is `45.3`.
- `E N²` for `b = 5/6`: `0.152`, `0.180`, `0.205` at `1/a = 32, 64, 128`. The bound is 35.

## 10. Open

1. The version of `graded_relaxes` with second moments, in Lean.
2. Better constants in Lemmas 3 and 4.
3. For SU(2): any proof of decay from the boundary in a box above the confinement scale.
