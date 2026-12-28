# Track DP: a box criterion that allows rough boundaries

**The mass gap is not proved.** This track replaces `BoxCondition`, which is probably false
([RefereeBox.md](RefereeBox.md)), by a criterion that excludes rough boundary conditions and asks that they heal. The
criterion gives `LocalDecay` (Lean). Whether it holds for SU(2) at weak coupling is **open**. I found no refutation, but the two
hypotheses do pull against each other (section 4).

Labels: **[Lean]** proved in Lean, **[paper]** proved on paper, **[guess]** neither.

Files, in import order: `ExcursionPair`, `ExcursionCore`, `ExcursionRelax`, `ExcursionTorus`, `Excursion`. Axioms: `propext`,
`Classical.choice`, `Quot.sound`. No text or code was copied.

## 1. The criterion

Boxes are cubes of `2R + 1` cells, at all positions `i`. Choose a roughness `h y ≥ 0` for each cell `y`. It reads the links of
`y` and its neighbours, so it also sees the seams between cells.

1. **`PairContracts`.** Take two configurations with `h j ≤ K` for all `j` within `R + 2` of the centre of the box. The two heat
   baths can be coupled so that the cell `z` differs with probability at most the sum of `k_i(y,z)` over the cells `y`
   that differ. For each `z`, the sum of `k_i(y,z)` over `y` and over the boxes that contain `z` is at most their number minus `δ`.
2. **`Heals`.** For each `y`, average over the boxes that can change `h y`. The expected new roughness is at most
   `B + ∑ c(y,j) h(j)`, with `∑_j c(y,j) ≤ c₀ < 1` and `c(y,j) = 0` for `j` further than `2R + 3`.
3. **Size of `K`.** `K ≥ healing R δ c₀ * B`.

`R, δ, c₀, B, K` are the same at all large periods and infinitely many spacings. `h` may depend on both.

The configurations in 1 include the old links inside the box. So a boundary that admits no smooth interior is
excluded too. This makes the hypothesis weaker.

The threshold [Lean] grows like `R^48` for fixed `δ` and `c₀`. It is not optimized: for `δ = c₀ = 1/2` its natural logarithm is
98 at `R = 1` and 209 at `R = 20`.

## 2. The proof (paper, and all of it in Lean)

For configurations `U, V` let `d_z` be `1` if they differ in the cell `z`, else `0`. Put `H_y = h_y(U) + h_y(V)` and
`S_y = ∑_x exp(-η|x-y|) d_x`. Consider functions `f` with

`|f(U) - f(V)| ≤ ∑ a_z d_z + ∑ b_y H_y S_y^α` for all `U, V`,

where `α` is small. Apply the mean of the `n` block heat baths.

- **No rough cell near the box.** Use the coupling of hypothesis 1. The new `d_z` is bounded by `∑ k_i(y,z) d_y`.
- **A rough cell `j` near the box, and a difference near the box.** Use any coupling, and `1 ≤ H_j/K`. As `S_j^α` is of order one,
  the cost is at most `const · H_j S_j^α / K`.
- **No difference near the box.** Fill the box in the same way in both.
- **The roughness terms.** One update adds at most a box of new differences. Summed over the boxes, `S_y` grows by at most `L S_y`,
  so `S_y^α` grows by at most `α L S_y^α`. Here `L` is a power of `R`. If `y` is resampled, hypothesis 2 applies, with a factor
  `((1 + L) e)^α`, close to `1`. The constant `B` gives `B ∑_y b_y S_y^α`, which is at most `const · B ∑_x d_x`.

The sums `A = ∑ a` and `D = ∑ b` then satisfy, with `σ = (1 - c₀)/2`,

`n A' ≤ (n - δ) A + const · B · D` and `n D' ≤ (n - σ) D + (const / K) A`.

If `K/B` is large, a weighted sum of the two contracts at rate `min(δ, σ)/2` per sweep. On a fixed torus `h` is bounded, so this
gives relaxation in mean square with some constant. By `norm_pow_le_of_decay` that constant can be taken to be `1`. This is
`GapCondition`, and the existing proof takes over.

**Why the power `α`.** Near a rough cell one update can multiply the number of differences by the volume of a box. With `α = 1` that
growth beats the healing unless `c₀` is tiny.

**Published conditions, checked.** Conache, Kondratiev, Kozitsky and Pasurek
([arXiv:1501.00673](https://arxiv.org/abs/1501.00673), (2.9) to (2.14)) treat single sites on a graph of degree `Δ` and chromatic number `χ`.
They ask for contraction in total variation for `h ≤ K`, for `∑ c < 1/Δ^χ`, **not** `∑ c < 1`, and for an explicit lower bound on `K`.
Their constant `B` is `1`. The version of Conache, Daletskii, Kondratiev and Pasurek (J. Math. Phys. 2018, Theorem 29) also has a small threshold for
`∑ c`. Both bound correlations or uniqueness with sup norms or moments. I did not see the texts of Dobrushin and Pechersky (1983) or
Belitsky and Pechersky. The statement here, with `∑ c ≤ c₀ < 1` and mean squares, is not quoted from any of them; I do not
know if it is new.

## 3. In Lean

| Theorem | Content |
| --- | --- |
| `step` | One sweep, for any finite system with block updates |
| `relaxes_of_excursion` | The two hypotheses give relaxation, for any finite geometry with the listed counts |
| `torus_relaxes` | The same on the torus, with the threshold `healing` and the rate `healRate` |
| `gapCondition_of_excursion` | `ExcursionCondition` gives `GapCondition`, for any `Sectors` |
| `localDecay_of_excursion` | `LocalDecay`, given also `SmoothInBoxes`, `SectorsInvisible` and `BoxesPositive` |
| `localDecay_of_excursion_whole` | One sector: `LocalDecay` from `ExcursionCondition` and `SmoothInBoxes` |
| `su2_massGapStrong_of_excursion` | SU(2), from the published theorem and these two open clauses |
| `excursionCondition_of_tiny` | The criterion holds at strong coupling, in the case of `boxCondition_of_tiny`, with `h = 0` |

**Flux sectors.** The theorems above hold for every `Sectors`. The version for `LocalSectors` (`CoreBox`) is not done, and is not
a small change. There the error off the core carries explicit constants, and here the constant contains the maximum of `h` on the
torus. That maximum may grow faster than any power of `1/a`.

## 4. Kill tests

**U(1), weak coupling: fails, as it should.** [Lean] gives decay for every choice of `h`, against the massless photon. This uses the known
massless phase, and `SmoothInBoxes`, which holds for the free field. Directly [paper, free field]: a constant field survives resampling, so
for an `h` that grows with the field, `Heals` needs `c₀ ≥ 1`. If instead `h ≤ K` allows two constant fields that differ by much more than the
fluctuations, every cell of the box tells them apart, whatever `R` is, and `PairContracts` fails.

**SU(2) in five dimensions, weak coupling: fails if the Coulomb phase exists**, which is believed but not proved. The abstract theorem does
not depend on the dimension; the Lean torus has dimension four. Directly [guess]: weak constant abelian fields survive, as for
U(1), while the box is small compared with the length at which such a field feels the non-abelian terms. For larger boxes I rely on the theorem and
have no direct mechanism.

**The referee's face pattern: excluded, if `h` is chosen well.** [guess] The alternating `-1` on a face costs action of order
`β/a³`, in lattice units `β D³`. Two natural choices of `h` do **not** exclude it:

- the action divided by the number of plaquettes, since `β D³ / D⁴` tends to `0`;
- the largest local action over all places and scales, since typical fields already have local peaks of order `log(1/a)`.

**Candidate `h`.** [guess] For each length `r = 2^(-k)` between `a` and `1`, smooth the field at scale `r`, for example by the gradient flow, and let
`E_r(Σ)` be its action, with coupling `g(r)`, in a slab `Σ` of thickness `r` near the cell. Put

`h = exp(λ · sup over r and Σ of (E_r(Σ) - b r^(-3))₊)`, with `λ` small and `b` large.

A typical slab has action of order `r^(-3)`, so `h` should have bounded mean uniformly in `a`. A face pattern at scale `r` has
action `r^(-3) log(1/r)`, so it is excluded when `r` is small. The exponential matters: `K` is a high power of `R`, but
only `log K`, about `48 log R`, enters the allowed action.

**Variants.**

| Pattern | Result |
| --- | --- |
| Pattern on a small patch | Allowed if the patch is small in physical units. It orders only its own neighbourhood |
| One rough cell | Heals unless the cell is outside the box; that happens for a fraction of order `1/R` of the positions. Fine if the effect is local |
| Pure gauge roughness | Harmless [paper]. On the lattice a gauge transformation of the boundary extends by `1` to the inside |
| **Constant abelian field on the face, `h` just below `K`** | **The dangerous one**, see below |

**The two hypotheses pull against each other.** [guess] A strong abelian field on the face keeps a U(1) symmetry. Behind it lies a layer
of charged fields of thickness `F^(-1/2)`, which can break that symmetry or form a crystal. The layer is three-dimensional with stiffness of order `1/g²(F^(-1/2))`,
which grows with `F`. If it orders, one cell of the boundary steers the whole layer. By the referee's count `PairContracts` then fails. So:

- `K` must be above `healing R δ c₀ * B`, which grows with `R`;
- `K` must be below the level where such a layer orders.

This is not a contradiction. The stiffness grows only like the logarithm of `F`, and one box size is enough. But for a given `h` the
criterion is probably false for very large `R`, and can only hold in a window of `R`. I have no estimate of the critical stiffness, so I
cannot say that the window is not empty. A smaller threshold than `R^48` would widen it.

## 5. Can `Heals` hold uniformly in the spacing?

- **Massive free field: yes, with hypothesis 1 as well.** [paper, sketch] Given the outside, the field is a harmonic part plus an independent
  field. Take for `h` the square of a norm of negative order that controls traces on hyperplanes. The harmonic part decays like
  `e^(-m·distance)`, so `c₀` is of order `1/R`. Changes of size `√K` are felt to depth `log K / m`, of order `log R`. The influences
  sum to at most `(log R)⁴ / R`, up to constants. So both hold for large `R` with `K = R^48` times a constant. Spins are unbounded
  here; the Lean version asks for `h` bounded on each torus.
- **SU(2): I expect so, but have no proof.** [guess] The reason is screening: a field `F` on the boundary costs `F^(3/2)` per unit area inside, less than `F²`.
  With the exponential `h` more is needed: just inside a face, `log h` may exceed its largest value nearby only by a constant. If
  the action can concentrate in one cell, this fails.

## 6. Open

1. `ExcursionCondition` for SU(2) at weak coupling, with some `h`.
2. `SmoothInBoxes`, as before.
3. The order of the layer behind a constant abelian field. A simulation with field strength as parameter would test the window.
4. `BoxesPositive` for sectors other than `whole`, where it is proved.
5. The version for `LocalSectors`.

`PairContracts` asks for one coupling for each pair of configurations, not only for changes of one cell. So it is not
literally weaker than `BoxCondition`, even with `K` infinite.

## 7. To add elsewhere

- `MassGap.lean`: `import MassGap.Excursion`
- `Audit.lean`: `#print axioms` for `YangMills.LocalBox.localDecay_of_excursion`, `YangMills.LocalBox.localDecay_of_excursion_whole`,
  `YangMills.LocalBox.su2_massGapStrong_of_excursion`, `YangMills.LocalBox.excursionCondition_of_tiny`.
