# Track E: negative controls

Files: `YangMills/TrackE/{FlatCount,FiniteGroup,Z2,SpectralLower,Balls,LowerZ,SU2Geometry,SU2}.lean`.
Axioms of every headline theorem: `propext`, `Classical.choice`, `Quot.sound`.

## Proved

ℤ₂ (`z2 : UGroup 1`, the matrices `±1`), in `Z2.lean`:

- `card_flat` (`FlatCount.lean`): a finite abelian group `A` has exactly `|A|^(X-1) · |A|^4` flat link
  configurations on `QTorus N` with `X` sites. The heuristic count `2^(X+3)` is right.
- `tendsto_defect_z2`: `1 ≤ L → Tendsto (fun β => defect z2 β L) atTop (𝓝 (3 * Real.log 2))`.
- `z2_no_bounded_seed`: `∀ M, ∃ β₀, 0 ≤ β₀ ∧ ∀ β, β₀ ≤ β → ∀ L ≤ M, ¬ SeedAt z2 β L`.
- `z2_no_single_L`: `¬ ∃ L, ∀ β, 0 ≤ β → SeedAt z2 β L`.

SU(2), in `SU2.lean`:

- `su2_defect_log_lower`: for `2 ≤ L` there are `C`, `β₀ ≥ 1` with
  `1/2 * Real.log β - C ≤ defect UGroup.su2 β L` for all `β ≥ β₀`. `C` and `β₀` depend on `L`.
- `tendsto_defect_su2`: for `2 ≤ L` the defect tends to `+∞` as `β → ∞`.
- `su2_no_bounded_seed`: the ℤ₂ statement with `UGroup.su2` in place of `z2`.

Trivial group, in `Z2.lean`:

- `trivial_defect`: the defect is `0` for every `d ≥ 1`, `β`, `L`.
- `trivial_seed`: `256 ≤ L → SeedAt (trivialGroup d) β L`, for every `d ≥ 1` and `β`.

General tool, every gauge group (`SpectralLower.lean`):

- `defect_ge`: for `β ≥ 0`, `L ≥ 2`, with `J β` the single-link integral,
  `log Z(L,2L,2L,2L) - 3 L (2L)³ log J β ≤ defect G β L`.

## Assumes

Nothing beyond the hypotheses displayed.

## What this rules out, and what it does not

- Ruled out: a proof of the seed with an `L`, or a bound on `L`, independent of `β`, for ℤ₂ or SU(2).
- Not ruled out: `∀ β, ∃ L, SeedAt G β L`, for either group. Here `β₀` depends on `M`, so the seed may
  still appear at a larger `L` for each `β`. `SU2AllCouplings` and `SU2ScalingSeed` are untouched.
- The seed holds for the trivial group. An argument valid for every `UGroup` is therefore not
  refuted by that case; it would be refuted by ℤ₂ once the open item below is proved.

## Argument for SU(2)

1. The rows of the transfer kernel integrate to at most `J^(3V)`: each new spatial link lies in one
   temporal plaquette. So the top eigenvalue is at most `J^(3V)`. With `Z(2L) ≤ μ₀^L Z(L)` this is
   `defect_ge`; no upper bound on a partition function by Laplace's method is needed.
2. `J β ≤ C m(β^(-1/2))`, where `m(r)` is the Haar measure of the `r`-ball (doubling).
3. Constant links in the maximal torus are flat. Counting them with their gauge orbits gives
   `Z(L) ≥ c M⁴ m(r)^(3X+1)` with `r = β^(-1/2)` and `M` of order `1/r`.
4. So the defect is at least `log(M⁴ m(r)) - C`, and `m(r) ≥ c r³` gives `(1/2) log β - C`.

The coefficient `1/2` is not claimed sharp. Counting conjugates of the torus as well suggests `3/2`
(heuristic, not proved).

## Not done: ℤ₂ at one `β`, all `L ≥ 256`

Claim (paper sketch, **not formalised**): there is `β` with `¬ SeedAt z2 β L` for every `L`. This would
make `∀ β, ∃ L` false for ℤ₂. I estimated 600 to 1000 further lines and stopped here.

1. Let `C` flip the links in direction 1 on the hyperplane `y₁ = 0`. It commutes with the transfer
   operator `T ≥ 0`. Let `a`, `b` be the traces of `T^L` on the even and odd parts. Then
   `Z(L) = a + b`, `Z(2L) ≤ a² + b²`, and `a - b = Z_tw`, the partition function twisted in the
   (0,1) plane. With `τ = Z_tw / Z(L)`, `defect ≥ log(2 / (1 + τ²))`, which exceeds `0.058` if
   `τ² ≤ 0.88`.
2. Sum over sets `D` of bad plaquettes, with weight `w^|D|`, `w = e^(-2β)`. `D` runs over a nontrivial
   cohomology class for `Z_tw` and over the trivial class for `Z(L)`.
3. Split `D` into components (adjacent plaquettes share a 3-cube). Each is closed. A component with
   fewer than about `L/2` plaquettes fits in a box and is exact.
4. Removing all non-exact components leaves an exact set, and at least one was removed. So
   `τ ≤ exp(6X Σ_{n ≥ L/2} (κ w)^n) - 1` with `X = 8L⁴` and `κ` a lattice-animal constant. This is
   small uniformly in `L ≥ 256` once `β` is large.

Missing in Lean: the even/odd trace identity with the twist, exactness of closed plaquette sets in a
box, and the count of connected plaquette sets.

## Failed or rejected

- Upper-bounding `Z(2L)` for SU(2) by pinning links along a tree loses a factor `β³` from the four free
  holonomies, which is more than the gain. `defect_ge` avoids this.

## Next lemma that matters most

`τ ≤ 1/2` for ℤ₂ at one `β`, uniformly in `L ≥ 256` (step 4).
