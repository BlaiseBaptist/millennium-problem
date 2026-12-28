# Track FA: the open step, through the centre vortex

Status: **Descent, TwistOnset and NeutralGap are all still open. Nothing here closes any of them.**
Proved, with no hypothesis: the classical energy of a centre vortex is zero for SU(2) and at least `4β`
for every abelian gauge group, on every box; a U(1) control at bounded scale follows. Both bounds carry an
error proportional to the volume, so they say nothing at the scales where the seed is asked.
`scripts/audit TrackFA`: axioms only `propext`, `Classical.choice`, `Quot.sound`.

Files, in import order: `YangMills/TrackFA/{Eater,Abelian,Separation,Control}.lean`; `num/twod.py`.

## Choice

TwistOnset. Reason: it is the only one of the three for which I found a tool that the control groups
do not share. Track ME lists the vortex route as dead because its known tools (duality, positivity,
the sign of the twist) hold equally for ℤ₂ and U(1). A *twist eater* does not: two group elements with
`I J = -J I`. It exists in SU(2) and in no abelian group. Descent and NeutralGap offered no such handle.

## Proved

`twistRatio G β L m = Z_twist(m)/Z` on `L × (2L)³` (Track H); `V` sites; `m(r)` the Haar measure of a ball.

| Theorem | Statement |
|---|---|
| `eats_eater` (Eater:174) | If `I J = -J I` in `G`, the configuration `I` on the last time layer, `J` on the last layer of each twisted direction, `1` elsewhere, has every plaquette holonomy equal to the sign of the temporal twist `m`. The twisted action vanishes there. All `m`, all boxes |
| `Ztw_lower` (Eater:205) | Then `e^{-48βVr²/d} m(r)^(3V + N₂N₃) ≤ Z_twist(m)`: the lower bound Track BI has for `Z` |
| `ratio_lower` (Eater:254) | `log Z_twist(m) - log Z ≥ -C V + 4 N₂N₃ log m(1/√β)`, all boxes with sides `≥ 2` |
| `abelian_action` (Abelian:159) | `G` abelian, `-1 ∈ G`, `m 0 = 1`: `Σ_p twTerm ≥ 2 N₂N₃/(N₀N₁)` at **every** configuration |
| `Ztw_abelian_le` (Abelian:213) | so `Z_twist(m) ≤ exp(-2β N₂N₃/(N₀N₁))`; on `L × (2L)³` this is `e^{-4β}` |
| `ball_poly` (Separation:47) | every gauge group: `log m(1/√β) ≥ -(a log β + b)` for `β ≥ 1` |
| `su2_twist_cost` (Separation:237) | `β ≥ 1`, `L ≥ 2`, all `m`: `log twistRatio su2 β L m ≥ -C L⁴ (1 + log β)` |
| `u1_twist_cost`, `z2_twist_cost` (Separation:242, :247) | `m 0 = 1`: `log twistRatio ≤ -4β + C L⁴ (1 + log β)` |
| `su2_vs_abelian` (Separation:253) | `G` abelian with `-1`, fixed `L ≥ 2`: `log twistRatio su2 - log twistRatio G → +∞` as `β → ∞` |
| `abelian_no_bounded_seed`, `u1_no_bounded_seed` (Control:28, :68) | `∀ M, ∃ β₀, ∀ β ≥ β₀, ∀ L ≤ M, ¬ SeedAt G β L`. First U(1) control in Lean here; bounded scale only |

Proof of the abelian bound: in a commutative group the holonomies of a closed plane multiply to `1`
(`comm_core`), the plane holds one plaquette of the stack, so the twisted holonomies multiply to `-1`,
at distance `2√d` from `1`. Triangle inequality, then Cauchy-Schwarz over the torus.

## Assumes

Nothing. No theorem of this track has an unproved input, and none is conditional.

## Where the group enters, and the controls

The non-abelian property used is exactly `I J = -J I`. Continuity is **not** used: the quaternion group
has an eater too. Dimension 4 is not used either. So the theorems are necessary conditions, not a mechanism.

| Control | Eater bound | What it shows |
|---|---|---|
| ℤ₂ | fails, proved (`z2_twist_cost`; Track BF has it uniformly in `L`) | separated |
| U(1) | fails, proved (`u1_twist_cost`) | separated, at a fixed box only |
| SU(2), 5D | holds (the construction is the same in any dimension; not stated in Lean, which is 4D) | not separated |
| SU(2), short fixed time extent | holds: `ratio_lower` is for every box with sides `≥ 2` | not separated |
| SU(2) with adjoint matter, conformal window | holds classically (the centre is intact) | not separated |
| θ = π | not checked | |

So any proof of TwistOnset needs, beyond the eater, a step that uses the dimension, the growing time
extent and the absence of an infrared fixed point. I do not have one.

## Paper analysis (heuristic, not in Lean)

1. At a fixed box and `β → ∞`, count Gaussian directions. Twisted: 4 isolated flat connections with
   discrete stabiliser, `9V` directions. Untwisted: a 4-parameter family of abelian flat connections with
   stabiliser U(1), `9V - 3` directions and a logarithm from the singular points. So
   `-log twistRatio ≈ (3/2) log β + log log β + c(L)`, against `π² β` for U(1). The same count gives
   `defect ≈ (3/2) log β` (Track E proves `1/2`). Our bound has `C L² log β` where the truth has `3/2`.
   Check of the counting in a solvable case: 2D SU(2), exact character sums, predicted exponent `-1/2`;
   `num/twod.py` gives `-0.512` at `β = 1600` (0.04 s).
2. With the coupling running, `β` becomes the coupling at scale `L`. Then the vortex free energy falls by
   `(3/2)(11 log 2/(3π²))/β_L` per doubling. This is Track BH's "next lemma" in the perturbative window, and
   it is nothing but asymptotic freedom: the sign flips in 5D, and the drop stops at a fixed point.
3. It gives no information where `β_L` is of order one, which is where Descent lives. In that window the
   vortex route has no expansion parameter, like every other route.

## Failed, and why

- **A bound uniform in the volume.** Jensen with any Haar-preserving map `Φ` gives
  `-log twistRatio ≤ ⟨S_twist(ΦU) - S(U)⟩`. With `Φ` = multiplication by the eater the plaquettes across the
  two layers cost `β` each, because the links are not near the centraliser of `I` in any gauge on a large
  box. Fixing a gauge first helps only while `L² ≪ β`, and then the cost still grows like a power of `L`.
  An `O(1)` answer needs the Gaussian integral to `O(1)` in a growing volume, which is renormalization
  group control of the twisted box (Bałaban's programme), not an inequality.
- **Reflection positivity for a lower bound on `Z_twist`.** Same wall as Tracks BF and X: reflecting a
  twisted box cancels the twist. The eater does not change this.
- **NeutralGap from TwistOnset.** Not possible in general: a confining theory times a decoupled massless
  neutral field has twist ratios tending to 1 and excited weight bounded below. So the two inputs are
  independent, and a vortex argument can give at most half of Descent.
- **One finite inequality at a fixed terminal coupling.** I found nothing strictly easier than Track ME's
  `TwoSpacing` plus one passing box (or Track G's H1 and H2), so nothing is added. Remark only: `e^{-D}` is
  the purity `Tr ρ²` of the thermal state at temperature `1/L` in the volume `(2L)³`, so the seed is a bound
  on a Rényi entropy; in the continuum limit along the construction's couplings Descent is one inequality for
  one function of the physical size, with no small parameter.
- **SeedAlongCouplings.** Nothing here is along the couplings: every bound is at a fixed box.

## Next lemma

For the vortex route: `-log twistRatio su2 β L m = (3/2) log β + log log β + O_L(1)` at a fixed box. It is a
finite Laplace expansion with a degenerate critical set, it would settle the constant in Track E, and it
is the same computation as Track ME's item 3 (`OneStep` at `n = 0`). It does not approach Descent.

Judgment: I see no step on this route worth funding as an attack on Descent. The fixed-box expansion is
worth doing only if the test of `OneStep` needs it.

## Credit

Twist eaters and twisted boundary conditions: 't Hooft; Groeneveld, Jurkiewicz and Korthals Altes; Lüscher
and Weisz (from memory, not re-read). Flat-connection counting on the torus: Lüscher, van Baal (from memory).
Twisted partition functions and sectors: Track H. Tree gauge, peeling and the ball bounds: Tracks BI and E.
