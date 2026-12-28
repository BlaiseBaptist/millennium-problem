# Track BH: step scaling

Status: a conditional reduction of T3, not a proof. **UV and NFP/Descent are open for SU(2).** NFP is
proved only up to the purity threshold (about 0.0594), for every group, so with no SU(2) content.

Files, in import order: `YangMills/TrackBH/{Ladder,Region,Compact,Weak,Extend}.lean`. `D(β,L)` is
`defect G β L`. Check: `scripts/lean-slot lake build YangMills.TrackBH.Extend`.

## The inputs, as other tracks should target them

- `UV U K β₀` (Ladder:40): `∀ β, β₀ ≤ β → ∃ L : ℕ, 2 ≤ L ∧ defect su2 β L ≤ U ∧
  (L:ℝ) ≤ K * twoLoopLength β`. In words: by the physical scale the defect has come down to `U`.
- `Descent G U M L₀ b` (Ladder:35), the weak form of NFP: `∀ β, b ≤ β → 0 ≤ β → ∀ L, L₀ ≤ L →
  D ≤ U → ∃ j ≤ M, D(β, 2^j L) ≤ 0.058`. In words: from `U`, the seed is at most `M` doublings away.
- `NFP G U η L₀ b` (Ladder:30): for `L ≥ L₀`, `β ≥ b`, `0.058 ≤ D(β,L) ≤ U` gives
  `D(β,2L) ≤ D(β,L) - η`. One doubling always lowers the defect by a fixed amount.
- `TwistDescent`, `NeutralDescent` (Extend:156, :161): Descent split by flux sectors.

`U` may be large. A larger `U` makes UV easier and NFP harder.

## Proved

**The reduction**
- `su2ScalingSeed_of_descent_uv` (Ladder:135): `0 < K → Descent su2 U M L₀ b → UV U K β₀ → SU2ScalingSeed`.
- `su2ScalingSeed_of_nfp_uv` (Ladder:155): the same from NFP, `η > 0`. The number of doublings is
  `steps U η ≤ (U - 0.058)/η + 1` (`steps_le`, for `U ≥ 0.058`).
- `scalingSeed_iff_uv` (Ladder:168): given Descent and `U ≥ 0.058`, T3 is equivalent to UV. So UV is
  the weakest possible partner.
- `su2AllCouplings_of_descent` (Ladder:114): T2 with no rate.
- `exists_defect_eq` (Ladder:58): every `u ≥ 0` is attained at each `L ≥ 2`, so `Σ(u, L)` is nonempty.

**Weaker replacements for NFP**, every group
- `exists_nfp_iff` (Compact:41): some uniform NFP holds iff every limit pair has `u' < u`. A limit pair
  is a limit of `(uₙ, uₙ')`, `uₙ' ∈ Σ(uₙ, Lₙ)`, `Lₙ → ∞`. The `uₙ` may vary. For limit points at exactly
  fixed `u` the argument would need equicontinuity, which is not available.
- `exists_nfp_iff_noFixed` (Weak:188), for `U ≥ 0.058`, `b = 0`: NFP is equivalent to (i) no limit pair
  `(u, u)`, and (ii) `D(β,L) = U → D(β,2L) < U` for large `L`. The inequality is needed at the one value
  `U`; below it, excluding equality is enough (continuity in `β`).
- `nfpSome_of_avg`, `descent_of_some`, `some_of_descent` (Weak:40, :49, :86): NFP on average over `J`
  doublings gives NFP at some step among `J`, which is equivalent to Descent.
- `exists_descent_iff` (Weak:107): Descent holds for some `M, L₀, b` iff there is no `Trapped`
  trajectory: `βₙ → ∞`, `Lₙ → ∞`, `D ≤ U` at `Lₙ`, `D(βₙ, 2^j Lₙ) → w j`, all `w j ≥ 0.058`.
- `descent_of_scalingSeed` (Weak:170): T3 gives Descent, if `D ≤ U` occurs only at
  `L ≥ κ · twoLoopLength β` (open). Under that condition T3 is UV and Descent together.

**What is known of NFP**
- `nfp_purity` (Compact:157): `NFP G 0.0585 (1/5000) 1024 0`.
- `exists_nfp_below` (Extend:128): NFP on `[0.058, U]` for each `U < φ(e^{-3.486}) ≈ 0.0594`.
- `nfp_iff_noFixed_above` (Extend:133): only fixed points `u ≥ φ(e^{-3.486})`, and (ii), remain.
- `exists_descent_iff_sectors` (Extend:179), `-1 ∈ G`: Descent iff twist descent and neutral descent.
- `su2ScalingSeed_of_sectors_uv` (Extend:223): T3 from UV and those two.

## The permitted region of `(u, u') = (D(L), D(2L))` under `Syl.SymSpec` alone

The exact set was **not** found. Proved, in `Region.lean`:
- `0 ≤ u' ≤ 27 u` for `L ≥ 2` (`iso_double_le`:67). `27` is attained at `L = 2` (`permitted_27`:278).
- For `u < 0.0594` and large `L`, `u' ≤ φ(θ φ⁻¹(u)) < u`, with `θ < 1` depending on the bound for `u`
  (`iso_contract`, Extend:35).
- No positive lower bound: for each `u > 0`, `ε > 0` some `u' ≤ ε` is permitted (`permitted_small`:177).
- Fixed points `(log N, log N)` for every `N ≥ 1` and `L` (`permitted_log`:170), including `log 2`.
- Growth `u' > 8u` is permitted at every `L ≥ 2` (`permitted_growth`:261), but in the example `u` is of
  order `L³`. The set is closed under addition (`permitted_add`:120).
- Hence no bound `D(2L) ≤ c D(L)` with `c < 1`, and no monotonicity, follows from `SymSpec` for general `u`.
- Open: the best constant for large `L` (between 8 and 27), and whether fixed points or growth exist
  for `u` between 0.0594 and `log 2` at large `L`.

`wilsonLike_not_nfp` (Compact:176): Track J's structure, plus the seed on any `[0, B]`, does not give
NFP for `U ≥ log 2`.

## Controls

| | Descent / NFP | UV-type input |
|---|---|---|
| ℤ₂, `U > 3 log 2` | false: `not_nfp_z2`, `not_descent_z2`, `not_twistDescent_z2` | holds at each fixed `L`, large `β` |
| ℤ₂, `U < 3 log 2` | not decided; may hold | fails for `β ≥ 1` if Descent holds (`z2_not_both`) |
| U(1) (heuristic) | with `b = 0`: a line of fixed points in the Coulomb phase; with `b` large it may hold vacuously | should fail: `D` grows like `log β` at every `L` |

So Descent alone is not the statement that must fail for the control groups: the pair is. An argument
for Descent with `U > 3 log 2` that also works for ℤ₂ is wrong. For U(1) the burden may fall on UV.

## Assumes

- `su2ScalingSeed_of_*`: UV together with one of Descent, NFP, no trapped trajectory, limit pairs with
  `u' < u`, or twist and neutral descent. All open for SU(2).
- `descent_of_scalingSeed`: T3 and the lower bound `hlow`. Open.
- Everything else: nothing. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The extra SU(2) statement, and where the attempt stops

The smallest SU(2) statement found is `TwistDescent ∧ NeutralDescent`, equivalent to Descent.
- *Twist descent*: a centre flux costs no free energy at large scale ('t Hooft's confinement
  criterion). This is the half that ℤ₂ violates for `U > 3 log 2`.
- *Neutral descent*: the zero-flux sector has one vacuum and a gap. Nothing proved here ties it to the
  twist half.
On paper these are the continuum confinement and mass-gap statements in a finite volume. I know no proof.

Attempt at twist descent, on paper only. Let `F(L) = -log(Z_twist/Z)`.
1. Doubling the two directions along the flux multiplies `F` by about 4 (log-convexity in each length).
2. Doubling the two directions across it lets the flux spread. In the Gaussian theory `F` is
   proportional to (area along)/(area across), so this gives exactly 1/4 and `F` is unchanged: U(1).
3. Descent needs a factor below 1/4 by a fixed amount, which is the running of the SU(2) coupling.
**It stops at step 3.** Reflection positivity does not give it: reflecting a box with one twist gives two
twists, which cancel, and the bound becomes `Z_twist ≤ Z`. Track AA's comparison bounds the numerator by
absolute values and loses the spreading. Tomboulis's argument aims at this step and is disputed (Track H).

Extending NFP past 0.0594:
- For every group: the barrier balances growth of the excited weight like the volume (three transverse
  directions) against one exponential in time. Improving it needs a relation between the directions that
  Track X also did not find. This resembles a modular bootstrap on the 4-torus (heuristic).
- Flux sectors (H): the exact split bounds `D₀` and `p_el` at one scale. It contains no step from `L` to
  `2L`, and a single sector family is not symmetric under all axes, so purity does not apply to it.
- Characters (F) and comparison (AA): no inequality between `D(L)` and `D(2L)` was obtained from either.

## Is UV plausible? Comparison with Track V

Yes, for large `U`; not proved. Heuristically `D ≈ c log(1/g²(L)) + C` at weak coupling, so UV asks that
the coupling at the physical scale be bounded, not strong. The OpenAI construction ends at such a scale.
At a fixed number of unit cells an error proportional to the volume is `O(1)`, which UV with large `U`
can absorb. It would still need: (1) the flow on `L × (2L)³`; (2) the same vacuum scalar per site on both
boxes, up to `O(1)` in total, at the same bare coupling; (3) every `β ≥ β₀`, with the two-loop length up
to a constant. Track V found none of the three. `U` would then be the defect at `g² ~ 4·10⁻⁶`, and NFP
would have to cover the whole range from there, where the expected drop per step is very small.

## Numerics (evidence only)

`YangMills/TrackZ/numerics/scale_mc.rs`, SU(2), statistical errors, no autocorrelation study.
Commands: `scale_mc su2 1 4.0 40 3000 8` (23 s); `scale_mc su2 2 4.0 24 2500 6 1.6` (D from `β = 1.6`).

| β | D₁ | D₂ | D₂ (second run) | D₄ |
|---|---|---|---|---|
| 2.0 | 11.76(2) | 5.8(3) | 5.20(8) | -0.3(6) |
| 2.2 | 12.47(2) | 13.1(3) | 12.35(10) | -1.5(10) |
| 2.6 | 13.26(2) | 16.9(4) | 16.13(11) | 7.7(14) |
| 4.0 | 14.62(2) | 19.5(4) | 18.85(12) | 11.3(15) |

- **`L = 1 → 2` violates one-step NFP** for `u` above about 12.4: the defect grows. `L = 2 → 4` decreases at
  every coupling from 2.0 to 4.0. I read the first as a small-lattice effect, which is why `L₀` is needed;
  two size pairs do not settle it. The range `L ≥ 256` is not tested.
- 2D Ising (Kaufman, exact), as a model with a transition: `D` at `K_c` tends to 0.785, above `log 2`.

## Failed or not done

- NFP for SU(2) beyond 0.0594; the exact permitted region; UV.
- Work on the negations and on critical couplings was dropped on instruction.

## Next lemma

For SU(2), `F(2L) ≤ (1 - c) F(L)` when `D(β, L) ≤ U` and `L` is large, with `c > 0` depending on `U` only.
It must fail for U(1), where `F(2L) = F(L)` in the Gaussian approximation.

## Credit

Step scaling: Lüscher, Weisz and Wolff. Purity: SYLforge; Lean by José Cláudio da Silva Junior; barrier
constant from Track X. Flux criterion: 't Hooft. ℤ₂ input: Tracks E and BF.
