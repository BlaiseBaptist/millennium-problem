# Track CA: literature scout, and the range of T1 for SU(2) up to 1/3

Status: T1 for SU(2) is proved for every `β₁ < 1/3` (before: `1/(2√3) = 0.2887`), with no hypothesis.
**The open core is not touched**: this is strong coupling, and nothing here bears on `Descent`,
`TwistOnset` or `NeutralGap`. `scripts/audit TrackCA`: 141 declarations, axioms only `propext`,
`Classical.choice`, `Quot.sound`.

Files, in import order: `YangMills/TrackCA/{Scalar,Ball,Moment,Flow,Smooth,Sens,Compare,Seed}.lean`.

## Proved

| Theorem | Statement |
|---|---|
| `seedUpTo_su2_third` (Seed:51) | `∀ β₁ < 1/3, SeedUpTo su2 β₁` |
| `seedUpTo_su2_333` (Seed:60) | `SeedUpTo su2 0.333` |
| `cov_lip` (Sens:138) | `f` chordal 1-Lipschitz on S³, `|e| = 1`, `|a|² ≤ 4`: under the law `∝ e^{⟨a,u⟩}`, `|Cov(f, ⟨e,·⟩)| ≤ 1/4` |
| `sens` (Sens:152) | the means of `f` at `a` and `b` differ by at most `|b - a|/4`, `|a|², |b|² ≤ 4` |
| `cov_sharp` (Seed:63) | `f = ⟨e,·⟩` attains `1/4` at `a = 0`, so the constant is best possible |
| `flow_smooth` (Flow:33) | the estimate for `C¹` functions, by the ball flow |
| `hasDerivAt_flux` (Ball) | flux of `H w` through the sphere of radius `r`: derivative `r³ ∫ DH(ru)[w]` |

## Assumes

Nothing beyond the statements.

## Argument

1. Track D moves mass along S³. There `8/(9π) = 0.2829` is the best constant at `a = 0`, and it proved
   `√3/6 = 0.2887`. A chordal Lipschitz function extends to a 1-Lipschitz function on ℝ⁴, so mass may
   cross the interior of the ball. At `a = 0` the constant field `e` then gives exactly `1/4`.
2. For `a ≠ 0`, with `c = ⟨a,e⟩`, `A = |a|²`, `s = |x|²`, the field is `e^{⟨a,x⟩}(e + cα x + cγ a)`,
   `α = -1/4 + A(3 - 2s)/96`, `γ = -(1 - s)/8`. Its normal component on S³ is `⟨e,u⟩ + const`. Its
   divergence is not zero but `e^{⟨a,x⟩} c A(3 - 2s)⟨a,x⟩/96`, paid for with `|F - mean| ≤ 2`.
3. The cost is a polynomial in `A` and `c²` after exact moments and exact integration in `r`
   (`radInt_one_le`, Moment:203). It is at most `Z/4` for `A ≤ 4`. No interval arithmetic is used.
4. `|a| ≤ 6β ≤ 2` and `12 · β/4 < 1` are both `β < 1/3`. The rest is Tracks C and D unchanged.

## Limit of the method

By `cov_sharp` the influence per shared plaquette is at least `β/4`, and Track C shows (paper) that no
gauge fixing has average row sum below 12. So single-link chordal Dobrushin ends at `1/3`.

## Literature, searched 2026-12-28

`β = 4/g²` throughout, as here. "Claimed" means an unrefereed preprint whose proof I did not check.
All but the last three groups are strong coupling. None separates SU(2) from U(1) at weak coupling.

| Work | Claim | Status | What would transfer |
|---|---|---|---|
| [Rajabu, Zenodo 25503120](https://zenodo.org/records/25503120) | `2 log Z_Λ(T) - log Z_Λ(2T) ≤ 0.004045 \|Λ\| e^{-0.000236 T}`, `β ≤ 0.8123`, even periods ≥ 1012 | claimed, computer-assisted; statements read | With `T = L`, `Λ = (2L)³` this is our `D`: it would give T1 to 0.8123 at large even `L` |
| [da Silva Junior, Zenodo 25303933](https://zenodo.org/records/25303933) | `\|D(β,L)\| ≤ 983370240 L⁴ e^{-(⌊L/4⌋-1)/10⁵}`, `β ≤ 0.6246`, `L ≥ 8` | claimed, computer-assisted; abstract read | Exactly our `D`: T1 to 0.6246 |
| [Yan, Zenodo 24245672](https://zenodo.org/records/24245672) | edge-pair contraction for O(4) spins; lattice gap to 0.672487, infinite volume | claimed; abstract read | a two-link Dobrushin block after decimation |
| [Kang, 0.56](https://github.com/d3741141-arch/su2-wilson-transfer-gap) | periodic transfer gap, `β ≤ 0.56` | claimed; README read | a gap, not `D` directly |
| [Rajabu, Zenodo 24436616](https://zenodo.org/records/24436616) and Part II in [23691339](https://zenodo.org/records/23691339) | `β ≤ 0.419` by decimation; chordal constant `1/4` for `\|a\| ≤ 4` | claimed; the proof of the constant was read | **The constant: used here**, with a different proof |
| [Cao-Nissim-Sheffield, 2509.04688](https://arxiv.org/abs/2509.04688); [Shen-Zhu-Zhu, 2204.12737](https://arxiv.org/abs/2204.12737) | area law; log-Sobolev by Bakry-Émery, 't Hooft regime | papers; introduction / excerpt read | small `β` only; for SU(2) weaker than the rows above |
| [Shen, 2611.39042](https://arxiv.org/abs/2611.39042) | gap with some plane couplings arbitrary, the mixed ones small | paper; abstract read | nothing isotropic |
| [Piazza-Shen, 2610.35286](https://arxiv.org/abs/2610.35286) | log-Sobolev at all `β`, two dimensions | paper; abstract read | nothing in 4D |
| [Francescato, 2612.00919](https://hexagonmath.org/abs/2612.00919v2) | 3D SU(2): gap and area law for `β ≤ 1.80` from small-torus certificates | claimed, under stated arithmetic hypotheses; abstract read | the finite-size method; in 4D it covers a bounded range at best |
| [Misumi, 2612.00849](https://arxiv.org/abs/2612.00849) | weak-coupling gap on R² × T² with 't Hooft flux, fixed number of sites `N` | paper; abstract read | not uniform in `N`; our boxes are untwisted |
| OpenAI construction, [assessment](https://github.com/yang-mills-group/YM) | 4D continuum existence, any simple compact group | accepted by that group; no gap, no uniqueness | ultraviolet side only (Track V) |
| [arhancanli](https://github.com/arhancanli/yang-mills-mass-gap), [Bhattacharjee et al., 202611.1282](https://www.preprints.org/manuscript/202611.1282) | gap from one finite-box inequality | conditional; the inequality is open. README read; the second page blocked access | same reduction as ours |
| [Meurice, 2612.06189](https://arxiv.org/abs/2612.06189) | tensor RG programme | roadmap, no theorem | none yet |
| [Tomboulis, 0707.2179](https://arxiv.org/abs/0707.2179) | vortex free energy decays at all `β` | disputed: Ito-Seiler 0711.4930, Kanazawa 0805.2742 | would be `TwistOnset` |
| [Faizal-Shabir, 2606.19362](https://arxiv.org/abs/2606.19362), [Jacobsen, 2506.00284](https://arxiv.org/abs/2506.00284) | full 4D gap | claimed; abstract / excerpt read. I found no independent confirmation | not usable |

No new correlation inequality for nonabelian gauge groups was found (one search). The arhancanli
notes also claim that the theory at `θ = π` keeps reflection positivity and the perturbation series but
has `D` bounded below; if right, a proof must also fail there. I did not check it.

## Judgment

No method I found closes the core. The proofs and claims above that reach our `D` are expansions or
contractions around `β = 0`; they can raise T1's constant, not reach all `β`. Certificates on small tori
handle bounded intervals of `β`. At weak coupling the published control is ultraviolet, or at a fixed
number of sites. The missing item is unchanged: for SU(2), a fixed relative drop of the vortex free
energy per doubling at bounded `D`, false for U(1), and a neutral gap.

## Not done

- No attempt on `TransverseGrowth`, `TwistOnset` or `Descent`: no candidate mechanism was found.
- Past 1/3. Paper estimate: average over a second line family of links before each update, and use that
  a partner link acts only through the mean of the averaged link (at most `6β/4`). With a bound `κ₃` on
  the second derivative of `a ↦ E_a f`, the condition is `β²(6.75 + 6 κ₃) < 1`: `β < 0.348` at
  `κ₃ = 0.25`, `0.366` at `κ₃ = 0.12`. Neither `κ₃` is proved.
- The expansion behind 0.6246 or 0.8123 would gain more, and needs a verified walk count in Lean.

## Next lemma

For T1: a Lean version of the da Silva Junior bound on `D` (0.6246). For the core: none identified.

## Credit

The constant `1/4`, and the idea of a flow through the ball: H. T. Rajabu (Part II, Theorem 7.6), whose
proof uses a harmonic potential and a Bessel-series certificate. The polynomial field and its
certificate are ours. Sensitivity, staple and comparison: Track D. Gauge fixing: Track C. Seed
machinery: vendor (MIT, José Cláudio da Silva Junior).
