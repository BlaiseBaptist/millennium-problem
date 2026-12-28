# Track Z: what must hold at a critical coupling

Files: `YangMills/TrackZ/{ScaleSum,Plaquette}.lean`, numerics in `YangMills/TrackZ/numerics/`.
Check: `scripts/lean-slot lake build YangMills.TrackZ.Plaquette` (prints the axioms).
Imports `YangMills.TrackB.Equicontinuity` and `YangMills.TrackI.Derivative`, so it depends on those
tracks' theorems (`IsCritical`, `defect_decay`, `analyticAt_defect`, `hasDerivAt_defect`).

T2 is not proved. No contradiction special to SU(2) was found. The result is one differential
inequality whose failure is forced at a critical coupling, and which is therefore sufficient for T2.

## Proved, for every `G : UGroup d`

`dyadicSum G β M N = Σ_{k<N} defect G β (2^(k+1) M)`. It plays the part of a susceptibility: the
purity theorem is the finite-size criterion ("defect ≤ 0.058 at one `L ≥ 256` gives exponential
decay"), and its failure at every scale makes this sum diverge.

| Theorem | Statement |
|---|---|
| `dyadicSum_le_two` | `0 ≤ β` and `SeedAt G β L₀` give `dyadicSum G β (100 L₀) N ≤ 2` for every `N` |
| `IsCritical.le_dyadicSum` | `IsCritical G βc` and `256 ≤ M` give `0.058 N ≤ dyadicSum G βc M N` |
| `IsCritical.scale_derivative` | `IsCritical G βc`, `0 ≤ β₀ < βc`, any `C : ℝ`, `L₁ : ℕ`: there are `β ∈ [β₀, βc]` and `L ≥ L₁` with `C (defect G β L + defect G β (2L)) < ∂_β defect G β (2L)` |
| `IsCritical.plaquette_shift` | the same with `∂_β defect(β, 2L)` written as `16 (2L)⁴ · TrackI.plaqDiff G (2L) β` |
| `allCouplings_of_scaleBound` | `ScaleBound G → AllCouplings G` |
| `su2AllCouplings_of_plaquetteBound` | `PlaquetteBound su2 → SU2AllCouplings` (the one conditional theorem) |

`ScaleBound G`: for every `B` there are `C`, `L₁` such that for `0 ≤ β ≤ B` and `L ≥ L₁`,
`∂_β defect G β (2L) ≤ C (defect G β L + defect G β (2L))`.
`PlaquetteBound G` is the same with the derivative replaced by `16 (2L)⁴ · plaqDiff G (2L) β`, where
`plaqDiff` is the sum over the six orientations of `P_{(4L)⁴} − P_{2L×(4L)³}` and `P` is the mean of
`1 − Re tr U_p / d`.

Proof of `scale_derivative`. If the inequality held on `[β₀, βc]` for all `L ≥ L₁`, put
`u_k = defect(·, 2^k M)` and `Φ = Σ_{k=1}^N u_k`. Then `Φ' ≤ K (Φ + U)` with `K = 2 max(C, 0)` and
`U = sup u_0`, so `e^{−Kβ}(Φ + U)` is non-increasing. `Φ(β₀) ≤ N · 0.029 e^{−K(βc−β₀)}` for a large
base scale `M`, and `Φ(βc) ≥ 0.058 N`. This fails for large `N`.

## Assumes

`su2AllCouplings_of_plaquetteBound` assumes `PlaquetteBound G5A.UGroup.su2`. It is an explicit
hypothesis, not proved, and it is at least as hard as T2. Nothing else. Axioms: `propext`,
`Classical.choice`, `Quot.sound`.

## The comparison with Simon–Lieb, Aizenman–Barsky and Duminil-Copin–Tassion

1. Finite-size criterion. This step exists already and is group-independent: the purity theorem.
   No gauge Simon–Lieb inequality is needed for it.
2. Divergent sum at `βc`. `le_dyadicSum`, against `dyadicSum_le_two` below `βc`.
3. Differential inequality. For spins, `dχ/dβ ≤ c χ²` or the Duminil-Copin–Tassion inequality give
   sharpness: a bound on how the critical point is approached, and an order parameter above it. They
   never exclude a critical point. The gauge analogue here is `IsCritical.rate` of Track B
   (`L ≳ (βc − β)^(−1/4)`), which comes from `|∂_β defect| ≤ 192 L⁴`.
4. Exclusion needs more: the `β`-derivative must be dominated by a change of scale with a bounded
   coefficient. For a two-point function this reads `∂_β G(t) ≤ C · (−t ∂_t G(t))`, a
   Callan–Symanzik inequality with a bounded beta function, where the spin inequalities have a
   convolution `G * G` instead. With `G ~ e^{−mt}` the convolution gives `∂_β m ≥ −c/m`, which
   allows `m → 0`; the dilation gives `∂_β log m ≥ −C`, which does not. `ScaleBound` is this
   statement at the level of the defect.

In transfer-matrix terms (paper only), with `p_i(t) = μ_i^t / Z(t)` on the slice `(2L)³`,
`∂_β defect = 2L Σ_i (p_i(L) − p_i(2L)) ∂_β log μ_i`, so the missing input is a bound, uniform in the
volume, on the logarithmic `β`-derivative of the low gaps: `∂_β (E_i − E_0) ≥ −C (E_i − E_0)`.
The operator bound `|∂_β H| ≤ H/β` of the Hamiltonian limit gives this for absolute energies only;
the vacuum energy is extensive, which is where the factor `L⁴` comes from.

## The missing inequality

`PlaquetteBound su2`: on each `[0, B]`, for all large `L`,

    16 (2L)⁴ Σ_o (P_{(4L)⁴}(o) − P_{2L×(4L)³}(o))  ≤  C (defect(L) + defect(2L)).

Why it is plausible for SU(2) (heuristic). In a gapped regime `defect(2L) ≈ e^{−mL} defect(L)` up to
powers and `∂_β defect(2L) ≈ −2L m' defect(2L)`, so the ratio is about `|∂_β log m|`, bounded when
the mass falls no faster than exponentially in `β` (asymptotic freedom: `3π²/11`). At strong coupling
the leading terms are `β^{8L}` against `β^{4L}`.

Compatibility with groups that have transitions. By `not_scaleBound_of_not_allCouplings` it is false
for every group whose seed fails somewhere. At a first-order point the left side is of order `L⁴`
on a window of width `L⁻⁴` while the right side stays of order one; at a continuous point with
exponent `ν` the ratio grows like `L^{1/ν}`. Lean has no proof that the seed fails for ℤ₂ or U(1)
(Track E proves less), so "false for ℤ₂" is not a Lean statement.

## Numerical evidence (not proofs)

`numerics/exact_2d.py` (2 s). 2D analogue `D_L = 2 log Z(L×2L) − log Z(2L×2L)`,
`R_L = sup_β ∂_β D_{2L} / (D_L + D_{2L})`. Kaufman's formula agrees with brute force to `1e-12`.

| `L` | 1 | 2 | 4 | 8 | 16 | 32 |
|---|---|---|---|---|---|---|
| 2D ℤ₂ gauge (no transition) | 0.950 | 0.939 | 0.939 | 0.939 | 0.939 | 0.938 |
| 2D U(1) gauge (no transition) | 0.263 | 0.079 | 0.020 | 0.005 | 0.001 | 0.000 |
| 2D SU(2) gauge (no transition) | 0.076 | 0.020 | 0.005 | 0.001 | 0.000 | 0.000 |
| 2D Ising (transition) | 3.27 | 4.47 | 8.77 | 17.3 | 34.0 | 67.4 |

So the bound holds uniformly where there is no transition and fails linearly in `L` (`ν = 1`) where
there is one.

`numerics/scale_mc.rs` (30–50 s per run, 8 threads). 4D Metropolis on the boxes of `D_L` and `D_{2L}`,
`∂_β D = ⟨A⟩_{big} − 2⟨A⟩_{small}`, `D` by trapezoid integration from `β = 0`. Check: ℤ₂ gives
`D_1 → 2.12` at `β = 1`, against the exact limit `log 8 = 2.079`.

| Group, `L → 2L` | peak of `∂_β D_{2L}` | at `β` | ratio to `D_L + D_{2L}` there |
|---|---|---|---|
| ℤ₂, 1 → 2 | +199 ± 7, then −215 ± 10 | 0.43, 0.44 | 25, −27 |
| U(1), 1 → 2 | 73 ± 2 | 0.90 (grid 0.05) | 5.5 |
| SU(2), 1 → 2 | 36 ± 2 | 2.0 (grid 0.1) | 2.1 |
| SU(2), 2 → 4 | 56 ± 11 | 2.3 (grid 0.1) | 3.3 ± 0.7 |

Reading: the ratio is largest for ℤ₂, then U(1), then SU(2). For SU(2) the peak moves by `0.3` in
`β` per doubling of `L`; two-loop scaling predicts `0.26`. The SU(2) ratio rose from 2.1 to 3.3 ± 0.7
between the two pairs. That is two sizes with coarse grids, and it does not decide whether the ratio
stays bounded. The ℤ₂ integral of `D_2` through its spike is not resolved (it ends at 0.52 instead of
2.08), so only the derivative is to be trusted there. Also seen: `D_L` is not monotone in `β` for ℤ₂
and U(1) at these sizes.

The hypothesis concerns `L ≥ L₁`, in the theorem's use `L ≥ 256`. Nothing here tests that range.

## Failed, or not done

- No unconditional contradiction at `βc`. Everything proved holds for every gauge group.
- Lower bound on correlations by summing over states: the defect is a trace over all states, so it
  bounds a sum of connected correlations over an orthonormal basis of slice observables, not one
  Wilson loop or plaquette correlation. Nothing beyond Track B's `IsCritical.excited` was obtained.
- Specific heat: `∂²_β defect = 2 Var_L(A) − Var_{2L}(A)`, and `steep` forces this difference to be
  large somewhere below `βc`. For the variance itself this is weaker than its trivial extensive size,
  so it was not formalized.
- A multiplicative bound `|∂_β defect(L)| ≤ C L⁴ (defect(L) + excited weight at time L − 1)` was
  sketched from `∂_β Tr T^t = t Tr(T^{t−1} ∂_β T)` and positivity of the kernel. Not checked, not
  formalized, and it has the same exponent `L⁴` as Track B's Lipschitz bound.
- A scaling inequality between `defect(L)` and `defect(2L)` without a smallness assumption: none found.

## Next lemma

For SU(2), in the range where the seed is already known (`β < 1/18`): prove `PlaquetteBound`
restricted to `B < 1/18` from the polymer expansion. It is true there if the heuristic is right, and
a proof would show which cancellation between the two boxes has to survive at larger `β`.
