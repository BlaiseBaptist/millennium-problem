# Track Y: analyticity in complex β

Status: steps 1 and 2 proved. Step 3 is stated as a Prop and discussed; nothing proved towards it.
Files: `YangMills/TrackY/{Lagrange,TwoConstants,Analytic,Entire,Propagation}.lean`.
Axioms of every headline theorem: `propext`, `Classical.choice`, `Quot.sound`.

## Proved

Step 1 (`Entire.lean`), for every `G : UGroup d` and box `N`:

- `ZqC G β N` (line 132): `∫ exp(−β Σ_p plaq_p) dHaar` for complex `β`.
- `ZqC_ofReal` (149): `ZqC G ↑β N = ↑(ZqG G β N)`.
- `differentiable_ZqC` (156): `Differentiable ℂ fun β => ZqC G β N`.
- `norm_ZqC_le` (163): `‖ZqC G β N‖ ≤ exp(volK N · max 0 (−Re β))`, `volK N = 12 ∏ N μ = 2|P|`.

Step 2, analysis (Mathlib only):

- `lagrange_bound_exp` (`Lagrange.lean:131`): a polynomial of degree `≤ n` bounded by `η` at the
  `n+1` nodes `x₀ − ρ j/(n+1)` is bounded by `η 4ⁿ e^(n+1)` on `|z − x₀| ≤ ρ`.
- `interval_to_disc` (`TwoConstants.lean:104`): `f` holomorphic and `≤ M` on `|z − c| < R'`,
  `≤ M e^{−s}` on the real interval `[c − R/32, c]`, `R < R'`. Then `|f| ≤ M e^{2 − s/4}` on
  `|z − c| ≤ R/32`. This is the two-constants theorem with exponent `1/4` and the small set a real
  interval. Mathlib has no two-constants theorem; Hadamard three lines was not needed.
- `exists_log` (`Analytic.lean:44`): `Z` entire with the bounds of `ZqC`, zero-free on
  `|z − c| < δ`, `c ≥ 0`. Then `Z = exp g` there with `|g| ≤ K(2δ + 3c)` on `|z − c| < δ/2`
  (Borel–Carathéodory). `K` is the volume; the constant does not depend on the volume.
- `exists_defect` (135), `chain` (196): the analytic defect and the iteration.

Step 2, Wilson (`Propagation.lean`):

- `defect_bound_of_zeroFree` (92): `0 < δ ≤ 1`, `L ≥ 5`, `ZeroFree G β₁ δ L`, `0 ≤ β ≤ β₁`,
  `β ≤ 1/40 + k δ/128`. Then
  `|defect G β L| ≤ 384 L⁴ (2δ + 3β₁ + 1) exp(3 − (L − 4)/4/4^k)`.
- `seed_of_uniformZeroFree` (150): `UniformZeroFree G β₁ → ∃ L, ∀ β ∈ [0, β₁], SeedAt G β L`.
- `seedUpTo_of_uniformZeroFree` (169): `UniformZeroFree G β₁ → SeedUpTo G β₁`.
- `su2AllCouplings_of_uniformZeroFree` (174): `(∀ β₁, UniformZeroFree su2 β₁) → SU2AllCouplings`.
- `not_uniformZeroFree_of_no_seed` (178): if the seed fails at every `L` for one `β ≤ β₁`, then
  `UniformZeroFree G β₁` is false.

## Assumes

`UniformZeroFree G β₁` (`Propagation.lean:37`), and nothing else:

    ∃ δ > 0, ∃ᶠ L in atTop, ∀ c ∈ [0, β₁], ∀ z, |z − c| < δ →
      ZqC G z ![L,2L,2L,2L] ≠ 0 ∧ ZqC G z ![2L,2L,2L,2L] ≠ 0

In words: along some sequence of boxes `L → ∞`, the complex zeros in `β` of the two seed partition
functions stay at a fixed distance `δ` from the real interval `[0, β₁]`. This is the statement that
Fisher zeros do not pinch the real axis below `β₁`.

The strong-coupling input is the vendored `Dob.Seed.seed0_bound` with `s = 2`, real `β ≤ 1/40`.
No complex cluster expansion is used: `interval_to_disc` needs smallness only on a real interval.

## Does the two-constants argument work? Yes

- Logarithm: zero-freeness gives no lower bound on `|Z|`, but `Re log Z = log|Z| ≤ 2|P|δ` from
  above and `log Z(c) ≥ −2c|P|` at the real centre, so Borel–Carathéodory gives `|log Z| = O(|P|)`
  on the half disc radius. Hence `|defect| ≤ M = O(L⁴)` on a neighbourhood of fixed width.
- Volume factor: after `k` steps the bound is `M e^{3 − s/4^k}` with `s = (L − 4)/4` and
  `M = O(L⁴)`. At fixed `k` this tends to `0`. The `L⁴` costs only a logarithm in `L`.
- Dependence: `k = ⌈128 β₁/δ⌉`, so the seed scale is `L ≈ 4^k · (log terms)`, i.e. exponential in
  `β₁/δ` with a bad constant. A sharp harmonic-measure estimate would give `exp(π β₁/(2δ))`-type
  growth; the chained version loses in the constant only.

## Step 3: relation to T2

- `∀ β₁, UniformZeroFree su2 β₁` implies T2. The converse is not known and not attempted: T2 gives
  a gap, and a gap does not obviously give analyticity of the finite-volume free energies in a
  uniform complex neighbourhood. So the hypothesis is at least as strong as T2.
- It gives no T3: the scale `L` grows like `4^(128 β₁/δ)`, far beyond `twoLoopLength` unless `δ`
  grows linearly in `β₁`.
- ℤ₂ and U(1): by `not_uniformZeroFree_of_no_seed` the hypothesis fails for `β₁` beyond any
  coupling where the seed fails at every `L`. For ℤ₂ in the deconfined phase the defect should tend
  to `3 log 2` (eight degenerate flux sectors), and U(1) has a massless phase (Fröhlich–Spencer).
  Neither failure is in Lean: Track E has the ℤ₂ failure only for `L` bounded as `β → ∞`.
- What blocks a proof for SU(2): the theorem holds for every `G`, so a proof of the hypothesis must
  use the group, and no Lee–Yang type theorem is known for gauge actions. Positivity of the
  character coefficients gives `Z > 0` on the real axis and `|Z(β)| ≤ Z(Re β)`, but no lower bound
  off the axis: zero-freeness is about cancellations. A complex cluster expansion would give a
  uniform zero-free disc `|β| < β₀`, which is not formalized here and would not reach past the
  strong-coupling radius.

## Failed / not done

- No zero-free region proved, not even the small disc. Only the trivial `Z > 0` on `ℝ≥0`.
- The constants (`32`, `1/4`, `128`) are far from sharp.

## Next lemma

A volume-uniform zero-free disc `|β| < β₀` for `ZqC`, from a polymer expansion at complex `β`.
It would not extend T1 by itself, but it is the only instance of the hypothesis within reach, and
it would test the definitions.

## Credit

Roadmap: Y. Meurice, arXiv:2612.06189 (zeros not pinching the real axis). Strong coupling:
vendored `Dob.Seed.seed0_bound` (J. C. da Silva Junior). Borel–Carathéodory, Cauchy estimates,
Lagrange interpolation: Mathlib.
