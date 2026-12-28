# Track U: block-spin contraction (section 7 of the seed challenge)

Status: no contraction for the real 4D theory. Proved: exact contraction in 2D, the one-step
inequality for the hierarchical model (strong coupling only), and that the abstract contraction
hypothesis is equivalent to the seed. Files: `YangMills/TrackU/{Contract,Seed}.lean`,
numerics `YangMills/TrackU/num/mk.rs`. Axioms: `propext`, `Classical.choice`, `Quot.sound` only.

## Norm and blocking

Effective action = one normalized plaquette weight `f` on the group (`∫ f = 1`, Haar);
norm `N(f) = sup |f - 1|`; strong coupling fixed point `f = 1`.
Blocking = decimation: integrate out interior links. In 2D this is exact and closed on single
plaquette weights (`decimation`). In 4D it is not closed; the hierarchical model replaces it by
`Φ f = (f^p / ∫ f^p)^{*q}`, `p = b^(d-2)`, `q = b²` (Migdal–Kadanoff; Track F has its global flow).

## Proved (`Contract.lean`, any compact group with bi-invariant, inversion-invariant probability measure)

- `decimation` (l.76): `∫ f(a v) g(v⁻¹ b) dv = (f * g)(a b)`.
- `doeblin` (l.95): `∫f = ∫g = 1`, `g ≥ m`, `|f - 1| ≤ ε` give `|f * g - 1| ≤ (1 - m) ε`.
- `twoD_contraction` (l.153): `|f^{*(n+1)} - 1| ≤ (1 - m)^n ε` for `m ≤ f`, `|f - 1| ≤ ε`.
- `twoD_flow` (l.164): for every positive continuous normalized `f` there are `θ < 1`, `C` with
  `|f^{*(n+1)} - 1| ≤ C θ^n`. So 2D flows to strong coupling from every weight, every group.
- `mkStep_bound` (l.220): `sup|f - 1| ≤ ε < 1` gives
  `sup|Φ f - 1| ≤ (1 - ρ^{-p})^q (ρ^p - 1)`, `ρ = (1+ε)/(1-ε)` (here `q + 1` plaquettes are merged).
- `mk4_contract` (l.243): `p = 4`, four plaquettes: `sup|Φ f - 1| ≤ 0.64 ε` when `ε ≤ 1/20`.
  Strong coupling only, every group.

## Proved (`Seed.lean`)

- `effDefect_block` (l.49): an exact block step of scale `b` (partition function preserved up to
  `exp(c · volume)`) maps the defect at scale `b L` to the defect of the blocked action at `L`.
- `seedAt_of_rg` (l.109): hypotheses `hemb` (Wilson theory at `β` is the point `a₀`), `hpos`,
  `hex` (exactness), `hcon` (`‖Φ a‖ ≤ θ ‖a‖` when `‖a‖ > ε`), `hstr` (`‖a‖ ≤ ε` gives defect
  `≤ 0.058` at all `L ≥ L₀ ≥ 256`), and `θ^n ‖a₀‖ ≤ ε`. Conclusion: `SeedAt G β (b^k L₀)`, some `k ≤ n`.
- `contractingRG_iff` (l.184): for `β ≥ 0`, `ContractingRG G β ↔ ∃ L, SeedAt G β L`.
  `su2AllCouplings_iff` (l.188): T2 `↔` a contracting exact RG at every `β`.
  The converse uses the trivial blocking `Z_k(n) = Z(2^k n)` and the norm `2^(K-k)`, with Track B's
  `defect_decay`. So the abstract hypothesis has no content beyond the seed.
- `no_contraction_of_fixed` (l.96): a fixed point outside the ball excludes `hcon`.

## Assumes

`seedAt_of_rg`: `hemb`, `hpos`, `hex`, `hcon`, `hstr` (all explicit arguments). Nothing else.
None of them is established for any concrete 4D blocking.

## Numerics (guidance only; `rustc -O mk.rs`, 7 s)

One-step ratio `N(Φ f)/N(f)` along orbits of Wilson weights, `b = 2`:

- Weak coupling limit of the ratio is `b^((d-4)·dim G/2)`: 0.125, 0.354, 2.83 for SU(2) in
  `d = 2, 3, 5`; 0.5, 0.71, 1.41 for U(1). It crosses 1 exactly at `d = 4`, for every group.
- `d = 4`, SU(2): ratio `< 1` at every step for every `β ≤ 16` tried; on the orbit about
  `1 - 0.4/β`; steps to `N ≤ 1/20` about `4β` (scale `2^(4β) ≈ e^(2.8β)`).
- `d = 4`, U(1): first step ratio `> 1` for `β ≥ 1` (1.165 at `β = 1`), then `1.000000`;
  `N ≤ 1/20` not reached in 150 steps for any `β ≥ 1`. The norm passes the U(1) test in the model.

## Failed, and why

- A uniform `θ < 1` cannot hold in this norm: `N(Wilson β) ~ β^(3/2)` would put the seed at a scale
  polynomial in `β`. The contraction must be marginal, `1 - θ ~ 1/β`; that term comes from the
  curvature of the group (the factor `θ/sin θ` in the SU(2) heat kernel), absent for U(1).
- Doeblin (`doeblin`) is group-blind, so it cannot give the 4D step: bond moving multiplies
  `log ρ` by `p`, and the bound closes only for `ε ≤ 1/20`.
- For the free photon (gauge group `ℝ`) every Gaussian is a fixed point of the 4D step (paper
  computation: variance `σ² → σ² q/p`), so by `no_contraction_of_fixed` no norm works there.
- Real 4D decimation generates multi-plaquette terms; nothing here controls them.

## Next lemma

Hierarchical asymptotic freedom, SU(2) only: for the orbit of the Wilson weight under `mkStep μ 4 3`,
`N(Φ f) ≤ (1 - c/β) N(f)` with `c > 0`, hence `N ≤ 1/20` in at most `C β` steps. Track F's rate
(`1 - exp(-2κπ²)`) is exponentially slow and group-blind. A proof must use the class
`f = h · K_t`, `K_t` the SU(2) heat kernel, and fail for U(1).

## Credit

`continuous_conv` copies Track F. `defect_decay` is Track B (purity theorem: SYLforge, Lean proof
José Cláudio da Silva Junior). Hierarchical flow: Ito (1985), Müller–Schiemann (1985, 1988).
