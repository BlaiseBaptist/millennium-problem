# Track FH: a path from the Higgs regime of SU(2) with one doublet

2026-12-28. Labels: [Lean], [paper] (argued here, not formalized), [computed], [read] (source opened), [guess]. **The mass gap is not proved.**

## 1. Verdict: dead

**In physical units the path has no interior.** The quartic coupling of one doublet is not asymptotically free. As the spacing goes to 0, every Higgs phase has `v/Λ → ∞`. Between it and pure SU(2) lies a
first-order jump, not a continuous walk. On a box at the jump the defect is about `log 2`, never 0.05. U(1) with a charged field has the same start and the same kind of jump, and a massless end.
So the gap at the start says nothing about the end.

The connection of Fradkin and Shenker is real, but it goes around the end of the transition line at small `β`, where the spacing is not small.

## 2. The fatal step

**One loop** [paper]. `V = λ(φ⁺φ)²`, `ρ = λ/g²`, `dτ = g² d(log μ)/16π²`:

    dρ/dτ = 24ρ² + (16/3)ρ + 9/8,   discriminant -79.6, so no fixed point.

- Towards the infrared `ρ` falls from any start, `+∞` included (fixed length), to 0 in bounded `τ`. Meanwhile `g²` grows at most by the factor **27.6** [computed; the bound `exp(43 T₀/3)` is `flow_bound`, Lean].
- A stable Higgs phase needs `ρ(v) ≥ -O(g²)`. So `g²(v) ≤ 27.6 g₀²` to leading order, which gives **`v/Λ ≥ exp(0.40/g₀²) = exp(0.10 β)`**. If `ρ` could run to `-∞`, the factor would be 24270 and the bound still tends to infinity.
- Below that `v` the scalar makes its own expectation value (Coleman-Weinberg), and the transition is first order. In the same way the scalar mass on the confining side cannot be small on the scale of the smallest `v`. In the limit only two points are left: `v/Λ = ∞` and
  pure SU(2).
- The gauge coupling is small along this whole flow if `β` is large, so the argument is at weak coupling. The one nonperturbative piece is the start at `λ = ∞`. There it uses the triviality of the O(4) model.
- More flavours do not help: with `b ≥ 0` and no Yukawa couplings, `24x² - (9-2b)x + 9/8 > 0` for all `x ≥ 0` (`no_fixed_ratio`, Lean). Cheng, Eichten and Li find that one vector of SU(N) needs `N ≥ 3` [read].

**On the lattice** [read]: [Bonati et al.](https://arxiv.org/abs/0911.1721), fixed length. They credit to Fradkin and Shenker that the O(4) transition at `β = ∞` becomes first order at large `β`. They measure a first-order line that ends at `β = 2.7266(16)`, with
scaling checked at `β = 2.775` to `2.8`. That the line has no gap up to `β = ∞` is [paper], from the flow.

**Why a jump kills the box test** [Lean, `coexistence`, `coexistence_fails`]. Let two phases have weights `a, b` on the short torus and `A ≤ a²`, `B ≤ b²` on the long one. If one phase dominates at the start and the other at the end, then on every box
some point of the path has defect at least `log 2`. That the torus splits into two such weights is [paper].

## 3. Question 1: what would be enough

Let `ℓ(s)` be the least passing box in physical units. The set where one box passes is open, since `D(s, L)` is continuous in `s` for each `L`.

- **Closed if `ℓ` stays bounded** at fixed spacing (`pass_of_bounded` [Lean]). For the clause the bound must be uniform in the spacing.
- **Sufficient law: `ℓ' ≤ C ℓ`** (`box_le_exp` [Lean]). In terms of the lightest mass, `|dm/ds| ≤ C m`.
- **What one gets:** by Feynman-Hellmann `d(m²)/ds = ⟨1| φ⁺φ |1⟩`, a matrix element of order one. So `ℓ' ~ ℓ³`, and this reaches infinity at finite `s` (`cubic_blows_up` [Lean]). In general a perturbation that grows with exponent `y` gives `ℓ' ~ ℓ^(1+y)`. A mass term has `y ≈ 2`. The linear law
  needs `y ≤ 0`, but a term that takes one theory to another at a fixed scale has `y > 0` [paper].

The missing lemma would be `⟨1| φ⁺φ |1⟩ ≤ C m²`: the mass term decouples from a particle that becomes light. It is false inside this very model, at the end of the first-order line, where a scalar becomes massless.

## 4. Question 2: kill tests [paper unless marked]

| Theory | Step that fails |
|---|---|
| U(1), charged field | bounded `ℓ`: jump or critical point, then a photon. **Same step as for SU(2), so the step does not tell them apart: fatal** |
| SU(2), adjoint field | the start: one photon stays massless. Fails at once, if the photon phase exists at finite hopping [guess, as in `EN.md`] |
| Z₂ with matter, large `β` | bounded `ℓ`: transition between the Higgs and the deconfined phase |
| SU(2) in 5D | the end: Coulomb phase at large `β` |
| Doublet and many flavours | bounded `ℓ` at the end: the start gives mass to the gauge bosons only, and the end is conformal |
| Stacked theories | none, but `ℓ` is the longer scale, so `C` depends on the ratio |
| Nonlinear actions, first-order lines | bounded `ℓ`: `coexistence` on the line, a massless scalar at its end |
| Field `W` | it has no hopping, so no start |

## 5. Question 3: zeros in the hopping

**No circle theorem, and no zero-free neighbourhood of the positive axis at all `β`, for SU(2) or U(1).** At `β = ∞` the links are pure gauge, and `tr U` becomes the *nearest-neighbour coupling* of the O(4) or O(2) model, not a field. Both have a transition in 4D. So zeros approach the
positive axis there, and by Hurwitz also for large finite `β` that may depend on the box [paper].

Criteria were fixed before the run (`num/zeros.py`): a conjecture only if the zeros stay away for SU(2) and not for U(1). **Result: fail.** Complete graph `K_n`, `β = ∞`, `K = nκ`, zero of smallest angle found by a search from many starting points [computed]:

| `n` | 8 | 16 | 32 | 64 | 128 |
|---|---|---|---|---|---|
| SU(2), `K_c = 4` | 4.05 + 3.71i | 4.36 + 2.50i | 4.40 + 1.70i | 4.35 + 1.16i | 4.28 + 0.80i |
| U(1), `K_c = 2` | 2.29 + 2.06i | 2.38 + 1.34i | 2.34 + 0.88i | 2.28 + 0.59i | 2.21 + 0.40i |

- The angles agree within half a degree: 42°, 30°, 21°, 15°, 10°. So the groups are not told apart. `K_n` is a mean-field graph, not the 4D lattice.
- One plaquette with four links: the zeros are already off the imaginary axis at `β = 0.5` for both groups, for example `0.81 + 3.12i` for SU(2). So there is no circle theorem at finite `β` either.
- A wedge `|Im| < |Re|` free of zeros, as in the Lee-Yang argument for Z₂ with matter in part of its diagram ([read](https://arxiv.org/abs/cond-mat/0411163)), fails for both groups from `n = 8` on.
- A source for the length of the field is the mass term itself. It crosses the same first-order line, so its zeros approach the real axis too [paper]. At fixed length it is a constant factor.
- For small `β` the region without zeros is the known analytic one of Osterwalder and Seiler. It does not reach the continuum.

## 6. Question 4: what the end would give

**`ClassSeed`, if `ℓ` stays bounded up to and including the pure theory.** At fixed lattice and box `D` is continuous in the hopping, so the pure theory passes the plain box test. For SU(2) that is `ClassSeed` and contains confinement. With matter present the test asks for a gap and one vacuum only.
So the string tension would have to enter through the uniform bound near the end. If `ℓ` is finite at each positive hopping but unbounded at the end, nothing follows, not even a gap. Z₂ shows that the difference is real.

## 7. What is left

- **Limits.** The kill is one-loop perturbation theory plus triviality of the O(4) model, not a theorem. It covers one doublet, any number of fermions without Yukawa couplings, and any bare quartic.
- **What escapes:** theories where the quartic is tied to `g`, such as supersymmetric SU(2) with one flavour, or suitable Yukawa couplings. There a continuum path may exist [guess]. It still needs section 3, ends in a theory with a gluino, and `NW.md` closes the next step. Not worth funding.
- **Reusable:** `coexistence` for any path argument, and the test "does the path exist as the spacing goes to 0?" before any lemma on it.

## 8. Files and checks

`YangMills/TrackFH/Path.lean`, alone with `lake env lean`: no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`. No full build. `YangMills/TrackFH/num/flow.py`, `zeros.py`, outputs `.txt`; under 30 seconds. A first version of `zeros.py` lost precision and gave false zeros for small `n`; the
present one uses positive terms only and asserts it. No Monte Carlo was run.

## Credit

Fradkin, Shenker and Osterwalder, Seiler (through Bonati, Cossu, D'Elia, Di Giacomo). [Cheng, Eichten, Li](https://slac.stanford.edu/pubs/slacpubs/1250/slac-pub-1340.pdf). Lee-Yang for Z₂ with matter: the linked paper, which cites F. Dunlop. The beta functions are from general knowledge.
