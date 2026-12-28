# Track PB: weights with small extra loops

2026-12-28. Labels: [Lean], [paper] (argued here, not formalized), [computed], [read] (in our notes), [guess]. **The mass gap is not proved.**

## 1. Verdict: dead as a mechanism

- **No must-fail SU(2) theory was found inside the class**, if the norm has an exponential weight. So the no-gos of `EN.md` and `CL.md` do not apply to it. This is a paper check, not a theorem.
- **First fatal kill: U(1) at weak coupling.** The same class around the U(1) Wilson weight has every property found here, and all of it should be in the photon phase. The class says "nearby theories behave alike". It does not say how. No step uses the group.
- **The probe argument (question 3) fails twice.** Its premise is false for a unit adjoint field [computed]. For a Gaussian field it is true, but the bound points the wrong way [Lean].

## 2. The class and the kill tests

`C(κ₀, μ)`: weight `exp(β Σ ½tr U_p + V)`, with `V` a real sum of products of loop traces. Norm: the sum over terms through one site of `|coefficient| · exp(μ · length)`, at most `κ₀`. Here `μ > 0` is fixed and does not depend on `β`.
For `β ≫ κ₀` the term `V` is a smooth change of relative size `κ₀/β` near the flat links [paper].

| Theory | Outside for small `κ₀`, uniformly in `β`? [paper unless marked] |
|---|---|
| Adjoint Higgs, photon phase | yes. By Dobrushin the field decays in every background if `8 tanh κ < 1`, that is `κ < 0.125`. At `β = ∞` order starts near 0.45 [computed, `8⁴`] |
| `ZFine` of `CL.md` | yes. It needs a hopping of order one on 18-link loops, and it has no Wilson term on the small plaquettes |
| Conformal window, light matter | yes, **only because of the exponential weight**: long loops make the norm infinite. See below |
| Many heavy species, 12 scalars of `T3D.md` | yes. The norm counts species. Hopping 1.2 is far above the threshold |
| Nonlinear plaquette actions | yes. Finite norm bounds all derivatives of `V`, so there is no second narrow well of width `β^(-1/2)`. That no transition is left is a [guess] |
| Stacked theories, SU(2) in 5D | yes. Other group or other dimension |
| θ = π | yes. `V` is real. If complex `V` is allowed: the coefficient of the naive charge is fixed, not growing with `β`; its strength at `θ = π` is about 0.48 (`μ = 0`) |
| Z₂, U(1) | not SU(2) theories. But each has its own class, see section 1 |

**A norm without exponential weight is dead** [paper]. Two must-fail theories get arbitrarily small strength, because they are diluted on a sublattice of spacing `b`:

- *Higgs field made of loops.* In each cell of side `b` hold one plaquette `h_x` near trace zero (strength about `β`, to beat the Wilson term), and add hopping `n` on `h_x U h_y⁻¹ U⁻¹` with straight lines `U` of length `b`. The strength per site is about `(β + n) b⁻⁴`.
  With `b` large but far below the physical length, a photon phase is expected as in `EN.md` [guess].
- *Massless adjoint scalars.* Their loops have strength `0.026 b⁻⁴` per scalar and site: 0.026, 0.0016, 0.0001 at `b` = 1, 2, 4 [computed, Gaussian count; I assume that tuning the mass keeps this finite].

With weight `exp(μ · length)` the second has infinite norm. The first has at least about `β e^(2μb) b⁻⁴ ≥ 3.4 β μ⁴`, which is large at large `β`. So `μ` must stay fixed as `β` grows: if `μ` falls faster than `β^(-1/4)`, the kill returns.

## 3. What is stable

| Operation | Keeps the class? |
|---|---|
| Limits at fixed `β`, reflections and symmetries of the lattice | yes |
| `β → β + s` | yes, `κ₀` grows by a multiple of `\|s\|` |
| Adding heavy fields with small hopping | yes, `κ₀` grows |
| Reflection positivity | not automatic; it is an extra condition on `V` |
| **Integrating out one link** | **no.** The new term is `log(2 I₁(βs)/(βs))`, with `s` the length of the sum of the six staples. It varies by 13.4, 53.6 and 172 at `β` = 3, 10, 30 [computed], so its strength is at least half of that. It grows like `3β` |
| Blocking | no, for the same reason. After one step the distance to a Wilson weight is of order `β` |

**What the norm alone controls** [Lean, `log_partition_close`, `defect_close`]: `D` moves by at most `2κ₀(4L)⁴`. This is useful up to `L ~ κ₀^(-1/4)`. The clause needs `L ~ e^(cβ)`.

**Differential inequality in `κ`.** At `κ = 0` the theory *is* the pure theory. An inequality that starts there needs the gap of the pure theory as its initial value. Sharpness proofs for spin models start from independent spins; here only the probe is
independent at `κ = 0`, not the gauge field. I know no other theory in the class with a known gap at weak coupling to start from.

**Wrong direction.** Stability is an *upper* bound on the change of `D` under a small change of the weight. The clause needs a *lower* bound on its drop. By `drop_eq` of `AN.md` the drop is coupling shift times action excess, and the class bounds neither from below.
The model `Zb` of `AN.md` makes this concrete: with couplings `β + s`, `|s| ≤ κ₀`, it depends smoothly on `s`, and its defect stays above 0.12 for every member at every size [paper, from the Lean bound there].

## 4. The external probe

**The premise is false for unit length.** A background can *help* the field to order. It switches off two of the three colours, and the remaining one behaves like an Ising spin, which orders more easily.

- *Exact chain* [Lean, `two_links`; computed]. Two links between neighbours, transports `1` and `diag(i, -i)`: the coupling becomes `2κ φ₃φ₃'`. The correlation length is longer than in the flat background at all six couplings tested: by 6%, 46% and a factor 10 at `2κ` = 1, 2, 4.
- *4D* [computed]. Diagonal links with random angles. `R` is `χ/L²` at `L = 8` divided by its value at `L = 4`: below 1 for decay, large for order. Criterion fixed first: refuted if `R > 1.3` with the background and `R < 1` without, each by 5 sigma.

| `κ` | 0.43 | 0.44 | **0.45** | 0.46 |
|---|---|---|---|---|
| flat | 0.385(7) | 0.515(10) | **0.876(18)** | 1.653(22) |
| background | 0.398(13) | 0.700(24) | **1.764(57)** | 3.636(52) |

So the flat `κ_c` is not a bound for all backgrounds. The Dobrushin value 0.125 is.

**The best lemma, for a Gaussian probe** [Lean, `probe_le`, `le_probe`, `probe_eq`]. Let `K ≥ 0` be minus the covariant Laplacian of any background, `n` any composite adjoint field, `G = (K + m²)⁻¹`. Then

    |n|⁴ / (⟨n, K n⟩ + m²|n|²)  ≤  ⟨n, G n⟩  ≤  |n|²/m².

- The diamagnetic side is the *upper* end. Composite order means `⟨n, K n⟩` small, and then the response is *at* the upper end. If `n` is covariantly constant there is equality. So the bound allows full order.
- **Check against the adjoint Higgs model.** Add a second, heavy probe. In the photon phase it decays as the bound says, while `n = φ` is ordered. The probe does not see the difference.
- What would help is a lower bound on `K` itself: no composite field with small covariant gradient at scale `L`. That is a statement about the infrared gauge field, not about the probe. It fails for the Higgs phase and for U(1), as it should. I have no way to prove it, and it would concern flux only.

## 5. What is left

The only candidate lemma is: *for some `κ₀, μ`, every theory in `C(κ₀, μ)` at large `β` satisfies the clause.* It contains the clause for the Wilson weight (`V = 0`) and gives no tool for it. Universality suggests that the two are equivalent [guess].
**Do not fund this lens further.** Two things are reusable:

1. The class as a filter: a proposed inequality may fail at hopping of order one and still be true near the Wilson weight. A proof must then use a norm with exponential weight.
2. The correction in section 4: do not use "no background orders a unit adjoint field below the flat `κ_c`".

## 6. Files, checks, limits

- `YangMills/TrackPB/Probe.lean`, alone with `lake env lean`: no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`. `K` is an abstract symmetric nonnegative operator; that the covariant Laplacian is one is standard, not formalized.
- `YangMills/TrackPB/num/probe.rs`, `criteria.txt` (written before the run), `out.txt`; 23 seconds. The last three lines of `out.txt` (shortest loops with weight) are not used. The link numbers in section 3 come from a one-line sum of the Bessel series, not saved.
- Monte Carlo: `L` = 4 and 8 only, four backgrounds per point. The backgrounds are rough and are not typical of weak coupling; the claim tested was about *any* background.
- That the class lies in the basin of the pure theory is expected, not shown. No literature was searched.
