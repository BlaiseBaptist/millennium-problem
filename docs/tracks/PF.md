# Track PF: multiscale Bakry-Émery with the curvature of SU(2)

**Verdict: dead in the form proposed.** The criterion needs a bound for *every* configuration of the
frozen (or coarse) variables. At weak coupling some configurations order the remaining links, and the
conditional constant grows with the volume. This is proved for conditioning on links. For the plain heat flow
on all links it is a paper argument. What is left after removing the worst case is control of
typical backgrounds down to a scale of strong coupling, which is the open step itself.

The mass gap is not proved, and nothing here says that it fails.

`scripts/audit TrackPF`: 293 declarations, only `propext`, `Classical.choice`, `Quot.sound`.
Files, in import order: `YangMills/TrackPF/{GaussCS,Chain,Infrared,Modes,Order,Conditional}.lean`, and
separately `Criterion.lean`, `Units.lean`.

## 1. The criterion

Metric: unit sphere `S³` on each link, so `Ric = 2`. Flow: `½Δ` on all links, `e^{-V_t} = P_t e^{-V_0}`,
`V_0` the Wilson action. Bochner's formula gives, for `λ_t = ∫_0^t λ'`,

    ½ Ric + Hess V_t(U) ≥ λ'_t   for every U and t,     1/γ = ∫_0^∞ exp(-2 λ_t) dt.

With a scale-dependent metric `g_t` add `½ ∂_t g_t`. This is Theorem 3.20 of the survey of Bauerschmidt,
Bodineau and Dagallier ([2307.07619](https://arxiv.org/abs/2307.07619)), who write that they know of no
interesting application. I found no application to gauge fields.

**What curvature can pay for.**
- `V_t` has a maximum on a compact group, so `inf Hess V_t ≤ 0` always. The gain per unit of heat time is at
  most `½ Ric`. For U(1) it is never positive.
- At length `ℓ` and coupling `β_ℓ`, the modes carry heat time about `ℓ²/β_ℓ` in lattice units, and curvature
  gains about `c/β_ℓ` per scale (paper scaling). To stop the growth `ℓ²` one scale must gain `log b`.
  So it needs `β_ℓ < 2c/log b`: strong coupling at that scale, where a single-scale bound suffices.
- With asymptotic freedom the gains before that add up to about `log(β/β_ℓ)`: a power of `β`, not an exponential.

So summing over scales does not lower the threshold. It only transports a strong-coupling bound back to
the lattice, if the losses on the way are bounded.

## 2. Proved

| Theorem | Statement |
|---|---|
| `condPoincare_slab` (Conditional:240) | SU(2) Wilson action on `T × N³`, every link frozen at 1 except the time links of one layer. If `β ≥ 27/2`, `N = 2(m+1) ≥ 4`, every Poincaré constant of this conditional law is at least `N³/6` |
| `not_uniformPoincare` (Conditional:351) | for `β ≥ 27/2` no constant serves all tori, all sets of free links and all frozen configurations |
| `action_slab` (Conditional:103) | that conditional law is the nearest-neighbour `O(4)` model on `(ℤ/N)³` at coupling `β` |
| `long_range_order` (Order:219) | unit spins in `E`, any single-spin law: `E|Σφ|² ≥ (1 - 27 dim E/(16β)) N⁶` |
| `infrared` (Infrared:352), `tr_le` (Chain:400) | the infrared bound in one direction, by reflection positivity |
| `multiscale_poincare` (Criterion:65) | the multiscale criterion for a chain of Markov kernels |
| `semiconvex_nonpos` (Criterion:149) | no positive Hessian bound on a compact space |
| `constant_ge`, `constant_ge_flat` (Criterion:165, :188) | with curvature gains only, the certified constant is at least `(1 - e^{-κS})/κ`; for `κ = 0` at least the total heat time `S` |
| `no_certificate_weak` (Criterion:200) | scale accounting: no finite constant while `β_k ≥ 2c/log b` |
| `cert_le` (Criterion:233) | the per-scale inequalities that would be enough |
| `mass_ge`, `mass_phys` (Units:79, :104) | from a Langevin gap to a mass |

## 3. What the obstruction kills

- Proved: any inequality uniform in the frozen links. The usual hypotheses of single-scale Bakry-Émery,
  Dobrushin and Otto-Reznikoff pass to conditional laws (standard, not formalized), so none can hold at
  `β ≥ 27/2`. The same goes for a multiscale scheme that integrates a layer of time links in one step.
- The heat flow on all links also gives a Poincaré inequality for every conditional law
  `∝ e^{-V_0(W)} Π p_t(U_e, W_e)`, for every `U`. **Not proved**, paper argument: take spatial `U = 1` and
  time links `U = ±1` alternating in space, `t` of order one. The sources cancel to first order and the time
  links choose a common direction in `S²`, a broken continuous symmetry in three dimensions. Then
  `inf Hess V_t` goes to `-∞` with the volume. This is the mechanism of van Enter, Fernández and Sokal
  ([hep-lat/9210032](https://arxiv.org/abs/hep-lat/9210032)) for block spins.
- **One link is already bad** (numerics, `YangMills/TrackPF/numerics/onelink.py`). For `V_0 = β(1 - cos θ)` the
  Hessian of `V_t` at the antipode falls to about `-0.3 β²` for `t` of order `1/β`. The integrated loss there is
  `-10.9, -23.5, -49.5, -102` at `β = 10, 20, 40, 80`, about `1.1 β` to `1.3 β`. The true gap of this
  measure is of order `β`; the criterion certifies `e^{-2.5β}`.
- In two dimensions the same layer is a one-dimensional spin chain and does not order. This fits the known
  log-Sobolev inequality at all `β` ([2610.35286](https://arxiv.org/abs/2610.35286), abstract only).

## 4. Kill tests

| Theory | What the argument gives | Wrong step, if any |
|---|---|---|
| U(1), 4D | nothing, at any `β` (`constant_ge_flat`) | none. But it also gives nothing at strong coupling, so it separates the groups by a defect of the criterion, not by confinement |
| ℤ₂, 4D | does not apply: no gradient. The ordering of frozen layers is the same (`long_range_order` allows spins `±1`) | none |
| SU(2), 5D | nothing: `β_ℓ = β ℓ` grows, the gains `Σ c/β_ℓ` are bounded | none. Curvature is the same as in 4D, so the whole difference is the assumption that `β_ℓ` falls. That is not supplied by curvature |
| SU(2), short time direction | **a false gap**, if one tracks a single coupling: beyond the time extent the spatial coupling becomes strong | the links that wrap around time (Polyakov loops) stay weakly coupled, `β_ℓ ~ βℓ/T`, with two wells `±1`. The inequality must hold for every block link. `condPoincare_slab` at `T = 1` is this case |

U(1), 5D and high temperature rows are paper arguments except where a theorem is named.

## 5. Units: from Langevin gap to mass

Let `γ` be the Langevin gap in lattice units. The true `γ` is at most about `β a²` (diffusive slowing down), so
a physical mass must come from `γ ≥ g β a²`.

- Finite speed of propagation gives a decay rate `γ/β ~ a²` per lattice step. In physical units that is a mass
  of order `a`, which tends to 0. **Useless.**
- The transfer matrix gives the square root: `1 - ρ ≥ ρ √(γ/K)`, `ρ` its second eigenvalue
  (`mass_ge`). With `γ ≥ g K a²` the mass is at least `min(√g, 1)/2` for all `a ≤ 1` (`mass_phys`).
- A factor `θ` lost in `γ` costs `√θ` in the mass. So powers of `β` matter too. The one-link loss alone costs
  `e^{-1.3β}`, and the physical mass tends to 0.
- This route bounds the transfer gap, the kind of statement `massGap_of_physicalGap` takes. The link to
  `PhysicalGap` is not formalized.

## Assumes

- `condPoincare_slab`, `not_uniformPoincare`, `long_range_order`: nothing.
- `multiscale_poincare`: `local_poincare` and `gradient`, for every coarse configuration.
- `cert_le`: `early` (loss up to the physical scale bounded in units of the bare coupling) and `late` (each
  later scale wins). **Both open** for 4D SU(2). `late` is strong coupling at a physical scale.
- `no_certificate_weak`: the scaling forms of `s_k` and `r_k` in section 1. Paper only.
- `mass_ge`: `langevin` (the Poincaré inequality for sums over time, with `Cov = ρ^|s-t|`), and `smoothing`,
  `ρ² G ≤ K(1-ρ)`. The second is an identity with `K = 2β` in the Hamiltonian limit. For the Wilson action
  it is expected with `K ~ β` and **not proved**.

## Would a refined version survive?

One can replace the infimum over `U` by an average along the flow (Feynman-Kac). By a rough estimate this
repairs the single link. For the lattice it needs (i) that bad backgrounds are rare and stay harmless at every scale,
and (ii) strong coupling of the effective action at a physical scale. (i) is the large-field problem of the
renormalization group; (ii) is the open step. Curvature supplies neither. I see no reason to spend
another slot on this route unless someone has a separate argument for (ii).

## Reusable

`long_range_order` and `infrared` are general (any unit spins, periodic cube of even side at least 4).

## Credit

Infrared bounds and long-range order: Fröhlich, Simon and Spencer. Criterion: Bauerschmidt and Bodineau.
Pathologies: Griffiths and Pearce, Israel, van Enter, Fernández and Sokal. Quaternion form of SU(2): Track D.
Lattice and slices: vendored code of José Cláudio da Silva Junior. Earlier paper analysis: Track W, item (a).
