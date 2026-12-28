# Track DS: the dual form (spins on plaquettes)

2026-12-28. Labels: [Lean], [paper] argued here, [computed] exact rational numbers, [read] in a source or note I opened, [guess]. **The mass gap is not proved.**

## 1. Verdict: dead at the first question, the signs

The weight of a spin assignment `j` in the dual form is `∏ c_j(β) · W(j)`, with `W(j) = ∫ ∏_p χ_{j_p}(U_p) dU`. This is already summed over all intertwiners. **`W(j)` can be negative, in 3D and in 4D, on boxes that embed in `Z³` and `Z⁴`.**
No choice of intertwiner basis, phase or gluing can change that, since `W` does not depend on them. No other plaquette weight with all `c_j > 0` can either (heat kernel included). So the spins have no probability law at fixed `β`, and FKG, log-concavity or a comparison
with the integer model of U(1) have nothing to act on.

The sign also points the wrong way: **U(1) and Z2, which must fail, have nonnegative dual weights** (`∏ I_k(β)` on closed integer surfaces). SU(2) has not. An argument that needs positive weights would hold for the photon and not for SU(2).

## 2. The negative weights

Plaquettes are named by corner and plane; the full lists are in `num/ds.txt`.

| Complex | Plaquettes with `j > 0` | `W` |
|---|---|---|
| 4D box `2×2×1×1`, all spins 1/2, a **projective plane** | 24 | `-2⁻²³` [computed, two methods] |
| one hypercube, spins 1/2 and 1 | 18 | `-1/1119744` [computed, two methods] |
| 3D box `2×2×2`, spins 1/2 and 1 | 30 | `-1/264479053824` [computed] |
| torus `2³`, spins 1/2 and 1 | 16 | `-1/17006112` [computed] |
| 3D box `2×2×2`, integer spins 1 and 2 only | 33 | `-1/140126044921875000` [computed] |
| one hypercube, integer spins 1 and 2 only | 20 | `-1/1771470000` [computed] |

**Why, in 4D** [paper]. Let every link carry 0 or 2 plaquettes of spin `j`. Then `W = (-1)^(2jχ) (2j+1)^(χ-F)`, with `F` plaquettes and Euler number `χ` (one vertex for each circle of plaquettes around a site). A crosscap costs a sign, because spin 1/2 is pseudoreal.
`R⁴` contains projective planes, `R³` does not. The link rules behind this are in Lean, `YangMills/TrackDS/Crosscap.lean`, with `ht = tr/2`:

| Theorem | Content |
|---|---|
| `glue`, `glue'` | two plaquettes that share a link: `∫ ht(au) ht(u⁻¹b) = ht(ab)/4`, `∫ ht(au) ht(bu) = ht(ab⁻¹)/4`. Positive |
| `crosscap` | one trace through the link twice in the same direction: `∫ ht(a u b u) = -ht(ab⁻¹)/2` |
| `projective_plane` | `∫ χ_{1/2}(u²) = -1` |

The application to the lattice surface is [paper] plus [computed], not Lean.

**Counts** [computed]. Random admissible spins up to 1, and up to 3/2. The samples come from a walk, so the shares are not probabilities in the theory.

| Complex | negative / tested, `j ≤ 1` | negative / tested, `j ≤ 3/2` |
|---|---|---|
| cube, `2×1×1`, `2×2×1` | 0 / 196 | 0 / 1187 |
| `2×2×2` | 2137 / 23285 | 331 / 2911 |
| torus `2³` | 370 / 3229 | 51 / 313 |
| torus `2×2×3` | 338 / 1513 | 46 / 186 |
| one hypercube | 6407 / 30025 | 12498 / 33016 |
| two hypercubes | 4989 / 14471 | 1738 / 3845 |

With spins 0 and 1/2 only, no negative weight was found on these complexes. In 4D the box `2×2×1×1` is the first to show one: 24000 of the 568315 surfaces with at most two plaquettes per link (all enumerated), and none on one or two hypercubes. For 3D I have no proof that spin 1/2 alone is always nonnegative.

## 3. Repairs that fail

- **Sum over the integer spins, keep only the surface `Σ` of half-integer spins.** Its weight is `∫ ∏_Σ sinh(β t_p) ∏_rest cosh(β t_p)`, `t = tr/2`. For the projective plane above it is `-2⁻⁴⁷ β²⁴ (1 + O(β²))`: negative at small `β` [paper]. At large `β` on a fixed box the sign should become positive, since flat
  fields dominate [paper, rough]; nothing uniform follows.
- **Integer spins only** (the SO(3) part): negative as well, see the table. So the sign is not a function of `Σ`.
- **Hope that signs are rare.** Cherrington simulated this dual form in 4D [read, [0910.1890](https://arxiv.org/abs/0910.1890)]: the mean sign is about 0.1 on `2⁴` and 0.01 on `8⁴` near `β = 1.8`, falling with `β`, and he expects it to fall with the volume. We need large `β`.

**Not excluded:** other groupings of the terms, or positivity of the half-integer surface weights in 3D. I have no candidate for either.

## 4. The dictionary, for the record [paper]

| Original | SU(2) dual | U(1) dual |
|---|---|---|
| configuration | spins with parity and polygon rules at each link, weights `c_j(β)`, amplitude `W` | integer 2-chain `k` with zero boundary, weights `I_k(β)` |
| twist on a stack of plaquettes | factor `(-1)^(2j)` on the stack | phase `e^(iθk)` |
| electric flux sector | winding class mod 2 of the closed surface `Σ` | winding numbers of `k` in `Z` |
| `D(L)` | the same number, a ratio of sums with signs | the same, a ratio of positive sums |
| box test passes | winding of `Σ` is rare **and** one neutral state is left | both fail in the photon phase |

- **Photon phase of U(1).** Up to windings `k` is the boundary of an integer 3-chain `h`, which is an integer gauge field on the dual lattice. The photon is the rough phase of `h`: it fluctuates like a real field, and winding costs a finite amount at every scale.
- **What could forbid it for SU(2)?** Not the constraints. The polygon rules are weaker than zero boundary; only the parity is conserved, so there is no integer field `h`. But SU(2) with the loops of `EN.md` obeys the same rules, has the same kind of dual form, and tends to U(1). So roughness must be excluded by the
  size of the weights, and these have signs.

## 5. Questions 3 and 4, not pursued

- **Adjoint loops** add a spin on each extra plaquette, with positive coefficients `c_j(n)` that become flat in `j` as `n → ∞`. All signs stay. An inequality for signed sums that ignores the size of `c_j(n)` dies by `closed_class` [Lean, `CL.md`].
- **Weak coupling.** I did no expansion. The dual form is an exact change of variables, so its leading order has to be three free photons, and I expect the first difference to be the one-loop running [guess]. Nothing here suggests otherwise.

## 6. Kill tests

The lens has no surviving lemma, so there is no step to test. For its premise "nonnegative dual weights":

| Test | Outcome |
|---|---|
| **SU(2), 3D and 4D** | **fatal: the premise is false** |
| U(1) at weak coupling, Z2 at large `β` | premise true, although both must fail |
| SU(2) with Higgs loops, 5D, nonlinear actions with `c_j > 0`, stacked theories | premise false, same surfaces |
| Conformal window, field `W` | not a plaquette theory; not applicable |

**Do not fund this lens further.** Reusable: *an argument that treats plaquette spins of SU(2) as random variables is dead, in 3D as well as in 4D.*

## 7. Files and checks

`YangMills/TrackDS/num/`: `plan.txt` (criteria fixed before the first run; the integer scan was added after it), `ds.rs` with outputs `ds.txt`, `integer.txt`, and `pairings.py` with output `pairings.txt`.

- `ds.rs` integrates each link exactly with a basis of invariant tensors. Cubes, two cubes with a shared face and the flat torus agree with the known values.
- `pairings.py` is independent: spin 1 becomes `χ_{1/2}² - 1`, and links become sums over noncrossing pairings. It confirms the first two rows of section 2. The other rows rest on `ds.rs` alone.
- Lean: `lake env lean YangMills/TrackDS/Crosscap.lean`; no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`. No full build, no commit.
- Literature: two keyword searches. That the 18j symbol of the 3D dual form takes negative values is known [read, [0705.2629](https://arxiv.org/abs/0705.2629)]. I found no source for the projective plane; I claim no priority.
