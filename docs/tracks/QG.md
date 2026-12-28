# Track QG: SU(2) at a root of unity in three space dimensions

2026-12-28. Labels: [Lean], [paper] argued here, [computed], [read] in a source I opened, [guess]. **The mass gap is not proved.** No Lean was written: no lemma survived.

## 1. Verdict: dead

**The gap at the two ends belongs to two different phases, and the path between them must cross transitions.** The braiding acts as a theta angle. Along the coupling axis it runs from 0 to `2πk`.

- The physical window is `β ≪ √k`, not `β ≪ k²`. Already at `β ≈ √(k/2π²)` the angle passes `π`.
- For odd `k` there is an exact statement: at the self-dual point `β* = (k+2)/π`, in a box with one unit of 't Hooft flux, the sectors with electric flux 0 and 1 have the same lowest energy, in every volume. So the model is not gapped, confining and with one vacuum there.
- The U(1) analogue has the same ends, the same duality, and a photon in the middle. No step tells them apart.

## 2. The facts

Spins `j = 0, 1/2, ..., k/2` on the links, `x = π/(k+2)`, `d = 2 cos x`, `β = 4/g²`. `W_l` is the spin-1/2 loop around link `l`, with value `2 cos((2j+1)x)`; `W_p` is the spin-1/2 loop along plaquette `p`:

    H = K Σ_l (1 - W_l/d) + b Σ_p (1 - W_p/d),   K = g²/(4x²),  b = 4/g².

The first term tends to `(g²/2) j(j+1)`. The constraints at the vertices are imposed exactly.

| Question | Answer |
|---|---|
| Ground state at `K = 0` | Modular input: one state on every closed space, no deconfined particles in the bulk; anyons on a surface [read, [1208.5128](https://arxiv.org/abs/1208.5128), [1104.2632](https://arxiv.org/abs/1104.2632)] |
| Integer spins only | Odd `k`: still modular. Even `k`: spin `k/2` is transparent, so the bulk has Z2 order, with a boson for `k = 0 mod 4` and a fermion for `k = 2 mod 4` [paper] |
| Space-time weight at `K = 0` | `exp(iπcσ/4)`, `σ` the signature [read, 1104.2632]. So 1 on a torus, but a phase in general |
| Parity | `P` and `T` are broken, `PT` is kept [read for the abelian models, [1303.0851](https://arxiv.org/abs/1303.0851)] |
| Field theory | `bF + bb`, that is `F∧F` after integrating out `b` [read, 1208.5128]; Maxwell theory at `θ = 2πk` for the abelian models [read, [1405.2988](https://arxiv.org/abs/1405.2988)] |
| `k → ∞` at fixed `g` and fixed box | The Kogut-Susskind Hamiltonian of SU(2), without theta term [paper]. One plaquette converges [computed], but it cannot see theta |
| Gap at `K = 0` | About `b·3x²/2`, of order `β/k²`, not of order one [paper] |

**The extra term** [paper, leading order in the field]. The spin-1/2 loop around a plaquette also feels the electric flux through it: it measures `B + αE` with `α = 4π/(k+2)`. Expanding `(1/2g²)(B + αE)²` gives a term `E·B`, and

    θ(g) = 8π² α/(g⁴ + α²),    g_eff² = g² + α²/g².

Checks: `θ → 2πk` as `g → 0` (up to `k` against `k+2`), and the self-dual point has `θ = πk`. For `β ≪ k`, `θ ≈ 2π³β²/k`. **So the term vanishes as `k → ∞` at fixed `β`, but a continuum limit needs `k ≫ β²`.**

## 3. The coupling axis

| `β` | What is there |
|---|---|
| `β < β₀` | gap by the strong coupling expansion, uniform in `k` [paper, standard] |
| `1 ≪ β ≪ √k` | SU(2) with `θ ≈ 0`: the physical window |
| `β ≈ √(k/2π²)` | `θ = π`, at weak coupling when `k` is large |
| up to `β ~ k²` | `θ` passes `π, 3π, ..., (2k-1)π`. The longest correlation length is about `exp(3πk/22)` spacings [paper, one loop] |
| `β > (k+2)²/(π²β₀)` | gap, the mirror image of the first row [paper] |

- **Interior check, as in `FH.md`.** The proved end is not close to the window at any `k`, and moves away as `k` grows. Between them lies SU(2) at `θ = π`, which cannot have a single gapped vacuum with confinement: `CP` is broken, or there is no gap, or there is topological order [read, [1703.00501](https://arxiv.org/abs/1703.00501)].
- **The ends differ by an invariant** [paper]. A phase with a gap and an unbroken Z2 centre symmetry has a class `p` mod 4, and `θ → θ + 2π` shifts it by 1. The ends have `p = 0` and `p = k`. So for `k ≠ 0 mod 4` **every** path that keeps the centre symmetry crosses a transition, whatever terms are added.
  The abelian models can be joined only if vertex violations are allowed [read, 1303.0851]; those break the symmetry.

## 4. The exact part: duality and a forced crossing

**Duality** [paper; the two dual bases are in Dittrich, [1701.02037](https://arxiv.org/abs/1701.02037), read]. For a modular category the states are those of Chern-Simons theory on the surface of the thickened lattice. The complement of the thickened lattice is the thickened dual lattice, with the same surface. So `W_l` and `W_p` change places:

    H(K, b) on the lattice  =  H(b, K) on the dual lattice,  up to complex conjugation.

In terms of the coupling, `β → β*²/β` with `β* = (k+2)/π`.

**Sectors** [paper]. Let `e` be the parity of the electric flux through the planes and `m` the twist.

1. The spin-`k/2` loops along all plaquettes of a plane multiply to `(-1)^e`: a piece of the surface joins them to the links through the plane.
2. With twist `m`, each plaquette on the twisted stack prefers flux `k/2`, on which that loop is `(-1)^k`. So at large `β` the ground state has `e = km`; at small `β` it has `e = 0`.
3. Duality turns the twist into one on links. A spin-`k/2` line brings it back and shifts `e` by `km`. Hence **`E₀(e, m; K, b) = E₀(e + km, m; b, K)`**.
4. For odd `k` and `K = b`: `E₀(0, m) = E₀(m, m)` for every `m ≠ 0` and every cubic torus. In a confining phase with one vacuum exactly one of them is light.

**Test** [computed]: `k = 1`, torus `2³`, criteria fixed before the run.

| `b/K` | 0.5 | 0.8 | 0.95 | 1 | 1.053 | 1.25 | 2 |
|---|---|---|---|---|---|---|---|
| `E₀(m,m) - E₀(0,m)`, units of `K` | 3.270 | 1.872 | 0.519 | 0 | -0.546 | -2.340 | -6.539 |

The relation in step 3 holds to `2·10⁻¹³`. For one link and one plaquette the duality holds to rounding error for `k` up to 101.

**What the duality does not give.** It maps the window to `β ~ k^(3/2)` or more, not to the proved region. At the self-dual point it gives a degeneracy, not a gap. For `k = 1` the thermodynamics is that of Z2 gauge theory, with one first-order transition [read, 1303.0851]. I found no sign, no monotone quantity and no commuting transfer matrix.

## 5. Kill tests [paper unless marked]

The step would be "gap and one vacuum at both ends, hence in between".

| Test | Outcome |
|---|---|
| **SU(2)_k itself** | **fatal**: false for odd `k` (section 4), and for `k ≠ 0 mod 4` (section 3) |
| **U(1) with charges mod `p`** | **fatal**: same ends and duality. For `p ≥ 5` and a cosine electric term, the two confined phases are separated by a Coulomb phase [read, 1303.0851] |
| The rest of the list | not worked out: the route is dead before it |

## 6. What is left

- **Not excluded:** `k = 0 mod 4` with an added `E·B` term that holds `θ` near 0. There no invariant forbids a path. But nothing would show a gap along it, the U(1) test still applies, and the ends are at strong effective coupling. Not worth funding.
- **Reusable:** a gap at both ends of a path means nothing until the response of the ground state to 't Hooft flux agrees at both ends. This is a cheap test for any path argument.
- **Limits.** `θ(g)` is a leading-order formula, not a theorem. Section 4 is a topological argument plus the test at `k = 1`; I did not test a nonabelian `k` on a torus. The forced crossing is in the twisted sector and is no direct statement about `D(L)`.
  If a first-order transition is there, `D` is about `log 2` on large boxes at it (`FH.md`, `coexistence`).
- **Literature:** two searches. The abelian phase diagrams are known. I found no source for `θ(g)` or for the crossing at odd `k`; I claim no priority.

## 7. Files

`YangMills/TrackQG/num/`: `plan.txt` (criteria), `oneplaq.py`, `semion.py`, outputs `.txt`; under 10 seconds together, with `uv run --with numpy --with scipy python FILE`. The first run of `semion.py` failed its criterion B1: I had asked for a local form without the known phases (`semion_first.txt`). The second run uses only the commutators and
relations of the loops, so it tests the sector argument and not the local form of the model. No commit.
