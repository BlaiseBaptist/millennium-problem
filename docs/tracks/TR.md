# Track TR: rigorous tensor renormalization

**Verdict.** Alive in 2D, dead in 4D near `β = 2`. It certifies a gap for 2D O(4) up to correlation length `ξ ≈ 2.4`, at one coupling at a time. The cost grows like a high power of `ξ`.
Everything here is 2D or a cost estimate. The 4D mass gap is not proved by it.

**Object.** `D(L) = 2 log Z(L, 2L) - log Z(2L, 2L)`, periodic. Files: `YangMills/TrackTR/`. Criteria were fixed first (`num/plan.txt`).

## The lemma

- [Lean] `uniform_gap_of_certificate`: `D(L) ≤ 0.223` at one `L` gives `λᵢ ≤ e^(-1/(200 L)) λ₀` on every ring of `2^(k+1) L` sites, `k ≥ 2`. Only the three standard axioms.
  Proof: let `x` be one minus the purity of `T^L / tr T^L`. Doubling the box and swapping the two axes gives `x → at most 4.7 x²` for `x ≤ 1/5`. The enclosure is a hypothesis.
- [paper] The spin models satisfy the structure `TorusZ` used there (positive transfer operator, symmetric torus).
- [paper] Error of a cut: by reflection positivity the torus of mirrored tiles is a seminorm. Cutting a leg costs `|QρQ|_HS` per bond, not `tr Qρ`. The first discarded states are treated exactly.

## Task 1: certified upper ends (pass: at most 0.223)

| model, β | ξ | L | D, not certified | certified D ≤ | |
|---|---|---|---|---|---|
| O(4), 1.0 | 1.0 | 8 | 0.0105 | 0.0625 | pass |
| O(4), 1.2 | 1.4 | 8 | 0.0627 | 0.1237 | pass |
| O(4), 1.3 | 1.7 | 8 | 0.1336 | 0.2177 | pass |
| O(4), 1.4 | 2.0 | 8 | 0.2612 | 0.3880 | no |
| O(4), 1.5 | 2.4 | 16 | 0.0236 | **0.1784** | pass |
| O(4), 1.6 | 2.8 | 16 | about 0.07 | stopped at the 6 GB limit | open |
| O(3), 0.8 | 1.1 | 8 | 0.0160 | 0.1008 | pass |
| O(3), 1.0 | 1.7 | 8 | 0.1429 | 0.2117 | pass |
| O(3), 1.2 | 3.0 | 16 | about 0.08 | stopped at the 6 GB limit | open |

- [computed] **Every β in [0.95, 1.225]** for O(4): `D(8) ≤ 0.215`. This uses convexity of `log Z` in β on a grid of step 0.025.
- `ξ = 4` and `ξ = 8` were not reached. The planned width of 0.05 was met by no pass in the table; only the threshold was.
- "Certified" means double precision with rounding bounds derived by hand, not interval arithmetic and not a kernel check. The eigenvectors are checked afterwards, not trusted.
- Comparison. Dobrushin type bounds: O(4) `β < 1`, O(3) `β < 3/4` [read, for O(3)]. Counting walks without backtracking would give 1.44 and 1.07; self-avoiding walks 1.69 and 1.25 [computed; not checked that they are proved for these N].
  So only O(4) at 1.5 is past the second bound, and nothing that passed is past the third.
- Prior work [read]: A. Ursachi, Research Square rs-11440706 (October 2026, not refereed), has the same criterion and eight couplings of O(3), `0.60 ≤ β ≤ 0.85`. The criterion is not new with us.

**Controls** [computed], all as they must be.
- Ising: the exact value (Kaufman) lies in all 12 enclosures, on both sides of the transition. At and below the critical temperature `D ≥ 0.684`: fails. At K = 0.42 (`ξ ≈ 11`) it passes at L = 32, as it should.
- O(2) at β = 1.2, massless phase: `D ≥ 1.45, 1.49, 0.86` at L = 4, 8, 16: fails.
- Small tori of O(2), O(3), O(4) agree with a second program in explicit components to 9 digits. The Monte Carlo code of track RS agrees within 2σ.
- **Where the kill tests fail:** at the number `D` itself. The method is a computation, so it holds no argument that separates SU(2) from U(1).

## Task 2: cost at `L ≈ 5 to 6 ξ`

- [computed, from measured spectra, extrapolated beyond 300 multiplets] Multiplets per leg for a cut error of 0.01 in `D`: O(4) 315, 1338, 6327, 17887 at `ξ` = 1.3, 2.8, 6.3, 12.4.
  Fit `199 ξ^1.8` (misses 9%; a law in `log² ξ` misses 59%). For O(3) `124 ξ^1.4`; there the two laws cannot be told apart.
- For an error of 0.2, enough to pass: `43 ξ^1.8` for O(4).
- Memory goes like the 4th power of that number and time like the 6th: about `ξ^7` and `ξ^11`. Measured: 100 multiplets, L = 16, 342 s, 5.3 GB. An error of 0.01 was not reached.
- Cause: short-range entanglement at the corners makes the spectrum fall only like a power. Better norms change the constant. Removing that entanglement should change the exponent [guess]; we know of no version with error bounds.

## Task 3: one step

`f` is the nearest-neighbour weight at β, `g` its decimation. Step: `D(f, 8) ≤ D(g, 4)`.
- [computed] Certified for **every β in [1.2, 1.325]** and at β = 1.4 (`0.388` against `0.867`). Both values are above `δ = 0.0385`, so this is not trivial.
- A chain down from a high coupling needs the step at all boxes up to about `ξ(f)`. It then costs as much as testing the top coupling directly.
- **What analysis must supply:** for all `β ≥ B` and all `L` from `L₀` up to the scale where the running coupling reaches `B`,
  `D(f_β, 2L) ≤ D(f_β', L) + e(β)`, with `e` explicit, summable along the orbit and uniform in `L`; and one certified box at `B` with `L₀` about `5 ξ(B)`.
- Asymptotic freedom in 2D gives this in perturbation theory only. We found no source with explicit constants. Claims for all β exist, not refereed and without constants [read, second hand].

## Task 4: 4D SU(2)

- [computed] Rényi-2 entropy of a face at β = 2: `S₂ = 0.195` per unit area. Four sizes agree within 10%, so the area law holds. At β = 2.3 it is 0.548.
- [paper] Keeping weight `1 - e` needs at least `(1 - e)² exp(S₂)` states. For the leg of a tile of side 4: `10^8.1` states; for half of it `10^5.4`.
- So one map from two half legs to a leg has `10^18.9` entries, about `10^20` bytes. The limit set for "dead" was `10^18`. This counts states; symmetry lowers the count of numbers, by how much was not computed.
- The cheapest 4D scheme we know (5th power, from memory) needs about `10^41` bytes: **dead by about 23 powers of ten**, or 2 for the single map. A realistic count for error 0.001 is far worse, `10^26` patterns [estimate, independent cells].
- Possible lead [guess]: at β near 1 the entropy is tiny (0.004 per unit area). A certified box of side 2 there is not excluded.

## Process

Several runs broke the 6 GB limit for a time (highest 11.2 GB, last 6.7 GB) and some used 3 threads at load above 12. Both were fixed; the final pass at β = 1.5 used 5.3 GB. `scripts/audit TrackTR` was run afterwards by the lead: pass.
