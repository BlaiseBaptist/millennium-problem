# Track CB: can machines certify the SU(2) lattice gap beyond `β = 16/25`?

Status: **no extension of the proved range. It stays at `β ≤ 16/25` (Track MM).** No route compared here has a method of
proof that reaches 0.9. The best one ends at 0.822 and is already claimed to 0.8123 in a preprint. I stopped there, as the brief asks.
New: a Lean theorem that says which certificate would be enough, and a way to remove the bulk from the box test.

**All of this is strong coupling at fixed lattice spacing. It is not the continuum.** Action `β Σ_p (1 - ½ Re tr U_p)`, `u = I₂(β)/I₁(β)`.

## The routes

| Route | Largest `β` | Cost | What must be trusted |
|---|---|---|---|
| (a1) box of side 2, transfer matrix | the box itself passes to about 1.09 [paper, leading order]; no certified `β` | at least `3·10⁴` states at `β = 1` [read, CAP]; no usable bound on the rest | spin network code, interval arithmetic |
| (a2) box of side 4, plaquette bracket by semidefinite programs | about 0.06 at the level I could run [computed]; the box itself passes to about 2 [read, ME] | width too large by `10⁴` at `β = 1` | dual certificate checker, loop equations on paper |
| (b) influence uniform in the boundary fields | 0.68 for MM's system [read]; 0.822 for walk bounds of this kind; an obstacle near 0.94 for any | small tables | nothing beyond Lean, in MM's form |
| (c) polymer expansion | 0.8123 [claimed by Rajabu; text read, not checked]; method ends near 0.822 | minutes of counting | a 20-page argument on paper and a counting program |

**(a1).** The leading wrapping surfaces give `D(β, 2) ≈ 480 u⁸`: 192 tubes and 48 flat sheets, twice. This is 0.0053 at `β = 1` and meets 0.0105 at
`β = 1.097`; higher orders lower that. The difficulty is the part cut off. On the slice `2 × 4²` (96 plaquettes) the magnetic
factor is bounded in norm only by `e^{84}` times its mean at `β = 1` [paper]. A cut must beat that with electric factors `u` per link, so it must keep
flux on about 59 links. The `3·10⁴` states count only what matters, not what can be proved to be negligible. A sharper bound on the rest
is itself an expansion, that is, route (c).

**(a2).** `D(β, 4) = 24576 ∫₀^β (P_{8⁴} - P_{4×8³})`, `P` the mean plaquette. The bulk cancels if one bracket for `P` holds on both tori. The SU(2) loop
equations are linear in single loops, and they and Gram positivity hold on both tori for loops of extent at most 3, after averaging over the axes
[paper]. So one semidefinite program would serve both. The integrated width must be at most `1.02·10⁻⁶`. If the width grows like `β¹²`, that is about `1.3·10⁻⁵` at `β = 1`.

| 4D, level 2 (475 paths, 895 loops) | `β = 0.1` | 0.3 | 0.64 | 0.8 | 1.0 |
|---|---|---|---|---|---|
| width [computed, floating point] | 0.0003 | 0.0085 | 0.075 | 0.127 | 0.194 |

In 2D one more level divides the width by 4.5 at `β = 0.5` and by 3.7 at `β = 1`. In 4D it multiplies the paths by about 22 (13, 475, 10303). At these rates `β = 1`
needs about 7 more levels, near `10¹²` paths [extrapolation]. I did not try other operator sets or reflection positivity in the program; a gain of
`10⁴` from them seems unlikely [guess].

**(b).** With two link colours fixed, the other two form an O(4) model on a graph of degree 6. Walk bounds that allow every fixed field need `5u < 1`, so `β < 0.8222` [computed].
There is also a real obstacle. Freeze all spatial links of two neighbouring slices to 1. The temporal links between them are then the O(4) model on `ℤ³` at coupling `β`, which
orders near 0.94 (value from memory). So **no estimate that is uniform in all boundary fields can reach `β = 1`** [paper, given that value]. Larger blocks do not change this.

**(c).** Read in full except the last pages: Rajabu, Zenodo 25503120, CC BY 4.0. It fixes two colours, expands in closed nonbacktracking walks on the same graph, and uses the
other two colours through parity. Each step costs `u` and has 5 choices. A discount for repeated visits gains 0.6% in the allowed step weight. So 0.8123 is close to the end
of the method. I found no error in the parts I read, but I did not verify them or run any of the code.

## How the cost grows

- Walk methods do not get slowly dearer. They stop at `5u = 1`. Near it the rate goes to zero: 0.0298 at 0.806, 0.00024 at 0.8123 [claimed].
- Loop hierarchies gain a factor of about 4 per level (seen in 2D only), while each level costs a factor of about 20 in paths (4D). The accuracy needed falls like `L⁻⁴`.
- **For certified steps further up: do not plan on them with these tools.** Past `β = 0.94` a proof must average over the boundary fields. None of the certificates here does that.

## Proved [Lean], `YangMills/TrackCB/Certificate.lean`

| Theorem | Statement |
|---|---|
| `uniform_gap_of_box` | defect at most 0.0105, 0.025 or 0.0385 at one `L ≥ 2`, 4 or 8 gives one `m > 0` with `TransferGap β n m` for every slice side `n` |
| `defect_le_of_bracket` | a bracket of the mean plaquette energy on the two tori, for all couplings below `β`, gives `defect ≤ 96 L⁴ ·` (integrated width) |
| `uniform_gap_of_bracket4` | at `L = 4`, integrated width at most `0.025/24576` gives the gap |
| `uniform_gap_of_pressure` | `defect(β, T) ≤ C (2T)³ e^{-gT}` for even `T ≥ T₀` and `16/25 < β ≤ β₁` gives the gap for all `0 ≤ β ≤ β₁` |

The hypotheses are not supplied. The last theorem has the form of Rajabu's Theorem 1: if that theorem is right, the gap here holds to 0.8123. That is a conditional statement, not a result of ours.
Checked alone with `lake env lean` (5 s); axioms `propext`, `Classical.choice`, `Quot.sound`. `scripts/audit TrackCB`: 21 declarations, pass. Not imported by a root module.

## Numerics

`num/loops.rs` writes the loop equations and Gram matrices, `num/sdp.py` solves for the bracket, `num/test_sdp.py` tests it, `num/pilot.txt` has the output. Floating point only,
nothing is certified. Tests: in 2D the exact value lies inside the bracket at `β` = 0.2, 0.5, 1; with a wrong Casimir the program reports infeasible. Runs were on bigarch
(3 threads, under 2 minutes each), because the Mac was over the load limit. They were not repeated on a second machine.

## What could still move this

- Checking route (c) line by line and formalizing it would raise the proved range from 0.64 to about 0.8. It is new Lean on polymer expansions, and it is their result.
- Summing closed surfaces instead of walks, and bounding the sum by a model with positive weights, might pass 0.822 [guess]. I have no proof; my rough estimates put its end between 0.9 and 1.

## Credit

Rajabu (route c). Tracks MM and BK (range, frame), ME and X (small boxes), CAP (state counts), BD (Monte Carlo), CA (literature). `Dob.Seed` (vendor, MIT, José Cláudio da Silva
Junior): derivative of the defect. Loop equations with positivity: Kazakov and Zheng, 2404.16925 (known from our notes; not opened here).
