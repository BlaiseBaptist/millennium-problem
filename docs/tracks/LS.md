# Track LS: literature sweep beyond LT, October to 28 December 2026

**The mass gap is not proved, here or in anything I found.** No find proves or weakens our open clause, and none separates SU(2) from U(1) and from
adjoint Higgs outside perturbation theory. Nothing below is peer reviewed, as far as I saw. Labels: [text] = parts of the text read; [abstract]; [README].
No Lean claim was built or opened.

## Finds that LT does not have

**1. [Oshikawa, RP^2 and RP^3 in 2D, arXiv 2610.41256](https://arxiv.org/abs/2610.41256)** [text: statements and proof outline; AI proof, Lean claimed].
Claim: every finite `β`, `|C(x,y)| ≤ C exp(-c log²(2+|x-y|))`, with signed couplings; exponential decay only at `β < log(3/2)`. RP^3 is the SO(3) matrix chiral model.
- Method: the O(n) rotation inequality makes the two relative rotations of an annulus cost a relative error `≤ 1/2`, **uniformly in the spins pinned on both
  boundaries**. So the annulus kernel is (its rotation average)/2 plus a nonnegative remainder. The average kills the observable. Each annulus gives a factor 1/2.
- What is new for us: it is a short, clean way from a twist estimate to decay of an observable that is invariant under a **local** `Z₂`, with no Ising signs or
  circle inequalities. LT section 3 calls that second step open.
- **Limit (my reading): the observable is still charged under the global SO(3).** A local gauge-invariant observable in 4D is charged under nothing, so the average
  does not kill it. That step fails for pure SU(2), for adjoint Higgs and for U(1) alike. It cannot separate them. U(1) and XY also fail earlier (no commutator).
- Liu (LT) claims a stronger rate for a class that contains RP^(n-1). The gain here is a claimed Lean check, not a stronger theorem.
- It gives no step towards link variables: LT's gradient estimate problem is untouched.

**2. [SYLforge, yang-mills-spectral-tests](https://github.com/SYLforge/yang-mills-spectral-tests)** [README only; the author calls the results proposed].
Claim: freeze all links but a spatial cube of parallel links in one time step. The first weak-coupling correction to the conditional variance of the centre link is,
at large radius, **negative for nonabelian groups and positive for tori** (SU(2): first negative at radius 10).
- A claimed exact difference between SU(2) and U(1), at each fixed radius.
- It is perturbative and at fixed radius, so it names no infrared step. My guess: adjoint Higgs has the same sign at short range, so it would not separate there.

**3. [Champoleello, open cubes](https://github.com/Champoleello/wilson-open-cube-lean) and [twisted square](https://github.com/Champoleello/wilson-twisted-square-lean)** [README; Lean claimed].
Claim: SU(2) transfer spectrum at weak coupling, `β/m⁴ → ∞` (open 3D cubes) and `β ≥ C n⁵` (2D twisted squares).
- A finite-size, free-field gap. Physical size tends to zero. The authors say so. It names no step that fails for U(1) or adjoint Higgs. No use for the clause.

## By question

| | Result of the search |
|---|---|
| (a) 4D, weak or intermediate coupling | Nothing usable. Many new Zenodo items: fixed strips and small blocks, strong coupling, or conditional reductions |
| (b) follow-ups of the 2D O(n) proof | Find 1. [Zenodo 25690119](https://zenodo.org/records/25690119), unbounded vector spins [abstract]: free two-point function, spins only. Nothing on gauge links or on CP^(N-1) beyond Liu |
| (c) 3D SU(2) confinement, all `β` | Nothing beyond LT |
| (d) inequalities between groups, vortex costs | No nonperturbative inequality found. Find 2 is the only new difference seen |
| (e) rigorous RG, tensor RG with bounds, 3D or 4D | Nothing found. [2612.09847](https://arxiv.org/abs/2612.09847) is a 2D truncation without bounds [abstract] |

Smaller: [da Silva Junior](https://github.com/JoseClaudioSJr/yang-mills-mass-gap-lean) [README] now states a box threshold `D_ret ≤ 0.058` (before 0.008), using a
SYLforge purity theorem. It helps the bridge from a seed, not the seed, and I did not check that `D_ret` matches our `D`. The OpenAI repository history for
December shows no new gauge or sigma-model item that I saw (only its top entries and the contents list were read).

## Suggestion

Keep find 1 as the form of the last step in any 2D control (LT Idea 2, charged half). Do not expect it to give `NeutralGap`.

## Limits

Keyword searches on the arXiv listing interface, Zenodo, GitHub and the web. One or two searches per question. Unusual titles can be missing.
