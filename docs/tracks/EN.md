# Track EN: information in space, edge modes, approximate Markov properties

**Verdict: dead.** The mass gap is not proved, and this lens gives no part of `ClassSeed`. There are entropy inequalities in which the
non-commutativity enters with a sign. A Higgs field does not break them, because SU(2) with a unit adjoint Higgs field *is* a pure
SU(2) gauge theory on a graph with one extra loop at each site. In a limit that theory is U(1), with the U(1) defect.

Labels: [Lean], [paper] argued here, [read] in a source I opened, [guess]. No simulation was run: no lemma survived to be tested.
Files: `YangMills/TrackEN/Concentrate.lean`, `YangMills/TrackEN/HiggsGauge.lean`.

## 1. The fatal kill: the Higgs field is a gauge field

Put a self-loop at each site `x`, with holonomy `h_x` in SU(2) of trace zero. Then `h_x = i φ_x·σ` with `|φ_x| = 1`. The plaquette with the sides `h_x, U, h_y⁻¹, U⁻¹` has
half trace `φ_x · Ad(U) φ_y`. This is the hopping term of the Higgs field. So hopping `n` is an ordinary Wilson weight at coupling `n` on that plaquette.
In other words: a five-dimensional lattice with one site in the fifth direction, where the loop in that direction is held at trace zero.

| Lean, namespace `YangMills.TrackEN` | Content |
|---|---|
| `trace_hol` | half trace of `(i v·σ)(i w·σ)*` is `v · w` |
| `loop_eq` | any compact group, any finite graph: integrating out the loops leaves one weight per link |
| `partition_tendsto` | as `n → ∞`, the partition function over one constant per link tends to that of the centralizer of the loop |
| `range_ι₁` | for SU(2) the centralizer of `diag(i, -i)` is U(1) |
| `su2_defect_tendsto` | for any two graphs with `\|E₂\| = 2\|E₁\|`: the defect `2 log Z₁ - log Z₂` of SU(2) with Higgs field tends to the defect of U(1) Wilson theory at the same `β` |
| `higgs_fails` | if U(1) has defect above `θ` on a box, so has SU(2) with a Higgs field, for all large `n` |

The tori `2L × (4L)³` and `(4L)⁴` satisfy the condition on the links. At weak coupling the U(1) defect on a fixed box grows like `(3/2) log κ` (`OS.md` [paper]), so the limit fails the clause.

**Consequence** [paper]. Take any inequality that holds for all SU(2) lattice gauge theories with positive class-function weights on closed loops, on every finite graph, and that
survives limits. Then it holds for SU(2) with a Higgs field and for U(1) Wilson theory. Gauss's law, reflection positivity in the four directions, the centre symmetry of the links, strong subadditivity
and the edge decomposition are all of this kind. So "there is no matter" is not something an entropy on a cut can know.

**What escapes.** An argument that uses the hypercubic graph itself, or the numbers of the Wilson weight on it. But blocking produces such loops: a small plaquette
with a tail to the corner of its block transforms like `h_x` [paper]. An inequality used on blocks must therefore say why these loops do not align. That is the infrared question again.

**Limits.** The order is `n → ∞` at a fixed box. A massless photon at fixed `n` on all boxes is still [guess], as in `RM.md`. Track ME already listed a critical adjoint Higgs field against
arguments from positive loop couplings. New here are the exact identity, the limit and the Lean proof.

## 2. Where the group does enter with a sign

| Inequality | Sign | Why it does not help |
|---|---|---|
| **Edge term** `Σ p(R) log dim R ≥ 0` on each cut link; zero for U(1) | yes | It cancels in every balanced combination: `cut_cancel` [Lean] for conditional mutual information across a collar. Donnelly says the same for mutual and topological entropy [read]. He also says that matter at the vertices goes into the bulk term [read], so **the edge term keeps its form with a Higgs field** |
| **Uncertainty** for a class function on the group: `h(\|f\|²) + H(p) + 2 Σ p(R) log dim R ≥ 0`, from Hausdorff-Young | yes, the wrong one | The group term makes the bound weaker than for U(1) [paper]. It is an inequality for one link, so it is the same with a Higgs field |
| **Colour average**: `∫ ρ(g h g⁻¹) dg = χ(h)/dim`, below 1 in size unless `h` is central | yes, the right one | For U(1) and Z₂ the factor has size 1. It needs a nearly uniform relative orientation `g`. See section 3. A four-element version for traceless insertions is `TrackG.colour_average` [Lean] |

## 3. The nearest thing to a lemma

**Orientation lemma** [paper]: cut a Wilson loop into blocks with holonomies `g_i h_i g_i⁻¹`. If each `g_i`, given all earlier blocks and *in the worst case*, has relative entropy at most `δ` to Haar measure, the loop is at most
`∏ (|χ(h_i)|/dim + √(2δ))` in each matrix coefficient, up to a constant. That is an area law if this is below 1. Small *average* entropy is not enough: a mixture that is aligned with
probability `ε` has small entropy per block, and its loop stays near `ε`.

| Test | Step that fails |
|---|---|
| U(1) at weak coupling, Z₂ | the colour average: factor of size 1 |
| SU(2) with a Higgs field | the hypothesis: `g_i` lies near the stabilizer of `φ` |
| SU(2) in 5D, conformal window | the hypothesis [paper]: orientations stay correlated at each scale |
| Stacked theories | none; each factor alone |
| Nonlinear actions | none known; flux may decay on both sides of a transition |
| `W` of `Threshold.md` | it has no loops, so the lemma says nothing |

So the named step for the Higgs field is the *hypothesis*, not the inequality. Section 1 shows that no general entropy inequality can supply that hypothesis. It is decay at one scale, which is tool 1 of `Infrared.md`. Even if granted, it bounds
Wilson loops and says nothing about glueballs, so it does not give the clause.

## 4. The other parts of the lens [paper]

- **Conditional mutual information across a full collar is exactly zero** for the Wilson measure of every group, at every coupling: the measure is a Markov field with range one plaquette. So "small at one scale" is
  empty. With coarse variables on the collar it is **Split** of `Infrared.md`, which is short-distance work and also true for U(1).
- **Mutual information without conditioning.** For a photon it depends on the ratio of the sizes only. With a wide enough ratio it is below any threshold at every scale, and nothing decays. So a threshold must be tied to a fixed shape and lie below the
  value of the massless field. That is the situation of `Threshold.md`.
- **The clause is already an entropy.** Without flux, `D` is the Rényi-2 entropy of the thermal state of the box, `-log tr ρ²`. It counts states and has no cut, so edge modes do not enter.
- **Brascamp-Lieb, Finner.** The bound uses that each plaquette holonomy is Haar distributed and how often a link is used. Both are the same for U(1) and SU(2).
- **Entropy power.** On a compact group convolution does not lower the entropy, for U(1) as well. The nonabelian gain is the colour average again.

## 5. What to keep

A sharper kill test, for the common list: **replace "SU(2) with a Higgs field" by "pure SU(2) on `Z⁴` with a trace-zero loop at each site".** Any proposed proof must name the step that uses the absence of these loops.
"No matter", "Gauss's law" and "representations on the cut" are not such a step.

## Checks

`lake env lean` on both files: no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`. No full build. The weights, gauge transformations and tori are my own definitions in
`HiggsGauge.lean`, not the project's `Lattice4D`; the match is by reading.

## Credit

Edge term: W. Donnelly, [1406.7304](https://arxiv.org/abs/1406.7304) (the passages on the lattice formula, matter and mutual information read). An adjoint scalar from a compact fifth direction is standard
([0911.3609](https://arxiv.org/abs/0911.3609), search excerpt only). Hausdorff-Young for compact groups is from memory.
