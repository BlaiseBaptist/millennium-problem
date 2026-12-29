# Track SK: an attack on the last open clause

**The mass gap is not proved or refuted.** Labels: **[Lean]**, **[paper]** (argued, not formalized), **[guess]**.
Files: `Sceptic.lean`, `ScepticUnit.lean`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## Verdict

**Strong obstruction, no refutation.** One cell is one unit of the published family, and nothing relates that unit to the correlation length `ξ`.

- If the unit is much shorter than `ξ`, I expect `GradedCondition` and `AveragedTight` (below) to be **false** [paper sketch, section 2].
- If the unit is comparable with `ξ`, it is undecided. It depends on the critical coupling of the layer (track AF).
- **Repair:** let the cell be any fixed number of units (`AnyUnit`). It still gives `LocalDecay` and the SU(2) goal [Lean]. It is open.

## 1. The criterion sees improbability only cell by cell

`h` reads a cell and its neighbours, and it enters linearly. So "this boundary is improbable as a whole" is no excuse. [Lean: `average_le`, `steered_le`]

Let `ν` be a law of pairs of boundary conditions that differ in one cell. Suppose its density with respect to the Gibbs measure is at most `10^13` *near each single cell*.
Its joint density may be as large as `(10^13)^(number of cells)`. If such pairs influence one cell `z` too much (`3 · #boxes ≤ c · #pairs`), for every `R`, the criterion is false:

- `not_gradedCondition_of_layerOrder`: `LayerOrder C → ¬ GradedCondition C (whole C)` [Lean];
- `not_averagedTight_of_layerOrder`: the same for `AveragedTight` [Lean]. The global density `K` may depend on `R` but not on the period, so `exp(-θP)` cannot exclude `ν`.

`LayerOrder` is a hypothesis. Unlike `FaceOrder`, it asks for boundaries that are locally typical.

**Size of `amplify`** [Lean: `amplify_ge`]: `(1-c₀) · amplify R c₀ ≥ 8·10^13 · (2R+3)^4`, for every `R` and `c₀`. That is where `10^13` comes from.

**`AveragedTight`** is `AveragedCondition` with `M ≤ B/(1-c₀)`. The graded clause gives this [Lean: `tight_of_graded`]. `AveragedCondition` itself does not tie `M` to `B`, and the smallness condition contains only `B`.
So my theorem does not cover `M` much larger than `B`. I expect no gain from that freedom at large `P` [guess].

## 2. Why `LayerOrder` is expected when the unit is short [paper sketch]

Let `ℓ` be the unit, `g = g(ℓ)` small, so `ξ/ℓ` is about `exp(1/(2b₀g²))`.

1. **Exact symmetry.** Let the boundary be an abelian field of strength `F = 1/r²` on a face. A constant rotation about its axis leaves the boundary unchanged. So the conditional law in the box is invariant under U(1).
2. **The layer breaks it.** An abelian continuation into the box costs `F²` per volume. A non-abelian one has thickness about `r` and costs about `r^-3` per area. It carries a charged field with a phase.
3. **Three dimensions, weak coupling.** The stiffness of the phase is about `1/g(r)²` in units of `r`. For `r ≪ ξ` this is large, so the phase should order across the face.
4. **Locally typical.** The background costs about `(ℓ/r)^4/g²` for each cell. At `r` of order `ℓ g^(-1/2)` that is of order 1, far below `log 10^13 = 30`. The charged field then changes the law of one cell by order 1, since its noise is `g/ℓ²`.
5. **Noise on the boundary** pins the phase, like a random field. Choose `ν` so that its sum over each large block of the face vanishes. That is a few conditions for each block, so it hardly changes the local density.
6. **One cell steers.** Give a small patch of outside cells a definite charge, at typical strength. Then the phase of the whole layer follows. So about `R³` outside cells influence each layer cell, in about `R³` positions: `R⁶` against `R⁴`.

Weak points: step 3 for this layer, step 5, and the passage from a patch to one cell in step 6. For `R` below `r/ℓ` there is no layer. There the criterion fails for another reason: it would give a rate of about `1/(Rℓ)`, far above `1/ξ`.

**Is the published unit short?** The statement gives only `denominator 0 = 1` and `beta 0 p = reference > 0` (`Existence.lean`, `Trajectory`). So the unit is where the lattice coupling equals `reference`, and any positive value is allowed.
A construction controlled by perturbation theory down to the unit scale suggests that `reference` is large, so the unit is short [guess]. `su2_massGapStrong_of_graded_only` asks for the clause for **every** realized family.

**Unit comparable with `ξ`.** The layer orders only for `r ≤ κξ`. The cost for each cell then grows like a power of `ℓ/r`, and it must exceed about `30 + 3 log R`. I cannot decide this without the critical coupling.

## 3. The other attacks

| Attack | Result |
| --- | --- |
| Total variation per cell, `D → ∞` | Survives [paper]. If every neighbour of a changed cell always differs, the average over positions is at most `216/(2R+1)`. So `R` must be at least about 110 if nothing better is known. Deeper cells see a smooth change, whose effect at scale `2^j` is local, so no factor `log D` is expected |
| `Heals`, enormous fields | Survives [paper sketch]. The least action behind any boundary falls with depth like `C/depth³`, with `C` independent of the boundary. So huge fields come down within one cell |
| Roughness of order `log P` or `P` somewhere | No new problem: where `φ h ≥ 1` nothing is asked. The cost sits in the mean of `h` |
| Winding of the boundary field | Harmless: a gauge transformation inside the box removes it. `SU(2)` is simply connected, so there is no flux class |
| Chern–Simons number 1/2 | Two minimizers, each of action at least `4π²/g²`. Outside and inside together cost `8π²/g²`, against about `32/g²` to `43/g²` for `R³` to `R⁴` at `R ≈ ξ/ℓ`. Survives [paper] |
| Two boundaries in different classes at moderate `h` | Only the abelian layer above is dangerous, as far as I found |
| Holds trivially | No. `beta → ∞` by `running`, the period grows, and for typical pairs the box must contract. `∃ᶠ N` is harmless |
| Conflict with a published property | None found. The rate forces `R` of at least the order of `ξ` in units |

## 4. The repair

`Rescaled C C' ℓ`: the same lattices and couplings, in cells of `ℓ` units. `AnyUnit C`: some `ℓ` and `C'` with `AveragedCondition C'`.

- `localDecay_of_anyUnit`, `su2_massGapStrong_of_anyUnit` [Lean]. The rate is divided by `ℓ`.
- `anyUnit_of_averaged` [Lean]: it is implied by the present clause.
- **Why it helps** [paper]. For `ℓ ≫ ξ`, order across one cell needs a pattern over the whole cell face, at scales below `ξ`. Its probability falls at least like `exp(-c(ℓ/ξ)³)`, while `R` stays bounded. So `10^13 · R⁴` can be beaten by the choice of `ℓ`. A larger `R` cannot do this, because `amplify` grows with `R`.
- **Limit.** `coarse` needs `2ℓ` to divide every period. The published statement gives only `4 ∣ period`, so `ℓ = 2` is always possible and more is not guaranteed. Either the periods of the family are chosen divisible, or cells of unequal size are needed.

## 5. Where the notes and Lean differ

- `Graded.md` section 5 counts the layer correctly, but it treats `h_ord / B` as something large `R` or `q` might reach. Section 1 above shows that the local density of the pattern limits it for **every** `h`.
- `Averaged.md` does not say that `M` is independent of `B` in the smallness condition.
- No note says that the unit of the family is an unstated parameter of the clause.

## 6. Next

1. State the open clause as `AnyUnit`.
2. Track AF: besides the critical coupling, give the action of the ordered layer per cell. The test is whether it exceeds `30 + 3 log R`.
3. Repeat AF's face with thermal noise on the fixed links (step 5).

Check: `LEAN_NUM_THREADS=2 lake env lean -j2 MassGap/Sceptic.lean`, and the same for `ScepticUnit.lean`. I ran no full build and no `check.sh`.
