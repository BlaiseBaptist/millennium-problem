# Referee: the finite-box criterion

The mass gap is not proved or refuted. Reviewed at commit `0c512c9`. Lean file: `RefereeBox.lean`, axioms `propext`,
`Classical.choice`, `Quot.sound`.

## Verdict

| Clause | Verdict | Basis |
| --- | --- | --- |
| `BoxCondition`, one sector, SU(2), weak coupling | **Probably false, for every `R` and `δ`** | Lean reduction to `FaceOrder`; `FaceOrder` rests on a paper argument and a small simulation |
| `SmoothInBoxes` | Plausible, open | Paper: true for the free field |
| `SectorsInvisible`, one sector | Theorem (`sectorsInvisible_whole`) | Lean, theirs |
| `CoreBox` | Doubtful for the same reason | Guess |
| `CoreSmooth` | As `SmoothInBoxes` | Paper |
| `RuleReached` | Open, no contradiction found | Read only |
| `PowerInsertions` | Not implied by the published statement | Their argument; I agree |
| `PowerRare` | Plausible | Paper |

The implications proved in Lean are not affected. What is in doubt is that their hypothesis can be met.

## 1. `BoxCondition`

### Proved in Lean

- `not_blockContracts_of_influence`: enough pairs (block, boundary cell) with influence at least `c` on one cell refute
  `BlockContracts`.
- `FaceOrder C` (**hypothesis**): for every box size there are links around the cube for which each cell just outside a face
  influences each cell just inside it by at least `1/2`.
- `not_boxCondition_of_faceOrder`: `FaceOrder C` gives `¬ BoxCondition C (whole C)`.

**Does averaging over positions help?** Not against order along a face. For a fixed cell `z`, count the boxes with `z` in the
layer behind one face: `(2R+1)³`. In each, `(2R+1)³` outside cells influence `z`. The sum is at least `(2R+1)⁶ / 2`, and
the allowance is `(2R+1)⁴`. If only *adjacent* cells had influence of order one, the sum would be of order
`(2R+1)³`, and averaging would win for large `R`. So the question is whether influence along a face decays.

### Why a face can be ordered (paper, not proved)

`BlockContracts` takes the worst boundary condition for each block, however improbable. Give the plaquettes in one plane of the face
the value `-1`, by setting alternate links of the face to `-1`. These links are central, so the boundary keeps
the global colour rotation symmetry. The layer behind the face is frustrated: its links choose directions in colour
space. The layer is three-dimensional with stiffness of order `β`, and a continuous symmetry can be broken in three
dimensions. At large `β` it should have long-range order. Rotating the links of one outside cell then turns the whole layer. The
layer is a few lattice steps thick and `β` grows as the spacing falls, so the effect does not go away in the continuum limit.

`LocalBox.md:57` ("Rough boundaries") bounds the least *action* behind a rough boundary. It does not address order in the
layer, which costs little action to turn.

### Simulation (evidence, not proof)

SU(2) heat bath with overrelaxation, box of `L⁴` sites, the boundary above. The links of a cube of side 2 on the face are rotated about
colour axis 1 or 3. Measured: the largest axis of the colour tensor in a block of side 2 at the opposite corner of the layer.
"Response" is the probability that it is the pinned axis; no influence gives 1/3.

| `β` | `L` | Response, axis 1 | Response, axis 3 |
| --- | --- | --- | --- |
| 20 | 6 | 0.749 | 0.769 |
| 20 | 8 | 0.763 | 0.706 |
| 20 | 12 | 0.783 | 0.777 |
| 40 | 6 | 0.950 | 0.949 |
| 40 | 8 | 0.930 | 0.935 |
| 40 | 10 | 0.904 | 0.926 |
| 40 | 12 | 0.936 | 0.946 |

- No decay with `L` is visible. With trivial links on the face the response is 1/3 at `β = 10, 20, 60`.
- At `β = 2.6` there is no response, and at `β = 6` and `10` it is weak (`L = 8`).
- **A pin of side 3 gave no clear response** (`L = 8` at `β = 20`; `L = 12` at `β = 20, 40`). Sides 2 and 4 did. I take this for
  a parity effect of the alternating pattern, but did not check it.
- `β` here is far above the values used in practice. The clause is about `β → ∞`, so that is the relevant range.
- One run per entry, no error bars. Sizes are in lattice steps, not in cells of many steps as in `FaceOrder`.
- The program was a scratch file and is not in the repository.

**What would settle it:** a proof of order in the layer at large `β`, by reflection positivity or a spin-wave bound.

### Other candidates

- Centre or gauge transformations of the boundary: a pure gauge change of the whole boundary moves the inside by the same
  gauge transformation. One cell's share of that acts on nearby cells only. No refutation found.
- Instantons, Gribov copies: no refutation found; not studied in depth.

## 2. `SmoothInBoxes` in the free field (paper)

True. Given the outside, the field is a harmonic part plus an independent field with the Green function of the box. A word at
separated points becomes a Wick polynomial in the harmonic part, with contractions between separated points. At distance at least
1 from the boundary the harmonic part is smooth, with variance bounded uniformly in the spacing. This needs composite insertions to be
Wick ordered. The raw mean square of a smeared composite field of dimension 4 diverges, so the averaging is needed. For
one sector the place `s` is irrelevant by translation invariance.

## 3. Sanity cases

- **Holds at strong coupling (Lean).** `blockContracts_wilson`, `boxCondition_of_tiny`: with boxes of one cell and `δ = 1/2`, for every
  gauge group, if `|β| · 3200 · plaqs D ≤ 1`, where `plaqs D = 30 D⁴`. This is not the continuum regime. A fixed small `β` with
  fine cells is not covered.
- **U(1), weak coupling:** must fail, since `torus_mixing` would give exponential decay. On paper only.
- **SU(2), short time extent:** the definition has only symmetric tori, so this case cannot be stated in it.

## 4. The `SO(3)` clauses

- `CoreBox` still takes every boundary condition that the rule allows. The `-1` pattern above is invisible in `SO(3)`, but strong smooth
  fields are allowed: `clean` only asks for positive trace. A test with a constant abelian field on the face (`L = 8`, two copies)
  showed partial correlation across the layer. That is too little to conclude. `not_blockContracts_of_influence` applies to these
  sectors too; `not_boxCondition_of_faceOrder` is stated for one sector only.
- `RuleReached`, `PowerRare`: `fluxCore` allows `L/100` bad cubes with `L = (log₂ D)²`. The probability of more is about
  `exp(-c L log D)`, against `exp(C L log L)` positions, so the two do not conflict on paper.
- I found no contradiction among the five.

## 5. Junk values

None that matters.

- `share` and `meanSq` divide by positive numbers. `heat` returns `f U` only where the weight vanishes.
- With no sectors, `BoxCondition` and `SmoothInBoxes` are vacuous, but `SectorsInvisible` then says that all connected
  correlations vanish. So nothing is gained.
- `CellRule.Flux` is empty if there are infinitely many classes. Then `CoreBox` and `CoreSmooth` are vacuous, but `RuleReached`
  excludes this case, and an empty core contradicts `PowerRare`.

## 6. Repair

`GapCondition` asks only that the mean of the block heat baths relaxes in mean square at rate `δ` per sweep. Exceptional
boundaries then count by their probability. In Lean:

- `gapCondition_of_boxCondition`: it is weaker than `BoxCondition`.
- `localDecay_of_gapCondition`, `localDecay_of_gap`: it gives the same conclusion with the same rate.

The existing proof survives: `connected_le` and `localDecay_of_clauses` are copied with the call of the mixing theorem changed.

**The price.** It is a statement about the whole torus, uniform in its size, not about one box. It is a spectral gap for the block
dynamics, and I regard it as close to the full problem in another form. A finite-box repair would have to restrict or average the boundary
conditions. I have no proof that such a condition gives decay.
