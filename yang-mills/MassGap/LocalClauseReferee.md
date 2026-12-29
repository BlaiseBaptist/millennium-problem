# Second reading of `LocalClauseMain`

**The theorems stand, and the new clause should become the main one: the old clause implies it for every group (`new_of_old` [Lean]).** The table in section 3 of the note claims too much. The mass gap is not proved. Labels: [Lean], [paper].

**1. Definitions: correct.**
- `twPart` is the partition function with the plain Wilson weight, where the plaquettes at the corner of each plane are multiplied by `z(φ)`. `twPart_zero` gives the untwisted one [Lean]. `twSum` divides by `|A|³`, and by `|B|³` after `restrict`.
- For `B = 0`, `boxDefect` at `L` is the old defect at side `2L`, with the limit `0.05` in place of `0.058`: `twSum_bot`, `boxDefect_periodic` [Lean].
- A map `A → centre` with a kernel of order `k` adds `3 log k` to the defect of its image. So it only makes the test harder [paper].
- No silly way to pass: every `twPart` is positive, so no logarithm is junk. The `Fintype` instance does not change the value. `B` may depend on `N`, but finitely many choices make this empty, as in `neutral_choice`.

**2. Old and new.**
- `twistSeed_of_boxTest`: the old box test gives `TwistSeed`, for every `A` [Lean].
- `subsingleton_kernel`, `twistSeed_of_classSeed`: for simply connected `g` the old clause gives `TwistSeed`. The cover branch is not needed there [Lean].
- **No group loses.** For groups that are not simply connected the implication goes through the cover branch.

**3. `PowerInsertions`.** Not needed for simply connected groups. `yangMillsMassGapStrong_split` [Lean] takes `UpstreamFullExistence` for them, and `PowerInsertions` only for the others (`SU(N)/Z_k`, `SO(n)`, ...).
Even there only the cover branch uses it. With `B = A` in the cover branch it can be avoided, since that test is the old box test (`top_iff_boxTest`). I recommend this split form as the main theorem.

**4. The table** [paper].
- The criterion `Λ ∩ (B × B^⊥) = 0` is right if the light states on the torus are exactly one for each flux in `Λ`. Row 1 follows: a group `Λ` of prime order cannot contain both a pure electric and a pure magnetic flux.
- Row 2 holds under the same assumption. For `Z2 × Z2` I listed all 15 Lagrangian subgroups: some `B` passes for each. Three of them fail `TwoSeed`.
- Row 3 is right: `Λ = Z2 × Z2` inside `Z4 × Z4` meets `B × B^⊥` for all three `B`.
- **Both first rows break if the assumption is dropped.** A phase with a gap may have extra topological order that is not named by the centre, such as an emergent discrete gauge field. Its torus states are more, no local field sees them, and every `B` fails. T1 in `LocalClause.md` is the model.
  So replace "always passes" by "passes if the centre names all light torus states".
- **Groups that are not simply connected can fail with a squarefree centre.** Take `SU(6)/Z3`, with the `Z3` part confined and the `Z2` part not. The twist branch sees the light `Z3` magnetic fluxes. The cover branch sees the light `Z2` electric fluxes. Both fail, while the same phase of SU(6) passes with `B = Z2`.
  The repair is one test with twists by the centre **and** cover fluxes together.
- Missing in the table: `Spin(2n+1)` belongs to row 1. `G2`, `F4`, `E8` have no centre, so only `B = 0` exists and confinement is not an issue.
- This agrees with `TZ.md`: if SU(2) confines, `B = A` fails on every large box and `B = 0` is the branch that can pass. For the truth of the clause nothing is gained; only a proof may skip confinement.

**5. Kill tests.** The step that stops a massless theory is the descent `defect_le`: one pass at `L ≥ 256` forces the defect to `0` on all larger boxes.
`no_box_of_massless` [Lean] states this for the lattice functions themselves, for any gauge group, at fixed coupling, with error `0`: if the defect of the states without flux stays above some `c > 0` on arbitrarily large boxes, no box passes.

| Theory | Result [paper] |
|---|---|
| U(1), weak coupling | fails: photon defect about `1.94` at every size, no flux needed |
| Adjoint Higgs, photon phase | fails in the same way, if the photon is massless. The matter does not see the centre, so the structure should hold, but our Lean statement has no matter |
| Conformal window | fails: the defect is constant in the size. With fundamental matter there is no centre and only `B = 0`. Fermions are outside our Lean statement |

**6. Checks.** `LocalClauseReferee.lean` alone with `lake env lean`, `LEAN_NUM_THREADS=2`: no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`. Not run: `lake build`, `check.sh`. I read the definitions, the statements and the main proof, not every line of the other six files.
