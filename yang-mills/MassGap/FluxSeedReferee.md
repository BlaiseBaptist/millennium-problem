# Second reading of the box test for the flux class zero

**No refutation of `ClassBridge` and none of `ClassSeed`.** The mass gap is not proved. Labels: [Lean] checked, [paper] argued here, not formalized.

`ClassBridge` survives every attack I tried, on paper. It is still unproved, and this note is not a proof of it. `ClassSeed` is open. The implications of `FluxSeed*.lean` are taken as checked by Lean; I read the statements, not every proof line.

## 1. `ClassBridge` [paper]

**Short distances.** The argument against the one-cell clause needs a density bound fixed before the spacing, or two configurations that agree exactly across a cell face. Neither occurs here. Nothing is coupled, and all sums are
exact at each spacing.

- *Small sides.* The shortest side is `2 D` steps, and lines may have length `r = (log₂ D)²`. A long line needs a number of large plaquettes proportional to `r`, and each costs a power of `1/D`. So the weight of long
  lines is about `exp(-c (log D)³)`, below every power of `D`, also after the choice of the place and of the `(P D)⁴` side lengths. `ε D² ≤ η` holds with much room.
- *Relative to the class zero.* The error must be small against `Z 0`, not against the full `Z`. First take the trace formulas with the absolute error `W` (weight of long lines). Three directions give `Z φ ≤ Z 0 + c W` for all 64 classes. The sum gives `Z 0 ≥ (Z - c' W)/64`.
  Only then divide by `Z 0`. In the other order the argument is circular.
- *Overlap of classes.* `classSet` allows any lift, so one `U` can lie in two classes. Then two families of short pieces together cover a surface that winds. Its area is at least of order `D²`, so this needs at least about `D²/r` large plaquettes. The weight is far below `ε`.

**Exact positivity.** It does not depend on a good rule. Give each strip (slice `x`, time links, slice `y`) any value `c` in `(Z/2)³` that is unchanged under reflection. The operator on (slice, element of `(Z/2)³`) that shifts by `c` is then exactly self-adjoint, its
square is positive, and it commutes with the shifts. The rule matters only for the identification of the trace with a class, up to `ε`.

**Lines that cross or touch a slice.** Fix one lift for each slice, as a function of the slice only. Let `c` be the class of the strip relative to the two fixed lifts, if it is unique with short pieces, and `0` otherwise. A slice sees the end points of a cut line; their number is even. Another choice of the
lift changes `c` by a term of `x` plus a term of `y`, and these cancel around the torus. If all lines are short, the pieces of neighbouring strips meet only near these lines, so they do not chain, and the `c` add up to the flux. This closes the first weak point of `FluxSeed.md`, on paper.

**The other points.**

| Point | Finding |
|---|---|
| Unequal sides | `large_field_general` already allows four different even sides [Lean]. Missing: the version for the Wilson law with unequal sides, and the count of lines |
| Odd `t` | The torus has the side `2 t`, so parity does not matter |
| `A m` against `G` | `G` may be chosen: all slices in one common `A m`. The sets `A m` must be disjoint, so slices with two fluxes are removed. That costs a rare set |
| Every Hilbert basis | Harmless. The block has a bounded kernel, so it is Hilbert-Schmidt. The sums of `μ^n`, `n ≥ 2`, do not depend on the eigenbasis |
| Symmetry of `Z 0` | Exact. Exchange of two axes inverts plaquettes, and the trace in SU(2) does not change |
| Measurability | It must be proved. If `classSet` were not measurable, `classZ` would be `0` by convention and `Twisted.pos` would fail. It is a finite union of images of σ-compact sets, so it is Borel |

## 2. `ClassSeed`

- **Not false for a simple reason that I can find** [paper]. The bulk free energy cancels, since `2 · V = 2 V`. The restriction to short lines changes the defect by less than any power of the spacing.
- **The factor 8 is right.** `8 Z 0` is the trace over all electric sectors, so for one light state the defect is `0`: `twisted_one`, `seed_one` [Lean]. The sign is right: the defect is `2 log W(L) - log W(2L)`, which is at least 0 for a trace.
- **Size** [paper]. One particle of mass `M` gives a defect of about `0.05` when `L M` is about 3. A larger `L` makes it smaller, so a gapped confining theory passes for large `K`.
- **A gap alone is not enough.** The seed also asks for one light state among the 8 electric sectors, that is, for confinement. Eight states of equal energy give the defect `log 8`: `twisted_free`, `seed_free` [Lean].

| Must fail | Result |
|---|---|
| `ℤ₂` at large `β` | It fails, in the model with eight electric states [Lean]. The lattice theory itself was not treated |
| U(1), or any theory without a gap | `no_seed_of_persistent` [Lean]: if the defect does not tend to 0 on large boxes, no box passes. For free photons on this box the first modes alone give about `1.0` [paper] |
| Independent copies | The defects add. A fixed number of gapped copies passes on a larger box, as it should. Layers of a three-dimensional theory are not symmetric in the four axes, so `Twisted.symm` excludes them [paper] |

## 3. Both together

- They do not exclude each other in the abstract: `twisted_one` satisfies `Twisted` with error `0`, and its defect is `0` [Lean]. This says nothing about the Wilson family.
- They are not too strong. If `Twisted` holds and there is no gap, the seed fails (`no_seed_of_persistent`, error `0`).
- The seed is sufficient, not necessary: a gapped theory without confinement would be missed.

## 4. Repair

None is needed for truth. For the proof of `ClassBridge` I suggest to state the trace formulas first with the absolute error `W`, and to divide by `Z 0` last.

## 5. Checks

`FluxSeedReferee.lean` with `lake env lean`, `LEAN_NUM_THREADS=2`: no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`. Also there: `one_mem_class`, the trivial configuration is in the class zero. Not run: `lake build`, `check.sh`. `FluxBridge*.lean` was not reviewed.
Suggested audit lines: `YangMills.FluxSeed.Referee.twisted_one`, `twisted_free`, `seed_free`, `no_seed_of_persistent`.
