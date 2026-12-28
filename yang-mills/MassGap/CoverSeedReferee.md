# Second reading of the box test for every finite central cover

**Later:** `ClassBridge` is proved for every finite central cover (`BridgeOperatorProof.lean`), and the covers exist (`CoversFundamental.lean`). The main theorem is in `CoverSeedMain.lean`.

**No refutation of `ClassBridge`, `ClassSeed`, `OnePair` or of the five hypotheses together.** The mass gap is not proved. Labels: [Lean] checked, [paper] argued here, not formalized. `ClassBridge` is still unproved for every group, and this note does not prove it.

## 1. `ClassBridge` for general `A`

| Point | Finding |
|---|---|
| Signs of plaquette and sheet | Correct for every cover. If one configuration has a lift without wrong plaquettes for `φ` and one for `φ'`, then `φ = φ'`: `flux_unique` [Lean] |
| Reflection | The strip rule must be odd, as `CoverSeed.md` says. An even rule can give weights that see `k` and not `-k`. These do not satisfy `Twisted`: `not_twisted_chiral` [Lean] |
| Characters | `Twisted` holds with nontrivial characters for every finite abelian `A`, cyclic or not: `twisted_free` [Lean] |
| `timePart`, `spacePart` | Harmless. The trace formula sums over all electric fluxes, so their sign does not matter. The sign of a magnetic flux only renames the blocks [paper] |
| Axis permutations | Exact for the class zero. The distance is invariant under inverse and conjugation, and the energy uses the real part of the trace [paper] |
| Branching lines | The argument uses only that the flux sum is closed and that a short piece can be filled. No step uses that lines are unbranched [paper] |
| Non-cyclic `A` | Nothing changes. The kernel is the whole fundamental group, since `sphere` makes the covering group simply connected |

## 2. The new classes

- **Small spacing.** The radius depends on the group, not on the spacing. A plaquette of the lift that is far from the whole kernel has a fixed positive action below. So it costs a power `D^(-c)`, with `c > 0`, because `β / log D` tends to a positive slope [paper].
- **Large rank.** `c` can be very small: for `SU(N)` the separation is about `π / √N`, and a sixth of it enters squared. Only the size of `N` from which the estimates hold becomes worse. A line longer than `(log₂ D)²` still costs about `exp(-c' (log D)³)` [paper].
- **Six plaquettes** that are not wrong determine the sum around a cube: `cube_sum` [Lean].
- **`sep` is a chosen number**, at most half the least distance in the kernel. Nothing says that it is half. The proof of the bridge must use only `sep_pos` and `sep_eq`.
- **A wrong plaquette can cost nothing**, since it may be near another central element. Count large plaquettes of `U`, not wrong plaquettes of the lift.
- **Correction to `FluxSeedReferee.md`, overlap of classes.** I wrote that an overlap needs about `D²/r` large plaquettes and that this weight is small. The number alone is not enough: with `c < 2`, a torus has about `D^(4-c)` large plaquettes, which is more than `D²`.
  One needs that they are **connected** at the scale `r = (log D)²`. A cube of side about `r` without large plaquettes can be cleaned for both lifts, so an overlap needs a connected set of at least about `(D/r)²` cubes, each with a large plaquette. Each cube has the
  weight `r⁴ D^(-c)`, which tends to `0`, so the sum over connected sets is far below `ε` [paper]. The conclusion stands.

## 3. `ClassSeed`

- `0.05` does not become harder with `|A|`. One light state has defect `0` for every `A`: `seed_const` [Lean].
- `|A|³` equal electric states have defect `3 log |A|`, so the seed fails for every nontrivial `A`: `defect_free`, `not_seed_free` [Lean]. The seed asks for confinement, as for `ℤ₂`.
- For a fixed group a finite `K` is enough, if there is a gap and a string tension `σ`: the electric states add about `2 |A|³ exp(-c σ L²)`. `K` may depend on the group and on the family. The theorem allows this [paper].
- `ClassSeed` tests the whole centre of the covering group, not only `A`. For `SU(4)/ℤ₂` the class zero still contains the electric sectors of the other central elements [paper].

## 4. `OnePair`

The seed asks for **one light state on the box**. That is more than a gap [paper]:

- *One vacuum.* Two vacua, for example from a broken charge conjugation, would fail.
- *Confinement*, if the covering group has a centre. The periodic torus contains all electric sectors. With equal energies the two slices remember a common sector, so they are not independent.
- For `G₂`, `F₄`, `E₈` the centre is trivial, and only a gap and one vacuum are asked.

This is what a confining theory with a gap and one vacuum should give. So the two properties should be named next to `pair` and `seed`. Neither is an extra hypothesis in Lean: both are contained in the clauses, which are sufficient and not necessary.

## 5. The five together

- In the abstract, `Twisted` and the seed inequality hold together, for every `A` (`twisted_const`, `seed_const` [Lean]). This says nothing about the Wilson family. The other parts of `Bridge` were not tested in a model.
- `CoversAssumed` is data, not a statement. It should be inhabited: a compact connected simple group has a compact simply connected cover with finite central kernel, and `π₂ = 0` [paper, classical].
- `coverOf` cannot conflict with it: the proved cover is used where it exists. Two covers of one group differ by an isomorphism and by the matrix form, so by the radius only [paper].
- `published` is asked also for groups that are not connected. The theorem uses it only for connected ones. A premise `g.IsConnected` would make the hypothesis weaker at no cost.
- `seed`, `pair` and `bridge` speak of **every** family with the published properties. `WilsonRegularity` alone fixes `β` only up to `o(log D)`, which does not fix the physical unit. The published limit along every sequence of volumes, with `TraceTest`, should exclude a
  unit that runs to `0` or `∞` [paper, not checked in detail].

## 6. Checks

`CoverSeedReferee.lean` with `lake env lean`, `LEAN_NUM_THREADS=2`: no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`. Not run: `lake build`, `check.sh`. `FluxBridge*.lean` and `FluxRare*.lean` were not reviewed.
Suggested audit lines, namespace `YangMills.CoverSeed.Referee`: `flux_unique`, `cube_sum`, `twisted_free`, `not_seed_free`, `seed_const`, `not_twisted_chiral`.
