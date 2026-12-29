# Second reading of the uniform form: one box and some finite central cover for every group

**Later:** `ClassBridge` is proved for every finite central cover (`BridgeOperatorProof.lean`), and so is the existence of the simply connected cover (`CoversFundamental.lean`). Form C was the clause
"some finite cover with `ClassSeed`". The main theorem in `CoverSeedMain.lean` also asks that the cover is simply connected. `UniformReferee.lean` is now stated for `FiniteCover`.

**Form C survives. No refutation.** The mass gap is not proved. For simply connected groups it asks exactly what `OnePair` asks. For the other groups the assumed cover is not gone: it has moved into the open clause.
Labels: [Lean] checked, [paper] argued here, not formalized.

## 1. The trivial kernel

`ClassSeed` then says `2 log Z(2L; (4L)³) - log Z(4L; (4L)³) ≤ 0.05`, with `D ≤ L ≤ K D`, `L ≥ 256`, where `Z` counts configurations with short pieces of large plaquettes only.

**`classSeed_iff_seedAlongCouplings` [Lean]: for a trivial kernel, `ClassSeed` holds exactly if the old box test `SeedAlongCouplings` holds.** The only premise is `WilsonRegularity`. So none of these matters:

- the value of `sep`, about which nothing is known for a trivial kernel except that it is positive;
- `lineLength`: the left-out weight is small on both tori (`class_near_all` [Lean]);
- `0.05` or `0.058`, and the bound `D ≤ L`: a box that passes gives larger boxes that pass better;
- plaquettes near a central element of `g` that is not in the kernel, which now count as wrong. Long sheets of them are rare.

The test is expected to hold for a theory with a gap, one vacuum and confinement [paper].

| Kill test | Result |
|---|---|
| Two or more vacua | Fails: `n` equal states have defect `log n` [paper] |
| Centre symmetry broken (no confinement), or `ℤ₂` at large `β` | Fails: `log 8` for `ℤ₂` (`FluxSeed.Referee.seed_free` [Lean], a model) |
| No gap, U(1) | Fails if the defect does not tend to 0 (`no_seed_of_persistent` [Lean]) |
| Independent copies | Defects add. A fixed number of gapped copies passes on a larger box, as it should |

## 2. Against `OnePair`

`classSeed_iff_onePair` [Lean]: for a trivial kernel, `ClassSeed κ C ↔ ∃ Q, OnePair C Q 0.01 0.001`. Neither asks for less. The size `Q` or `K` may change. Form C also allows another kernel, so its seed clause is formally weaker. The price is `ClassBridge`, which `OnePair` did not need.
The simply connected case could avoid that price: use this equivalence and the old route.

## 3. Covers that are not simply connected

A seed that passes while the gap fails would contradict `pairDecay_of_box` [Lean], once the bridge holds. So the only question is whether the seed fails where it should. Let `Γ` be the part of the fundamental group of `g` that `H` does not unfold.
The class zero of `H` then still contains `|Γ|³` magnetic fluxes. In a confining theory their energies differ by an amount that is exponentially small in the area, so the defect tends to `3 log |Γ|` [paper].

- **SO(3) with the identity cover:** eight nearly equal states, defect near `log 8`. The seed fails [paper]. By section 1 it is the plain box test for SO(3). There is no lucky smaller size: with the bridge, a box that passes forces one state on every larger box.
- **`SU(4)/ℤ₂ → PSU(4)`:** also `log 8`, fails.
- **`H` not connected**, for example `g × A`: `FiniteCover` allows it. The classes with flux are empty, and the defect is that of `g` plus `3 log |A|`. It fails, so it is harmless.

So in a confining theory only the simply connected cover passes.

## 4. `ClassBridge κ C` for every `κ`

I expect it to be true for every such `κ`, also for a trivial kernel, a part of the fundamental group, or a group `H` that is not connected [paper]. It is not proved as a whole here.

- `class_of_good`, `powerRare_sameMag`, `twisted_of_abs_char` use the kernel, the distance and the action. A search finds no use of `sphere`, `ext` or `torus` in `FluxBridge*`, `FluxRare*` and `CoverSeed*`.
- The size of a large plaquette comes from `exists_near`. It needs only that `π` is an open map with a finite kernel, and that `g` is faithful.
- For a trivial kernel all fluxes and characters are trivial. For `g × A` every good configuration has flux zero, and the shifts act freely, as in `twisted_free` [Lean].
- **It needs an even period.** The clause has `period / 2`. For an odd period the block and `Z` have different sides, and it would be false. Realizing families have periods divisible by 4 (`Trajectory.periodFour`). So keep the premise that `C` realizes the published statement.

## 5. What a reader may miss

1. **`∃ κ` hides an assumption.** For a group that is not simply connected the clause contains the existence of a compact simply connected cover in matrix form. Before, this was the named classical hypothesis `covers`. Say so in the docstring. For quotients of `SU(N)` the cover is proved.
2. **The clause is more than a gap**: one vacuum, and confinement if the covering group has a centre. It is sufficient, not necessary.
3. `κ` may depend on the family, and nothing asks that it is the universal cover. This is harmless by section 3.
4. The clauses speak of every realizing family, not of one.
5. The bridge is asked for every `κ`, but the proof uses it only for the `κ` of the seed. If it is proved in Lean for every `κ`, it leaves the statement.

## 6. Checks

`UniformReferee.lean` with `lake env lean`, `LEAN_NUM_THREADS=2`: no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`.
Not run: `lake build`, `check.sh`. The refactor was read while in work and not compiled. `BridgeOperator*.lean` was not reviewed.
Suggested audit lines, namespace `YangMills.CoverSeed.Uniform`: `class_near_all`, `classSeed_iff_seedAlongCouplings`, `classSeed_iff_onePair`.
