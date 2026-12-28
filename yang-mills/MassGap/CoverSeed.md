# One box for every group with a finite central cover

**The mass gap is not proved.** Labels: [Lean], [paper] (a sketch, not checked by Lean), [guess].

## 1. Verdict

- The reduction of `FluxSeed.md` works for every finite central cover, cyclic kernel or not [Lean].
- **The constants do not depend on the kernel `A`.** `L ≥ 256`, the start `0.05` and the rate `1/(400 (K+1))` are those of `ℤ₂`. Only the weight `8` becomes `|A|³`.
- The whole strong goal now rests on one box for each group: `yangMillsMassGapStrong_of_boxes` [Lean]. Its other hypotheses are `published`, `covers` and `ClassBridge`.
- Nothing in `ClassBridge` was found to be false for larger `A` **once two points are changed** (section 4). A copy with `ℤ₂` replaced by `A` would have been wrong.
- **Open:** `ClassSeed`. **Not proved:** `ClassBridge`, for any group in these files.

## 2. Files

| File | Content |
| --- | --- |
| `CoverSeedTwist.lean` | `Twisted` with characters, `root_neg`, `top_char`, `Twisted.near`, `le_zero`, `ge_off`, `all_close`, `flip`, `twisted_const` |
| `CoverSeedGap.lean` | `Seed`, `Bridge` for any functions of a flux and four sides; `block_trace_of_defect`, `pairDecay_of_box`; `ClassSeed`, `ClassBridge` for a `FluxCover`; `massGapStrongFor_of_seed`, `PSU_massGapStrong_of_seed` |
| `CoverSeedAll.lean` | `yangMillsMassGapStrong_of_boxes` |

Used without change: `FluxSeed.defect_le`, `Near`, `tail_sq`, `abs_log_sub_le`, `exists_top`, `pairDecay_of_traces`, `Short`, `lineLength`.

## 3. Does the start 0.05 still close? Yes

- The descent acts on `W = |A|³ Z₀`. By the bridge this is the trace of one positive operator, on slices without magnetic flux, with all `|A|³` electric fluxes included. If one state dominates, its defect is small, for every `A`.
- So `3 log |A|` belongs to the quantity. It is not an error that must be beaten. Without it the defect would be about `-3 log |A|` and would not control the tail.
- `defect_le` never sees `A`. It is used as it stands.
- What can depend on `A` is the size `K` at which the seed holds. The states with electric flux add at most about `2 |A|³ e^(-σ L²)` to the defect if there is a string tension, so `L²` grows like `log |A|` [paper, heuristic].

## 4. What changes for larger `A`

1. **Signs become characters.** With `χ = ±1` and `A` of odd order, a character that is a sign is trivial (`sign_trivial` [Lean]). The copied structure would say that all electric classes are exactly equal up to `ε`. That is false at finite size [paper].
2. **One nonnegative trace is not enough.** For `ℤ₂` the dominant state cannot have the sign `-1`, since the trace would be negative. For `A = ℤ/5` its eigenvalue could be `e^(2πi/5)`, whose real part is positive. The traces with
   all multiples of the flux exclude this: a root of unity other than `1` has a power with real part at most `-1/2` (`root_neg` [Lean]). This needs that each state carries one **character**, so the structure asks for it.
   The bridge can supply it, because the shifts form a group that commutes with the operator [paper].
3. **Reflection reverses electric flux** [paper]. Let `K(x, y; c)` be the weight of a strip from slice `x` to slice `y` with electric flux `c`. Reflection gives `K(y, x; c) = K(x, y; -c)`: a plaquette through the time axis goes to the
   inverse of a conjugate, and a plaquette without the time axis keeps its orientation. The step operator on (slice, `α ∈ A³`) has the kernel `K(x, y; β - α)`. Its adjoint has `K(y, x; α - β)`, which is the same. So it
   is self-adjoint **because** of the inversion, and its square is positive. The same holds in each direction.
4. **The rule for bad strips must be odd.** `FluxSeed.md`, section 5, step 1 allows "any symmetric rule" off the core. For general `A` the rule must satisfy `c(y, x) = -c(x, y)`. A symmetric rule with `2c ≠ 0` breaks self-adjointness. Use `c = 0`.
   For `ℤ₂` both conditions agree.
5. **A test of the orientation.** The structure implies that `Z(φ + k)` and `Z(φ - k)` agree up to `2 ε Z₀` for `φ` without flux through `a` and `k` through `a` (`Twisted.flip` [Lean]). Reflection demands exactly this, up to the
   place of the sheet, which a change of lift moves back [paper].
6. **Symmetry of the class zero.** An axis permutation can reverse a plaquette. The class zero does not see this, since `x` and `x⁻¹` are equally far from `1`. Other classes would need a sign. The structure asks for symmetry of the class zero only.
7. **Monopole lines branch.** For `ℤ/3` three lines of charge 1 can meet. The charge is conserved on each connected piece, so a short piece can still be filled locally [paper].

## 5. The classes

- `wrong`: a plaquette of the lift is wrong if its distance to the central element of the sheet is at least a sixth of the separation of the kernel. Large plaquettes far from the whole kernel count as wrong too. Six plaquettes that
  are not wrong determine the sum around a cube.
- For `ℤ₂` this is **not** the same set as in `FluxSeedGap.lean`, which uses the sign of the trace. So `ClassSeed (ofDouble κ)` and `FluxSeed.ClassSeed κ` are different clauses. They should agree up to rare configurations [guess].
- `Bridge` and `Seed` are stated for any functions `Z`. Another definition of the classes needs no new proof of the reduction.

## 6. The bridge on paper

The steps 1 to 6 of `FluxSeed.md`, section 5, with the changes above: orientation signs in all sums (`FluxCoverCochain.lean` has the signed cochains for any abelian group), an odd rule off the core, and `|A|³` for `8`. The same weak points remain: a line that crosses
a slice, and the weight of long lines on tori with unequal sides. I checked the algebra of steps 1 to 4 for general `A` by hand. I did not check steps 5 and 6 again.

**After the second reading of the `ℤ₂` version** (`FluxSeedReferee.md`) [paper]. I see no obstacle to carrying its findings over, with one change.

- Its rule for a strip is "any value that is unchanged under reflection". For general `A` it must be **reversed** under reflection. Its concrete rule (the class relative to the two fixed lifts if unique, else `0`) is odd by itself.
- State the trace formulas first with an absolute error, and divide by `Z₀` last. The factor `64` becomes `|A|⁶`.
- `ClassSeed` asks for more than a gap: one light state among the `|A|³` electric sectors, that is, confinement. States of equal energy in all sectors would give the defect `3 log |A|`.
- `classSet` must be shown to be Borel, else `Twisted.pos` fails by convention.

## 7. Hypotheses of the main theorem

`yangMillsMassGapStrong_of_boxes`:

- `published : GradedAll.PublishedWithPowers`. A hypothesis in this file;
- `covers : GradedAll.CoversAssumed`. Assumed, classical: types B, C, D, E₆, E₇ and other groups that are neither simply connected nor quotients of `SU(N)`;
- `pair`, **open**: `∃ Q, Converse.OnePair C Q 0.01 0.001` for simply connected groups;
- `seed`, **open**: `ClassSeed (coverOf ...) C` for the others;
- `bridge`, **not proved**: `ClassBridge (coverOf ...) C` for the others.

The last three are asked of every family that realizes the published statement and has `PowerInsertions`.

## 8. Checks

Each file alone with `LEAN_NUM_THREADS=2`, the earlier ones compiled to a temporary folder. Axioms `propext`, `Classical.choice`, `Quot.sound`. No `sorry`. Not run: `lake build`, `check.sh`.
It is not shown that `Seed` and `Bridge` can hold together for a Wilson family. `twisted_const` shows only that `Twisted` is not empty.
The proofs of `Twisted.*`, `block_trace_of_defect` and `pairDecay_of_box` follow the proofs of the `ℤ₂` files.

**For the integrator:** import `MassGap.CoverSeedTwist`, `CoverSeedGap`, `CoverSeedAll`. Audit `Twisted.all_close`, `pairDecay_of_box`, `massGapStrongFor_of_seed`, `PSU_massGapStrong_of_seed`, `yangMillsMassGapStrong_of_boxes`
(namespace `YangMills.CoverSeed`).
