# Track UB: the defect at one fixed physical size

**The mass gap is not proved. The bound of this file is not proved either.** Paper work only, no Lean. Labels: **[Lean]**, **[source]** (file:line in the
published Lean source, path from `repo/lean/YM/`, read but not run), **[paper]** (argued here, not formalized), **[guess]**.

## Verdict

1. The bound is not within 1,000 lines, so no Lean was written.
2. The comparison of two tori can be avoided. The defect is *exactly* a property of the joint law of a few time slices on **one hypercubic torus** (section 1) [paper].
   The vacuum scalar cancels, because only one torus occurs.
3. What is left on that torus is one statement about one block step, and a window for the coupling (section 2). Both are open.
4. SU(2) no longer needs this bound when `GradedCondition` is assumed (`UltraGraded.lean:165`). It is useful only beside decay in mean square, as in `OneBox`.

## 1. An exact identity [paper]

`T` is the transfer operator on the slice of side `l`, `K_t(x, y)` the kernel of `T^t`, `Z(t) = Tr T^t = ∫ K_t(x, x) dx`. Take `l = n q`. On the torus of
side `l`, the slices at times `0, q, ..., (n-1) q` have joint density `J = ∏ K_q(x_i, x_{i+1}) / Z(nq)`, cyclic in `i`.

**Domination with constant `B`:** there are finite measures `a_1, ..., a_n` on slices, with product of total masses `B`, such that `J ≤ a_1 ⊗ ... ⊗ a_n`.
Equivalently, `E ∏ f_i(slice i) ≤ ∏ ∫ f_i da_i` for all measurable `f_i ≥ 0`.

> The smallest possible `log B` is `n log Z(q) - log Z(nq)`.

- *Upper bound.* Cut the slice space into finitely many cells `P` on which `K_q` is nearly constant, with value `κ_P` (it is continuous on a compact space). Test
  `J` on `P × ... × P`: `κ_P^n ν(P)^n ≤ Z(nq) ∏ a_i(P)`. Take the `n`-th root and sum over cells. Hölder gives `Z(q) ≤ (Z(nq) B)^(1/n)`.
- *It is attained.* `T ≥ 0` gives `K_q(x, y)² ≤ K_q(x, x) K_q(y, y)`, so `∏ K_q(x_i, x_{i+1}) ≤ ∏ K_q(x_i, x_i)`. Take `a_i = K_q(x, x) dx / Z(nq)^(1/n)`.

| Use | Slices | Result |
| --- | --- | --- |
| `defectAt h` | two, on the torus of side `2h` | `defectAt h = min log B` |
| `slabDefect q (4q)`, the clause in `OneBox` | four, on the torus of side `4q` | `slabDefect ≤ (1/2) log B`, since `Z(4q) ≤ Z(2q)²` |

So `OneBox` does not need a torus with unequal sides. Check: for one oscillator with `z = e^(-ωh)` both sides are `log((1+z)/(1-z))`; for a free field the sum
over modes converges uniformly in the spacing.

**Which entropy.** A projection of rank `R` that carries a part `c` of the thermal state of time `2h` gives `Z(2h) ≤ (R/c) μ_0^(2h)`. This is a bound of order
infinity at time `2h`. It bounds the defect at time `2h`, not at time `h`: very many light species can be invisible at `2h` and count at `h`. So it is
not enough for `defectAt_le_of_sliceDecay`, which needs the quarter time. Overlap in mean (affinity, total variation) has the same limit. Domination does not.

## 2. The route: go down the scales on one torus

Notation of the source: level `j` has spacing `1/den j`, level `N` is the lattice. Given the field `V` at level `j`, the law of the field at level `j+1` is explicit
(`weight`, `Integration/WilsonHeldExteriorLaw.lean:144`). Around each of the four slices take a slab, a little thinner at each finer level.

**Constants multiply** [paper]. If the slabs at level `j` are dominated with `a_i`, and for every `V`

    law of the fine links in the four slabs, given V  ≤  p_1(· | V on slab 1) ⊗ ... ⊗ p_4(· | V on slab 4)

with kernels `p_i`, then level `j+1` is dominated with `a_i p_i`. This is one line in the form with functions `f_i`. No error is added, so a bad constant at the
start does no harm. An overlap in mean does not have this property: rough fields then cost an additive error that must be small against the starting constant.

**Start** [source + paper]. At a fixed level `M`, `B_M ≤ exp(c_M · sites)`, with `c_M` free of `N`. It follows from the upper bound of the density (`exponent_hi`, `Vac/Shelter.lean:108`; `gas_le_one`,
`SectorNext/VACUUM_NORMALIZATION/Covered.lean:251`) and the lower bound of its integral (`denominator`, `Shelter.lean:114`). The scalar `v` is the same in
both and cancels. Haar measure on disjoint links is a product.

### The missing lemmas

1. **One-step domination (smallest open statement).** On the torus of period `4Q`, for `M ≤ j < N` and every `V`, the displayed inequality holds, and the masses of `a_i p_i` exceed those of `a_i` by
   factors `e^(ε_j)` with `∑ ε_j` bounded independently of `N`. Expected: `ε_j ~ (den j)³ exp(-c · collar width · den j)`.
   The `p_i` may carry a weight that is large at rough fields, if its mean under `a_i` stays near 1.
2. **Coupling window.** On the torus of period `4Q`, started from `beta N p`, the coupling stays in the band of the source down to the fixed level `M`, for all large `p` and then large `N`.

**What the source has for 1.** Exact resampling with any set of links held and `V` held: `registered_links` (`WilsonHeldExteriorLaw.lean:233`). Multiplicative comparison under a change of the action:
`held_comparison` (`WilsonHeldRefillMoment.lean:56`). Decaying weights for all fields: `Rep.Lawful` (`RG/History.lean:172`). I found no
statement that far links are nearly independent *jointly and pointwise* given every `V`. The doubtful point is a rough `V` in the collar.

**What the source has for 2.** Each step follows a shift without the period up to `hatBeta^(-0.08)` (`modeFee`, `MatchingLedger/Compass/Sail.lean:31`), which has no bounded sum. Sharper bounds compare with a prediction on the
same torus (`scene_reset_uniform`, `Integration/FVA1Physical/Wilson/SceneResetRate.lean:39`). The period dependence of that prediction would have to be bounded by winding. The tolerance is wide, since `M` may be large.

**Literature.** Decay of one-step fluctuation integrals at small fields is standard (Bałaban; Dimock for φ⁴ in three dimensions; Brydges, Dimock, Hurd; King). I know no published form of lemma 1
for all coarse fields. This is from memory, not checked.

**Size** [guess]: identity 300 to 600 lines; scale argument and start 500 to 1,000; lemma 1 5,000 to 15,000 inside the source; lemma 2 1,000 to 4,000.

## 3. The other routes

| Route | Missing lemma | Status |
| --- | --- | --- |
| a. One construction for both tori | A step whose output sites are fixed by the support and agree on covers, with all published bounds proved again; then stability of two runs with equal densities | The source uses more than stated properties: the chosen sites enter the output (`LocalityCopy.md`, "Does a step depend only on totals?"). 2,000 to 6,000 lines were estimated before that obstruction, now more [guess] |
| b. Vacuum scalars step by step | `cost_local` along the actual runs, with an error that beats `den^(-4)` | One step is proved for transplanted inputs (`family_cost_local`). The runs need `step_local`, so this is route a again |
| c. Spectral, on one torus | Lemmas 1 and 2 above | Best route. No labels are compared, no scalar, no second torus |
| d. Reflection and chessboard | An upper bound for `log Z` of the small torus | Reflection positivity gives only the other direction and allows any defect (`no_upper_bound_of_positivity`, `WindingCheck.lean:189`). Held fields help only through lemma 1 |

## 4. Kill tests [paper]

- **Independent rings, number growing as the spacing shrinks.** By the identity `B` is unbounded, so the bound fails, as it must. In lemma 1 the error at level `j` is about (number of rings) `· e^(-mQ)`: the
  physical decay does not improve with `j`, so the sum diverges.
- **Fixed lattice, `β → ∞`.** The coupling leaves the band and the constant at the start is unbounded. No claim is made there.
- **Conformal theory, free photon at bounded `β`.** The bound may hold. It contains no infrared information.

## 5. Limits

- Sections 1 and 2 were not formalized and not checked by a second reader. The source was searched by name in part, so an existing form of lemma 1 could have been missed.
- `U` would be huge: `sites` is `(4Q · den M)⁴`.
- With `GapCondition` instead of `OneBox`, an arbitrary `U` is not known to be enough (`Ultra.md`, section 6).
