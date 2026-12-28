# Split and Start

**The mass gap is not proved. Neither `Split` nor `Start` is proved.** Labels: **[Lean]** (`SplitStart.lean`), **[source]** (file:line in the published Lean
source, path from `repo/lean/YM/`, commit c1bb5a55, read but not run), **[paper]** (argued here, not formalized), **[guess]**.

## Verdict

1. The abstract chain Split + Start → `OneSlab` → SU(2) is proved [Lean].
2. **It cannot be filled with the published construction as it stands.** `OneSlab` lives on the torus `2Q × (4Q)³`. The construction has hypercubic tori only.
3. A second chain on hypercubic tori is proved too [Lean]. It fits the construction and needs no coupling window. The price: `Start` is asked for at every large period, with an exponentially small error. So it
   is no longer a statement about one finite lattice.
4. The published estimates do not give `Split`, on any torus. "Typical" cannot mean "no large fields": they do occur at fine levels. The missing step is a new expansion with two slabs held.
5. Stage 3 was not started. My estimate is 7,000 to 21,000 lines, far above the limit of 3,000.

## 1. The statements [Lean]

A `Tower` (`:30`) has fields `Field j` of the whole torus, laws `law j`, conditional laws `refine j` to the next finer level, and two slabs `left j`, `right j`. Level `0` is the coarsest, level `depth` the lattice.

- `Tower.Start η` (`:71`): the two slabs at level `0` are independent up to `η`.
- `Tower.Split ε q` (`:75`): at each level there are kernels `p`, `p'` and an event `G` with `P(Gᶜ) ≤ q j`. For `z ∈ G` the law of the two finer slabs given the **whole** field `z` is within `ε j` of `p(left z) × p'(right z)`.
- `Tower.error` (`:81`): `3 ∑ (ε j + 2 q j)`.

| Theorem | Says |
| --- | --- |
| `Tower.indep` (`:95`) | Start and Split give independence of the finest slabs up to `η + error` |
| `slabIndep_iff` (`:188`) | the condition in `OneSlab` is `Indep₂` for the pair of slices |
| `oneSlab_of_split_start` (`:203`) | `OneSlab C Q (η + σ)`. Split for all small spacings, Start for infinitely many |
| `su2_massGapStrong_of_split_start` (`:213`) | SU(2) with `0.007 + 0.007` |
| `periodGap_of_split_start` (`:234`) | family tori: errors `≤ e^(-mP)/8` each give `PhysicalPeriodGap C m` |
| `su2_massGapStrong_of_split_start_cube` (`:281`) | SU(2) from that |

A tower of depth `0` is allowed. Then `Split` is empty and `Start` *is* the final clause. So the theorems have content only together with a named tower.

**The published tower** [source, not formalized]. On period `per`, cutoff `N`, coarsest level `M`:

| Tower | Source |
| --- | --- |
| `Field j` | `Config G (C.side (M+j) per)` |
| `law j` | `scene C.path N per (M+j)`, `OPE/Therm/Law.lean:34` |
| `refine j` | density `actualConditionalDensity C N per (M+j) V`, `Integration/ActualNormalizedPush.lean:18`; mass one: `:42` |
| `consistent` | from `density_total`, `RG/Block.lean:192` |
| `depth` | `N - M`; the finest law is the Wilson law, `starts` in `RG/History.lean` |
| slabs | links in a slab around each slice, thinner at each finer level |

## 2. The shape of the torus

`Site n` is `(ZMod n)⁴` with one side (`Lattice/Site.lean:19`). Two ways out were checked.

**A rectangular construction.** Not a change of notation. Every activity must be covariant under all signed permutations of the axes (`Valid.moves`, `RG/Activities.lean:109`; `symmetric`, `RG/History.lean:113`), and one number `beta` describes the
kinetic term. On `2Q × (4Q)³` time and space have different winding corrections, so two couplings are needed. The whole construction would have to be redone.

**A hypercubic test of one size.** Near independence of opposite slices on `(4Q)⁴` bounds the trace at time `4Q` (`partition_le_of_near_product`, `UltraThermal.lean:167`). The box test needs time `2Q` at the same cross-section. Species that are
invisible at `4Q` can count at `2Q`, and total variation at `4Q` does not see them. I know of no argument that closes this without a bound `U` at a shorter time, which is the open statement of `UltraFixed.md`. The remark there that no unequal sides are
needed is about domination, not about total variation. So `near_of_typical` does not remove that obstacle on a hypercube.

What is left is the chain on the family's own tori, for all large periods.

| | Box torus | Family tori |
| --- | --- | --- |
| Published construction applies | no | yes |
| Coupling window | needed | not needed |
| Start | one fixed finite lattice, error 0.007 | every large period, error `e^(-mP)/8`, `M = 0` possible in principle |
| Split | sum of errors `≤ 0.007` | sum of errors `≤ e^(-mP)/8`, including the exceptional events |

On the family tori `Start` is a mass gap at spacing `1/den M`, uniform in the volume and at the very small coupling of the construction. It is the infrared problem without the continuum limit.

## 3. Do the published estimates give Split?

**Large fields are typical** [paper]. At level `k` the cut-off is `threshold = hatBeta^(-1/2) · monitor`, with `monitor = exp((log log hatBeta)²)` (`RG/History.lean:72-74`).

- The source bounds one flagged plaquette by `exp(-q · monitor^(1/5))` for any `q`, and a set `J` by `|J|` times that (`face`, `faces`, `Integration/PhysicalWilsonHotAllowance.lean:81`, `:158`).
- The true size should be about `exp(-c · monitor²)`. The number of sites is about `(P den k)⁴`, and `log den k = (hatBeta - bar)/slope` (`RG/History.lean:70`).
- `monitor²` grows slower than any power of `hatBeta`. So the expected number of flagged plaquettes tends to infinity with `k`. An event "no flags in the collar" has probability near 0, not near 1.

`G` must therefore allow scattered flags. The right event is: no chain of rough blocks crosses the collar. The collar is about `den k` blocks wide, so this should be very likely.

| Step | Source has | Missing | Lines [guess] |
| --- | --- | --- | --- |
| 1. The tower | densities and total masses, section 1 | kernels as Mathlib objects, slabs, end law | 300 to 800 |
| 2. Rarity of chains | one plaquette, and a union bound (`faces`) | a bound `δ^|J|` for *all* of `J` flagged, then a count of chains. Chessboard tools: `Cells/Chess.lean` | 700 to 2,000 |
| 3. **Decay with both slabs held** | see below | the law of the fine links given `V ∈ G` and given the fine links of both slabs: the logarithm of its normalization is a left part plus a right part plus `e^(-c · distance)` | 5,000 to 15,000 |
| 4. Sum over levels | constants per level | uniform constants from one level on; on family tori also decay in `P` | 500 to 1,500 |
| 5. From there to `Near` | none needed | density ratio to total variation, `p` and `p'` by conditioning | 300 to 1,000 |

**Step 3 is where it breaks.**

- `registered_links` (`Integration/WilsonHeldExteriorLaw.lean:233`) is an exact averaging identity with links held. It has no decay.
- `held_comparison` (`Integration/WilsonHeldRefillMoment.lean:56`) changes the action by an oscillation `a` and pays `e^a - 1`. To separate the slabs one must cut the action on a surface. There `a` is about `hatBeta` times the area, which is huge. One cut
  cannot work. Decay has to be collected over many layers.
- `WilsonLocalHeldRough.lean:15` moves the rough part into its own conditional mean. No smallness is claimed.
- `Rep.Lawful` (`RG/History.lean:172`) has decaying weights for the *output* activities, with all fine links integrated. The slabs here are held at arbitrary fine values, also rough ones, on about `(P den k)³` links. The expansion has to be done again with these boundary values.
- A search for conditional independence, decoupling and total variation found no statement of this kind. Names in the source are odd, so one could have been missed.

**Is Split plausible?** Yes [guess]: given the block averages, the remaining fluctuations have a range of a few blocks. Independent rings with a growing number of species fail it. It says nothing about confinement.

## 4. The coupling window again

It is needed only for one fixed size, at the coupling `beta N p` of another period.

- **Continuation is available.** The source runs a step from any coupling in the band `[hatBeta/2, 2 hatBeta]` (`initial`, `advances`, `Shoot/Criteria.lean:100-102`). No tuning to `bar` is needed if the run stops at level `M`.
- **Drift.** The coarse bound `hatBeta^(-0.08)` per step (`modeFee`, `MatchingLedger/Compass/Sail.lean:31`) has no bounded sum. The sharper bound of `scene_reset_uniform` (`Integration/FVA1Physical/Wilson/SceneResetRate.lean:39`) is about
  `hatBeta^(-(r + 1/4)/2)`. Blocks have length at least 3, so `hatBeta` grows at least linearly in the level, and this is summable from `r = 2` on.
- **Two gaps.** That theorem is about runs tuned to `bar` on their own torus, not about this run. And the prediction depends on the period, so its winding must be bounded; `enrolled` (`Integration/WilsonFiledPeriodSeam.lean:24`) does this for coefficients of the perturbative action.
- Still open, 1,000 to 4,000 lines [guess]. It would be wasted unless a one-size route exists, and by section 2 none does at present.

## 5. Advice

- Do not start on `Split` before the shape of the torus is settled. On family tori it leaves a `Start` that is a gap at fixed spacing for all volumes.
- Compare that `Start` with `GradedCondition` first. Both are one infrared clause for SU(2). `Start` has no fine links and no continuum limit, but it needs `Split`.
- `Infrared.md` section 3 says that `OneSlab` follows from the two statements. That is right for a tower on the box torus. It should say that the published construction does not supply one.

## 6. Checks and limits

- `LEAN_NUM_THREADS=2 lake env lean -j2 MassGap/SplitStart.lean`: no errors. Axioms: `propext`, `Classical.choice`, `Quot.sound`. No full build and no `check.sh`.
- No code was copied from the source (Apache-2.0).
- Sections 2 to 4 are paper arguments. In particular, no lower bound for the number of flagged plaquettes was proved.

**For the integrator:** `MassGap.lean`: `import MassGap.SplitStart`. `Audit.lean`, namespace `YangMills.SplitStart`: `Tower.indep`, `oneSlab_of_split_start`, `su2_massGapStrong_of_split_start`, `periodGap_of_split_start`,
`su2_massGapStrong_of_split_start_cube`.
