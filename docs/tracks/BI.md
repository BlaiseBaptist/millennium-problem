# Track BI: large fields, a defect bound at weak coupling, and the averaging kernel, for UV

Status: done as far as proofs went. **UV is not proved.** What is proved unconditionally: a large-field
estimate, an upper bound on the defect at weak coupling, and a gauge-covariant averaging kernel with
exact blocking. UV follows from two named inputs about that kernel, which are open.
Files: `YangMills/TrackBI/*.lean` (14 files). `scripts/audit TrackBI`: 507 declarations, axioms only
`propext`, `Classical.choice`, `Quot.sound`.

`plaqTerm U p = 1 - (1/2) Re tr U_p`, in `[0, 2]`. `|S|` is `S.card`.

## Proved

**Large fields** (all tori with even sides, all finite sets `S` of plaquettes, all real `t`, all `β ≥ 1`;
`C` is one absolute constant per theorem):

- `large_field_su2` (LargeField:120): `P_β(∀ p ∈ S, t ≤ plaqTerm U p) ≤ (C β^24 e^{-βt})^|S|`.
- `large_field_single` (LargeField:145): the case of one plaquette.
- `large_field_sharp` (Sharp:88): `≤ (C β^{24/(N₀N₁)} e^{-βt/2})^|S|`.
- `large_field_sharp_large` (Sharp:119): if `log β ≤ N₀N₁`, then `≤ (C e^{-βt/2})^|S|`, no power of `β`.
- `large_field_general` (LargeField:79): every gauge group, coupling lowered by a factor `1 - s`.
- `large_field_union` (UV:105): `P_β(some plaquette ≥ t) ≤ #plaquettes · C e^{-βt/2}`, if `log β ≤ N₀N₁`.

Proof: a chessboard estimate by reflections through lattice sites (`ZA_chess`, Growth:298), then
`Z((1-s)β)/Z(β)` from per-site bounds on `log Z`.

**Defect at weak coupling:**

- `su2_defect_upper` (Defect:135): `∃ C > 0, ∀ β ≥ 1, ∀ L ≥ 2, defect su2 β L ≤ C L³ + 36 L² log β`.
- `defect_le_general` (Defect:60): every gauge group, `defect ≤ C L³ - 24 L² log m(1/√β)`, where `m(r)`
  is the Haar measure of the ball of radius `r`, for `β > 0` with `m(1/√β) > 0`.

Proof: gauge-fix a forest exactly (`partition_tree`), peel plaquettes for the upper bound
(`partition_upper`, Tree:239), restrict to a ball for the lower bound. The `β`-dependence of the volume
term cancels; only surface links carry `log β`.

**Averaging kernel.** `M(U)_ℓ` (`avg`) is the mean of parallel transports over all offsets within `R/2`
of the block point and all orderings of the axes. The coarse links are independent given `U`, with density
`∝ exp(a Re tr(V_ℓ M_ℓ*))` (`avD_eq_prod`, Kernel:70). The strength `a` may depend on `β` and `R`.

- `avgKernel_markov` (Kernel:168): `(avgKernel a).Markov`, in Track G's sense.
- `avK_gauge` (Kernel:110): the image of `κ(U)` under `g` at the block points is `κ(gU)`.
- `avK_iso` (Kernel:130), `avK_refl` (Kernel:147): covariance under each lattice isomorphism that maps
  block points to block points, and under reflections through block points.
- `isBlocked_avg` (Kernel:176), `partition_eq_avg` (Kernel:183): exact blocking of the Wilson weight,
  and `Z(fine) = ∫ blocked density` for `β ≥ 0`.
- `avK_comp` (Kernel:192), `dker_comp` (DKer:125): `R₁` then `R₂` is the kernel with density
  `∫ K₁(U,V) K₂(V,W) dV`; it is Markov and blocks exactly. No identity with the one-step kernel at
  `R₁R₂` is proved, and I expect it to be false.

**Reduction of UV:**

- `uv_of_terminalClose` (UV:72): for any Markov family and any reference `(βr, Rr)`, `βr ≥ 0`, Track G's
  `TerminalClose κ βr Rr M s ε η` with `2 ≤ Rr M`, `η ≤ 1/2` gives, for some `β₀ > 0`, Track BH's
  `UV U (s M) β₀` with `U = defect su2 βr (Rr M) + 3(ε + 2η)`. The conclusion is written out, since
  Track BH is not imported.
- `uv_of_split` (UV:86): for the averaging kernel and `βr ≥ 1`, `SplitH2` gives the same with
  `U = C (Rr M)³ + 36 (Rr M)² log βr + 3(ε + 2η)`.

## Assumes

Only the reduction assumes anything. `SplitH2` (UV:53) is H2 for the averaging kernel, split. For a block
size `Rb β` with `Rr ≤ Rb β ≤ s · twoLoopLength β`, on both block tori `M × (2M)³` and `(2M)⁴`:

1. `SmallClose`: where all coarse plaquettes are `< t`, the log-ratio of the blocked densities at
   `(β, Rb β)` and `(βr, Rr)` is within `ε` of `v(β) · #sites`, with the same `v` on both tori.
2. `LargeSmall`: each blocked density has at most a fraction `η` of its mass off that set.

Both are open. I have not shown that the hypotheses can be met. They are not vacuous by choice of a bounded
`Rb`: at fixed `L` the defect tends to infinity with `β` (`TrackE.tendsto_defect_su2`).
`ε` may be large, for example proportional to `M⁴` at fixed `M`, but must not depend on `β`.

## Chain from the large-field bound to UV

"Paper" is my recollection of the literature, not checked against the texts for this track.

| # | Lemma | Status |
|---|---|---|
| 1 | Large-field bound for the Wilson measure, uniform in volume | **Lean, here** |
| 2 | Exact blocking by a gauge-covariant averaging kernel; composition | **Lean, here** |
| 3 | One step at fixed block size `b`, small fields: the effective action is Wilson at a new coupling plus a small local remainder | Paper: Bałaban. Large part of the OpenAI construction (Track V) |
| 4 | One step, large fields: a large coarse plaquette costs `e^{-p(β_k)}` in the *effective* measure at step `k` | Paper: Bałaban. OpenAI: `Rep.Lawful` |
| 5 | Iteration over all steps down to a fixed weak coupling `βr`, with summable errors | Paper: Bałaban (ultraviolet stability), with errors proportional to the volume in unit cells. OpenAI: `History.partition_eq`, `band` |
| 6 | Two-loop running with bounded error: `Rb β ≤ s · twoLoopLength β` for **every** `β ≥ β₀` | Expected from perturbation theory. OpenAI gives one-loop slope only, on discrete windows. I know of no complete proof |
| 7 | Same `v` and same schedule on `M × (2M)³` and `(2M)⁴`, error `O(1)` at fixed `M` | Plausible from locality of steps 3 to 5; not stated by OpenAI (hypercubic tori only). I know of no written proof |
| 8 | 3 to 7 give `SplitH2` for a composed kernel | Needs Lean and paper work, see Limits |
| 9 | `SplitH2` or `TerminalClose` implies UV | **Lean, here** |

**Where the mass gap sits.** Not in this chain. It stops at a weak coupling `βr`, and `U` may be large. The
strong-coupling step is the passage from a defect `≤ U` to a defect `≤ 0.058`: NFP or Descent in Track BH.
If H2 is used directly for the seed (Track G), `βr` must be a coupling where the reference defect is
already below `0.058`, and then steps 3 to 5 must run through intermediate coupling. That is the gap itself,
and neither Bałaban nor the OpenAI construction does it.

## Limits and what failed

- `su2_defect_upper` is far from UV. At `L` of order `twoLoopLength β` it grows like `exp(9π²β/11)`. The
  upper and lower bounds on `log Z` have different constants per site, and nothing here makes these cancel.
  The expected size is `O(log β)` (heuristic).
- Spectral structure alone does not remove `L³`: Track BH's `permitted_growth` allows a
  factor above 8 per doubling of `L`.
- The union bound cannot reach the two-loop length. There the box has about `exp(12π²β/11) ≈ e^{10.8β}`
  plaquettes, while `βt/2 ≤ β`. So some fine plaquettes are probably large, and large fields must be
  treated locally, step by step. This is why step 4 is not a corollary of step 1.
- The fine bound does not transfer to coarse plaquettes at large `R`: a large coarse plaquette only forces
  some fine plaquettes to be of order `R⁻⁴`.
- One averaging step with large `R` is probably the wrong kernel. Transports of length `R` should average
  to about `e^{-cR/β}`, so the kernel tends to Haar for `R ≫ β` (heuristic). A composition of steps with
  fixed `b` is needed. `uv_of_terminalClose` accepts any Markov family, but `SplitH2` is stated for the
  one-step kernel, and an iterated `KernelFamily` was not built: `fine (R₁R₂) N` and `fine R₁ (fine R₂ N)`
  are equal only propositionally, so it needs a cast.
- Even sides are needed for the large-field bounds. The exponent 24 is not optimal. `C` is not computed.

## Next lemma

Step 4 for one block step at fixed `b`: for the averaging kernel with `a` proportional to `β`, bound the
blocked mass of `{plaqTerm V p ≥ t for all p ∈ S}` by `(C e^{-cβt})^|S|`, uniformly in the volume, with `c`
depending on `b` only. The inputs are here: `large_field_sharp_large`, the independence of coarse links
(`avD_eq_prod`), and a lattice Stokes bound on a block. For UV as a whole the lemma that matters most is
7, the volume comparison at `O(1)`.

## Credit

Lattice, Haar and transfer-matrix layer: the vendored corridor by José Cláudio da Silva Junior. Chessboard
estimates: Fröhlich, Israel, Lieb, Simon. Averaging kernels and the small/large-field split: Bałaban.
Terminal-scale comparison: OpenAI's construction, through Track V. Quaternions: Track D. Ball measure and
partition lower bound: Track E. Blocking interface and defect transfer: Track G. UV and NFP: Track BH.
