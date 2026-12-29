# Track BX: carrying out the certified side-2 box

**Verdict. Stopped early on request. Nothing is certified and no `β` was reached.** The proved range stays `β ≤ 16/25` (Track MM). There is no new Lean.
Step 1 (proofs) is partly done, below. Step 2 (the run at `β = 0.70`) was not reached: only a first pilot of single elements ran, and its error bound is still too large.
All of this is strong coupling at fixed spacing, not the continuum. Files: `YangMills/TrackBX/num/`. Notation as in `SX.md`.

`T = K^{1/2} M K^{1/2}` on the `2³` slice, `k_s = Π u`, `M_{ss'} = ⟨s|M|s'⟩`, `m` a magnetic twist, `e` an electric sector. `tr_e T_m² = Σ_{s,s' ∈ e} k_s k_s' |M_{ss'}[m]|²`.

## Bounds with a proof on paper (written once, checked by nobody else)

**1. One element by halves.** All plaquette factors commute. Split the 24 plaquettes into two sets of 12: the gap `x: 0→1` with the sheet `x = 1`, and the gap `1→0` with the sheet `x = 0`.
The first set does not touch the `x`-links of the second gap, and conversely. So `M_{ss'} = ⟨A, B⟩`, with `A` the first set applied to `s` and its gap links projected on the labels of `s'`, and `B` the mirror case.
If the computed vectors are off by `δA`, `δB` in `l²`, Cauchy-Schwarz gives an error of at most `|δA||B| + |A||δB| + |δA||δB|`, with `A`, `B` the computed vectors.

**2. What a dropped term can cost.** Let `f = Σ c_j χ_j`, `c_j = (j+1)u_j ≥ 0`, be one plaquette factor. Suppose a part `δ` is dropped while a set `R` of plaquettes is still to act. Let `D` be the sum over
the open gap links of |label minus final label|. One factor `χ_j` changes a link label by at most `j`, and a gap plaquette touches two such links. So only terms with `2 Σ j_p ≥ D` (sum over the gap plaquettes in `R`) survive the final projection.
Since `|χ_j| ≤ j+1`, for every `θ ≥ 0` the cost is at most `e^{-θD} |δ| Π_{p ∈ R} Σ_j c_j (j+1) e^{κθj}`, with `κ = 2` on gap plaquettes and 0 on sheet plaquettes. Parts with different `D` are added by the triangle inequality.
Inside the recursion `χ_{j+1} = χ_1 χ_j - χ_{j-1}`, a part dropped at level `i` enters later levels as `χ_{j-i} δ`; so its factor is `Σ_{j ≥ i} c_j (j-i+1) e^{κθ(j-i)}`.

**3. Pairs outside the cut.**
- One state `s` fixed, all omitted `s'` with `k_s' ≤ κ_s`: their sum is at most `k_s κ_s ((M²)_{ss} - Σ_{kept} |M_{ss'}|²)`, by completeness.
- Both states in a set where `k ≤ k*`: with `K_>` the part of `K` there, Cauchy-Schwarz for the Hilbert-Schmidt product gives `tr(K_> M K_> M) ≤ tr(K_>² M²)`.
  For `0 < θ ≤ 2` this is at most `(k*)^{2-θ} ∫ M²(U) κ_θ(U) dU`, where `κ_θ(U) = Σ_s k_s^θ |ψ_s(U)|²`.

**4. Diamagnetic bound, in place of part of SX's guess.** `κ_θ(U) ≤ κ_θ(1)` for every field `U` on the `2³` slice. Proof: `κ_θ(U) = ∫ dg Π_l F(U_l⁻¹ g_x U_l g_y⁻¹)`, with `F = Σ (n+1) u_n^θ χ_n`.
Take `θ = 1` first; then `F > 0`. Split the sites into `x = 0` and `x = 1`. The coefficients of `F` are non-negative, so Cauchy-Schwarz over the two halves bounds `κ(U)²` by the product of two such integrals,
each with one half doubled. In both, the links across the split have become trivial, because `F` is a class function. Repeat in `y` and `z`. For `θ ≠ 1` the step needs `F ≥ 0`, which holds for `u_n^θ` replaced by `xⁿ` (Poisson kernel) but is **not checked** for `u_n^θ`.
This gives a proved bound for the pairs with both states far out. It does not bound a single `(M²)_{ss}`, which SX's guess was also used for.

**5. Sector form of the chain.** Let `t_{e,m}(4) = tr_e T_m⁴`. The sector traces of the next channel, slice `4 × 2 × 2`, are
`¼ Σ_{k_c,k_d} (-1)^{e'_c k_c + e'_d k_d} Σ_{e_c,e_d} (-1)^{e_c m'_{ac} + e_d m'_{ad}} t_{(e'_a,e_c,e_d),(k_c,k_d,m'_{cd})}(4)`.
**The signs matter: upper bounds alone are not enough.** Twisted traces enter with a minus sign, so lower bounds for them are needed too. `SX.md` says that lower bounds are needed only for the excited levels; that is incomplete.
For the first doubling, eigenvalues of `T_m` cut to a few states give such lower bounds. For the second, a trial-state bound in the two long directions with the twist in the short plane should do; it is not worked out.

## Pilot [computed, not certified], `num/out_t1.txt`

`β = 0.70`, element by halves, amplitudes with radii. The code has passed none of the planned tests C1 to C6, so its bounds are not to be trusted yet.

| drop threshold | `⟨0\|M\|0⟩` | bound of its error | time |
|---|---|---|---|
| 1e-5 | 1.006098981 | 0.077 | 0.4 s |
| 1e-6 | 1.006107724 | 0.055 | 1.5 s |
| 1e-7 | 1.006108937 | 0.052 | 7.2 s |

SX has 1.00610897, also uncertified. The value settles, but the **bound stalls near 0.05**. The run needs about `2·10⁻⁴`. I did not find the cause. Suspect [guess]: the cap of 7 on the link labels, whose loss does not shrink with the threshold.
The run was stopped before `β = 0.83`.

## Missing

- An error bound for one element that is small enough, and tests C1 to C6 of `num/plan.txt`.
- An upper bound for `(M²)_{ss}` of single states or shells (idea: the same code at coupling `2β`).
- The lower bound of `Z(4⁴)`: formula as in `SX.md`, not written out or coded. The twisted lower bounds of point 5, and the subtraction of levels.
- The runs at 0.70 and above, the grid in `β`, and any Lean. `uniform_gap_of_enclosure` (Track SX) already takes the final enclosure as its hypothesis.

## Where to resume

1. In `num/core.rs`, function `act`, print the parts of the error separately: label cap (`ov`), dropped terms (`filter`), series tail (`rest`). Then widen the labels or sharpen the largest part. If the bound of `⟨0|M|0⟩` cannot be brought to about `10⁻⁴`, the design fails.
2. Compute `⟨0|M|0⟩` a second way, by transfer on the `2 × 2` sheet, and compare.
3. Keep pairs by the product `k_s k_s'`, not by a cut on each state: far fewer elements for the same tail [estimate].
4. By SX's leading counts, the chain with sectors but without level subtraction costs about `3280 q`, which meets 0.0105 near `β = 0.847`. So a first run at 0.70 does not need the subtraction [estimate].

## Credit

Track SX (design, spin network engine `net.rs`, copied with wider keys), CB (criterion), MM (range).
