# Track IS: the step inequality in the 2D Ising model

2026-12-28. Labels: [Lean], [paper] (argued here), [computed], [read], [guess]. **The mass gap is not proved.**

## 1. Verdict

- **The step can be proved in an interacting model, but only by first proving decay of correlations at the fine coupling.** The step is then a corollary of the gap, not a way to it.
- [Lean] `step`: `D(K, 2L) ≤ D(K', L)` for the 2D Ising model, every `0 ≤ K ≤ 1/400`, every `L ≥ 2`, no `δ`. This is strong coupling, not a crossover.
- [paper] For every `K < K_c` it holds for `L ≥ L₀(K)`, with one `L₀` for all `K ≤ K*`.
- [computed] It is false near `K_c`, on both sides. So no tool that works at every coupling (Griffiths, switching, positivity, duality) can prove it alone.

**Model.** `D(K, L) = 2 log Z(L × 2L) - log Z(2L × 2L)`, periodic, `tanh K' = tanh²(2K)`. This is the right shape: with time along the short side `D = -log tr ρ²`, and the bulk cancels.
`K* = 0.304689`, `K_c = 0.440687`, `K'(K_c) = 0.5493`.

## 2. Where it holds [computed]

`num/step.rs` (Kaufman's formula; checked against transfer matrices to `2·10⁻¹⁶`). Criteria are in the file headers. The first run failed its own check (a sign error) and was discarded.

| Range of K | Result |
|---|---|
| `K ≤ K*` | holds, `L = 1` to 32, 48, 64, 128. At `K*` the ratio of the two sides is `e^(-0.92)` at `L = 2`, `e^(-4.6)` at `L = 8` |
| `K* < K ≤ 0.4265` | holds for the same `L ≥ 2`; the flow goes to order, the model is disordered |
| near `K_c` | **fails for every `L`**: `[0.4268, 0.6755]` at `L = 4`, `[0.4380, 0.4858]` at `L = 32`. Excess up to 0.095, so a small `δ` does not repair it |
| ordered, away from `K_c` | holds for `L ≥ 2` |

- **Why it fails.** `D(K_c, L) → 0.78502` (theta functions; 0.785049 at `L = 128`), above `log 2`. But `K'` is well inside the ordered phase, where `D → log 2`. `D` is not monotone in `K`.
- **`L = 1`** fails from `K = 0.382` on.

**A step with a real crossover.** Plain Migdal-Kadanoff has correlation length at most 1.64 for `K ≤ K*`, so it never sees a long crossover. Tune instead: `K''` with `mass(K'') = 2 mass(K)`, exactly, `K'' < K_c`.
Then `D(K, 2L) ≤ D(K'', L)` for every `L ≥ 3` tested (3 to 64) and every correlation length from 0.5 to 200. There is no margin in the length; the lattice errors have the good sign, as `TD.md` finds for SU(2) at weak coupling. No proof.

## 3. The proofs

**Excess identity** [Lean, `excess`]. Any finite graph, any seam, any `K`. Take two copies of the half torus. The full torus is the same pair with the copies crossed at a seam.
`Z_half² - Z_full` is a sum of nonnegative weights over the bond sets with a cluster that goes round an odd number of times. So `1 - e^(-D)` is a probability.

**Small K** [Lean]. A bad bond set contains a simple path round the torus (`exists_path`). Each path costs about `K` per step; there are few paths (`upperT`). One straight line gives a lower bound at `K'` (`lowerT`). Then `8L K^(2L)`, up to constants, is less than `2 (4K²)^L`.
No correlation inequality is used.

**All K < K_c, large L** [paper]:
1. *Switching lemma*: `1 - e^(-D(K, M)) ≤ Σ ⟨σ_x σ_y⟩²`, `x` in slice 0, `y` in slice `M/2` of the half torus. Checked at `M = 2, 4`, `K ≤ 1.5` [computed].
2. *Decay at K* (Simon-Lieb criterion on a finite box): the right side is at most `C L² e^(-2aL)` for `M = 2L`, any `a < m(K)`.
3. *Griffiths II at K'*: `D(K', L) ≥ log(1 + r^L)`, where `r ≥ tanh K'` is the ratio of the two top eigenvalues, and `-log r` is at most `m(K')` in the limit.
4. *Rates*: `2 m(K) > m(K')`. For `K ≥ K*` this is monotonicity, since `K' ≥ K`. For `K < K*` it needs a number, `m(K) = -log tanh K - 2K`; then `2m(K) > -log tanh K'`, with equality exactly at `K*`.

For small `L` between 1/400 and 0.4265 there is only the computation.

**Does the change in the number of couplings matter?** Yes. Griffiths compares each side with its own coupling, never `K` with `K'`. The comparison enters only through the rates in line 4. I found no repair that avoids them.

## 4. The two-point form survives where the step fails

`⟨σ_0 σ_(2x)⟩_K ≤ ⟨σ_0 σ_x⟩_K'` had **no failure at any K** (0.01 to 1.00, tori 8 × 8 and 16 × 8, all separations; coarser grid to 1.5) [computed]. So it holds even at `K_c`. It would give `m(K') ≤ 2 m(K)`, line 4, with no gap put in. I have no proof for all `K`.
- The version that moves bonds in one direction only fails (+0.094 on 4 × 8, `K = 0.47`), as in `SP.md`.
- What Griffiths does prove: fusing each 2 × 2 block gives the same bound with `K' = 2K` [paper]. That flow only grows, so it is useless.
- **Kill** [paper]: for 4D U(1) the analogue for Wilson loops at every `β` would give confinement at every `β`, because that flow always ends at strong coupling (`F.md`). U(1) has Griffiths and Ginibre inequalities. So a proof must use more than these.

## 5. The inputs, model by model

| Input | Z2 gauge, 4D | U(1), 4D | SU(2), 4D |
|---|---|---|---|
| Excess is a probability; switching | switching: yes, every `β` [read: [2502.19942](https://arxiv.org/abs/2502.19942)]. Excess identity: same parity argument [paper], not in Lean | not in this form | **not known** |
| Griffiths II | yes [read: same paper] | yes (Ginibre) | **not known**. For spins with `n ≥ 3` components unproved as of 2002, and Ginibre's method fails [read: [hep-lat/0205028](https://arxiv.org/abs/hep-lat/0205028)] |
| Few paths at weak bonds | small `β` (surfaces) | small `β` | small `β`; a gap is proved for `β ≤ 11/20` (`STATUS.md`) |
| Finite-box criterion for decay | not found | not found | the seed itself |
| Decay at the fine coupling, rate at least half the coarse one | below the transition only | **false** in the Coulomb phase | **the open problem** |

**First input SU(2) lacks:** in order, the switching lemma. It can be avoided, since `D ≤ 2 log(Z/λ₀^M)` always. **The first one that cannot be avoided here is decay at the fine coupling**, and that is the gap.

**Kill tests.** The proof fails at the decay input for U(1) at weak coupling, Z2 at large `β` (loops have no area law), SU(2) in 5D and `W`. The other tests were not needed. It gives nothing new for SU(2).

## 6. What this says about `TunedStep`

- The step can be true for a whole massive phase and still have no proof that is easier than the gap. The Ising proof does not go scale by scale.
- The one lead is the two-point form for an Ising or Z2 gauge model: a true-looking one-scale statement that does not assume a gap. A proof there must use Z2 (kill in section 4), so it would not carry over to SU(2) as it stands.

**Not done.** Z2 gauge theory: neither numerics nor proof. Section 3's large-`L` proof is not in Lean. The constant 1/400 is not optimized.

**Files.** `YangMills/TrackIS/{Cover,Torus,Main}.lean`; `scripts/audit TrackIS`: 241 declarations, axioms only `propext`, `Classical.choice`, `Quot.sound`. `tanh_mk` checks the formula for `K'`. Numerics `num/{step,corr,more,range}.rs`, output in `.txt`.
Mathlib has the FKG inequality (`FourFunctions.lean`) but nothing on Griffiths, Ising or switching; the project had none either. One web search found no earlier inequality for bond moving in the two-point function.
