# Track AD: abelian domination of the twist

2026-12-28. Labels: [Lean], [paper], [computed], [read] (source opened), [summary] (search result only), [guess].
**The mass gap is not proved. Nothing here touches the 4D clause.**

## 1. Verdict

1. **Lemma AD is false as stated** [computed]. It fails on boxes long in one direction of the twisted plane. On `2×32×4` at `β = 8` SU(2) pays 3.76(18); U(1) pays at most 2.47 by a theorem.
2. The weak form `F_SU(2) ≤ C β L₂/(L₀L₁)` on *all* boxes fails too, for every constant `C` [paper, from the mechanism below].
3. On the boxes `2L × (4L)²` the statement survives with a wide margin and is **open**. No proof found.
4. Even there it gives no area law in infinite volume (section 4).
5. The spin analogue of the weak form is **true, with a short proof** [Lean].

`TrackT3D.su2_onset` is a correct implication, but its hypothesis `AbelianDomination` covers all boxes, so it should be read as false. Use `FamilyBound` and `family_onset` in `YangMills/TrackAD/BoxTwist.lean`.

## 2. The violation

Twist in the plane 01, `β = 8`. `B` is the U(1) upper bound of `u1_box_lower`. Rule fixed first (`num/CRITERIA.txt`): SU(2) above `B` by 4 sigma, then again with a new seed and 4 times the sweeps.

| Box | SU(2), first run | SU(2), repeat | U(1) | `B` |
|---|---|---|---|---|
| `2×16×4` | 4.23(31) | 4.55(16) | 4.03(41) | 4.93 |
| `2×24×4` | 4.87(23) | 3.28(29) | 1.43(27) | 3.29 |
| `2×32×4` | 3.78(31) | 3.72(23), 3.76(18) | 0.53(20) | 2.47 |
| `2×48×4` | - | 3.62(25) | 0.32(20) | 1.64 |
| `2×16×8` | 10.98(40) | 10.94(20) | 6.65(56) | 9.86 |
| `2×32×8` | - | 10.68(18) | 1.16(20) | 4.93 |

- By the rule, `2×32×4` is a confirmed violation (4.2, then 5.4 and 7.4 sigma). `2×24×4` exceeded `B` in the first run and **did not repeat**; its two runs differ by 4.3 sigma, so errors on long boxes are underestimated. `2×32×8` is 31 sigma above `B`, one run. Statistical errors only; no rigorous numerics.
- **Mechanism** [paper]. Read direction 0 as inverse temperature. The twist flips the sign of the loop in direction 0 on going round direction 1. For U(1) the loop turns slowly, at cost `~ 1/L₁`. For SU(2) the charged modes give the loop angle a potential with minima only at the centre `±1` (mode sum on the `2×2` slice: 5.82 at the centre, at least 6.76 half way, `num/modes.txt`). So the twist is a wall of length `L₂`. Its cost does not fall with `L₁` until `L₁ ~ e^(σL₂)`.
- Size: a wall costs about `√β L₂ / L₀^(3/2)`, so AD fails once `L₁ ≳ const·√(βL₀)`, for `L₀` below the confinement scale.
- A rigorous disproof looks possible at fixed small slice, `β → ∞`, then `L₁ → ∞`: the sign-odd level is about `e^(-c√β)` against `~1/β` for U(1) [paper, sketch only].
- `not_abelianDomination` [Lean]: one box where SU(2) pays more than `B` refutes the lemma. The numbers above are its unproved input.

**The family that matters** [computed, one seed], box `4×8×8`:

| `β` | 3 | 5 | 8 | 14 | 25 |
|---|---|---|---|---|---|
| SU(2) | 0.00(5) | 0.27(10) | 1.33(21) | 0.83(14) | 1.22(16) |
| U(1) | 2.41(15) | 4.20(26) | 6.39(34) | 10.01(27) | 17.67(38) |
| `B` | 3.70 | 6.16 | 9.86 | 17.26 | 30.82 |

Large `β` at fixed box cannot break it: SU(2) has twisted flat connections (`U₀U₁ = -U₁U₀`), so its cost grows at most like `log β`, against a multiple of `β` for U(1) [paper].

## 3. What this does to the proof routes

- **Every route that would work on all boxes is dead**, since its conclusion is false: a path of measures from SU(2) to U(1) with a signed derivative, induction by layers along `L₁`, positivity of recoupling coefficients on general complexes. I did not test them one by one.
- A proof on `2L × (4L)²` must use the bounded ratio `L₁/L₀ = 2`. The useful range is `L ≥ Kβ`, where the cost must become *small*. There is no small parameter there: it is 't Hooft's criterion at the confinement scale.
- **Spins.** `spin_twist_lower` [Lean]: for SU(2)-valued spins (the O(4) model) on any finite graph, a twist spread with angles `f_e` costs at most `β Σ(1 - cos f_e)`, the plane rotator bound. Proof: rotate by a diagonal field from the left, average over the two signs, `cosh ≥ 1`.
  - Why it does not lift [paper]: a site rotation passes through a bond to act on the relative spin alone. A link rotation inside a plaquette is conjugated by the other links. That is the contact term of `T3D.md` section 4.
  - The sharp form (O(4) cost at most the O(2) cost, same `β`) I neither proved nor found. The nearby scalar-product Griffiths inequality is open for `N ≥ 3` on general graphs [read: [hexagon 2611.01234](https://hexagonmath.org/pdf/2611.01234v2), introduction].

## 4. What it would give, and what is missing

- Tomboulis-Yaffe [read: Theorem 1 in [0808.3442](https://arxiv.org/pdf/0808.3442)]: `⟨W(C)⟩ ≤ 2 (½(1 - Z₋/Z₊))^(A_C/(L_μL_ν))` in the same periodic box, with a side condition on lengths.
- With a cost `≤ Kβ/L` this reads `(Kβ/2L)^(A/L²)`. For a fixed loop and `L → ∞` it is trivial. Infinite volume needs `1 - Z₋/Z₊ ≤ e^(-ρL²)`; a power is far too weak.
- Growing the box instead, at fixed transverse side [paper]: if `e` is the weight of the odd flux, one doubling gives `e(2L₀) ≤ e(L₀)² · e^(D)`, with `D` the defect of the flux-free sector. **So the neutral half is needed after all**, on one box of side `O(β)`. Without it one gets at best statements in a slab of width `4L`.
- Hence AD, even on its good family, is a flux bound and not a confinement theorem.

**Is 3D SU(2) confinement known at every coupling?** I found no proof.
- U(1), Wilson action, every coupling: area law claimed in [2611.38488](https://arxiv.org/abs/2611.38488) [read, abstract]. It covers groups that contain the U(1) of scalars. SU(2) does not.
- SU(2) for `β ≤ 1.80` claimed in [this repository](https://github.com/altair-veyr/su2-3d-gap-area-law) [read, README]: computer certificates, "no human expert has checked this material".
- [0707.2179](https://arxiv.org/pdf/0707.2179) claims SU(2) at all couplings; reported as disputed [summary].

## 5. Kill tests

They do not apply to a claim that is already false. For the surviving family form: U(1) *satisfies* it, so it separates nothing about neutral states. Twelve adjoint scalars break the AD bound on `4³` (`T3D.md`). In 4D the same bound is a constant and empty.

## 6. Recommendation and checks

**Do not fund further.** The general lemma is false, and the surviving form is the flux half of confinement at the scale where it sets in.

- Lean: single file, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`. It imports `TrackT3D/AbelianTwist.lean`, which I compiled outside the build folder. No full build.
- Program: `TrackT3D/num/twist.rs`, unchanged. Output: `num/slab.txt`, `num/slab_repeat.txt`, `num/family.txt`, `num/modes.txt`.
