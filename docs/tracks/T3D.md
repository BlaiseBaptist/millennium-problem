# Track T3D: a rehearsal in three dimensions

2026-12-28. Labels: [Lean], [paper] (argued here), [computed], [read] (in our notes or a source opened), [memory], [guess]. **The mass gap is not proved, and the 3D box test is not proved either.**

**Correction, same day: Lemma AD is false as stated** (computed, `AD.md`): it fails on boxes that are long in one direction of the twisted plane. On the boxes `2L × (4L)²` it is still open (`FamilyBound` in `YangMills/TrackAD/BoxTwist.lean`). `su2_onset` rests on the false form; use `family_onset`.

## 1. Verdict

1. **Dead as a route to the box test.** The fatal kill is U(1) itself, in 3D. A box of side about `β` is in its photon window: the defect there is about 0.47 [computed, continuum modes], not 0.05. All that power counting gives is shared with U(1).
2. **One half has a clean open lemma**, "abelian domination of the twist" (section 3). It would make the *flux* part of the 3D test small at side `O(β)` [Lean, given the lemma]. It says nothing about neutral states.
3. The lemma passed every numerical test. The two obvious ways to prove it are dead (section 4). **In 4D it is empty**: the same bound is the constant `π²β`.

## 2. The 3D test

`D₃(L) = 2 log Z(2L × (4L)²) - log Z((4L)³)`, to be small for one `L ≤ Kβ`, all large `β`.

- **What carries over** [paper, by reading; nothing ported]: transfer matrix, reflection positivity, symmetry of the sides, and the descent from one good box. It has two transverse sides instead of three, so the constants get better.
  Electric fluxes: 3 nonzero ones instead of 7, and their total weight is at most `v = 1 - Z₋/Z₊` for one time plane.
- **What does not**: the published existence theorem is 4D. A uniform statement in `β` would need its own ultraviolet input in 3D.

**Kill tests that remain in 3D**

| Test | Outcome |
|---|---|
| **U(1), `β ≪ L ≪ e^(cβ)`** | **fatal for the whole test.** The flux states are already heavy, the photon is not. The gap comes only from monopoles, at `L ~ e^(cβ)` [memory: Göpfert, Mack]. A proof at side `O(β)` must say how SU(2) loses its light neutral states there |
| Z₂, large `β` | the flux half fails. The spread twist needs a continuous abelian subgroup |
| Many light flavours | `β/L` stops falling. Growth by powers is not enough. Fundamental matter also breaks the centre |
| Nonlinear actions, stacking | no kill for the flux half: the U(1) bound needs only bounded curvature of the action, and costs add. They remain kills for the neutral half |

## 3. The lemma

`F = -log(Z₋/Z₊)`, with `-β` on one `01`-plaquette per layer, sides `A, B, C`.

**Lemma AD (open).** `F_SU(2)(β) ≤ F_U(1)(β)` for the weight `exp(β ½tr U)` and its restriction to diagonal matrices, on every 3D box, every `β`.

| `YangMills/TrackT3D/AbelianTwist.lean` | Content |
|---|---|
| `u1_twist_lower` | any finite graph: a U(1) twist spread with angles `f_p` costs at most `β Σ (1 - cos f_p)` |
| `u1_box_lower` | 3D box: `F_U(1) ≤ β π² C/(2AB)`, no hypothesis |
| `AbelianDomination` | Lemma AD, as a `Prop` |
| `su2_onset` | AD implies `Z₋ ≥ (1 - δ) Z₊` for SU(2) on `2L × (4L)²` once `L ≥ π²β/(4δ)` |

- **2D: true** [paper]. On a torus of area `A`, let `f` be the `A`-fold convolution of `exp(β cos θ)`. AD is equivalent to `2 f(0) f(π) ≤ (f(0) + f(π)) · mean f`. Ginibre's doubling gives
  `f(θ) f(π-θ) ≥ f(0) f(π)`. So `mean f ≥ √(f(0) f(π))`, which is at least the harmonic mean.
- **3D and 4D: tested** [computed]. Criterion fixed first: fail if `F_SU(2)` exceeds `F_U(1)` by 4 sigma. 24 points in 3D (`2³`, `2×4²`, `3³`, `4³`; `β` = 1 to 14) and 3 on `2⁴`. **No failure.** From `β = 2` on the margin is large:

| `4³` | `β` = 2 | 3 | 5 | 8 | 14 |
|---|---|---|---|---|---|
| SU(2) | 0.003(6) | 0.006(12) | 0.81(3) | 1.72(6) | 1.88(8) |
| U(1) | 1.18(2) | 2.50(3) | 5.05(4) | 8.93(7) | 16.72(15) |
| bound | 2.46 | 3.69 | 6.15 | 9.84 | 17.22 |

  At `β = 1` on `4³` both costs are zero within errors, so that point decides nothing. On `2×4²` the SU(2) cost falls from 3.77(8) at `β = 8` to 3.07(10) at 14. I suspect slow flat modes, so the errors at `β = 14` may be too small.

## 4. Why I could not prove it

1. **Conditioning, candidate (a): dead.** Fix the `U(1)\SU(2)` part of each link and keep the U(1) angle.
   - *What is true* [paper]: for a U(1) weight `Σ J_p cos(dθ + φ_p)`, arbitrary phases never raise a Wilson loop (Ginibre). It needs plaquettes that see only the curl `dθ`.
   - *What fails*: at weak coupling a typical background is near a pure gauge with *independent random* axes `n_x`. Then `U = exp(iθ n_x·σ)`, and to second order the action vanishes only at `θ = 0`. The U(1) is broken to Z₂.
   - [computed] one such background on `4³`: cost 7.68(6), 19.51(3), 35.74(4) at `β` = 3, 5, 8, against bounds 3.69, 6.15, 9.84.
   - Smooth axes in some gauge do not help: the contact term of `RM.md` leaves a photon mass of about `β^(-1/2)`, above the scale `1/β` [paper, rough].
   - The centre instead of U(1) gives a Z₂ theory in its ordered phase. Dead as in 4D.
2. **Inequalities valid for all positive loop couplings: dead.** By `EN.md` such a proof would cover adjoint matter. It fails there.
   - [computed] 12 unit adjoint scalars, hopping 1.2, `β = 3`, `4³`: cost 4.37(12), bound 3.69, 5.7 sigma. (First run 5.1 sigma. The planned repeat gave 3.7, short of my rule, so I ran a longer one.) At hopping 2: 3.72(16), undecided.
   - Exact limit [paper]: three loops per site frozen to an orthogonal triple leave Z₂. Its cost on `2³` at `β = 3` is 10.61, bound 7.03 [computed, enumeration].
   - With *one* scalar the cost stays below the bound at the 8 points run. So a proof must use the absence of further loops.
3. **Shift of variables: dead.** The contact term makes the cost grow like `β` times the side [paper, from the identity in `LT.md`].

**Candidate (b), few blocking steps.** From `β = 9·10⁵` to 2 there are 19 doublings in 3D, against `3.5·10⁶` in 4D. The error allowed for an `8³` box is about `6·10⁻⁵` per site (4D, `8⁴`: `7·10⁻⁶`).
But the steps at coupling of order one are the same open problem. And U(1) makes the same 19 steps: its blocked action has a small coefficient and is still a free photon. **A small blocked `β` is not strong coupling** unless the blocked links are close to Haar measure.

**Candidate (c), monopoles without a Higgs field.** A monopole of core `ρ` costs about `β/ρ`. Nothing fixes `ρ`, so it grows to `ρ ~ β`. There the fugacity is of order one and the screening length equals the core size: no dilute gas, no small parameter [paper, rough].

## 5. What it teaches about 4D

| Step in 3D | In 4D |
|---|---|
| spreading a twist costs `π²β/(4L)`, which tends to 0 | `π²β` at every `L`: **this step fails**. For U(1) in 4D the photon phase keeps it there. It must be replaced by the running of `β` with `L`, which U(1) lacks |
| AD | probably still true, and useless |
| neutral states | open in 3D already. **Growth of the coupling does not remove them** |

So the extra room in 3D helps confinement only. The neutral half is equally hard, and 3D U(1) at side `O(β)` is a cheap new kill test for any neutral argument: flux heavy, photon light.

**Do not fund** the lens for the clause. Lemma AD is a self-contained problem. If proved it would be a real 3D result: vortex cost at most `π²β/(4L)` for SU(2) at every coupling. By itself that is not an area law in infinite volume, since the third side is held at `4L`.

## 6. Checks and limits

- `lake env lean` on the file: no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`. No full build.
- `num/twist.rs` agrees with exact 2D sums at six points (not saved to a file); output `pure3d.txt`, `pure4d.txt`, `higgs.txt`, `cond.txt`, `z2.txt`. Only one random background was run. Statistical errors only.
- One keyword search found no inequality between SU(2) and U(1) vortex costs. For groups with a central U(1), 3D confinement (at least logarithmic) is known: [2602.00436](https://arxiv.org/abs/2602.00436) (search summary only). SU(2) has no central U(1).
