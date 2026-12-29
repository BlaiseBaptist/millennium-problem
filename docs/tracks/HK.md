# Track HK: the chain inside the heat-kernel family

**The mass gap is not proved.** Labels: [Lean], [paper], [computed], [guess].

## Verdict

1. **The reduction works** [Lean]. T3 follows from two open statements: `HeatStep`, a step inside one family with one coupling, and `FirstStep`, Wilson against the heat kernel on one box.
2. **`FirstStep` is not a detail.** Given `HeatStep`, it is *equivalent* to T3 [Lean]. All that concerns the Wilson theory has moved there. `HeatStep` alone gives a seed for the heat-kernel theory only.
3. **Task 2 is dead.** The semigroup, positive characters and exact subdivision all hold for U(1), and there the step is false at weak coupling, by a closed form. I stopped at this kill. No lemma survived, so Task 3 was not run.

Files: `YangMills/TrackHK/{Heat,Main}.lean`, `num/villain.rs`, `num/villain.txt`.

## 1. The statements

`hk t = Σ_n (n+1) e^{-t n(n+2)/2} χ_n`, about `(θ/sin θ) e^{-θ²/2t}` near the identity, so the width is `1/t - 1/3` for small `t` [paper]. `F(t, L)` is its defect.

**Schedule.** `t = 1/k → t' = 1/k'` with `Λ(k') = Λ(k) - log 2`, `Λ(k) = c₀ k - (51/121) log(1+k) + M log(k/(1+k))`. It is a function of `t` alone; no `β` enters. The margin of a step is exactly the slack it uses (`margin_eq`),
about `M log 2/(c₀ k²)` at weak coupling. `rem t` is the number of steps left before `t = 2.7`.

- **`HeatStep M δ L₀`, open:** for `0 < t < 2.7` and `m < rem t`: `F(t, 2^(m+1) L₀) ≤ max(F(t', 2^m L₀), δ)`.
- **`FirstStep c j`, open:** for large `β`, with `t₀ = 1/(β+c)`, `B = 2^(rem t₀) L₀`: `D(Wilson β, 2^j B) ≤ max(F(t₀, B), δ)`. The shift `c ≥ 0` and the `j` free doublings are arbitrary and cost a constant factor in the box.

| Theorem [Lean] | Says |
|---|---|
| `su2ScalingSeed_of_heatStep` | `HeatStep` and `FirstStep` give T3, for `M > 0`, `L₀ ≥ 1024`, `10⁻³ ≤ δ ≤ 0.0385` |
| `two_pow_rem_le` | `2^rem ≤ K ξ(β)`, explicit `K`, with the two-loop factor |
| `hk_end` | `t ≥ 2.7`: defect at most `10⁻³` on every `L ≥ 1024`. Track CN's gauge fixing, from the drop of the weight instead of its curvature |
| `seed_iff_firstStep` | given `HeatStep`: T3 ⟺ `FirstStep c j` for some `j` |
| `passes_iff_diagonal` | the steps with `m + 1 = rem t` alone say exactly that every heat kernel passes at its box |
| `hk_conv`, `hk_four`, `skeleton` | the semigroup; exact subdivision in 4D (section 3) |
| `stepAt_transfer` | a step passes to a pair of weights at distance `ε` in `log` if there is room `3264 L⁴ ε` |
| `fails_of_noSeed`, `z2_fails` | no seed: in every family that passes at its end, the step or the first step fails. ℤ₂ at every `β ≥ 1` |

Axioms: `propext`, `Classical.choice`, `Quot.sound`; no `sorry`. Positivity of `hk t` for small `t` is classical; it is not proved in Lean. The theorems do not use it, but without it `log Z` has no meaning.

## 2. Against `TunedStep`

- **I can show neither implication.** By `stepAt_transfer`, going from one to the other at `L = 1024` with a loss of 0.01 needs the weights to agree to about `3·10⁻¹⁸`. CN.md has `0.014`.
- **Gained.** One explicit weight per coupling; one function `F` of two variables; no `β`; no tuning on the output, no cap on the power. At strong coupling `t' ≈ 2^(1/M) t`, and tubes give `F ~ L³ e^(-6tL)`, so for `M > 1` the
  step has the right sign there also without `δ` on large boxes [paper]. For `TunedStep` that fails (RT.md).
- **Lost.** `TunedStep` gives T3 alone, `HeatStep` does not. The reduction to one coupling is put in by hand: nothing says that the true flow stays in the family. At `N = ∞` (LN.md) that is a theorem about the true theory, and the length is then a known
  function of the coupling. Here `F` is as unknown as before.
- **`FirstStep` at weak coupling** has the right sign for every `c ≥ 0` to leading order: by TD.md's constants the heat kernel at `t = 1/(β+c)` has the longer length, by `c₀(c + 1/12)` in the logarithm [paper]. In the infrared it is universality of two lattice actions, for which no method is known.
- A published existence theorem for the heat-kernel action would remove `FirstStep`. I did not look for one.

## 3. What the semigroup gives in four dimensions

**Subdivision** [Lean, `skeleton`]. The coarse theory with `hk(4t)` is exactly the fine theory with `hk(t)` on the fine plaquettes inside coarse plaquettes, and weight 1 (time `∞`) on all others. In 2D there are no others, so `D(t, 2L) = D(4t, L)`. In 4D
one quarter of the fine plaquettes is there and three quarters are missing. So the step compares two points of one fine lattice: all times `t`, against times `(t'/4, ∞)`.

**Exact derivatives** [paper]. `C_p` is the Casimir `n(n+2)`, meaning `-Δh/h` at `U_p`, and `E_p = ∇ log h(U_p)`.
- `d log Z/dt = -½ Σ_p ⟨C_p⟩ = -⅛ Σ_links Σ_(p≠q at the link) ⟨E_p · E_q⟩`. The second form is one integration by parts per link.
- `dF/dt = -½ Σ_p (⟨C_p⟩_half - ⟨C_p⟩_full)`. A path in the times has the same formula with `ṫ_p` inside. This is IP.md's slope, with the same difference of two boxes.
- There is no derivative in `log L`: on a lattice the only change of `L` is the path above.

None of this has a sign by itself, and all of it holds word for word for U(1).

## 4. The kill: U(1) with its heat kernel

Without monopoles everything is Gaussian. With `V` the volume of the box and `A` the area of a plane:

`log Z₀ = (3/2)(V+1) log(2π/t) + ½ log V - log det'(-Δ) + Σ_planes log θ₃(2π²V/(A²t))`, `θ₃(x) = Σ_n e^(-x n²)`.

Monopoles change `log Z` by order `V e^(-π²/t)`. The flux terms do not depend on `L`. So

`F(t, 2L) - F(t', L) = (3/2) log(t'/t) + [h(2L) - h(L)] + (exponentially small)`, `h(2L) - h(L) ≈ -9.9/L²`.

The first term is positive for **every** schedule with `t' > t`. The step fails for `5.1/√t < L ≪ e^(π²/4t)` (at `M = 0`, leading order), a window inside the range of the chain. There both sides are far above `δ`.

[computed, `villain.rs`; criteria in its header] The closed form agrees with the exact value on the box `2×1×1×1`. With SU(2)'s schedule:

| `t` | first failing `L` in the list, `M = 0` | `M = 5` | excess at `L = 48`, `M = 0` / `5` | `5.1/√t` |
|---|---|---|---|---|
| 0.35 | 10 | 10 | 0.144 / 0.119 | 8.6 |
| 0.25 | 12 | 12 | 0.099 / 0.089 | 10.2 |
| 0.1 | 20 | 20 | 0.035 / 0.035 | 16.1 |
| 0.02 | 40 | 40 | 0.0035 / 0.0035 | 36.1 |

At `t = 0.5`, `M = 5` the monopole criterion was missed at the first failure, so that row is not counted. My prediction that `M = 5` fails earlier was wrong: slack makes `t'` smaller.

**Which term differs for SU(2)** [paper]. The cost `(3/2) log(t'/t) ≈ 0.386 t` is the same number, and the `1/L²` term has the same sign. SU(2) has one more term, `t [c₁(2L) - c₁(L)] → -0.386 t`: the vacuum polarization, from the commutator in the plaquette. It
cancels the cost, and the slack decides. For U(1) it is exactly zero. So a proof must produce this term with its size. It is the sum of two parts of opposite sign (`11/3 = 4 - 1/3`), and a comparison of diamagnetic
type sees only the part with the wrong sign [guess].

**What dies.** Any sign for `F(t, 2L) - F(t', L)`, for the slope, or for its integral along a path, that rests on the semigroup, positive characters, the bridge, reflection positivity or the lattice. Conditioning the fine theory on the coarse links is of
this kind. What remains is the commutator term at `t` of order one, on all boxes: the open problem itself.

## Not done

Positivity of `hk` in Lean; the U(1) formula in Lean; the port to the published couplings (`TunedAlong.lean`); any simulation of `HeatStep` for SU(2). GS.md and NM.md support it only indirectly.

## Credit

Reduction and step count: Tracks TD, RT. End of the chain: Tracks C, CN, ES. Exact end point: Track IP. Fixed-box constants: Track OS.
