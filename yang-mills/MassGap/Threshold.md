# How far can the threshold of the box test be raised?

**The mass gap is not proved.** Labels: [Lean] checked, [paper] a sketch, [numerics] a short script, not rigorous, [guess].

## 1. Answer

- **A gain of a factor of four is impossible** with the properties that the descent uses [Lean]. There is a function that satisfies `Near` and `Twisted` without any error, has a defect of at most `0.19` on `L × (2L)³` for every `L ≥ 4096`, and never decays.
- Its defect tends to about `0.1661` [numerics]. So the best threshold satisfies `0.0594 ≤ θ* ≤ 0.1661`. The left end is what the present recursion gives for large `L` [paper]. **The exact value of `θ*` is not known.**
- At most a factor of `3.3` is open. In physical size this is at most a quarter (section 4).
- There is no new clause. `Seed` with `0.05` stays as it is. Going to `0.059` was not formalized: it is not worth a change.

## 2. The obstruction

A free field on a torus with the sides `2a, 2b, 2c, 2d`, antiperiodic in all four directions. Take only momenta with four positive components. `W a b c d` is the product of `2 Σ (1 - cos p)` over these momenta.

- It is symmetric in the four sides. In each direction it is a trace: `∏ 2 cosh(t E)` over the spatial modes, that is, a sum of `t`-th powers of positive numbers, each with weight one (`W_spec` [Lean]).
- The defect is `Σ φ(exp(-2 t E))` over the modes, with `φ(r) = 2 log(1+r) - log(1+r²)` (`defect_eq` [Lean]).
- The field has no mass, so `t E` does not change with the scale. The defect stays between `0.12` and `0.19` (`W_defect_ge` for `s ≥ 1`, `W_defect_le` for `s ≥ 4096` [Lean]).
- For any finite `A`, give all flux classes the value `W / |A|³`. This satisfies `Twisted` with `ε = 0` (`twisted_W` [Lean]).

This bound is lower than `log 2`. It is not a statement about Yang-Mills: `W` is not the partition function of a gauge theory. `Bridge` also says that `Z` comes from the blocks of the Wilson family.
The descent does not use this; the proof uses it only at the end, to pass from `Z` to the blocks. A larger threshold needs a property that `W` does not have.

| Lean, namespace `YangMills.Threshold` | Content |
| --- | --- |
| `near_W`, `twisted_W` (`ThresholdModel.lean`) | the properties hold without error |
| `no_threshold` (`ThresholdLimit.lean`) | for every `A` one `Z` with `Twisted`, `Near`, defect `≤ 0.19` for `L ≥ 4096`, and `≥ 0.12` for all `L ≥ 1` |
| `descent_false` | the statement of `FluxSeed.defect_le` with `θ ≥ 0.19` is false, for `ε = 0`, any least size, any rate `r > 0` and any constant `K` |

## 3. The recursion

- One step from `s` to `s + 1` multiplies `log ρ` by `1 + 1/s` and adds `C(ρ)/s` for each of the three sides. It closes if `-log ρ > 3 C(ρ)`, with
  `C(ρ) = ((1+ρ)(1+ρ²) log(1+ρ) - (1+ρ) ρ² log ρ) / (ρ(1-ρ))`. Equality is at `ρ = 0.03064`, `φ(ρ) = 0.0594` [paper, numerics]. So `0.05` is already near the end of this method.
- Doubling all sides at once is worse. Each side doubles the defect, so `ρ` becomes about `(8ρ)²`. This closes for `ρ < 1/64`, a defect of about `0.03` [paper, leading order].
- More starting boxes or other shapes do not avoid the obstruction: `W` satisfies the properties for all sides. Any valid test must reject `W` at every size.

## 4. Other shapes

Test on `T × (bT)³`, so the largest torus has the sides `2T` or `bT`. No threshold above the defect of `W` for that shape can work. The table gives this limit, and the size at which a free gas of one particle of mass `m` reaches it [numerics].

| `b` | limit for the threshold | `m T` at the limit | `m ×` largest side |
| --- | --- | --- | --- |
| 1 | 0.0088 | 5.83 | 11.7 |
| 1.5 | 0.058 | 4.71 | 9.4 |
| **2** | **0.166** | **4.43** | **8.9** |
| 2.5 | 0.342 | 4.35 | 10.9 |
| 3 | 0.602 | 4.32 | 13.0 |
| 4 | 1.438 | 4.31 | 17.3 |

Of these shapes, `b = 2` needs the smallest largest side. These are limits, not proved tests. The present clause, with `T = 2L`:

| threshold | `m L`, 1 state | 3 states | 8 states |
| --- | --- | --- | --- |
| 0.05 (now) | 2.99 | 3.67 | 4.26 |
| 0.166 (cannot be exceeded) | 2.21 | 2.93 | 3.54 |

**Grover, arXiv 2611.07400, equation (14).** The test is one ratio of cubes, `Z(2L)/Z(L)^16 ≥ 1 - 1/450` in four dimensions. It is the product of four purities, with the powers 8, 4, 2, 1. The last one is our test. The free gas passes at `m T = 11.3`, against `5.99` for
our clause, with the same largest torus. With the best threshold that `W` allows (`0.433`) the cube test would still need `m T = 5.18`, more than the `4.43` of our shape [numerics]. That paper says that its constants are not optimal.

## 5. What could help

A property of the Wilson family that `W` does not have. Candidates [guess]: inequalities for traces with insertions, or a bound that excludes a massless field directly. Raising the threshold alone does not make the clause much easier.

## 6. Checks

Both files with `lake env lean`, under 10 seconds each. No `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`. Not run: full `lake build`, `check.sh`.
**For the integrator:** import `MassGap.ThresholdModel`, `MassGap.ThresholdLimit`. Audit `twisted_W`, `near_W`, `no_threshold`, `descent_false`.
