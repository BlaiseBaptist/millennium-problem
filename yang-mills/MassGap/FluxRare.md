# Long monopole lines are rare on tori with unequal sides

**The mass gap is not proved.** This is the analytic half of `ClassBridge` (`FluxBridge.md`, section 0). `ClassBridge` itself is still not proved. Labels: [Lean] checked, [paper] argued here only.

## 1. Results [Lean]

- `good_rare` (`FluxRare.lean`): the clause of `FluxBridge.md`, word for word. For a family with `WilsonRegularity` and any `t > 0`, there are radii `ρ₁ ρ₂ ρ₃ ρ₅ : ℕ → ℕ` such that for every power `K` and every `η > 0`, for all large `N` and
  **all** half sides `s i` between `D` and `(P/2) D`: all radii are below the sides, and `badW · D^K ≤ η · Z`. The radii do not depend on `K`. In `good_rare_uniform` they do not depend on the period either.
- `rare_lines`: the basic bound. For each `k` and `c` there is one number `M`. Except with probability `D^(-k)`, chains of large plaquettes with steps at most `ℓ` end within `ℓ M`, for all `ℓ ≤ c (log₂ D)²`. All sides are even and at most `P D`.
- `rare_long`: chains of neighbours longer than `(log₂ D)²`, near large plaquettes.
- `twisted_of_abs` (`FluxRareDivide.lean`): `Twisted` with error `128 δ + e`, and `W ≤ 128 δ Z 0`, from trace formulas with the absolute error `W ≤ δ T`, `δ ≤ 1/2000`.
  The hypothesis `W0` of `FluxBridge.md` was not needed and is left out.
- `class_le`, `zero_ge`, `weight_le`: `Z φ ≤ Z 0 + 6 W` and `T ≤ |A|⁶ Z 0 + (6 |A|⁶ + 1) W`, for fluxes in any finite abelian group `A` and complex coefficients of norm at most 1.

## 2. Why it works

- The bound on the free energy per site was already there: `large_field_all` is uniform in all even sides.
- Each step of a chain costs one large plaquette, that is, a fixed power of `1/D`. The number of places for the next step is only a power of `log D`. So a fixed number of steps beats a given power of `D`.
- The estimate is uniform in the sides. So no sum over side lengths is needed.
- For radii that do not depend on `K`, `M = log₂ (log₂ D)²` is used. It tends to infinity, and `653 M⁴ ≤ (log₂ D)²` for large `N`.

## 3. Other covers

`FluxRare.lean` uses no cover: any gauge group, any `t > 0`. For a finite central cover one still needs that small plaquettes have lifts near the kernel, and that six of them close up around a cube. `FluxBridgeLift.lean` treats the double cover. For
general covers I did not write it on unequal tori. For general covers `twisted_of_abs` has no counterpart yet, but `weight_le` is its main step.

## 4. Not done

- `PowerRare` for the set `G` of `FluxBridge.md`. It should follow from `good_rare` on the cube [paper].
- Not run: `lake build`, `check.sh`. Each file was checked alone with `LEAN_NUM_THREADS=2`: no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`.
- `FluxRare.lean` imports `FluxBridgeGood.lean`, which imports `FluxBridgeTame.lean` and `FluxBridgeCochain.lean`. It must be landed with or after them.

**For the integrator:** import `MassGap.FluxRare`, `MassGap.FluxRareDivide`. Audit `YangMills.FluxRare.rare_lines`, `good_rare`, `weight_le`, `twisted_of_abs`.
