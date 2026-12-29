# Long monopole lines are rare on tori with unequal sides

**The mass gap is not proved.** This is the analytic half of `ClassBridge` (`FluxBridge.md`, section 0). `ClassBridge` itself is proved in `BridgeOperatorProof.lean`. Labels: [Lean] checked, [paper] argued here only.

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

## 3. Follow-ups [Lean]

- `powerRare_of_good` (`FluxRareMoreCore.lean`): `PowerRare` for every measurable set that contains the good configurations, on families with even periods. `powerRare_sameMag`: the case of `FluxBridge.SameMag`, along any axis, with the same
  radii as the bound for `badW`.
- `Signed.powerRare_sameMag` (`FluxRareMoreSigned.lean`): the same for any `FluxCover`, with `BridgeSigned.SameMag` of `FluxBridgeSigned.lean`.
- `twisted_of_abs_char` (`FluxRareMoreDivide.lean`): `CoverSeed.Twisted` for any finite abelian `A`. The error is `2 |A|⁶ δ + e`, the condition is `(6 |A|⁶ + 1) δ ≤ 1/2`. Also `W ≤ 2 |A|⁶ δ Z 0`.
- `FluxRareMoreCochain.lean`: cochains with signs on tori with unequal sides, with `box_exact` and `torus_exact`.
- `FluxRareMoreSlice.lean`: `mag`, `ele` and `exists_flux` with signs, for any time axis. The step `st` contains the sign of the time axis. `ele` is the value that all fillings give, so `ele_neg` holds for all cochains.
- `FluxRareMoreCover.lean`: any `FluxCover`, unequal sides. `near_kernel`: a plaquette of a lift that is not near the kernel is large. `lines_big`: the central elements close up around a cube without large plaquettes near it.
  `mem_class_iff`: a good configuration is in `classSet κ r φ` exactly when `mag` of one slice and the sum of `ele` over the steps are `φ`. The electric part has the sign `ts a {k}`: `1` if the time axis comes before the space axis, else `-1`.

## 4. Not done

- Trace formulas for general `A` (`BridgeOperator*.lean`), and the assembly of `ClassBridge`.
- Not run: `lake build`, `check.sh`. Each file was checked alone with `LEAN_NUM_THREADS=2`: no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`.

**For the integrator:** import `MassGap.FluxRare`, `MassGap.FluxRareDivide`, `MassGap.FluxRareMoreCore`, `MassGap.FluxRareMoreDivide`, `MassGap.FluxRareMoreCover` (it imports `FluxRareMoreSlice` and `FluxRareMoreCochain`). `MassGap.FluxRareMoreSigned` needs `FluxBridgeSigned`. `FluxRareMoreCore` needs
`FluxBridgeStep`, `FluxRareMoreCover` needs `FluxBridgeLift` and `CoverSeedReferee`. Audit `YangMills.FluxRare.rare_lines`, `good_rare`, `weight_le`, `twisted_of_abs`, `powerRare_of_good`, `powerRare_sameMag`, `twisted_of_abs_char`,
`Signed.exists_flux`, `Signed.powerRare_sameMag`, `Lift.lines_big`, `Lift.mem_class_iff`.
