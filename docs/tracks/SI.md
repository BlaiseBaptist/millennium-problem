# Track SI: search by computer for a separating inequality

2026-12-28. Labels: [computed], [paper] argued here, [read] in our notes, [guess]. **The mass gap is not proved.** No Lean was written, because nothing survived that needs it.

## 1. Verdict: dead, a clean negative

**In a class of 177,976 inequalities, none separates, matters and is new.** [computed]

- Many inequalities separate SU(2) from U(1). Most of them count generators or measure disorder. They say nothing about descent.
- In the hierarchical model 59 pass every test fixed in advance. An added test leaves two, and both contain the drop `D(L) - D(2L)` itself. The clearer one says: **one doubling lowers the coupling by at least a fixed amount.** That is the unknown factor of
  `AN.md` section 2, and `NFP` of `BH.md` in other units. The search found the question again, not a handle on it.
- On real 4D tori of the size a minute allows, lattice effects decide the sign of the drop. No inequality fitted there can speak about the infrared.

## 2. What was computed

Ranges, features, classes and criteria were fixed first, in `YangMills/TrackSI/num/plan.txt`.

| Platform | Systems | Scales |
|---|---|---|
| **H**, exact | hierarchical recursion of `BE.md`, block factor 2 and 3, `β` = 1 to 24. `D` is the defect of the 2D torus with the blocked weight | `n, n+1, n+2` |
| **S**, exact | a square times time, transfer matrix in the character basis | time only |
| **T**, Monte Carlo | 4D tori in the shape of the clause, `β` up to 4, loops of `EN.md` with hopping 1, 4, 16 | `L = 1/2, 1` |

Theories: SU(2) with Wilson and heat-kernel weight; U(1); Z2; SU(2) in 5D; a very nonlinear action; U(1)³. Features: `D(L)`, `D(2L)`, drop, `β ∂D/∂β` at both scales, `-log` of the fundamental and adjoint plaquette, action variance, `β`; in H also
`D(4L)` and the twist cost, in S the spectral ratio. Classes: small integer combinations of up to three features or their logarithms (this contains monomials), the drop times a monomial, and every triple with real coefficients.

**Left out, with reasons.** 2+1 dimensions: U(1) is expected to confine there too, so a separator would not concern descent [paper, from memory]. Theta graphs and ladders: like S, a fixed slice has a gap for every group. Loops at finite hopping in H: the recursion does not close; the
limit of large hopping is the U(1) row (`EN.md`).

**Checks** [computed]. The simulation agrees with exact 2D tori for SU(2), U(1), Z2 and the heat kernel, within 1.8 errors. For U(1) at large `β`, `D = (3/2) log(2πβ) + C(L)` exactly to leading order. At `β = 4` it gives 10.50 and 12.50; the simulation gives 10.40(2) and
12.89(26). The `1/β` correction explains the first difference.

## 3. Counts

| | H | S | T |
|---|---|---|---|
| tried | 79,133 | 57,936 | 40,907 |
| separate on the training half | 7,020 | 8,538 | 2,086 |
| also on the held-out half | 6,968 | 7,893 | 1,605 |
| placebo: Wilson against heat kernel, both SU(2), training half | 0 | 453 | 36 |
| pass every later test of the plan | 59 | (2,662) | 0 |
| of these, not descent in other words by the rule of the plan | 46 | (2,086) | 0 |
| left after the added test | **2, both contain the drop** | - | 0 |

- **S is void for descent.** The slice is fixed, so the drop is positive for every theory, U(1) included. The numbers in brackets mean nothing. This holds for every small system with a fixed slice.
- **False discovery.** The held-out half removes little, because the points lie on smooth curves; the real sample is about 64 orbits, not 1,269 points. The placebo in H is weak for the same reason: the two families overlap. So the strength comes from the kill tests, not from the statistics.
- 128 integer combinations separate in both H and T, each with its own constant. All use `β`, the plaquettes or the variance, that is, local disorder.

## 4. Why the 46 fell

All combine the bare `β` with a blocked quantity: 26 directly, 20 through `C = β² Var` or `β ∂D/∂β` (list in `search.txt`). An example is `(β A)² ≥ c · β ∂D/∂β`, with `A` the adjoint disorder. This compares the start with the present scale, so it records drops that *already* happened. It says nothing about the next one.

**Added test (after seeing the results): the swap.** Take the blocked SU(2) weight at step `n` and let the next step be five-dimensional. This is a legitimate SU(2) theory in 5D. All quantities at one scale are the same, and the drop is negative in 82 of 83 cases. 57 of the 59 accept such
a point. In general [paper]: **no inequality at one scale can imply descent in the model, since the weight does not know the next step.** On a real lattice an inequality at one scale has to use more than the blocked plaquette weight.

The two that remain, for each doubling (block factor 3 included):

    β · drop / (β ∂D/∂β) ≥ 0.057          drop · C / (β ∂D/∂β)² ≥ 0.013     (C = action variance)

The first is the shift of the bare coupling, to first order.

| Shift in H [computed] | SU(2) | U(1) | SU(2), 5D | nonlinear |
|---|---|---|---|---|
| range | 0.11 to 0.34 | -0.002 to 0.000 | -16 to -1.4 | -0.34 to 0.13 |

Asymptotic freedom needs 0.258 per doubling [read, `BE.md`]. In the model a bound of this kind is already a theorem: `coup_step`, `hier_nfp`.

## 5. The survivor on the real torus

**Statement.** For the Wilson weight there are `L₀`, `c > 0` with coupling shift at least `c` for each doubling from `L₀` on, while `D > 0.05`. Then `β / c` doublings reach strong coupling, up to the first-order approximation in the shift. This gives a seed at each coupling. The clause
also needs the right rate. This is the step inequality of Tracks OS, TD and BH. **I do not put it forward as a new conjecture.**

**It cannot be tested in a minute:**

- `L = 1/2 → 1`: false for SU(2). The drop is negative or zero at 21 of 26 points, and the shift falls to -6 at `β = 4` [computed]. U(1) and the loops at hopping 16 do the same.
- `L = 1 → 2`, `2 → 4`, `4 → 8`: **U(1) passes.** Its shift from lattice effects is `1.55 β`, `0.73 β`, `0.12 β` [computed from the exact constants, leading order in `1/β`]. It falls below 0.057 only at `L = 8 → 16`, and there only for `β < 2.1`. That
  step needs the torus `64⁴`.

So tests of this inequality on tori below `64⁴` do not have a working U(1) control. **This is the reusable result:** at small `L`, compare with the free-field constants `C(L)`, or do not call a drop evidence.

## 6. Kill tests

| Test | Shift inequality |
|---|---|
| U(1), SU(2) in 5D, nonlinear action | violated in H [computed] |
| Z2, large `β` | the drop is zero; the shift is 0/0, and the form `drop ≥ c · ∂D/∂β` holds trivially. It must be combined with `D ≤ U` as in `BH.md` |
| Loops at large hopping | by the limit to U(1) [paper]. Not seen on the tori used |
| Conformal window, stacked theories, field `W` | not computed. A plateau violates it by definition [paper] |

It fails where it should because it *is* the conclusion. No step of a proof is behind it.

## 7. Limits

- The class is small: three features, small coefficients. Nonlocal quantities, for example loops of several sizes or the Hessian of the blocked action, were not tried.
- In H, "`D`" is a 2D stand-in, and the recursion is not the lattice theory.
- T: the first coupling grid was too coarse at the transitions, changing `D(1)` of U(1) from 2.5 to 11.3 at `β = 1.6`; the finer grid is used. The nonlinear runs show hysteresis (negative `D(1)`) and were discarded, so that test is empty in T. The 5D runs are rough. The Z2 run was replaced by the exact limit `3 log 2`.
- In T the loops at hopping 1 and 4 were used only to test the implication to descent, not as theories that must be rejected.

**Do not fund this lens further** with small systems. Files: `YangMills/TrackSI/num/`: `plan.txt`, `si.rs` (H, S, search), `tori.rs`, `run.sh`, `u1weak.py`, outputs `search.txt`, `*.csv`, `check2d.txt`, `u1weak.txt`. No literature was searched.
