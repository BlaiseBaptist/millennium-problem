# Track F: Migdal–Kadanoff / Tomboulis

Status: the recursion and its flow are done for SU(2) and U(1). T2 is NOT proved. The comparison that would give it is open.

## Proved (axioms: propext, Classical.choice, Quot.sound)

| Statement | Where |
|---|---|
| `mkFlow_log_le`: `d ≤ 4`, `b ≥ 2`, any positive continuous weight on a compact group with `Curv T f κ`: `abs (log f_(n+1)) ≤ q^(n+1) κ π²`, `q = 1 - exp(-2b²κπ²)` | `MK.lean` |
| `Curv.mkFlow_basin`: any `d`; basin `(2π² b^(2(d-2))/b²) κ ≤ q < 1` | `MK.lean` |
| `su2_flows_to_strong_coupling`, `u1_flows_to_strong_coupling`: Wilson weights, every `β ≥ 0`, `κ = β` | `Groups.lean` |
| `coef_mkStep`: `c_n(new) = c_n(f^ζ)^(b²)` for SU(2) class functions (from the character product formula) | `Characters.lean` |
| `su2_coef_mem`: `0 ≤ c_k < 1` along the flow, `k ≥ 1`, every `d` | `Positivity.lean` |
| `su2_coef_tendsto_zero`: `c_k → 0`, `d ≤ 4`, every `β ≥ 0` | `Positivity.lean` |
| `raw_step_mono`: the unnormalized step is monotone in the coefficients | `Positivity.lean` |
| `normalized_step_not_monotone`: the normalized step is NOT monotone (`b = 2`, `ζ = 4`; raising spin 1 from 1/10 to 3/10 lowers spin 1/2) | `NotMonotone.lean` |
| `bond_move_upper`: powers `a_p` averaging to 1 over translations do not decrease `Z` | `BondMove.lean` |
| `su2AllCouplings_of_comparison`: `DecimationComparison su2 b → T2` | `Comparison.lean` |
| `u1_seed_of_comparison`: the same for U(1) | `Comparison.lean` |
| `comparison_of`: a defect `≤ 1/20 - ε` at infinitely many block scales gives the comparison back | `Comparison.lean` |
| `u1_twistComparison_false_of`: a U(1) Coulomb phase refutes `TwistComparison u1` | `Comparison.lean` |
| `implicit_function_gap`: the inference in Tomboulis's Appendix C is invalid | `Comparison.lean` |

Mechanism of the flow proof: a lower bound `-κ s²` on second differences of `log f` along conjugates of
a one-parameter subgroup. The power `ζ` multiplies `κ` by `ζ`; `b²` convolutions divide it by `b²`.
`ζ = b²` at `d = 4`, and Jensen with mean-zero second differences gives the strict factor `q`.

## Assumes

- `su2AllCouplings_of_comparison`: `DecimationComparison`, open.
- `u1_twistComparison_false_of`: `coulomb`, the U(1) Coulomb phase on tori `bⁿM`. Guth and
  Fröhlich–Spencer prove a Coulomb phase; Ito–Seiler Theorem 2.2(2) states the torus form for
  `L₃L₄ → ∞`, not for these tori. Not checked for this exact form.

## The missing inequality

`DecimationComparison`: for each `β` and infinitely many `n`,
`defect(β, 256bⁿ) ≤ defect(decimated weight after n steps, 256) + 1/20`.
Since the decimated defect tends to 0, this is about as strong as the seed at those scales. The flow
adds no information to it. `TwistComparison` is Tomboulis (5.22) at `r = 1`:
`Z⁻/Z` decimated `≤ Z⁻/Z` true. Neither implies the other here.

## Where arXiv:0707.2179 fails (read with arXiv:0901.4246 and arXiv:0803.3019)

1. `Z` and `Z⁺` each get their own interpolation parameter `α(t)`, `α⁺(t)`. The argument needs a common
   one, `α(t*) = α⁺(t*)` (5.14). Appendix C gets it from the implicit function theorem with
   `∂Ψ/∂t ≠ 0`, which gives a branch near `λ = 0` only, not up to `λ = 1`.
2. To keep `α` away from 1 he takes `r < 1`. Ito–Seiler report numerically (`r = 0.9`) that weak coupling
   then flows to the weak coupling fixed point. Not formalized here.
3. At `r = 1` the conclusion would hold for U(1) too, against the Coulomb phase.

## Literature

Flow theorem: Ito, PRL 55 (1985) 558; Müller–Schiemann, CMP 97 (1985) 605, LMP 15 (1988) 289. Only
abstracts and citations were available, so our proof has not been compared with theirs. The abstract of
CMP 97 as printed says `d < 4`; Ito–Seiler state the theorem for `D ≤ 4`.

## Unfinished

- The exact two-dimensional integration after bond moving, so Tomboulis III.1 is only half proved.
- Checking hypothesis `ha` of `bond_move_upper` for the Kadanoff powers.
- Coefficient statements are for SU(2) only; for U(1) the flow is proved for the weight itself.

## Next lemma

A bound on the twisted ratio (or the defect) that uses a property U(1) lacks. Without one, more work on
the recursion cannot help T2.
