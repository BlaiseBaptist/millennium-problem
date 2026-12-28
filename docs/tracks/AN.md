# Track AN: exact identities from the trace anomaly

2026-12-28. Labels: [Lean], [paper] (argued here, not formalized), [computed], [read] (in our notes), [guess]. **The mass gap is not proved.**

## 1. Verdict: dead

**No identity of this kind plus one sign excludes a plateau.** Two reasons, each enough.

1. **First fatal kill: U(1) at weak coupling.** It is a pure gauge theory with one parameter and no matter, and it obeys the same identity. It has a plateau, and there the difference of the mean actions is
   strictly positive [paper]. So "nothing else can compensate" is false. Z2 and SU(2) in 5D also have one parameter and no matter. The hoped-for reason, a second parameter in the identity, is absent in these three.
2. **A model with everything except the conclusion** [Lean]. It has one parameter, all the symmetry and trace properties the descent uses, the exact identity, a nonnegative mean action, and a strict sign on every pair of tori
   at every coupling. Its defect is at least 0.12 at every size.

## 2. Where the idea breaks

The identity is a derivative in `β` at a **fixed box**: `∂_β D(β, L) = 16 L⁴ plaqDiff(L, β)` (Track I, every group [Lean]). The clause is about a change of the **box** at fixed `β`. The link between the two is
`L ∂_L D = -(dβ/d log a) · ∂_β D`, up to sign convention and lattice errors. The factor `dβ/d log a` is not an identity. It is the running itself.

The exact lattice form has no approximation. For every group and `0 ≤ β' ≤ β`, if `D(β, L') = D(β', L)`, then [Lean, `drop_eq`]

    D(β, L) - D(β, L') = ∫ from β' to β of 16 L⁴ plaqDiff(L, t) dt.

Such a `β'` exists whenever the defect does not grow from `L` to `L'`, `L' ≥ 2` [Lean, `exists_matched`]. So **drop = coupling shift times action excess**. A sign of the excess says nothing about the shift. A plateau needs only one of the two
factors to vanish:

- **U(1): the shift vanishes, the excess does not.** With the sums over electric and magnetic flux, the plateau value depends on `β` as `(3/2) log β + const` at weak coupling. So `16 L⁴ plaqDiff → 3/(2β) > 0` at every
  large `L`. The flux sums give the coefficient 1.4939 at stiffness 1 and 1.5000 from 2 on [computed]; Track OS has 1.44(5) at `L = 2` by Monte Carlo [read]. The statement "a plateau means that the
  mean action difference vanishes" is therefore false as it stands.
- **An infrared fixed point: both vanish** as the box grows, with any strict sign kept. That is the model in section 3.

**Virial theorem for the lowest state.** In the continuum `E + L dE/dL` is the expectation of the trace of the stress tensor, that is, the beta function times the action of the state [paper]. For `E = c/L` it is zero. In U(1) a unit of
electric flux has `E = 1/(2βL)` up to renormalization. Here `E L` is exactly constant, while its action differs from the vacuum: `∂_β E = -1/(2β²L)`. No contradiction arises, because the beta function is zero. To exclude `c/L` one needs
that the product stays away from zero, which is the statement to be proved.

**Other sources of a sign.** Convexity gives `Var ≥ 0`, but the defect needs `2 Var(short) - Var(long)`, which has no sign (`trace_sign_neg`, `trace_sign_pos`, Track IP [read]). Integration by parts on the links relates the mean action to
the mean square force; it holds on every torus and for U(1) as well, so differences again carry no information on the shift [paper].

## 3. The model [Lean]

`Zb β a b c d = ∏ 2 (e₁ + β e₂)/(1 + 3β)` over the momenta of a torus. `e₁`, `e₂` are the symmetric functions of the four numbers `1 - cos p`. At `β = 0` it is the field `W` of `Threshold.md`.

| Theorem (`MassGap/AnomalyModel.lean`, namespace `YangMills.Anomaly`) | Content, for every `β ≥ 0` |
|---|---|
| `near_Zb` | symmetric in the four sides, a trace in each direction, no error |
| `hasDerivAt_log`, `act_nonneg`, `act_antitone` | `∂_β log Z = -` mean action; it is `≥ 0` and falls in `β` |
| `excess_pos` | `∂_β D` = action of the long torus minus twice that of the short one, and this is `> 0`, for all sides |
| `energy_strictAnti` | every one-particle energy falls strictly in `β`: a strict virial sign for each state |
| `lowest_le` | the lowest energy is at most `1.37/s` on the cross-section `(4s)³` |
| `Zb_defect_ge` | the defect on `2s × (4s)³` is at least `0.12`, every `s ≥ 1` |
| `identity_and_sign_not_enough` | the no-go: all of this together |

It even runs at one scale before it stops [computed]. The excess is `∂_β D`; the last column shows how it dies on the plateau.

| `β` | `D` at `s` = 1, 2, 4, 8, 16, 32 | excess at `s` = 8, 16, 32 |
|---|---|---|
| 0 | 0.376, 0.245, 0.180, 0.169, 0.167, 0.166 | 0.0096, 0.0023, 0.0006 |
| 5 | 1.32, 1.81, 0.85, 0.25, 0.179, 0.169 | 0.027, 0.0028, 0.0006 |
| 50 | 1.56, 3.14, 4.13, 3.13, 0.75, 0.21 | 0.060, 0.025, 0.0012 |

So nonzero running at one scale, plus the identity, cannot be carried through couplings of order one without a **lower bound with a number** on the product of shift and excess.
**Limits.** `Zb` is not a gauge theory and has no asymptotically free end. That the plateau is flat (about 0.166) is computed, not proved; the Lean bound is only from below. The no-go covers arguments that use the listed properties only.

## 4. The nonlinear plaquette actions

- The identity is the same for every weight `exp(-β s(U))`, so it cannot tell them from Wilson [paper].
- A sign claimed for **all** `β` that gives the clause must fail for them, at the bulk transition. So its proof would have to use the shape of the Wilson weight. No identity here does.
- An argument for **large `β` only** need not distinguish them: their violation may sit at a transition away from the continuum couplings. This does not help. The clause concerns boxes up to the correlation length, and
  there the blocked action has couplings of order one and an unknown shape. The same question returns for the blocked action.

## 5. Kill tests [paper unless marked]

| Test | Does a second parameter or matter appear in the identity? | Outcome |
|---|---|---|
| U(1), weak coupling | no | **fatal**: excess positive, shift zero, plateau |
| Z2, large `β` | no | fatal: no seed for `β ≥ 1` [read, Lean] |
| SU(2), 5D | no | fatal: same identity, `D` grows [read]. The sign of the excess was not computed |
| Conformal window | no, if the matter is massless: only `β` varies, and the determinant does not depend on it | fatal: both factors vanish |
| Adjoint Higgs, fixed hopping | no: at fixed hopping `∂_β` sees plaquettes only | fatal, if the photon phase exists [guess, as in Track RM] |
| Two stacked theories, `β₂ = β + const` | no | the identities add; a plateau between the two scales is allowed |
| Nonlinear actions | no | section 4 |
| Massless field `W` | it has no parameter; `Zb` adds one | fatal [Lean] |

## 6. What is left

The only content is a lower bound on the shift `β - β'` per doubling, down to couplings of order one. That is the step inequality of Tracks OS and TD, or in another form the bound of Track Z. **Do not fund this lens further.** `drop_eq` is reusable: it turns a
measured or proved shift into a drop of the defect.

## 7. Files and checks

- `YangMills/TrackAN/Drop.lean` (main project); `MassGap/AnomalyModel.lean` (worktree, imports `MassGap.ThresholdLimit`).
- Each checked alone with `lake env lean`: no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`. No full build, no `check.sh`, no commit.
- `YangMills/TrackAN/num/check.py`, output `check.txt`: sums in floating point, under a second. The mode formula agrees with the direct product at `β = 1`, `s = 2`. No Monte Carlo was run, since no lemma survived.
- No literature was searched. The anomaly and the sum rules are used from general knowledge.
