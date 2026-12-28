# Track RM: does the O(n) rotation mechanism work for SU(2) in 4D?

2026-12-28. Labels: [Lean] proved here; [paper] argued here, not formalized; [computed] Monte Carlo; [text] read in the source; [guess].

## 1. Verdict

1. **No version found that proves decay of the centre flux in 4D. No general no-go either.** The mass gap is not proved.
2. **Fixed colour frame: dead, by a theorem** [Lean]. The cost is `β ∑_p ⟨½ tr U_p⟩ ((F₁-F₄)² + F₂² + F₃²)`, at least `3βu ∑F²` when all plaquette means are at least `u`, however slowly `F` varies.
3. **Covariant frames: every version tried fails, but there is no theorem** [computed]. The full cost of a plain covariant shift grows with `N`. Letting the fast modes rotate along to first order
   ("lifted" shift) removes only about 40% of the excess, and the cost still grows. A better lift is not excluded: the lower bound measured for all lifts with the same response does not grow (section 5).
4. **There is also a structural obstruction** [paper, resting on an expected phase, section 7]. The O(n) proof uses only: positive local weight, compact variables, exact symmetry, bounded derivatives. In 2D it therefore still works with any extra charged
   matter. In 4D the same list is satisfied by SU(2) with one adjoint Higgs field, which should have a massless photon phase. So no argument from that list alone can work in 4D. A proof needs a bound on
   the contact term that fails when a Higgs field is added. I have none.
5. Best candidate: the rotation inequality with a better lift, section 4, open. Even if true it prices the flux twist only.

## 2. What each step of the O(n) proof uses [text]

Sources: OpenAI, O(n) paper, all sections; Liu, 23849551, sections 2 to 5 in part, and 23849842, sections 1 to 3.

| Step | Property used | In 4D SU(2) |
|---|---|---|
| Change of variables `σ_x → exp(-F_x) σ_x` | invariant measure at each site | holds for links |
| `W(dF) = W(B(F))`, `B = ½[F_x, F_y] + …` | one group acts on all sites in the **same** frame, bonds invariant | fails: the shift is carried around the plaquette |
| `⟨X(df)²⟩ ≤ β‖df‖²` | the line above, and `F ∥ g` commutes with itself | false in a fixed frame [Lean] |
| `R(h + df) = R(h)` | same | only for gauge transformations, which carry no flux |
| `(X₁X₂+H₁₂)(X₃X₄+H₃₄)` sums to a square | positive weight | holds |
| The other 11 terms are `≤ K‖T‖²` | (a) `H_k` is a sum over **single bonds**; (b) `∑ u_i(e) ū_i` is again a gradient, so one frame must serve all scales | (a) lost after lifting, (b) needs a frame good on all scales |
| Gain `λ ≥ ½ log N`, cost `O(log N)` | `∑ 1/r` over scales, dimension 2 | same count in 4D (`LT.md`) |
| `Z'' ≥ -δZ` gives the price | `Z` positive and periodic | holds [Lean, `price_of_curvature`] |
| Price to decay, O(n) | Ising signs, FKG, Ginibre | none known |
| Price to decay, Liu | rotate nested rings independently, average a **charged** observable to 0 | no charged local observable exists |

Liu needs neither signs of couplings nor special boundaries, and lets any extra variables be coupled in, charged ones included (the target `M` is any compact `K`-manifold).

## 3. Candidates

`f` is a wave of momentum `r/N` with `|f|² ~ r⁻⁴/N²`, `u = curl f`. Target: gain² `(log N)²` against cost `β² log N`.

| Candidate | Inequality and full cost | First step that fails |
|---|---|---|
| Link shift, fixed frame | `⟨X²⟩ = β⟨u_p⟩ ∑_p(…)`, no Jacobian; lowest wave costs `β`·`N²` times too much | gradient estimate, false [Lean] |
| Frame from transport along a tree | Jacobian 0, `ad` has no trace [paper]; links off the tree cost `1 - Ad(loop)`, of order 1 once the loop is longer than `β` | gradient estimate [paper] |
| Lowest mode of the adjoint Laplacian, bare links | `∑‖Dφ‖² ≥ (1/24) ∑_p ‖φ - H_pφ‖²` for every frame, however it depends on the field [Lean]. `μN²` grows by 3.9 to 4.0 per doubling [computed] | squared gradient; the true cost is smaller, see 5 |
| Same mode, smeared links | cost seen at each wave's own scale at most 1.9 times flat, all shells [computed] | assumes the smeared field sets the cost; that is a renormalization bound, open |
| Path of twists `U_p → U_p exp(tC_p)` on a surface, ending at `-1` | end point independent of the unit vectors `C_p(U)` | moving the surface at `t` between needs a covariantly constant `C`. Class functions of `U_p` commute, so no gain |
| Rotation of one wall against the other | exact symmetry, price 0 | no information: a gauge transformation of the inside undoes it |
| All links fixed except those in one direction | exact chiral model on layers, `d → D_A`, **no Jacobian**, frames may use the fixed links freely | see below |
| Integration by parts to cancel the contact term | `⟨X²⟩ = ⟨second variation⟩` is an equality, so nothing is left to gain in a fixed frame [Lean]. With a lift it cancels to first order in `1/β` on paper; at `β = 2.4` only partly | section 4 |

**Layers.** For fixed links `A, B` on the two sides of a time slab the time links `V` have weight `exp(β/2 ∑ tr(V_x B V_y† A†))`. Write `V = v₀ + v⃗`. Then `v₀` is transported trivially and `v⃗` in the
adjoint, so the action is `½β(∑|dv₀|² + ∑|D v⃗|²)`, at least `μ|v⃗|²` for the second part (`A = B`). A rough background is an **easy axis**: it pins `V` to `±1` instead of disordering it. On 2D layers an easy axis gives
order at large `β`; that is the anisotropic case in `LT.md`. In 4D the layers are 3D and order even for `A = B = 1`. So a twist price that is small for every background is false [paper].
Decay can only come from averaging over the background, which is the full problem.

## 4. Best candidate: the lifted rotation inequality

**Why a lift.** The unwanted cost of a slow shift `φ = f ε a(U)` is the current of the fast gluons `q`, `φ·J(q)`. Add `L_μ = φ_ν × D_ν D⁻² q_μ`, which rotates the fast modes along. Its free action
cancels `φ·J(q)` to first order, and it has no trace, so no Jacobian to that order [paper]. In general the smallest cost of any lift is the Fisher information of the slow field alone.

**Lemma (open).** For every `β` there is `C(β)` such that for every `N` there are gauge covariant frames `a, b, c = [a, b]`, not small, and lifts `V_i, W_i` of `f_i ε a, f_i ε b`, `f_i` on all scales 1 to `N`, with
- (i) `⟨s(∑ c_i V_i)²⟩ ≤ C ‖∑ c_i curl(f_i ε)‖²`, `s` the full score with Jacobian, same for `W`;
- (ii) `∑ [V_i, W̄_i] = λ h c` plus terms of score `≤ C log N`, `λ ≥ log N / C`, `h` the spread flux with `‖h‖ ≤ C`;
- (iii) the third and fourth order terms are at most `C log N`;
- (iv) `h c` generates a closed path that ends at one unit of centre flux.

Then the price of one flux is at most `C'(β)/log N`.

**First failing step: (i).** With the first-order lift the cost of the longest wave still grows with `N` at `β = 2.4` (C8). Whether some other lift satisfies (i) is open.
**Even with (i), I expect (iii) to fail** [paper, rough]. `D⁻² D` has tails `1/r³`, so after lifting `H_k` is no longer a sum over single plaquettes. The coupling of two curls decays like `r⁻⁴`, which is marginal in 4D: each
scale adds the same amount and the cost becomes `(log N)²`, the order of the gain. Then two constants compete. At weak coupling these are the two parts of the one-loop coefficient,
`22/3 = 8 - 2/3`: 8 from the commutator, `-2/3` from screening. So there the inequality is asymptotic freedom, and at coupling of order one nothing fixes the sign.
A 2D check of the same effect: free massless fermions with SU(2) symmetry have positive weight and exact gauge identities, and a constant twist price. Only locality of `H₄` fails.

(iv) is also unproved: `c = [a, b]` from two modes has zeros, in 4D on surfaces, and there the path does not end at `-1`.

## 5. Numerics against the criteria

Criteria were written before each run; the second set after the first. Code and outputs: `YangMills/TrackRM/num/`. Statistical errors only.

First set, `N = 4, 8, 16`, `β = 2.2, 2.4, 2.6`:

| Criterion | Result | Verdict |
|---|---|---|
| C1 bare frames fail if `μN²` grows by ≥ 3 from 8 to 16 | 3.93, 3.94, 3.99 | **fail** |
| C2 smeared frames (`ℓ = N/4`) pass if `μN²` changes by < 1.5 | 1.84, 1.79, 1.50 | **fail** at 2.2 and 2.4, on the line at 2.6 |
| C3 cost at own scale ≤ 4, maximum changes by < 1.5 | at most 1.92; 1.20, 1.25, 1.21 | pass |
| C4 `(cross + T²)/λ²` falls with `N` | β = 2.4: 609(111), 198(27), 81(24). Bare links: 2446, 3605, 11567 | pass; bare rises |
| C5 U(1), β = 1.1: gain in allowed directions is 0 | 0 exactly | control fails as it must |
| C6 fixed-frame identity within 3σ | six points, largest deviation 1.4σ | pass |

C3 was computed as a ratio of sums over a shell, not a mean of ratios (changed after a test at `N = 4`, before the grid). C5 is trivial: `[a, b] = 0`. C4 without C5 would also "pass" for U(1), so it proves nothing alone.

Second set: `K = ⟨s²⟩/(β · flat)` for the longest wave, `β = 2.4`, Jacobian included:

| `N` | configurations | plain shift | lifted shift | lower bound C9 | second variation only |
|---|---|---|---|---|---|
| 4 | 400 | 0.84(3) | 0.80(3) | 0.71(3) | 0.670(1) |
| 8 | 400 | 1.51(13) | 1.29(14) | 0.48(5) | 0.871(2) |
| 12 | 160 | 2.76(48) | 2.00(45) | 0.43(11) | 1.307(2) |

| Criterion | Result | Verdict |
|---|---|---|
| C7 plain shift fails if `K(8) ≥ 2 K(4)` | 1.80(17) | not failed by the letter; but `K` keeps growing, 2.76(48) at 12 |
| C8 lift must halve `K - 1` at 8 and grow by < 1.5 | lowered by 43%; growth 1.61(18) | **fail**, by about one standard error on each part |
| C9 lower bound grows like `N²`? | falls: 0.71, 0.48, 0.43 | no lift is excluded |

- An earlier run with 120 other configurations gave 1.50(17) plain and 1.09(20) lifted at `N = 8`, which would have passed C8. The larger run decides; the average of both is on the line. Outputs of both are kept
  (`score.txt`, `score2.txt`).
- At `β = 6`, `N = 8`: 0.94(10) plain, 0.76(11) lifted. No excess is visible there, so this does not test the lift.
- The second variation alone, which leaves out the Jacobian and the response of the frame, underestimates the cost by a factor of 2 at `N = 12`. The squared curl overestimates it. C1 to C4 are therefore proxies only.

## 6. Lean

Main project, `YangMills/TrackRM/`. `scripts/audit TrackRM` passes: no `sorry`, only `propext`, `Classical.choice`, `Quot.sound`.

| Theorem | Statement |
|---|---|
| `score_sq` (`Contact.lean:596`), `score_sq_torus` (`:660`) | the fixed-frame identity, SU(2), `β ≥ 0`, colour axis fixed, `F` real, any lattice whose shifts move sites and separate directions; the box `L⁴`, `L ≥ 2` |
| `score_sq_ge` (`Contact.lean:637`) | hence `⟨X²⟩ ≥ 3βu ∑F²` if every plaquette mean is at least `u ≥ 0` |
| `ward_second` (`Contact.lean:40`) | second-order Ward identity for finite trigonometric actions |
| `curvature_le_cost` (`Frame.lean:78`), `frame_cost_ge` (`:100`) | lower bound on the gradient of every covariant frame by the curvature |
| `price_of_curvature` (`Price.lean:22`) | `z'' ≥ -δz`, period `T`, gives `min z ≥ (1 - δT²/8) max z` |
| `twistOnset_of_rotation` (`Price.lean:81`) | the open clause `RotationPath` gives `TwistOnset` (Track BF) |
| `rotation_of_twistOnset` (`Price.lean:94`) | the converse with `ε' = π²ε/(4(1-ε))`: the clause restates the price, it is not progress by itself |
| `su2AllCouplings_of_rotation` (`Price.lean:122`) | with `NeutralGap` as a second open input, the lattice gap at every `β` |

**From flux to the neutral gap.** The missing step is `NeutralGap`: a small flux price forces a small weight of excited neutral states. Nothing in this mechanism gives it, so nothing here gives `OnePair` or `SeedAlongCouplings`.

## 7. Kill tests for the candidate [paper]

| Test | Outcome |
|---|---|
| U(1), weak coupling | gain 0. Correct |
| Z₂, large `β` | no shifts. Correct |
| SU(2), 5D | no logarithm in the gain. Correct |
| Independent stacked theories | each factor alone. Correct: flux decays in each |
| Very nonlinear plaquette actions | `C` grows with the action, flux decay on both sides of a transition is not contradicted. Not a kill |
| Conformal window | (iii) must fail: after integrating out light fermions the weight is not local. Consistent |
| θ = π | complex weight, so the square is not positive. Consistent |
| **New: one adjoint Higgs field, `\|φ\| = 1`, hopping `κ` large** | positive, local, compact, SU(2) invariant, centre intact. As `κ → ∞` it is U(1) gauge theory with its photon phase; expected at finite `κ` too [guess]. (i) or (iii) must fail there: the contact term is the W mass, `κ\|b × φ\|²`, and cannot be lifted. **Any proof of (i) must say where this breaks** |
| New: 23 or more adjoint scalars tuned massless | no asymptotic freedom (`22/3 - n/3 < 0`), the price should grow. (iii) must fail |

The Higgs test is the short form of the obstruction. In 2D a continuous symmetry cannot break, so matter is harmless. In a gauge theory nothing forbids a Higgs phase, and pure SU(2) has to be shown not to make its own.

## 8. Not checked

- The lemma, the first-order lift, the tail estimate and the reading of `8 - 2/3` are paper arguments, not proofs. The lift was tested on the longest wave only, at one coupling where an excess is visible.
- The photon phase at finite `κ` and the easy-axis order are taken from general knowledge, not from a source read here.
- Read once, not checked line by line: the O(n) paper. Not read: Liu's long paper beyond section 3. The Lean proof of the O(n) theorem was not built; its statement was read and says what the paper says.
- Autocorrelation was not measured. Boxes at `β = 2.2` to `2.4`, `N = 16` are larger than the confinement length, so they do not test weak coupling scaling.

## Credit

Rotation inequality and multiscale family: OpenAI. General groups and decoupling of rings: D. Z. Liu. Scale count and the fixed-frame identity on paper: Track LT. Gauge average: Track G.
