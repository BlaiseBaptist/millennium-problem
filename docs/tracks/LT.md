# Track LT: what others have done, September to December 2026

Searched 2026-12-28. **The mass gap is not proved, here or in anything I found.** Labels: [text] = I read the statement in the text itself, not every proof;
[abstract]; [README]; [paper] = argued here, not formalized; [computed] = floating point.

## 1. Verdict

1. **Nothing found proves or weakens `FiniteCriterion` for SU(2) in 4D.** No usable theorem.
2. **One find matters and is not in our files: the 2D O(n) model, n ≥ 3, has exponential decay at every temperature.** Two different proofs. This is the first
   mechanism I know that turns noncommutativity into decay with no plateau at coupling of order one. `NW.md` and `Infrared.md` say no tool does that. In 2D one now does.
3. **It does not carry over to 4D as it stands.** The first step that fails is the gradient estimate (section 3). A public attempt to port the related O(4) proof failed for the same reason.
4. The 2D O(4) proof of the *full* gap uses the one-box partition test, not contraction between boundaries. I found no 2D proof of the full analogue of `FiniteCriterion` either.
   So `SeedAlongCouplings` has a precedent as a target, and `FiniteCriterion` has none.
5. I found no report of an error in the existence proof, and nothing on rectangular tori for it.

## 2. Finds

None of the 2026 items is peer reviewed as far as I could see. "Formalized" is the authors' claim unless stated.

### 2D models with asymptotic freedom

| Work | Statement | Status | Use for us |
|---|---|---|---|
| [OpenAI, O(n) decay](https://github.com/openai/math/blob/main/preprints/Exponential-decay-in-two-dimensional-classical-On-models-September-23-2026/paper.pdf) | Every `n ≥ 3`, `β < ∞`: `0 ≤ ⟨σx·σy⟩ ≤ A e^(-m\|x-y\|)`, uniform in finite free subgraphs of Z² and strengths in `[0, β]`. Spin correlation only, not the full gap | [text], proof followed in outline. [Lean statement](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ClassicalON.lean) read | the mechanism, section 3 |
| [Ding, Huang, Yang, 2611.04908](https://arxiv.org/abs/2611.04908) | The same for the free two-point function, and the one-point function with constant boundary; loop soups, every real `N > 2` | [text], introduction only | none seen: it needs signs and loops of a spin model |
| [Liu, 23849842](https://zenodo.org/records/23849842) | Compact semisimple `K`, smooth `K`-invariant pair interactions, signs free: a charged observable decays with length `exp(4π κ₂ β/Γ_K + C√((1+β) log(2+β))`, **for every boundary condition**. Covers principal chiral, CP^(N-1), Grassmannian, RP^(n-1). Nothing on neutral observables | [text], introduction and Theorem 2.1. Follows the unrefereed O(4) paper | a 2D control for our clause, section 4 |
| [Liu, 23849551](https://zenodo.org/records/23849551) | Same class, weaker rate `exp(-c log R log log R)`, short proof | [text], statements and first lemmas | shows the twist estimate needs no positivity of couplings |
| [OpenAI, O(4) mass bounds](https://github.com/openai/math/blob/main/preprints/Sharp-mass-bounds-for-the-two-dimensional-O4-model-September-23-2026/paper.pdf) | Full gap between `c√β e^(-πβ)` and `C√β e^(-πβ)` for large `β`, positive at every `β` | [text], sections 1 to 3 in part. Not covered by the Lean result. Known to Track G | box test plus comparison of cutoffs |
| [OpenAI, O(3) continuum](https://github.com/openai/math/tree/main/preprints/The-canonical-massive-continuum-limit-of-the-two-dimensional-O3-model-October-4-2026) | Continuum limit with a unique vacuum and a gap | [abstract] | a template for the last step only |
| [Garban, de Montgolfier, 2610.16824](https://arxiv.org/abs/2610.16824) | With `σᶻσᶻ` multiplied by any `λ` in (-1, 1), decay is only a power law at large `β` | [text], abstract and introduction | a new kill test, section 5 |
| [Pei, 2611.01532](https://arxiv.org/abs/2611.01532) | Decay survives anisotropy up to some `δ(β) > 0` | [text], introduction | stability at fixed `β` only |
| [Fabbri, Goller, 2606.13075](https://arxiv.org/abs/2606.13075) | 2D lattice Gross–Neveu, many flavours, small coupling: long-range chiral order | [abstract] | none: large number of flavours, discrete symmetry |

### Gauge theory

| Work | Statement | Status | Use, and first step that fails |
|---|---|---|---|
| [arhancanli, stiffness in 4D](https://github.com/arhancanli/yang-mills-mass-gap/blob/main/leads/STIFFNESS_4D.md) and [its check](https://github.com/arhancanli/yang-mills-mass-gap/blob/main/leads/stiffness_s4/REPORT.md) | Attempt to port the O(4) stiffness proof with fixed walls. Its main clause was refuted; the repaired one is blocked by contact terms on rough walls | [text]; AI-refereed; it did not read the O(4) paper, and does not discuss the O(n) one | saves us that route |
| same repository | One-box test claimed for SU(2) up to `β ≤ 0.91` on `2 × 4³` | [README] | above the 0.8123 quoted in `CAP.md`; still strong coupling |
| [Bhattacharjee et al., 202611.1282](https://www.preprints.org/manuscript/202611.1282), title claims a proof | Search excerpt: the 4D SU(2) result assumes an inequality for a pair of tori, checked only to `β_W = 0.3626` | page blocked; excerpt only | fails at that inequality, at weak coupling |
| [Shabir, Gunara, Faizal, 2612.30552](https://arxiv.org/abs/2612.30552) | Conditional gap theorem with six hypotheses | [text], abstract and list of theorems | the uniform Wilson estimates are left open by the authors |
| [Suzuki, 2612.28122](https://arxiv.org/abs/2612.28122) | Gap from condensing monopoles | [abstract] | condensation is seen numerically, not proved |
| [Nair, 2608.10133](https://arxiv.org/abs/2608.10133) | Outline of a gap proof in 3D | [abstract] | an outline by its own words; 3D only |
| [Tomar, 2611.38488](https://arxiv.org/abs/2611.38488) | 3D U(1), Wilson action: area law at every `β`; also for closed subgroups of U(n) that contain the scalars | [text], main theorem | 3D, and uses the abelian monopole gas. SU(2) does not contain the scalars |
| [Misumi, 2612.00849](https://arxiv.org/abs/2612.00849) | Weak-coupling gap on R² × T² with flux, `N` fixed | [abstract]; in `CA.md` | not uniform in `N` |
| [Francescato](https://github.com/altair-veyr/su2-3d-gap-area-law) | 3D SU(2), gap and area law for `β ≤ 1.80` | [README]; in `CAP.md` | bounded range, 3D |
| [Cohen, 2+1 Hamiltonian](https://www.alphaxiv.org/abs/2612.su2-kogut-susskind-gap-bounds) | Certified gap up to intermediate coupling, six assumed hypotheses | excerpt only | its README says U(1) would pass too, so it cannot reach weak coupling in 4D |
| [Sussman, Alpöge, 3D](https://github.com/ethanwsussman/Yang--Mills-LLM-experiment) | Confinement in 3D if one box inequality holds | second hand | the public notes put its deciding coupling above `10^(10^11)` |
| [Ohta, 2612.40437](https://arxiv.org/abs/2612.40437) | The published *specification* does not force correlations to be linear, and its boundary clause can hold vacuously for two or more insertions. The accepted *construction* is linear and has finite mass | [text], abstract and introduction; Lean claimed | no error in the theorem. Check that `MassGap/GoalStrong` does not rely on that clause alone |

### Criteria and certificates

| Work | Statement | Status | Use |
|---|---|---|---|
| [Grover, 2611.07400](https://arxiv.org/abs/2611.07400) | One-box purity test in any dimension; with symmetry twists it allows nearly degenerate low states | [text], introduction and assumptions | same test as our seed. The twisted form may help groups with flux sectors |
| [Vallée et al., 2610.06272](https://arxiv.org/abs/2610.06272) | Semidefinite bounds on ground states, Z₂ in 1+1 and 2+1 | [abstract] | energy known to 2% at 97 sites. We need `10⁻⁶` |
| [Meurice, 2612.06189](https://arxiv.org/abs/2612.06189) | Tensor renormalization roadmap | [text] in part | no theorem |

I found no certified renormalization step for SU(2) at `β` of order 2 to 10.

## 3. The O(n) mechanism, and where it stops in 4D

**How it works.** Fix the spins on both sides of a ring of radius `N` and turn one side by an angle.
1. Rotations about axes `a` and `b` combine to one about `c = [a, b]`. A fourth derivative of the partition function gives `R(Q, Q) ≤ K(β) · cost`. The only positivity used is that a mean square is `≥ 0`.
2. A family of waves on all scales from 1 to `N` makes `Q` equal to `log N` times the twist, while the cost is only `log N`. So the price of the twist is at most `C(β)/log N`.
3. For large `N` it is small. Sign clusters then give decay.

There is no small parameter and no flow to follow, so no plateau can occur. For abelian groups `[a, b] = 0` and step 1 is empty.

**The count works in 4D** [paper, computed]. Take link fields `w(p) ε e^(ipx)` with one circular polarization `ε = (e₁ + i e₂)/√2` and `w² ~ |p|⁻⁴`, on a *trivial* background.
Then `ε∧ε = 0` but `ε∧ε̄ ≠ 0`, so the cross terms drop out to leading order.

| `N` | gain `λ` | cost (cross + `T²`) | cost / `λ²` | the same with opposite polarizations, cross only |
|---|---|---|---|---|
| 4 | 152 | 3445 | 0.149 | 0.99 |
| 16 | 236 | 4419 | 0.080 | 1.00 |
| 64 | 323 | 5796 | 0.056 | 0.99 |

Plain waves, sampled shells, no walls or cut-offs, constants of the inequality left out. In 5D the same count gives no gain [paper], as it should.

**Where it breaks: the gradient estimate (Lemma 2.1 of the paper).** For spins, turning site `x` by `f(x)` changes a bond only by `f(y) - f(x)`, whatever the spins are. So `⟨X(df)²⟩ ≤ β‖df‖²`.
In a gauge theory a link shift is carried around the plaquette by the other links. For a fixed colour frame and links away from the walls, invariance of Haar measure and averaging over the gauge give [paper]

`⟨X(F)²⟩ = β ⟨½ tr U_p⟩ ∑_p ( |F₁ - F₄|² + |F₂|² + |F₃|² )`,

where links 1 and 4 of `p` start at the same site. This is of order `β‖F‖²`, not `β‖dF‖²`. The cost then grows like `N²`, against a gain of `(log N)²`. This agrees with Track G (currents in a fixed frame are uncorrelated).

**Frames that follow the field do not repair it, as far as I can see** [paper, rough]. At weak coupling the leftover is about `1/β` per link instead of `1/N²`. So only waves with `|p| > N/√β` are usable, the gain is
`½ log β` instead of `log N`, and the bound is no better than the trivial one. That is the contact term the public attempt met.

**A second gap.** Even a small twist price gives only flux (charged) decay. The step to neutral observables uses inequalities for circles and Ising signs. None is known for SU(2) plaquettes, and there every physical local observable is neutral.

## 4. Best ideas

**Idea 1. The fourth-order inequality with covariant link fields.** Closest thing to a mechanism; I expect it to fail.
- *Next lemma, easy, a no-go:* prove the identity above in Lean for `UGroup` SU(2). It closes the fixed-frame version for good.
- *Then the real one, open:* for SU(2) at coupling `β` on a box of side `N` with fixed walls there are gauge covariant link fields `X_i(U)`, zero on the walls, whose commutators sum to `λ h` with `λ ≥ c log N`, and whose total
  cost, **contact and Jacobian terms included**, is at most `C(β) log N`.
- *Cheap test first:* the lowest eigenvalue `μ` of the adjoint covariant Laplacian on boxes `N` = 4, 8, 16. If `μN²` grows with `N`, no nearly constant frame exists. Stop there.
- *What it would give:* `TwistOnset`, not `FiniteCriterion`. `NeutralGap` stays open.

**Idea 2. Use 2D as a control for the clause itself.** Useful for judging `FiniteCriterion`; no step towards 4D.
- By Liu's Theorem 2.1 the charged half of the clause holds in 2D for *every* boundary, if that preprint is right. The neutral half is open there: the O(4) mixing theorem is stated only without pinned spins.
- *Next lemma:* in the 2D SU(2) chiral model, for typical boundaries `U, V` of a block of radius `R` cells of side `s(β)`, the laws of an inner cell differ by at most `C e^(-cR)` in total variation, neutral observables included.
- If this fails in 2D, drop `FiniteCriterion` and keep `SeedAlongCouplings`. If it holds, the proof shows what a neutral argument looks like.

**Idea 3. Twisted purity for groups with flux** (after Grover). *Next lemma:* for SO(3), a one-box test on the partition functions of the flux sectors that allows light flux states and bounds the gap above them. Not checked against `FluxSplitting`.

## 5. Kill tests

| Method | U(1) | Z₂ | SU(2), 5D | Stacked | Conformal window | Nonlinear actions |
|---|---|---|---|---|---|---|
| Rotation inequality, if step 1 could be repaired | fails, as it should: no commutator | fails, as it should: no rotations | fails, as it should: no gain in the count | passes: each factor is treated alone | **not settled**: positive matter weights keep the inequality, so a proof must break somewhere else | see below |
| One-box test (Grover, our seed) | fails, as it should | same | same | needs a box beyond the longer scale | same as 5D | the test must fail at a transition |
| Certificates at fixed `β` | pass at strong coupling only | same | same | same | same | same; they never see weak coupling |

- **The conformal window is a warning for Idea 1.** With fermions the plaquette weight is no longer local, so the local bounds fail. I did not find a cleaner reason.
- **Nonlinear actions are a milder test than `NW.md` says.** Liu's class contains very nonlinear interactions, for which first-order transitions are expected. Charged decay would hold on both sides of such a
  transition. So that test kills claims about the full gap or a smooth free energy, not claims about flux alone.
- **Two tests to add.** (a) `θ = π`: same perturbation theory and reflection positivity, but the box number stays above `4 log(4/3)` (arhancanli, [text], not checked). (b) Exact symmetry: in 2D any
  fixed anisotropy destroys the decay at large `β` (Garban, de Montgolfier). A proof must use the exact nonabelian symmetry.

## 6. Limits

- No proof was checked line by line. The Lean proof of the O(n) theorem exists ([final file](https://github.com/openai/math/blob/main/lean/OAI/Probability/ClassicalON/Main.lean), read only at its start); I did not build it or check its axioms.
- The O(n) paper was read except for the end of its section 4. For the other long papers I read the parts named in the tables.
- Not opened: 202611.1282 (blocked), the Sussman–Alpöge text, the assessment of the existence proof, Cohen's paper, Zenodo 25503120 and 25434121.
- The 4D count and the identity in section 3 are mine, on paper. The claim about covariant frames is an estimate, not a theorem.
- Searches were by keyword on arXiv, Zenodo and the web. Work with unusual titles can be missing.
- Scripts: `/tmp/lt-own/count.py` (temporary, not in the project).

## Credit

Rotation inequality and O(4) strategy: OpenAI. Loop soups: Ding, Huang, Yang. General groups: D. Z. Liu. 4D stiffness attempt, contact term and `θ = π` test: arhancanli's public notes.
