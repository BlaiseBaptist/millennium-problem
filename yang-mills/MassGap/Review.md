# Adversarial review of `YangMillsMassGap` (2026-12-28)

I found no proof that the goal is false and no theory unrelated to the lattice that satisfies
it. It is still weaker than Jaffe and Witten's text in four ways (1 to 4). "Lean" marks
what is proved in `ReviewTrivial.lean`; everything else is an informal argument.

## Findings, most important first

**1. The field content is not required to be complete. High, informal.**
`Token` and `Field d` are chosen by the prover. Jaffe and Witten ask for local operators "in
correspondence with the gauge-invariant local polynomials" in F and its covariant derivatives.
Here only the trace field, and whatever the OPE then forces, must exist. The Hilbert space is
the cyclic space of the chosen fields (`cyclicVacuum`), so the gap is tested only there.
Example: for SU(3), fields odd under charge conjugation never occur in the OPE of even ones.
From a full theory with that symmetry, dropping the odd fields leaves a solution of
the goal, and a gapless odd sector would go unnoticed.
*Fix:* index tokens by the invariant differential polynomials, with insertions that are
lattice transcriptions up to renormalization by terms of no higher dimension. A smaller partial
fix, following their footnote 1, prescribes `finrank (Field d)` as the dimension of the space of
such polynomials of dimension at most `d`; equations of motion need care, as `toLabel` is
injective.

**2. The trace field is not tied to Tr F². High. Lean for the supporting fact.**
`centeredTrace` is any element of `Field 4`; its token may be any gauge-invariant local
function, with any dependence on `N` and `p`. It need not be a Lorentz scalar or self-adjoint.
`trivial_satisfies_all_but_trace` shows how much rests on it: for every group, constant
insertions and the Hilbert space `ℂ` satisfy `WilsonRegularity`, `Converges`, `Reconstructed`,
the OPE and `ConstructionLaws`, and every `Δ` is an energy gap. Only `TraceTest` fails (and with
it `HasMassGap.finite`). So one two-point function in one phase carries all the nontriviality.
*Fix:* require a token `τ` with `project τ = ⟨4, centeredTrace⟩` and
`insertion N p τ x U = z N p * (∑_{i<j} (1 - Re tr (plaquette U x i j)/(n+1))) + c N p`.

**3. The slope is free and the coupling may depend on the volume. Medium. Lean.**
`regularity_any_slope`: `WilsonRegularity` accepts every positive slope and every bounded drift
`d N p`. A bounded drift in `p` changes the physical scale from one volume to the next, so the
theory and its gap may depend on the subsequence. A wrong slope should fail later: too small
gives a correlation length that vanishes in physical units, too large a free limit, and
`shortDistance` excludes both. That exclusion is informal and appears nowhere in the statement.
*Fix:* `slope = 11 (n+1) C / (24 π²)`, where `tr(ad X ad Y) = C · tr(X Y)` on the Lie algebra
(for SU(N) this is `11 N² / (12 π²)`), and `beta : ℕ → ℝ`.

**4. No stress tensor. Medium, informal.**
Jaffe and Witten list it among the short-distance predictions. Nothing here gives a conserved
symmetric tensor field generating the translations.
*Fix:* add one, with conservation and the Ward identity for `translations`.

**5. The asymptotic-freedom test is thin. Low, informal.**
It fixes the leading behaviour of one two-point function. The constant `3 dim G / π⁴` carries
no content: rescaling the trace field by a constant changes it to any positive number. The OPE
bounds the coefficients only by powers and does not prescribe them. `amplitudePositive`
is automatic. `excludes` follows from `shortDistance`, since the profiles have no negative
powers of `log r`.
*Fix:* with fix 2, normalize the field or drop the claim about the constant; optionally
prescribe the leading OPE coefficients.

**6. Stronger than the source. Low, informal.**
The OPE to all orders for all clusters, uniform in phase and spectators; the growth bound
uniform in position (an energy bound, not a Wightman axiom); every point of `Character` a
theory with a unique vacuum (a general decomposition gives this almost everywhere); one family
for every volume sequence. I expect these in Yang-Mills and found no conflict, but they are
extra work. Compactness makes the last one reasonable.

**7. Only the selected phase needs a gap. Low.** This matches the source, which asks for one
theory. State it in the docstring, or ask for the gap in every phase.

## What survived

- *Phase mixtures.* With all phases positive, a bounded density argument applies: the average
  over any set of phases of positive measure is dominated by the lattice limit, so it is given
  by a translation-invariant vector in the lattice limit's own Hilbert space. Full support and
  `characterContinuity` pass this to the selected point. If the limit has a unique vacuum, all
  phases equal it. Informal; domain questions for unbounded fields are not worked out.
- *Junk integrals.* `continuous` and `growth` make the boundary integrands integrable;
  correlations are smooth on separated points and tests have compact support there. The Wilson
  law is a probability measure (`Sanity.wilsonLaw_isProbability`).
- *Instances supplied as data.* The metric and Borel fields, the Haar measure and the Poincaré
  coordinates are pinned by their laws.
- *Gap clause.* `(0, Δ)` is the right window. `spectralRepresentation` and `diagonalIdentity`
  tie the projections to the translations; the cone condition leaves only zero momentum at zero
  energy. `finite` is `m < ∞`, and already follows from the other clauses
  (`exists_excited_of_laws`).
- *Signs.* The ordered tube, the Euclidean points and the direction of positive energy agree.
- *`covers`.* It is consistent when `Field d` means dimension at most `d`. If it meant exactly
  `d`, `covers` would fail, because sums of fields of different dimension are labels too.
- *Groups.* Connected closed subgroups of `U(n)` with simple Lie algebra are the intended ones.
- *Order of quantifiers.* Limits in `N` for every `p`, then a refinement in `p`, are obtainable
  by a diagonal argument.

## Not checked

Whether the clauses hold in real Yang-Mills theory (unknown); a Lean proof of phase rigidity or
of the claims about a wrong slope; the value `3 dim G / π⁴`; `BoxTest`, the transfer
interfaces and the inputs, which are not part of the statement.
