# Track CS: interfaces L, R and M

`SpectrumMain.lean` proves `BoxTransferWithLaws` from the lattice interfaces N, O and P only. The
interfaces `DecayToGap` (L), `MixtureToSelected` (R) and `EuclideanToHamiltonian` (M) of
`TransferPlan.lean` are proved exactly as stated there.

| File | Content |
| --- | --- |
| `SpectrumL` | L: decay of truncated heat functions on a total set gives the gap |
| `SpectrumR` | R: decay of the mixture gives decay in the selected phase |
| `SpectrumUnipotent`, `SpectrumWords`, `SpectrumTranslate` | translations of word vectors only move the tests |
| `SpectrumTube` | a phase with its continuation; uniqueness of tube boundary values |
| `SpectrumPair` | the smeared Osterwalder-Schrader formula in any phase |
| `SpectrumDelta`, `SpectrumPoint` | states created by unsmeared fields at complex times |
| `SpectrumTotal` | these states are total |
| `SpectrumM` | M |
| `SpectrumMain` | the combined theorem |

## Proof of M

1. **Growth.** The growth clause of `PhaseContinuation` is uniform in real times and positions, so
   it gives `PolynomialTube` with degree 0 (`Sel.polynomialTube`). It also makes every integral in
   the boundary clause absolutely convergent. No step uses an integral that is 0 by convention.
2. **`TranslationTrivial` is not assumed.** `wordShift` proves what is needed on word vectors.
   Labels are a countable union of finite-dimensional spaces (`covers`, `fieldFinite`). Boosts
   rescale a light-like translation, so it acts unipotently on each word. Matrix elements are then
   polynomial in the translation, and bounded by growth, hence constant. If the fields are
   faithful, `TranslationTrivial` itself follows (`translationTrivial_of_faithful`).
3. **Point states.** Continued words smeared with approximate delta functions converge, because
   their Gram matrix does. Matrix elements of `exp (-tH)` between the limits are values of the
   continuation (`inner_pointVec`).
4. **Creation.** `∫ f(x) φ(x₁) ⋯ φ(xₙ) Ω dx` has the paired correlation as heat function and the
   single correlation as vacuum overlap.
5. **Totality.** A vector orthogonal to these states is orthogonal to the point states at
   imaginary times, by the identity theorem at all complex times, hence to the continued words, and
   as the heights go to zero to all words. The vacuum is cyclic.

## `TranslationTrivial` and W0 to W3

W0 to W3 alone should not give `TranslationTrivial`: for a Wightman field `φ`, the multiplet
`(φ, x_μ φ)` is covariant with a unipotent action of translations on labels. This is an argument on
paper, not a Lean theorem. The multiplet violates the growth clause, so it does not affect M.

## What is still assumed

N, O and P, and the named hypotheses `ConstructionLaws` inside `BoxTransferWithLaws`: token laws,
the adjoint law, a continuation with growth for every phase, and `UniformPhases`. The reduction to
the full goal also needs `ConstructionPassingBoxWithLaws` and `ExcitedState`.

The new modules are not imported by `MassGap.lean` or listed in `Audit.lean`, because this track
was not to edit existing files. Each file prints the axioms of its main theorem.
