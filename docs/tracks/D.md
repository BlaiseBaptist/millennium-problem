# Track D: SU(2) range of T1

Status: done through (iv). Files in `YangMills/TrackD/`, axioms `propext`, `Classical.choice`,
`Quot.sound` only.

## Proved

| Theorem | Statement |
|---|---|
| `Seed.lean` `seedUpTo_su2` | `∀ β₁ < 1 / (2 * √3), SeedUpTo UGroup.su2 β₁` |
| `Seed.lean` `seedUpTo_su2_2886` | `SeedUpTo UGroup.su2 0.2886` |
| `Sens.lean` `sens` | `f` chordal 1-Lipschitz on S³, `‖a‖², ‖b‖² ≤ 3`: the vMF means at `a` and `b` differ by at most `√3/6 · ‖b - a‖` |
| `Staple.lean` `link_vmf` | the Wilson kernel of a link is vMF with parameter `a U`, `‖a U‖ ≤ 6β`, moving by at most `β · mult i j · dq` |
| `MetricDob.lean` `compare_metric` | Dobrushin comparison with Lipschitz influence in place of TV |

`1/(2√3) = 0.28867…`. Track C has `0.0835` for every group; the vendor's method has `1/18`.

## Assumes

Nothing beyond the statements.

## Argument

1. `Re tr(U W)/2 = ⟨U, W*⟩` on unit quaternions, so the law of a link is `∝ exp⟨a,u⟩ dσ` on S³ with
   `a = β Σ (staples)`. Changing one link moves its staple by exactly the chordal distance.
2. Sensitivity. Neither the variance `1/4` nor `√(Var f · Var X)` is the right quantity: for Lipschitz
   `f` one needs a transport field `V` with `div V + ⟨a,V⟩ = -(X - mean)`, and the cost is `E|V|`.
   Here `X = ⟨e,u⟩`, `Y = ⟨a,u⟩`, `c = ⟨a,e⟩`. The field `(1 - Y/4)(e - X u)` kills the term `XY`, and
   leaves the residual `(cY - XY²)/4`; its part `c²X/4` is absorbed on the left. By Cauchy–Schwarz the
   cost is at most `√3/6` for all `|a|² ≤ 3` (`Scalar.poly_cert`, a polynomial inequality with an
   explicit certificate). At `a = 0` it is `√(3/4)/3 = √3/6`.
3. The restriction `|a|² ≤ 3` with `|a| ≤ 6β` is `12β² ≤ 1`, the same as the Dobrushin condition
   `12 · (√3/6) β ≤ 1`. The two limits coincide, so both must improve to go further.
4. Track C's gauge fixing (12 neighbours instead of 18) is imported read-only. It transfers because
   `fix_invariant` is a statement about kernels and invariant laws, with no metric in it, and the
   gauge-fixed kernel is the Wilson kernel at the frozen configuration. Without it the same constant
   gives `18 · (√3/6) β < 1`, i.e. `β < 0.192`.

## Limits of the method (paper, not in Lean)

* `f = ⟨e,·⟩` at `a = 0` shows the influence constant is at least `1/4`, so with row sum 12 this
  method cannot pass `β = 1/3`. With the gradient condition only, the constant at `a = 0` is
  `8/(9π) = 0.2829`, which would give `0.2945`.
* The paper values in the literature (0.42 to 0.81, `RELATED_WORK.md` of the reference repository) use other methods (Hodge Laplacian,
  decimation). They are not reached.

## Next lemma

A block version: the same comparison with the conditional law of several links (for example the free
links of a plaquette or a cube) in place of one, in the chordal metric.

## Credit

`MetricDob.lean`, `Compare.lean`, `Seed.lean` adapt `DobTV`, `DobSlab`, `DobSeed` (MIT, José Cláudio da
Silva Junior) and Track C's versions of them.
