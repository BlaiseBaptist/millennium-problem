# Track C: strong coupling, every gauge group

## Proved

Files in `YangMills/TrackC/`. Axioms: `propext`, `Classical.choice`, `Quot.sound` only.

| Theorem | Statement |
|---|---|
| `Growth.lean` `seedUpTo_of_lt_one_div_eighteen` | `∀ β₁ < 1/18, SeedUpTo G β₁` |
| `StrongCoupling.lean` `seedUpTo_of_twelve_tanh_lt_one` | `12 * Real.tanh β₁ < 1 → SeedUpTo G β₁` |
| `StrongCoupling.lean` `seedUpTo_of_lt_artanh` | `∀ β₁ < Real.artanh (1/12), SeedUpTo G β₁` |
| `StrongCoupling.lean` `seedUpTo_835` | `SeedUpTo G 0.0835` |

All hold for every `G : UGroup d`. `artanh (1/12) = 0.083527…`; the vendor had `1/100`, and its
method gives `1/18 = 0.0555…`.

Assumes: nothing beyond the statements.

## Where 18 came from, and what was lost

`18 β` = 6 plaquettes per link × 3 other links × `β` per shared plaquette.

* **Per-plaquette bound.** The vendor already uses the osc/4 bound: `osc = 4β`, so `TV ≤ β`.
  The sharp form is `TV ≤ tanh (osc/4) = tanh β` (`Tilt.lean`). It gains only 0.1–0.2 % here.
  It cannot be improved for all `G`: for `G = {±1}`, flipping a link in one plaquette while the
  other staples cancel changes the kernel by exactly `tanh β`. (On the 4D lattice a link has 5 other
  staples, an odd number, so they do not quite cancel. The attained value is
  `tanh (2β)/2 = tanh β - O(β³)`. Other groups can only be better through group-specific estimates.)
* **Counting.** No plaquette is double counted. Links that share a plaquette share exactly one.
* **Gauge freedom.** This was the real loss. A gauge transformation can set a forest of links to
  `1`, and frozen links carry no influence.

## The gauge

`pat : (Fin 4 → Bool) → Fin 4` (`GaugeFix.lean`) gives a direction to each parity class of sites:

* it is constant along the line it selects (`pat_line`), so the selected links form straight lines
  and are fixed to `1` by an explicit gauge transformation (`gfix`), except across a seam;
* every plaquette contains a selected link (`pat_plaq`).

So every plaquette off the seam has at most 3 random links and the row sum is `6 · 2 · tanh β`
(`sum_fixCoef_le` in `Box.lean`). The pattern was found by computer search; Lean checks it by
`decide`. The comparison box is four-dimensional and avoids the seam (`Compare.lean`).

Fixing only temporal links would give 14 (2 temporal + 12 spatial neighbours).

## 12 is the best this method can do (paper proof, not in Lean)

Method: freeze a forest of links by gauge fixing, bound influence by `tanh β` per ordered pair of
random links in a common plaquette, and ask for weights `w` with `Σ_j c_ij w_j ≤ θ w_i`, `θ < 1`.

1. Such weights exist only if the spectral radius of the symmetric matrix `c` is at most `θ`, and
   that is at least the average row sum (test vector 1, large boxes).
2. A forest has at most one link per site, so the frozen density is `f ≤ 1` per site. There are 6
   plaquettes and 4 links per site, and each link is in 6 plaquettes. If `k_p` is the number of random links in
   `p`, then `avg k_p = (24 - 6f)/6 = 4 - f`.
3. The average row sum is `6 · avg k_p(k_p - 1) / (4 - f) ≥ 6 (3 - f) ≥ 12` by Jensen, with
   equality only if `f = 1` and every `k_p = 3`, which `pat` achieves.

Hence `12 tanh β < 1`, that is `β < artanh (1/12)`, is optimal for this method. Going further
needs a different influence bound, not a better gauge.

## Tried and not used

* 3D analogue of `pat`: impossible (short case check on a unit square), so the pattern is special to 4D.
* Linear patterns `f (a·x mod n)`: none for `n ≤ 16`.
* Not attempted in Lean: counting two disagreeing links in one plaquette once instead of twice.
  A heuristic calculation with the penalty `|D| - a · #pairs`, checked only on one- and two-link
  disagreement sets, suggests at most `tanh β ≈ 0.087`, about 4 %.

## Next lemma

A sharper single-link influence for a specific group: a bound `κ_G(β) < tanh β` on
`½ ∫ |k(x[j:=t]) - k(x)|`. `sum_fixCoef_le` uses `tanh β` only through `wilson_infl_tanh`, so a
bound `κ` in its place gives the condition `12 κ < 1`. This is Track D's estimate for SU(2).
