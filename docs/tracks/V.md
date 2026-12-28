# Track V: what the OpenAI existence proof supplies at its terminal scale

Status: done. File: `YangMills/TrackV/Terminal.lean` (372 lines, checked through `scripts/lean-slot`).
Axioms of all eight printed theorems: `propext`, `Classical.choice`, `Quot.sound`.

Result in one line: the construction supplies nothing usable for the seed. Its flow ends at unit
physical spacing with coupling `bar`, which is still deep in weak coupling, on hypercubic tori
only, and what it says about `log Z` is an exact identity plus an extensive bound.

Reference repository `/tmp/ym-ref/openai/repo` was read, never built. Only statements were read,
no proofs. Paths below are relative to it. Credit: all cited statements are OpenAI's.

## Table

| Statement | file:line | What it gives at the terminal level `m = 0` | Explicit constants | Uniform in volume `p` / cutoff `N` |
|---|---|---|---|---|
| `Schedule.a_zero`, `side` | `YM/Lattice/Scale.lean:101`, `:67` | Level 0 has spacing 1; lattice side `period p`, fine side `period p · denominator N` | yes | n/a |
| `Site n = Four (Per n)` | `YM/Lattice/Site.lean:19` | Every torus is hypercubic. No `L × (2L)³` box anywhere | n/a | n/a |
| `History.Selected.reaches` | `YM/RG/History.lean:239` | Terminal coupling `β N p 0 = bar`, exactly | `bar` is chosen by the proof, not a number | both |
| `Supply.Bar.threshold`, `Paid.bar` | `YM/Price/Intent.lean:127`, `:148` | `x^(-1/2) exp((log log x)²) ≤ 1` for all `x ≥ bar` | forces `bar ≳ 8.9·10⁵` (my numerics, not formalized) | both |
| `offset_tests`, `flat_limit` | `YM/UVExtension/Reports/Ultraviolet.lean:79`, `YM/UVExtension/Camp/Motto.lean:19` | Terminal coupling may be `bar + b`, `|b| < radius ≤ bar/16` | radius bound explicit | both |
| `History.Conv.band` | `YM/RG/History.lean:218` | `β N p m ∈ [β̂_m/2, 2β̂_m]`, `β̂_m = bar + slope·log(denominator m)` | yes | both |
| `History.Transfer`, `Running` | `YM/RG/History.lean:223`, `:229` | One step moves `β` by `slope·log(block)` up to `drift`; `|β − β̂_m| ≤ ε·scale m` eventually | slope `11 C_A/(24π²)` (`YM/Gauge/Colors.lean:184`); `drift` not | both |
| `WilsonRegularity.running` | `ChallengeSpec.lean:13` | Public form: `β(N,p)/log(1/a_N) → slope`, uniformly in `p` | no rate | both |
| `History.partition_eq` | `YM/RG/History.lean:242` | `∫ (rep N p m).eval = Z(fine torus, bare β)`, exact, every `m ≤ N` | exact | both |
| `History.Conv.good` (`Rep.Lawful`) | `YM/RG/History.lean:216`, `YM/RG/Activities.lean:98-111` | Per-site summable bounds on regular activities (`β̂^(-11/10)`) and large-field activities (`exp(−monitor^(1/5))`) | in terms of `β̂_m`, stage constants | both |
| `Rep.exponent_lo/hi`, `Rep.denominator` | `YM/Vac/Shelter.lean:101`, `:108`, `:114` | `log Z ≥ v·|Λ| − |Λ|·(per-site cost) − 4|Λ|·dim·log(16/s)` | per-site cost explicit (`treasury`, `YM/Vac/Treasury.lean:29`) | per-site constant uniform; error is extensive |
| `saved`, `raw_lost`, `field_independent`, `ceiling` | `YM/FullVolume/Scalar.lean:97`, `:68`, `:130`, `:44` | `e^{−scalar}·Z ≥ c(m,p) > 0` for all `N`; `Z → 0`; `v → −∞` as `N → ∞` | `c = exp(−O(|Λ_m|))` | in `N` only; `c` decays exponentially in the volume |
| `winding` | `YM/UVExtension/Upland/Summit.lean:56` | Normalized activities and `β N p m` converge as `N → ∞`, fixed `p, m` | no | not in `p` |
| `Directed.Move.forced`, `.δ` | `YM/PCalc/Band.lean:54-55` | Large-field bound and `|Δβ − α| ≤ 1` per step | no | both |

## Answers

- **Do these estimates bound `log Z(L×(2L)³)` against `log Z((2L)⁴)` up to `O(1)`?** No, for three
  independent reasons. (1) The rectangular box does not occur: all statements are for `(ℤ/n)⁴`.
  (2) The only bounds on `log Z` are of the form `v·|Λ| ± C·|Λ|`, with `|Λ|` the number of unit
  cells and `v` a constant that depends on `(N, p)`, tends to `−∞`, and is never compared between
  two volumes. An `O(1)` statement needs the bulk terms to cancel between the two boxes; nothing
  supplies that. (3) The bare coupling `β N p N` is tuned separately for each period so that the
  terminal coupling is exactly `bar`; I found no statement comparing it between periods.
- **Terminal coupling.** `β = bar` at unit physical spacing, i.e. `g² = 4/bar ≲ 4.5·10⁻⁶`. It can
  be moved by at most `bar/16`. The flow cannot be stopped later: `bar` is a lower threshold that
  every estimate needs (`1 < β̂`, small-field threshold `≤ 1`, all `betaEntry` gates,
  `YM/Price/Intent.lean:154`). The unit box is smaller than the scale where a gap can appear by a
  factor of order `exp(bar/slope)`. This agrees with §4 of the seed challenge: control only where
  the coupling is small cannot certify the seed.
- **Which extra estimate gives the seed?** `TerminalSeed` below, after `RectFlow`. Because
  `partition_eq` is exact, that estimate is the seed inequality itself for the fine lattice
  (`terminal_eq_seed0`). The construction converts the problem into the same problem for the
  effective action at coupling `bar`; it does not reduce it.

## Proved (exact statements)

`F : LogZ` is any family `β a b c d ↦ log Z`; `su2LogZ` is `R5.FwG su2`; `ScalingSeed F` is T3 with
`F` as parameter and `scalingSeed_su2 : ScalingSeed su2LogZ ↔ SU2ScalingSeed := Iff.rfl`.

- `su2ScalingSeed_of_terminal` (headline): `Supplied su2LogZ D → RectFlow su2LogZ D logR →
  TerminalSeed D logR p₀ → 0 < K → 0 < β₀ → TwoLoopCoverage D p₀ K β₀ → SU2ScalingSeed`.
- `terminal_eq_seed0`: under `Supplied` and `RectFlow`,
  `2·logR N p b − logW N p b = seed0 (F (bare N p b)) (half N p)`.
- `terminalSeed_of_seed`: the seed at the bare couplings of the flow gives `TerminalSeed`.
- `supplied_taut : ∀ F, Supplied F (tautData F)`: `Supplied` holds for every family.
- `not_scalingSeed_twoVacua`, `not_terminalSeed_twoVacua`: for `Z ≡ 2`, `Supplied` holds, and
  `TerminalSeed` (for any data with `Supplied` and `RectFlow`) and the conclusion fail.
- `hypotheses_consistent`: for `Z ≡ 1` all hypotheses hold together.
- `su2_all_but_terminal`: for the genuine SU(2) family, `Supplied`, `RectFlow` and
  `TwoLoopCoverage` hold for tautological data. Only `TerminalSeed` has content.

## Assumes

Hypotheses of the headline theorem, all open for SU(2) and none proved here:

1. `Supplied su2LogZ D`: slope `> 0`; `1 < bar`; `0 < radius ≤ bar/16`; `den 0 = 1`, `den`
   strictly increasing; periods positive, divisible by 4, strictly increasing; band and one-loop
   running of the bare coupling at offset 0; `logW N p b = F(bare)(side,side,side,side)`;
   `v·period⁴ − treasury·period⁴ ≤ logW`. Each field cites its source line. This is my reduction
   of the construction to scalars. It is not derived in Lean from the OpenAI repository, which is
   not a dependency.
2. `RectFlow`: the flow identity on `L × (2L)³` at the same bare coupling. Not in the construction.
3. `TerminalSeed`: `2·logR − logW ≤ 0.058` at one period, all cutoffs with fine side `≥ 512`.
   The missing terminal-scale estimate.
4. `TwoLoopCoverage`: every `β ≥ β₀` is a bare coupling of the flow at period `p₀`, with fine
   side `≤ K·twoLoopLength β`. Not in the construction: its bare couplings are a discrete family
   of windows, and `Running` fixes the length only up to `exp(o(β))`.

## Limits and uncertain points

- `Supplied` keeps only what bears on `log Z`. The construction has much more (local activities,
  correlations); none of it is a statement about ratios of partition functions.
- Because `Supplied` holds for every family, hypotheses 1, 2 and 4 are satisfiable for SU(2) by
  tautological data. The tautological data has slope 1. With the SU(2) slope `11/(3π²)` the same
  check needs a two-loop correction of the bare coupling, which I did not formalize.
- I did not verify that `slopeConstant` for SU(2) equals `11/(3π²)` in the normalization of
  `twoLoopLength` (it needs `C_A = 8` in their inner product). The action normalization
  `1 − Re tr/n` and probability Haar do match ours.
- `band` and `running` are verified in the source at offset 0 only, and are stated so.
- The upper half of the extensive bound was not traced to one statement, so `Supplied` has only
  the lower half.
- `bar ≳ 8.9·10⁵` is a floating-point evaluation of `Bar.threshold`.
- About 9,500 files: I searched statements by name and by `partition`, `log`, `.v`; a statement
  about anisotropic boxes or volume comparison under an unrelated name could have been missed.

## Failed

Nothing was attempted beyond the above. No attempt was made to prove `TerminalSeed`.

## Next lemma

A version of `Rep.denominator` with an `O(1)` rather than extensive error: for two tori built
from the same local terminal action, `log W(L×(2L)³)·2 − log W((2L)⁴)` bounded by boundary and
winding terms only. At coupling `bar` I expect this to fail (heuristic of §4 of the seed
challenge: the terminal theory has no gap at that scale; not proved), so it would have to come
after a flow that continues to strong coupling, the open step of §7 of the seed challenge.
