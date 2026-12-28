# Track X: reflection positivity in all directions; the purity threshold

Status: the threshold was not raised past the known optimum 0.0594. Proved instead: the purity
induction with free parameters, three new rows, monotonicity and a doubling map below the
threshold, pressure monotonicity. Files: `YangMills/TrackX/{General,Rows,Wilson}.lean`.
Axioms: `propext`, `Classical.choice`, `Quot.sound` only. Each file checked with
`scripts/lean-slot lake env lean -j2`; `General` and `Rows` also built as modules.

## Proved

Abstract (`Z` with `Syl.SymSpec`, `a(S) = Syl.A4 Z S (2S) (2S) (2S)`, `φ = Syl.phi`).
`Barrier q` means `q > 0`, `e^{-q} ≤ 1/4` and `Syl.HypC (q/3) r` for all `0 < r ≤ e^{-q}`.

- `purity_general` (General.lean:147): `Barrier q`, `L ≥ 2`, `κ ≥ 0`,
  `a(L) ≤ φ(exp(-(κ + q + q/L)))` give `a(S) ≤ φ(exp(-(κ S/L + q + q/S)))` for all `S ≥ L`.
- `purity_decay` (:172): same hypotheses, `a(S) ≤ 2 exp(-κ S/L)`.
- `defect_doubling` (:200): `0 < B ≤ e^{-(q + q/L)}`, `a(L) ≤ φ(B)` give
  `a(2L) ≤ φ(B² e^{q + 3q/(2L)})`.
- `defect_antitone` (:249): `a(L) ≤ φ(e^{-(q + 2q/L)})` gives `a(S') ≤ a(S)` for `L ≤ S ≤ S'`.
- `log_Z_le_volume` (:311): for boxes `2 ≤ (a,b,c,d) ≤ (a',b',c',d')` coordinatewise,
  `log Z(a',b',c',d') ≤ (a'b'c'd'/abcd) log Z(a,b,c,d)`.
- `barrier_q0` (Rows.lean:64): `Barrier 3.486`. No margin, against `c = 3.4835` with margin 0.01
  upstream.
- `purity_160` (:185): `L ≥ 160`, `a(L) ≤ 0.058` give `a(S) ≤ 2 exp(-S/(500 L))`, `S ≥ L`.
- `purity_1024` (:205): `L ≥ 1024`, `a(L) ≤ 0.059` give `a(S) ≤ 2 exp(-3S/(1000 L))`.
- `purity_4096` (:227): `L ≥ 4096`, `a(L) ≤ 0.0592` give `a(S) ≤ 2 exp(-S/(500 L))`.
- `seed_160`, `seed_1024`, `seed_4096` (:197, :218, :239): the same hypotheses give
  `a ≤ 0.058` at `28L`, `19L`, `28L`.

Wilson theory, every `G : UGroup d`, `β ≥ 0` (Wilson.lean):

- `seedAt_of_160` (:43), `seedAt_of_1024` (:48), `seedAt_of_4096` (:53): the relaxed seeds give
  `SeedAt G β (28L)`, `(19L)`, `(28L)`.
- `T2_iff_160` (:68): `SU2AllCouplings ↔ ∀ β ≥ 0, ∃ L ≥ 160, defect ≤ 0.058`.
- `T2_iff_4096` (:79): `SU2AllCouplings ↔ ∀ β ≥ 0, ∃ L ≥ 4096, defect ≤ 0.0592`.
- `T3_of_160` (:91), `T3_of_1024` (:102): T3 follows from the relaxed forms (`K` becomes `28K`,
  `19K`).
- `wilson_defect_antitone` (:114), `wilson_defect_doubling` (:122) with `q = 3.486`.

## Assumes

Nothing beyond the hypotheses written in each statement. `Wilson.lean` imports Track A's
`symSpec`.

## What the numbers mean

- Question 2. The best threshold proved is 0.0592 (at `L ≥ 4096`), against the upstream 0.058 and
  the optimum 0.0594 of this argument. The gain is 2%, and it costs a larger `L` and a rate
  `1/(500L)` instead of `1/(100L)`. The useful row is probably 160: same constant, smaller box.
  `φ(e^{-(3.486 + 3.486/L)})` is the limit of `purity_general` at `κ = 0`: 0.05815 at 160,
  0.05861 at 256, 0.05919 at 1024, 0.05939 as `L → ∞`.
- Question 3. Below `φ(e^{-(q + 2q/L)})` (0.0569 at 160, 0.0578 at 256, 0.0590 at 1024) the
  defect is antitone in `S ≥ L`. The doubling map `B ↦ B² e^{q + 3q/(2L)}` contracts exactly for
  `B < e^{-(q + 3q/(2L))}`, so `x* = φ(e^{-(q + 3q/(2L))})`: 0.0575 at 160, 0.0582 at 256,
  0.0594 in the limit. This is the purity threshold again, not more.
- Question 1. `log_Z_le_volume` is the only chessboard-type statement proved, and it is derived
  from the spectral representation, not from the Wilson measure.

## Failed, and why

- Raising the threshold past 0.0594. Tried on paper: replacing the infinitesimal step by a block
  step of factor `k` (cross three sides by `k`, then time by `k`). With the linearised cost the
  condition is `log(1/ρ) > 3 k log k/(k-1)`, which is smallest as `k → 1`; one-shot doubling needs
  `ρ < 1/64`, defect about 0.031. So the infinitesimal induction is the best order of these two
  moves. Doing time before space needs a crossing lemma from a side shorter than `2s`, and that
  brings in the defect of a differently shaped box, which the seed does not control.
- Using all four axes at once. Crossing the three sides simultaneously uses the same three loss
  estimates in sequence; no gain found. Diagonal reflections and gauge invariance are not in
  `SymSpec`, and nothing was proved from the Wilson measure directly.
- Not attempted: the loss lemma for `r > 1/4`; chessboard estimates proper; question 4.

## Unproved remarks (not in Lean)

- Question 4. An area law bounds the energy of electric flux sectors from below, hence the
  electric weight `p_el` of SEED_CHALLENGE section 3, and 't Hooft loop decay does the same
  through the twisted partition functions. Neither bounds the neutral part `D_0`, which needs a
  bound on the number of light neutral states per volume. Conversely the seed gives a gap
  (Track A) and so a bound on `p_el`, but no string tension by this route.

## Next lemma

A crossing lemma from a side `b < 2s`: bound `a(s; w, c, d)` by `a(s; b, c, d)` and the defect
of the box with `b/2` as time. That is what would let time steps precede space steps, the only
order in which the count above is not forced to 3.

## Credit

Purity theorem and its induction: SYLforge (one-box.tex, section 4). Lean proofs of `Syl.cross`,
`Syl.Spec.time_step`, `Syl.barrier` and the induction that `General.lean` follows: José Cláudio
da Silva Junior (MIT). The optimum 0.0594 is stated in his SEED_CHALLENGE.md.
