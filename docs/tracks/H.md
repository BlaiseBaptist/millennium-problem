# Track H: flux sectors

Files (all in `YangMills/TrackH/`): `Twist` (twists, moving the stack), `Slices` (twisted trace of the
transfer kernel), `Operator` (centre action on L², sectors), `Algebra` (real-number lemmas),
`Sectors` (on `QTorus N`), `Main` (defect and seed). Everything compiles with `propext`,
`Classical.choice`, `Quot.sound` only.

## Definitions

- `Ztw G β N m`: partition function with sign `(-1)^(m i)` on the plaquettes `(x; 0, i)` with
  `x_0`, `x_i` fixed. `Zsec G β N e = 2⁻³ Σ_m (-1)^(e·m) Ztw G β N m`.
- On `box L L = L × (2L)³`: `qsec = Z_e/Z`, `pel = 1 - qsec 0`, `twistRatio m = Z_twist(m)/Z`.
- `Dsec e = 2 log Z_e(L) - log Z_e(2L)`, spatial sides `2L` in both terms.

## Proved

For every `G : UGroup d` with `-1 ∈ G` (SU(2): `neg_one_mem_su2`), `β ≥ 0`, and `L ≥ 2` where a box
of `defect` appears:

- `Ztw_eq`: the value is the same for every position of the stacks, one position per plane.
- `Ztw_pos`, `Ztw_le`: `0 < Z_twist(m) ≤ Z` (the upper bound for time extent at least 2).
- `sum_Zsec`: `Σ_e Z_e = Z`. `Zsec_nonneg`: `Z_e ≥ 0` (time extent at least 2).
  `Zsec_family`: `Z_e(t) = Σ_i μ_i^t` for all `t ≥ 2`, with `μ_i ≥ 0` independent of `t`.
- `exp_neg_defect`: `exp(-D) = Σ_e q_e² exp(-D_e)`.
- `defect_le_neutral`: `D ≤ D_0 - 2 log(1 - p_el)`.
- `pel_le`: `2 p_el (1 - p_el) ≤ 1 - exp(-D)` and `p_el ≤ 1 - exp(-D)`, with no smallness condition.
- `Dsec_zero_le`: `D < log 2 → D_0 ≤ D`. `necessary_of_defect`: `D ≤ 0.058 → D_0 ≤ 0.058 ∧ p_el ≤ 0.0291`.
- `seedAt_of_neutral_of_twist(_explicit)`: `256 ≤ L`, `D_0 ≤ 0.030` and `Z_twist(m)/Z ≥ 1 - 0.0158`
  for all `m` give `SeedAt G β L`. SU(2) form: `su2_seedAt`.
- `neutral_and_twist_of_seedAt` (converse): `SeedAt G β L` gives `D_0 ≤ 0.058` and
  `Z_twist(m)/Z ≥ 1 - 0.0582` for all `m`.
- `twistRatio_strong`: if `1 ≤ s`, `18 β s < 1`, `2 ≤ R`, `2R+1 ≤ L`, then
  `Z_twist(m)/Z ≥ 1 - 2·6(2L)⁴·8 s^(-(R-1))·β`.
- `hypotheses_hold_strong`: both hypotheses of the explicit theorem hold at `β ≤ 1/100`, `L = 512`.

The neutral sector dominates (`Z_e ≤ Z_0`) because `Z_twist(m) > 0`. This replaces the
Perron–Frobenius argument for the neutrality of the vacuum in the necessary bounds.

## Assumes

- `seedAt_of_neutral_of_twist*` and `su2_seedAt`: `hneutral` (bound on `D_0`) and `htwist` (bound on
  every `Z_twist(m)/Z`). Neither is proved outside strong coupling.
- The other theorems have no unproved mathematical input.

## Limits

- **The strong-coupling twist bound is read off from the seed.** It uses `twistRatio_ge_defect`
  (`Z_twist/Z ≥ 1 - 2D`) and the vendored bound on `D`. So at strong coupling it gives no new route
  to the seed. An independent proof would compare the twisted and untwisted single-link kernels with
  `Dob.compare_tv`, moving the stack away from each plaquette. That was not tried.
- **The split does not weaken the problem.** By the converse theorem the two hypotheses are necessary
  up to constants (0.030 against 0.058, 0.0158 against 0.0582).
- **It cannot see the gauge group.** U(1) contains `-1`, so every identity here holds for it too.
  The non-abelian input must enter in the proof of `hneutral` and `htwist`.

## Why the twist bound is open at weak coupling

`Z_twist(m)/Z → 1` as `L` grows says that forcing a centre flux through the `(0,i)` planes costs no
free energy, i.e. that a unit of electric flux has energy growing with `L`. This is 't Hooft's
criterion for confinement. Heuristically, in a Coulomb phase the flux spreads over the `L × 2L` plane
and costs an amount of order `β` independent of `L`, so the ratio stays away from 1. For SU(2) the
same happens in boxes smaller than the correlation length, which is where perturbative control ends.
Tomboulis (arXiv:0707.2179) proposed a proof; Ito and Seiler (arXiv:0901.4246) dispute it. Nothing in
this paragraph is formalized.

## Next lemma

An upper bound on `1 - Z_twist(m)/Z` at `2L` in terms of the same quantity at `L`, for SU(2) and
false for U(1). Without a step that separates the two groups, neither hypothesis can be reached at
weak coupling.

## Credit

The centre action on the slice, the invariance of the kernel, `Ω_m`, the projectors and their
commutation with `T` are adapted from `Pure3Center.lean` and `Pure3Sectors.lean` in
JoseClaudioSJr/yang-mills-mass-gap-lean (MIT, © 2026 José Cláudio da Silva Junior). The exact split and
its thresholds are stated on paper in section 3 of that repository's `docs/SEED_CHALLENGE.md`.
The slicing lemmas in `Slices.lean` follow the vendored `R5_Partition.lean` and `R5_Trace.lean`.
