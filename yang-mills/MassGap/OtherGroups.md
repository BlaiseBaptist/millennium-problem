# Track OG: groups that are not simply connected

The mass gap is not proved. The hypothesis `openGap` of `yangMillsMassGap_of_seed` is expected to be
**false** for `SO(3)`. That is not proved. It is replaced here by a weaker one, which is open.

Files: `OtherGroups.lean` (repair), `OtherGroupsFlux.lean` (refutation from a flux hypothesis).

## 1. What `PhysicalGap` demands

`LatticeGap` bounds **every** eigenvalue of the transfer operator on the periodic torus except one, and
the whole excess of the partition function (`LatticeGap.second_le`, `LatticeGap.purity`). It is not
restricted to states made by local observables. `PhysicalGap C m` asks this at every large period, for
infinitely many spacings: spacing to zero first, then volume.

### Why it should fail for SO(3)

Physical argument, not proved. `L` is the physical side, `a` the spacing, `σ` the string tension.

- A periodic `SO(3)` torus sums over all 't Hooft twists of `SU(2)`. The sum over the three temporal
  twists keeps electric flux zero. The three spatial twists label magnetic flux classes: 8 sectors.
- **Splitting in the continuum at fixed `L`.** In the confining regime a twist through a plane costs
  free energy about (transverse area) × `σ exp(-σ L²)`. So the energy of magnetic flux is about
  `σ L exp(-σ L²)`. With `√σ = 440 MeV`, `σ L²` is about 5 at 1 fm and 20 at 2 fm. The splitting is
  positive at fixed `L` and tends to 0 as `L` grows. This order of limits is the one in `PhysicalGap`, so
  for each `m > 0` it fails at all large periods.
- **Symmetry check.** On `L⁴` a spatial twist has the same free energy as a temporal one. The latter
  tends to 0 with volume in the confined phase; this is the usual order parameter.
- **Lattice monopoles.** They are what changes the flux class at positive spacing. To change it,
  a monopole line must wind around the torus: `L/a` lattice steps, each costing action of order `β`.
  The rate is `exp(-c β L/a)`, and `β` grows like `log(1/a)`. This vanishes as `a → 0` at fixed `L`,
  far below the splitting above. Small monopole loops do not change the class. The couplings are far beyond
  the bulk transition of `SO(3)`.
- **Other regimes.** In a box much smaller than 1 fm the energies are of order `1/L` or smaller; this does not
  matter, since the period goes to infinity. In a Coulomb phase magnetic flux would cost about
  `1/(g² L)`, which also tends to 0. `PhysicalGap` survives only if magnetic flux has an energy bounded
  below at large `L`, which would be a Higgs-like phase. That is not expected.
- The same count for `G = G̃/K` gives `|K|³` sectors.

**How sure.** Very likely, at the level of confinement itself. The dependence on `L` is as unproved as
confinement. Literature: de Forcrand and Jahn, [hep-lat/0211004](https://arxiv.org/html/hep-lat/0211004)
(checked through extracted quotes only): periodic `SO(3)` sums over all twist sectors, monopoles are exponentially
suppressed at weak coupling, and the electric twist free energy tends to 0 in the confined phase. They did
not simulate the confined phase of `SO(3)`, which would need about `700⁴` sites. Aharony, Seiberg and
Tachikawa, [1305.0318](https://arxiv.org/pdf/1305.0318) (search summary only): at `θ = 0` the theory `SO(3)₊`
has a gap and a Z₂ gauge theory at low energy. That gives 8 ground states on a torus and one local vacuum.

## 2. Proved in Lean

- `FluxSplitting C`: for every `ε > 0`, at arbitrarily large periods and all small spacings, a second
  eigenvalue lies within physical energy `ε` of the top. **Hypothesis.**
- `FluxDegenerate C`: `Z(2l × l³) ≤ (1 - δ) Z(l⁴)²` at arbitrarily large periods. **Hypothesis**, a
  statement about two partition functions. Expected ratio: `1/8`.
- `not_physicalGap_of_fluxSplitting`, `not_physicalGap_of_fluxDegenerate`: either one refutes
  `PhysicalGap C m` for every `m > 0`.
- `not_seedAlongCouplings_of_fluxSplitting`: the box test fails too.
- `openGap_false_of_fluxSplitting`: one published family with flux splitting makes `openGap` false.

An unconditional disproof needs an upper bound on the energy of magnetic flux at large physical volume.
The ℤ₂ proof (`YangMills/TrackCV/Flux.lean`) does not carry over: it uses electric flux and a discrete group.

## 3. The repair

`C.LocalDecay m` (**open**, for every group): for each word of insertions and each test there is a constant
`K` such that, for each time distance `s ≥ 1` and error `η > 0`, at all large periods and infinitely many
spacings, `|⟨Θw · w(s)⟩ - |⟨w⟩|²| ≤ K exp(-m s) + η`.

| Theorem | Content |
| --- | --- |
| `yangMillsMassGap_of_localDecay` | `UpstreamExistence` and `LocalDecay` for some `m > 0` give `YangMillsMassGap`, all connected simple groups |
| `massGapFor_of_localDecay` | one group, one family |
| `yangMillsMassGap_of_seed_or_localDecay` | box test for simply connected groups, `LocalDecay` for the others |
| `localDecay_of_physicalGap` | `PhysicalGap C m` implies `LocalDecay C m` for a published family |
| `energyGap_of_decays` | the single-limit form: `T.Decays`, any constant |
| `localDecay_of_clusters` | clustering of all limits implies `LocalDecay` |

**Is it the weakest?** It is the weakest form I found on this route, not a proved minimum. It weakens
`T.Clusters` by allowing any constant. It is not shown to be necessary: a gap in the selected phase does not exclude
other phases with different local expectations, and then the mixture would not cluster. The rate could also
be allowed to depend on the sequence of volumes, since the goal fixes it only afterwards.

### Why flux does not break it

- Insertions have a fixed finite stencil (`WilsonRegularity.localSupport`). On a large torus they cannot
  measure flux through a whole plane. Up to winding monopole lines they do not connect flux classes.
- So a torus moment is a weighted mean over classes. `mixture_connected`: its connected part is the mean
  of the connected parts plus the variance of the one-point values. The energy splitting does not enter.
- `sectors_cluster`: if each class clusters up to `κ` and one-point values differ by at most `δ`, the mixture
  clusters up to `κ + δ²`. Flux classes should differ locally by about `exp(-σ L²)`, so `δ → 0`. That is the
  `η` in `LocalDecay`. These two are statements about finite sums; the link to the lattice is on paper.
- In the limit, `ConstructionLaws` makes every phase a Wightman theory with a unique vacuum, whatever
  the hypothesis. If flux classes look alike locally they give the same phase, not eight. The eight states
  belong to the torus, not to infinite space.

What would break `LocalDecay`: flux classes with different local expectations in infinite volume, a massless
particle, or several true phases. None is expected.

## 4. SU(2) and other simply connected groups

I expect no hidden problem of this kind. A periodic torus has no magnetic flux classes. If the centre is not
trivial there are electric flux classes, 8 for `SU(2)`. Their energy is about `σ L`, which grows. So:

- `PhysicalGap` is expected to be true. The sectors are nearly degenerate only in small boxes, or in a
  deconfined phase at zero temperature.
- On the box `L × (2L)³` the flux weight is about `3 exp(-2σL²)` and the glueball weight about
  `(2L)³ (m/2πL)^{3/2} exp(-mL)`. The test needs their sum below about 0.029. With `m = 1.6 GeV` a rough
  estimate gives passing boxes from slightly under 1 fm. `K` must allow that size.
- So "flux weights must become small" is right, but not enough: glueball weights must be small too. By
  Track CV the seed at fixed coupling equals a uniform gap plus an ultraviolet bound.
- For groups with trivial centre (`G₂`, `F₄`, `E₈`) there are no flux classes at all.

The seed is still stronger than needed. `yangMillsMassGap_of_localDecay` does not use it.

## 5. From SU(2) to SO(3)

`LocalDecay` for `SO(3)` could follow from the `SU(2)` statement only if that is strengthened to all twisted
boundary conditions, with local expectations independent of the twist as the volume grows. One must also show
that `SO(3)` at weak coupling is a sum over twisted `SU(2)` systems up to small monopole loops, and that the two
lattice actions and their couplings have the same continuum limit; none of this is proved.

## Not settled

- Any unconditional proof that `PhysicalGap` fails for `SO(3)`.
- Lean proof that `FluxSplitting` and `LocalDecay` can hold together for one gauge family.
- Whether `Decays` implies `Clusters` under the laws (expected).
- `MassGap.lean`, `Audit.lean`, `README.md` and `AssemblyAll.lean` are unchanged. The README row for
  `openGap` should point to `LocalDecay`.
