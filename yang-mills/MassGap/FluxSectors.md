# Track FX: flux sectors for `SO(3)`

The mass gap is not proved. For `SO(3) = SU(2)/{±1}` the clause `SectorsInvisible` of
[LocalBox.md](LocalBox.md) is **replaced**: it is no longer assumed. Three other statements take its place.
One is about configurations only, and two are ultraviolet statements at fixed period. **All are open in Lean.**
The two finite-box clauses stay open as before.

Files, in import order: `FluxSectorsMix`, `FluxSectorsRule`, `FluxSectorsCore`, `FluxSectorsDecay`, `FluxSectors`.
Axioms: `propext`, `Classical.choice`, `Quot.sound`. No code was copied from outside the project; some proofs
adapt those in `LocalBox*.lean`.

## 1. What was wrong in the plan

1. **Eight sectors are too few.** On the space-time torus there is a flux through each of the six planes, not only
   the three spatial ones, so there are 64 classes. With eight, `Sector.joined` is false: the flux through a plane that
   contains the time axis does not change under changes of one cell, and a conserved quantity is constant on a
   joined support (`Joined.constant`, Lean). That the flux is conserved and takes both values is a paper argument.
   `BoxCondition` would fail too, by `conserved_of_mixing`.
2. **`Sector.joined` is doubtful even with 64.** It asks for a path from *every* allowed configuration. If bad cubes
   are dense and their lines are almost at the length limit, each change of one cell may join two lines into a
   forbidden one. I have neither a proof nor a counterexample.
3. **`Sector.split` is true**, for every cube with `2r + 4 ≤ P`. It is now a theorem.

**Smallest change of the definition:** drop `joined` from `Sector`. Ask instead that most configurations, the *core*,
be joined to a reference configuration. `LocalSector` is `Sector` without `joined` and with values 0 and 1.

## 2. The sectors in Lean

- A 3-cube is `clean` if its links lift to `SU(2)` with all six plaquettes of positive trace. Otherwise it carries a
  monopole, or has a plaquette that is a rotation by `π`. No lift is chosen.
- `fluxRule`: no connected set of bad cubes extends over half a physical unit.
- Two allowed configurations are in the same class if changes inside contractible cubes join them. On paper these
  are the flux classes, up to exotic extra ones. The definition makes the Markov property provable without
  homology, because the class can be read outside the cube.
- `fluxCore`: in each cube of `2L + 1` lattice steps, with `L = (log₂ 1/a)²`, at most `L/100` of the 3-cubes are bad.
- `fluxSectors`: the classes that meet the core. The rest counts as left out.

## 3. Proved in Lean

| Theorem | Content |
| --- | --- |
| `CellRule.split` | The Markov property of every class, for any open local rule |
| `core_mixing` | The finite-box condition gives decay with mean-square constants if only the core is joined |
| `means_agree`, `meanSq_agree` | **Item 3.** Local means agree between sectors, from the finite-box condition |
| `localDecay_of_core` | `LocalDecay` from the clauses, for any sectors with a common local rule |
| `localDecay_of_cover` | The same for flux sectors of any covering group |
| `localDecay_of_fluxSectors` | The same for `SO(3)`, with the ultraviolet clause in two parts |
| `massGapStrongFor_of_fluxSectors` | The strong goal for such a group, from the published theorem and the clauses |
| `coreReached_trivial`, `coreRare_univ` | With the rule that allows everything, the new clauses are theorems |

**How item 3 works.** Heat baths in two sectors have the same inner factor, so they are the same maps. Iterate them on a
bounded local observable. In each sector the result is nearly constant on the core. The two reference configurations
agree near the origin, so finite speed makes the two constants nearly equal. Cutting off the observable replaces its
sup norm by mean squares, which `CoreSmooth` bounds.

## 4. The hypotheses of `localDecay_of_fluxSectors`

| Hypothesis | Kind | Do I believe it? |
| --- | --- | --- |
| `Upstream.Realizes C` | Published theorem, not verified here | |
| `CoreBox` | **Open.** Finite box, as `BoxCondition` | As for SU(2): moderately |
| `CoreSmooth` | **Open.** Finite box, ultraviolet, as `SmoothInBoxes` | Yes |
| `RuleReached` | **Open.** Configurations only, no measure. On the whole torus, not one box | Yes, from a sketch |
| `PowerInsertions` | **Open.** Insertions are at most a power of `1/a` | Yes for usual lattice fields |
| `PowerRare` | **Open.** At fixed period, leaving the core has probability below every power of `a` | Yes, from a sketch |

`RuleReached`: there are finitely many reference configurations in different classes, equal within a quarter period
of the origin. Every core configuration is joined to one of them by at most `K P^K` changes of one cell, with `K`
independent of the spacing.

*Sketch.* The references are 64 fields of rotations about one axis, with the flux half a period away. In a core
configuration the bad cubes are few, so clean shells surround them. Lift to `SU(2)` between the shells, and remove the bad
cubes shell by shell. Then deform to the reference in blocks of `L` steps. `π₀`, `π₁` and `π₂` of `SU(2)` vanish, so
nothing obstructs this at the block scale. Separated blocks are changed together, so the number of changes does not
depend on the spacing. **Weakest point:** that no intermediate step makes a long line when plaquettes are only known to
have positive trace.

`PowerRare`: *Sketch.* A bad cube has a plaquette away from `1`. Chessboard estimates apply, since the period is divisible
by 4 (`Trajectory.periodFour`). They give each such plaquette a factor `a^c`, up to logarithms. A bad window has
at least `L/100` bad cubes, so its probability is about `a^(c' L)`, below every power of `a`. The positions cost only
powers of `L` per cube. To formalize this one needs chessboard estimates for the Wilson measure and a lower bound on
the partition function.

A single small monopole loop is **not** rare: the number of places, `a⁻⁴`, probably beats its cost. So a rule
"no monopoles at all" would be wrong.

## 5. Does the published statement bound the insertions?

**No.** Read: `WilsonRegularity`, `LatticeData`, `WilsonData`, `GradedTokens`, `FixedPointReturns`, `ContinuumLimit`.

- They give continuity, gauge invariance, a fixed stencil and linearity. Moments are controlled only at separated
  points.
- Cauchy-Schwarz needs the mean square of a word, which has coinciding points. Reflection positivity bounds a word
  paired with its own reflection, not its mean square.
- *Paper argument that `PowerInsertions` does not follow.* Add to an insertion a real, gauge-invariant bump of height `h`,
  supported where one plaquette lies in a tiny set of probability `q`. At fixed spacing the moments at separated
  points change by about a power of `h q`. Take `q` very small and `h = q^(-3/4)`. The limits do not change, but `h` can
  exceed every power of `1/a`. I did not check this against each clause in Lean.

So the bound has to come from the explicit insertions of the published construction, or be added to the statement.

## 6. Not settled

- Lean proofs of the open hypotheses above.
- That the classes are the 64 fluxes. No theorem depends on it, but `RuleReached` was only thought through for them.
- A `GaugeGroup` for `SO(3)` with its `DoubleCover`. The project has none, so the theorems take the cover as data.
- For other quotients, `localDecay_of_cover` needs only a `Cover`. I did not check its clauses on paper.

## 7. To add elsewhere

- `MassGap.lean`: `import MassGap.FluxSectorsMix`, `MassGap.FluxSectorsRule`, `MassGap.FluxSectorsCore`,
  `MassGap.FluxSectorsDecay` and `MassGap.FluxSectors`, each on its own line.
- `Audit.lean`: `#print axioms` for `YangMills.LocalBox.localDecay_of_core`,
  `YangMills.LocalBox.localDecay_of_cover`, `YangMills.LocalBox.localDecay_of_fluxSectors` and
  `YangMills.LocalBox.massGapStrongFor_of_fluxSectors`.
- `README.md`, row `openDecay`: "For `SO(3)`, `SectorsInvisible` is replaced by a statement about configurations and two
  ultraviolet ones, all open ([FluxSectors.md](MassGap/FluxSectors.md))."
- `LocalBox.md`, section 4: 64 flux classes, not eight.
