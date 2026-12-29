# Track FX: flux sectors for `SO(3)`

The mass gap is not proved. For `SO(3) = SU(2)/{±1}` the clause `SectorsInvisible` of
[LocalBox.md](LocalBox.md) is **replaced**: it is no longer assumed. Of the three statements that took its place,
`PowerRare` is now **a theorem**, and so is `PowerInsertions` for the published family of every simple group
(section 5). `RuleReached` (configurations only) is open. The two finite-box clauses stay open as before.

Files, in import order: `FluxSectorsMix`, `FluxSectorsRule`, `FluxSectorsCore`, `FluxSectorsDecay`, `FluxSectors`,
`FluxSectorsSO3`, `FluxSectorsChess`, `FluxSectorsLarge`, `FluxSectorsClean`, `FluxSectorsRare`.
Axioms: `propext`, `Classical.choice`, `Quot.sound`. `FluxSectorsChess` and the section "Small balls" of
`FluxSectorsLarge` are copied from our own project `millennium-problem` (same author, commit `3663ca1`, SHA-256 of each
source in the headers), with namespaces renamed. Nothing else is copied; some proofs adapt those in `LocalBox*.lean`.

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
| `SO3.isSimple`, `SO3.isConnected`, `SO3.cover` | `SO(3)`, as the real unitary 3 by 3 matrices of determinant 1, is simple, connected and doubly covered by `SU(2)` |
| `large_field` | For every gauge group, even side and `β ≥ 1`: all plaquettes of `S` have action at least `t` with probability at most `(A β^k e^(-βt))^|S|` |
| `clean_of_small` | A cube whose six plaquettes have small action is clean, for any compact cover |
| `powerRare_fluxCore`, `powerRare_of_realizes` | **`PowerRare`**, for any compact cover, and for the published families |
| `localDecay_of_small`, `SO3.massGapStrong_small` | The conclusions without `PowerRare`, with a core of small fields (section 4) |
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
| `PowerInsertions` | **Proved** for the published family (section 5), not for every family with `Upstream.Realizes` | |
| `PowerRare` | **Proved**, `powerRare_of_realizes` | |

`RuleReached`: there are finitely many reference configurations in different classes, equal within a quarter period
of the origin. Every core configuration is joined to one of them by at most `K P^K` changes of one cell, with `K`
independent of the spacing.

*Sketch.* The references are 64 fields of rotations about one axis, with the flux half a period away. In a core
configuration the bad cubes are few, so clean shells surround them. Lift to `SU(2)` between the shells, and remove the bad
cubes shell by shell. Then deform to the reference in blocks of `L` steps. `π₀`, `π₁` and `π₂` of `SU(2)` vanish, so
nothing obstructs this at the block scale. Separated blocks are changed together, so the number of changes does not
depend on the spacing. **Weakest point:** that no intermediate step makes a long line when plaquettes are only known to
have positive trace.

*A way around it.* `PowerRare` holds whatever size "near `1`" has. So the core may ask for plaquettes within `δ` of `1`,
for any fixed `δ > 0`, except in few cubes, while the rule stays as it is (`coverAt`, `smallSectors`). The core gets
smaller (`fluxCore_small`), so `RuleReached` asks less. **Prefer `SO3.massGapStrong_small`.** Away from the bad cubes the
fields are then smooth at the scale of about `δ^(-1/2)` steps, and the step needed is to fill in smooth `SU(2)` fields with
curvature at most a constant times larger. *Guess:* this follows from known theorems on null-homotopies with linear
Lipschitz bounds. I have not checked it, and nothing of `RuleReached` is in Lean.

`PowerRare`, how the proof goes. If all six plaquettes of a cube are near `1`, lift a tree of its links in any way; five
small lifts fix the other links, and the sixth plaquette is a product of conjugates of these five. So a bad cube has a
plaquette of action at least a fixed `t`. A plaquette lies in at most 20 cubes as counted, so a bad window has
`n > L/2000` such plaquettes. Chessboard estimates (`4 ∣ period` gives even sides) and `β ≥ c log(1/a)` bound the
probability by `(P/a)⁴ (C L⁴ a^c')ⁿ`: the entropy is the factor `L⁴`. As `n` grows like `(log(1/a))²`, this is below every
power of `a`. The lower bound on the partition function uses that balls in the group have at least polynomial Haar
measure, which follows from doubling, so it needs no computation in the group.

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

So the bound has to come from the explicit insertions of the published construction. **They satisfy it, and
this is proved in Lean** (`translation/Translation/Insertions.lean`). The argument, with places in the published source:

- An insertion is `a^(-d)` times a fixed polynomial in link entries, applied to `threshold^(-grade)` times the
  coefficients `T⁻¹ v` (`YM/Source/Insertion.lean:79`, `:87`; `YM/Source/Local.lean:104`;
  `YM/Source/Construction.lean:42`; `YangMills/PerturbativeMatching/NativeLattice.lean:22`). Link entries are bounded.
- `threshold⁻¹ ≤ (b + c log(1/a))^(1/2)`, since `monitor ≥ 1` (`YM/RG/History.lean:70-74`).
- `|T⁻¹ v| ≤ (∏ columns(m+1)) |v|` over the steps from the reference level to the cutoff
  (`YM/Source/Insertion.lean:95`, `:103`, `:111`).
- `columns(m+1) ≤ block(m)^(1/16)` (`YM/RG/History.lean:106-109`, with `J ≥ 4` from `:64`). The blocks multiply to at most
  `1/a`, so the product is at most `a^(-1/16)`.

So the insertion is at most a constant times a power of `1/a`, uniformly in the period, the site and the field. The Lean
proof uses larger exponents than these.

`translation/Translation/InsertionsWitness.lean` names the family, for every simple group, as `CalibrationWitness.lean`
does for `SU(2)`: `family g hg` is the family of `YM.Independent.fundedRun`, read off the compiled proof of
`jointExistence`. All in the namespace `YangMills.PublishedInsertions`:

| Theorem | Content |
| --- | --- |
| `powerInsertions` | `PowerInsertions` for every family with the published properties `Makes`, any gauge group |
| `witness`, `realizes` | The published family of a simple group is `family g hg`, and it satisfies `Strong.Realizes` |
| `exists_powerInsertions` | For every simple group there are `B` and `C` with `Strong.Realizes B C` and `PowerInsertions C` |
| `SO3.massGapStrong` | The strong goal for `SO(3)` from `CoreBox`, `CoreSmooth` and `RuleReached`, all **open**, for the one family `SO3.family` |

These need the built published proof, so they are not part of `lake build` or `translate.sh`. They were compiled in the
sandbox on the build machine, and `leanchecker` replayed them and the flux modules there. That replay covers our modules
only; it takes the published ones as compiled.

## 6. Not settled

- Lean proofs of the open hypotheses above. `RuleReached` waits for the check of `BoxCondition` at weak coupling.
- That the classes are the 64 fluxes. No theorem depends on it, but `RuleReached` was only thought through for them.
- For other quotients, `localDecay_of_cover` needs only a `Cover`. I did not check its clauses on paper.

## 7. To add elsewhere

- `translation/README.md`, table of files: "`Translation/Insertions.lean`, `InsertionsWitness.lean` | The published
  insertions are at most a power of `1/a`, and the strong goal for `SO(3)` from three open clauses about one named family;
  needs the built proof and is not run by `translate.sh`. See `MassGap/FluxSectors.md`".
- `README.md`, row `openDecay`: "for `SO(3)` its sector clause is replaced by a statement about configurations, which is
  open ([FluxSectors.md](MassGap/FluxSectors.md))."
