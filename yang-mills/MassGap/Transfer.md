# Track CT: from the lattice gap to clustering of the limit

This does not prove the mass gap. It discharges interfaces of `TransferPlan.lean`; the construction
with a passing box is still an input.

| Interface | Theorem | File |
| --- | --- | --- |
| N `SpectralRepresentation` | `spectralRepresentation` | `TransferGlue.lean` |
| O `BoxToLatticeGap` | `boxToLatticeGap` | `TransferGlue.lean` |
| P `GapToClustering` | `Transfer.gapToClustering` | `TransferClustering.lean` |
| R `MixtureToSelected` | `Spectrum.mixtureToSelected` | `SpectrumR.lean` (other track) |
| L `DecayToGap` | `decayToGap` | `SpectrumL.lean` (other track) |
| M `EuclideanToHamiltonian` | proved | `SpectrumM.lean`; combined in `AssemblyAll.lean` |

## How P is proved

1. `TransferSlab*`: slab observables are operators; adjoint is time reflection, composition is
   concatenation of windows. Ported from JoseClaudioSJr (MIT, `2c29c74`).
2. `TransferTorus`: `hasSum_trace_read`, a Wilson moment of a window observable is a trace.
3. `TransferMoment`: `exists_gapped` moves the gap and the thermal bound of `LatticeGap` to the
   actual transfer operator (partition functions determine the top eigenvalue).
   `moment_clustering` is the inequality between moments on one torus.
4. `TransferSpectral`: `paired_sub_single_le`, the Hilbert-space inequality.
5. `TransferWord`, `TransferWindow`: smeared words are window observables; `TokenLaws` turn
   reflected and shifted tests into reflected and shifted configurations. Tests vanish near the
   seam of the torus, where `valMinAbs` does not commute with shifts and reflections.
6. `TransferClustering`: the limit.

## The thermal error

With `P_s` the pair moment, `e` the one-point moment, `t = exp(-m (period - R - 1))`:

`|P_s - |e|^2| <= exp(-m (s - 1)) |P_1| + 4 sqrt t |P_1| + sqrt t sqrt |M|`.

`M` pairs the pair test, moved to positive times, with its own reflection. It is a `smear` of a
fixed separated test **on the same torus**, so `Converges` bounds it. No sup norm is used.
`clustering_by_correlations` was not used: its thermal term lives on a shorter period, which
`Converges` does not control.

## For the coordinator

The new modules are not imported in `MassGap.lean` or `Audit.lean`, because this track may not
edit existing files.
