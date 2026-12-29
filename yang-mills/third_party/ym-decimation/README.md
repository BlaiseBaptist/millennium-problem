# Decimation flow, copied from the lattice project

Our own code (same author), from the project `millennium-problem`, branch `yang-mills-lean`, commit
`b07e0a725ea34e7211337b206e8f394b29f753b4`.

- Unchanged: `YangMills/TrackF/{Flow,MK,Groups,Moments,Characters}.lean`,
  `YangMills/TrackBE/{Angle,Gain,Conv}.lean`, `YangMills/TrackSF/{Spread,Step}.lean`.
- `YangMills/Decimation.lean` is made of excerpts from `TrackF/{Comparison,Positivity}.lean`,
  `TrackME/Orbit.lean` and `TrackSF/Flow.lean`. Its header lists the one change: `defect G β L` is written out as
  `E8.seed0 (R5.FwG G β) L`, because `YangMills/Target.lean` and `MassGap/AssemblySU2.lean` declare the same names.

Added later, from the same branch: `YangMills/TrackLB/Margin.lean` (unchanged) and `YangMills/TrackOS/Loss.lean`
(an excerpt), with checksums in `SHA256SUMS-LB`; `YangMills/TrackTD/`, with checksums in `SHA256SUMS-TD`.

It uses `YangMillsMassGap` from `third_party/ym-corridor`, which is identical in both projects.
`SHA256SUMS` covers the Lean files.
