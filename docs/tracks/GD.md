# Track GD: the defect at sides 8 and 16, stopped before the measurement

2026-12-28. **Verdict: not decided, at every width and at both L.** The production run was stopped on request after under 4 of about 710 minutes, when the project closed. The boxes that matter were not run. What is left is a tested GPU program, a fixed plan and a complete curve at side 2. **The mass gap is not proved**, and nothing here bears on it. All numbers [computed].

`D(k, L) = 2 log Z(L x (2L)^3) - log Z((2L)^4)` at width `k` on the tuned orbit; `X(k, L) = D(k, 2L) - D(k', L)`, `k'` the next width at `M = 5`.

## Method

- One ring of length 2L and two rings of length L run side by side on the GPU, with the same random numbers. A gauge rotation aligns them at each sweep. Much of the bulk noise cancels in the difference.
- **Width path** (production): `dD/dk` is the difference of `<d log f/dk>`; integrate from a width where `D` is nearly 0. One curve per L gives all widths and all `M`.
- **Slice path** (checks): weaken the two joining time slices by a factor `a`. At `a = 0` both systems are equal, so `D` is an integral over `a` at one width, with no start at strong coupling. It is noisy near `a = 0.4 to 0.6`, where the slices decouple.
- Gain of the pairing at L = 8, in variance at equal sweeps, against independent systems with overrelaxation: about 1.4 at width 2.25, 2.7 at 2.75, 9 at 4.5. Near the change to confinement there is little gain.

## Checks (pilots)

| Quantity | This program | Reference |
|---|---|---|
| 2D tori, SU(2), widths 2.75 and 4.5 (slice path) | 0.644(13), 2.488(19) | 0.639, 2.494 exact |
| 2D tori, U(1), widths 1 and 2 (slice path) | 1.136(12), 7.122(21) | 1.140, 7.107 exact |
| D(2.75, 2) | 17.74(8) slice, 17.67(1) width path | 17.84(7), NM's CPU code on 4^4, run again |
| D(2.0604, 4), slice path | 9.95(68) | 9.04(13), NM |
| D(2.5455, 4), slice path | 11.33(58) | 10.79(13), NM |
| U(1), D(1, 4), slice path | 7.47(49) | 8.10, weak-coupling formula |

- The width path at side 2 is 2.4 errors below the CPU value. Its panels are too coarse at the steep rise near width 1.55: on similar smooth peaks they give an error of -0.02 to -0.08. So its error is about 0.08, not 0.01.
- The width path was not compared with other values at L = 4 or 8.

## What finished

| Part of `jobs.txt` | Jobs done | By the criteria of `plan.txt` |
|---|---|---|
| L = 2 curve | 44 of 44 | no test is attached to it. D = 15.75, 17.22, 18.56, 19.68 at widths 2.0604, 2.5455, 3.2806, 4.2685 |
| L = 4 curve | 2 of 48 | X(L = 4): **not decided** |
| L = 8 curve | 0 | X(L = 4), X(L = 8): **not decided** |
| L = 16 curve | 0 of 48 | X(L = 8): **not decided** |
| U(1) step 0.7 -> 0.6119, which must fail | 0 | control **not done** |
| Higgs, beta 2.7, hopping 0.68, L = 4 and 8 | 0 | control **not done** |
| Least M against L; weakest place | | **not decided** |

## Found on the way

- **U(1) in its Coulomb phase cannot serve as a control at these sizes.** The exact weak-coupling formula with `M = 5` gives X from -0.89 to -1.01 at L = 4 (passes). At L = 8 it is at most +0.025, for widths below about 1.1. A failure that can be measured needs a step across the transition. Such a control would not show that a slow failure is seen.
- **The steep rise of D** is near width 1.55 at L = 2, 1.85 at L = 4, 2.05 at L = 8 (pilot derivatives). At L = 16 it should be near 2.25 [guess], so width 2.25 would be tested where D changes fastest.
- **Forecast for L = 8** from the pilot noise: errors of X about 0.33, 0.47, 0.57, 0.69 at widths 2.25, 2.75, 3.5, 4.5, for 8 GPU hours on 32^4. Expected X about -2, -1.3, -0.8, -0.7 [guess]. So 2.25 and 2.75 could be decided, 3.5 perhaps, 4.5 not.
- **Higgs theory at L = 16:** forecast error about 2 after an hour, effect about 1. Not affordable by this method.

## How to resume

1. On `littlearch`, `~/agent-work/ym-gd` has the program and all rows. If it is gone, copy `YangMills/TrackGD/num` there and run `cargo build --release`. Needs Vulkan and `glslc`.
2. Delete the part of the third L = 4 job (seed 1047) from `prod.csv`: it was cut off, and a rerun would write its rows twice.
3. `systemd-run --user --collect --unit=ymgd-prod -p MemoryMax=8G -p RuntimeMaxSec=43900 taskset -c 0-3 $HOME/agent-work/ym-gd/go.sh jobs.txt prod.csv`. Jobs in `prod.csv.done` are skipped. About 11.7 hours. `go.sh` pauses the run when it is too hot and writes `prod.csv.end` at the end.
4. Finer panels at the steep rise would be better (`PAN` in `mkjobs.py`). That changes the plan, so write it down before the run.
5. Then `kap.py` gives D at each L. The script for X, the systematic error and the least `M` is not written; the rules are in `plan.txt`.

**Files**, `YangMills/TrackGD/num/` (4 MB): `gd.comp`, `src/`, `go.sh`; `mkjobs.py`, `jobs*.txt`; `plan.txt`; `an.py`, `kap.py`, `integ.py`, `nodes.py`, `pack.py`; `result.txt`; rows `prod.csv.gz` (blocks merged), pilots `p1` to `p3`. `src/orbit.rs` is from Track NM, `src/gpu.rs` from Track SB.

**Machine.** `littlearch` rebooted cleanly at 19:34 after a system upgrade, before this track's first file arrived there. The longest group of GPU commands took 28.5 ms, once, in a pilot; about 15 ms after that. No process, service or timer of this track is left.
