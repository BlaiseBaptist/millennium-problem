# Independent check of the published existence theorem

`YangMills.jointExistence` (module `Comparators.Existence.Solution`, Lean 4.32.0) and everything its proof uses,
including Mathlib, was checked on 2026-12-28 with `nanoda`, a type checker written in Rust that shares no code with
Lean's kernel. All 184,936 declarations were accepted. **One change to nanoda was needed**, see below.

The theorem gives existence only. It contains no mass gap.

## Tools

| Tool | Version | Licence |
|---|---|---|
| [nanoda_lib](https://github.com/ammkrn/nanoda_lib) | 0.4.33, `7aa17cf6d5aca6a298db935f5a317076db2d1e25` | Apache-2.0 |
| [lean4export](https://github.com/leanprover/lean4export) | tag `v4.32.0`, `4e7915201d3f9f04470d9eae002fa695f7cdc589`, format 3.1.0 | Apache-2.0 |

nanoda accepts formats from 3.1.0 up to, not including, 3.2.0.

## Result

* **Declarations.** 184,936 accepted, 0 rejected, 0 left out: 139,325 theorems, 35,301 definitions, 58 opaque, 3,367 inductive
  types with 3,509 constructors and 3,369 recursors, 4 quotient constants, 3 axioms. That is more than the 182,104 constants
  counted by `Look.lean`, because the exporter always writes an inductive type with all its recursors.
* **Axioms.** `propext`, `Classical.choice`, `Quot.sound`. The checker refuses the file if it declares any other.
* **Statement**, as printed by nanoda:

  ```
  theorem YangMills.jointExistence (g : YangMills.GaugeGroup) (simple : YangMills.GaugeGroup.IsSimple g) :
    Exists (fun (free : YangMills.Maxwell.Reference g) =>
      Exists (fun (run : YangMills.Wilson.Construction g) => YangMills.Wilson.Construction.Realizes run free))
  ```

* **Same statement as `Challenge`.** `compare` reads both exports without Lean. The statement and all 40,955 constants behind it
  are identical. (`Challenge` itself also has `sorryAx`, because its proof is left open.)
* **Export.** 3,181,407,835 bytes, SHA-256 `a75691771abaa40d917c1a439888bb45f56f7db929eafc868900c01d3eb22bca`.

## The change to nanoda

Unmodified nanoda accepts 184,935 declarations. On the last one, the lemma `YM.PhysicalNext.Repeat.Luna.uniformE`, it did not
finish: it was stopped at 23 GB after about five minutes, with no verdict. An earlier run with its own program was stopped for memory too.

`order.py` changes two places in `tc.rs`. To show that two applications are equal, nanoda now compares the function (or its universe
levels) first and then the arguments from first to last, as Lean does. The conditions for "equal" are the same, only their order
differs. With this the lemma takes under a second. The final run used the changed version for all declarations, from the start.

`driver` replaces nanoda's main program. It calls the same `check_declar` for each declaration and records each one accepted.

## Tests

`tests.sh`, all as expected, with both versions:

* accepted: a theorem with number and string literals; the fundamental theorem of calculus from Mathlib (37,063 declarations)
* rejected: a "proof" of `False`; a "proof" of `5 = 2 + 2`; a use of an extra axiom; the Mathlib proof attached to another statement

A computation with `Quot.lift` was accepted by nanoda's own program; it was not run with the driver.

## What is still trusted

* nanoda, with the change above, the Rust compiler and the crates it uses (`num-bigint` for large numbers).
* **Built-in arithmetic.** For number literals nanoda computes `Nat.add`, `sub`, `mul`, `pow`, `div`, `mod`, `gcd`, `beq`, `ble`, `land`,
  `lor`, `xor` and shifts itself. It recognises them by name and does not check that the definitions in the file agree. String literals
  are likewise expanded by a built-in rule. Lean's kernel has built-in rules of this kind too.
* Quotients: nanoda checks the types of the four constants against its own and uses its own reduction rule.
* Inductive types: nanoda checks them and builds the recursors itself, then compares.
* `lean4export` and Lean's reading of compiled files. An error there could change what is checked, so the printed statement matters.
  The exporter drops `mdata` and the `nondep` mark of `let`, which have no logical meaning.
* The definitions behind the statement. No checker can say whether they mean what they should.

## Run it

On `littlearch`, with this folder copied to `~/agent-work/ym-kernel/scripts` and the publication built in `~/agent-work/ym-build`:

```
cd ~/agent-work/ym-kernel
bash scripts/tools.sh && bash scripts/tests.sh          # must end with TESTS OK
systemd-run --user --unit=ym-kernel-full -p MemoryMax=27G bash ~/agent-work/ym-kernel/scripts/full.sh run 3
cat out/full.progress out/compare.log out/solution.log  # COMPARE OK and ALL ACCEPTED
```

Everything that reads the publication runs in `box.sh`: no network, no home, only `out` writable. The exporter does not run
initializers. `full.sh run` was run from start to end on 2026-12-28, with a new export and an empty list of accepted declarations: the same
export checksum, `COMPARE OK`, 184,936 accepted, 0 rejected, 85 °C at most. The script deletes old exports and the old list first, because a leftover
list would make it skip what it names.

Resources: export under 2 minutes, final check under 3 minutes with 3 threads, about 3 GB of memory for the checker.
