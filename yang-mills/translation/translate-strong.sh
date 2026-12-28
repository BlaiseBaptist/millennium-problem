#!/bin/bash
# The strong goal (MassGap/StrongAssembly.lean) on the published definitions. First runs
# translate.sh, unchanged, then builds and checks Translation/Strong.lean and PlugInStrong.lean
# in the same work folder and the same sandbox. Same variables as translate.sh.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bash "$here/translate.sh"
threads=${THREADS:-8}
theorem=Comparators.Existence.Challenge; [ -z "${SOLUTION:-}" ] || theorem=Comparators.Existence.Solution

# The sandbox is the one defined in translate.sh.
definition=$(sed -n '/^sandbox() {/,/^}/p' "$here/translate.sh")
grep -q -- '--unshare-all' <<< "$definition" && [ "$(tail -1 <<< "$definition")" = '}' ] ||
  { echo "FAIL: no sandbox in translate.sh"; exit 1; }
eval "$definition"

echo "== strong: build"
cd "$WORK/translated"
sed "s/@PUBLISHED_THEOREM@/$theorem/" "$here/PlugInStrong.lean" > PlugInStrong.lean
cat >> lakefile.toml <<'P'

[[lean_lib]]
name = "Strong"
roots = ["Translation.Strong", "Translation.AxiomsStrong", "PlugInStrong"]
P
sandbox original lake build MassGap.StrongAssembly > "$WORK/out/original-strong.log" 2>&1 ||
  { tail -40 "$WORK/out/original-strong.log"; exit 1; }
sandbox translated lake build Strong > "$WORK/out/translated-strong.log" 2>&1 ||
  { grep -A30 -E '^error|✖' "$WORK/out/translated-strong.log" | head -150; exit 1; }

echo "== strong: our definitions mean the same in both builds"
roots=$(printf 'YangMills.%s,' YangMillsMassGapStrong YangMillsMassGapStrongFor UpstreamFullExistence \
  WilsonFamily.LocalDecay WilsonFamily.SeedAlongCouplings WightmanTheory.HasMassGap \
  yangMillsMassGapStrong_of_localDecay yangMillsMassGapStrong_of_seed_or_localDecay \
  su2_massGapStrong su2_massGapStrong_of_localDecay)
packages=$(cd "$PACKAGES" && for p in *; do printf ':/work/translated/.lake/packages/%s/.lake/build/lib/lean' "$p"; done)
sandbox translated lean --run Compare.lean "/work/original-build$packages" \
  "/work/translated/.lake/build/lib/lean:/work/published/.lake/build/lib/lean$packages" \
  MassGap.StrongAssembly "$roots" \
  Hierarchy=OurHierarchy,WilsonRegularity=OurWilsonRegularity,JointExistence=OurJointExistence | tee "$WORK/out/compare-strong.txt"

echo "== strong: the kernel checks our proofs again"
sandbox translated lake env leanchecker MassGap.OtherGroups MassGap.StrongAssembly Translation.Strong PlugInStrong && echo "replayed"

echo "== strong: axioms, applied to $theorem"
sandbox translated lake env lean Translation/AxiomsStrong.lean | tee "$WORK/out/axioms-strong.txt"
sandbox translated lake env lean PlugInStrong.lean | tee "$WORK/out/plugin-strong.txt"
[ "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' "$WORK/out/axioms-strong.txt")" = 4 ] || { echo "FAIL: unexpected axioms"; exit 1; }
[ "$(grep -c 'depends on axioms: ' "$WORK/out/plugin-strong.txt")" = 5 ] || { echo "FAIL: missing results"; exit 1; }
if grep 'depends on axioms: ' "$WORK/out/plugin-strong.txt" | sed 's/.*\[//; s/\]//; s/, /\n/g' |
  grep -vxE 'propext|Classical\.choice|Quot\.sound|sorryAx'; then echo "FAIL: unexpected axioms"; exit 1; fi
if [ -n "${SOLUTION:-}" ] && grep -q sorryAx "$WORK/out/plugin-strong.txt"; then echo "FAIL: sorryAx"; exit 1; fi
echo "OK: the strong goal follows from the published statement and the open lattice hypothesis"
