#!/bin/bash
# Proves in Lean that the published theorem gives our UpstreamExistence and UpstreamFullExistence.
# Needs Linux, bwrap, python3, Lean 4.32.0 and a compiled Mathlib at the project's revision.
#
#   PUBLISHED=DIR  the published `lean` folder; never written to
#   TOOLCHAIN=DIR  the Lean toolchain folder
#   PACKAGES=DIR   compiled .lake/packages
#   WORK=DIR       build folder (created)
#   THREADS=N      default 8
#   SOLUTION=1     PUBLISHED holds a finished build of the proof (Comparators.Existence.Solution
#                  in PUBLISHED/.lake); apply the results to it. Without this: to the `sorry`.
#
# Everything from the published project runs without network, home folder or write access outside
# WORK. Its own build results are read, and changes to them are thrown away.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); project=$(dirname "$here")
: "${PUBLISHED:?}" "${TOOLCHAIN:?}" "${PACKAGES:?}" "${WORK:?}"
threads=${THREADS:-8}
theorem=Comparators.Existence.Challenge; [ -z "${SOLUTION:-}" ] || theorem=Comparators.Existence.Solution

echo "== sources"
(cd "$project" && sha256sum --quiet -c third_party/openai-ym/SHA256SUMS)
(cd "$PUBLISHED/.." && grep -E '  (\./)?lean/(YangMills/([A-Za-z]+|PhysicalOPE/(Tree|PowerTrees))|Comparators/Existence/[A-Za-z]+|lakefile|lake-manifest|lean-toolchain)(\.lean|\.toml|\.json)?$' SOURCES.sha256 | sha256sum --quiet -c -)

mkdir -p "$WORK"/{original,translated}/.lake/packages "$WORK/out"
for copy in original translated; do
  (cd "$WORK/$copy" && find . -mindepth 1 -maxdepth 1 ! -name .lake -exec rm -rf {} +)
  cp -r "$project"/{PublicTheory,PublicWilson,ChallengeSpec}.lean "$project"/{MassGap,third_party} \
    "$project"/{lakefile.toml,lake-manifest.json,lean-toolchain} "$here/Compare.lean" "$WORK/$copy/"
done

echo "== the renaming"
cd "$WORK/translated"
# The only change to our files: three whole words. The two shims replace files whose text is published.
find . -path ./.lake -prune -o -name '*.lean' -print0 | xargs -0 sed -i -E \
  's/\b(Hierarchy|WilsonRegularity|JointExistence)\b/Our\1/g'
# One proof (not a definition) relied on how `import Mathlib` elaborates the inner product; see README.md.
sed -i -E 's/^    convert this$/    convert this <;> rfl/' MassGap/Euclidean.lean
cp "$here"/shims/*.lean "$here/lakefile.toml" .
cp -r "$here/Translation" .
sed "s/@PUBLISHED_THEOREM@/$theorem/" "$here/PlugIn.lean" > PlugIn.lean
python3 -I - "$PUBLISHED/lake-manifest.json" > lake-manifest.json <<'P'
import json, sys
m = json.load(open(sys.argv[1]))
m['name'] = 'translated'
for p in m['packages']:
    p['inherited'] = True
m['packages'].append({'type': 'path', 'scope': '', 'name': 'yang_mills', 'manifestFile': 'lake-manifest.json',
                      'inherited': False, 'dir': '../published', 'configFile': 'lakefile.toml'})
json.dump(m, sys.stdout, indent=1)
P

sandbox() { # sandbox FOLDER command...
  local folder=$1; shift
  bwrap --unshare-all --die-with-parent --new-session --cap-drop ALL --clearenv \
    --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib /lib64 --symlink usr/bin /sbin \
    --ro-bind /etc/passwd /etc/passwd --ro-bind /etc/group /etc/group --ro-bind-try /etc/ld.so.cache /etc/ld.so.cache \
    --proc /proc --dev /dev --tmpfs /tmp --tmpfs /home \
    --ro-bind "$TOOLCHAIN" /lean \
    --ro-bind "$PUBLISHED" /work/published \
    --overlay-src "$PUBLISHED/.lake" --tmp-overlay /work/published/.lake \
    --ro-bind "$WORK/$folder" /work/$folder --bind "$WORK/$folder/.lake" /work/$folder/.lake \
    --ro-bind "$WORK/original/.lake" /work/original-lake --symlink original-lake/build/lib/lean /work/original-build \
    --ro-bind "$PACKAGES" /work/$folder/.lake/packages \
    --chdir /work/$folder --setenv HOME /tmp --setenv PATH /lean/bin:/usr/bin --setenv LC_ALL C.UTF-8 \
    --setenv LEAN_NUM_THREADS "$threads" --setenv GIT_CONFIG_COUNT 1 \
    --setenv GIT_CONFIG_KEY_0 safe.directory --setenv GIT_CONFIG_VALUE_0 '*' "$@"
}

echo "== build"
sandbox original lake build MassGap.AssemblySU2 MassGap.GoalStrong > "$WORK/out/original.log" 2>&1 || { tail -40 "$WORK/out/original.log"; exit 1; }
if [ -n "${SOLUTION:-}" ]; then
  # Refuse to start building the published proof here: it takes hours.
  sandbox translated lake build --no-build "$theorem" > "$WORK/out/solution.log" 2>&1 ||
    { tail -5 "$WORK/out/solution.log"; echo "FAIL: $theorem is not built in $PUBLISHED/.lake"; exit 1; }
fi
sandbox translated lake build Translation PlugIn > "$WORK/out/translated.log" 2>&1 || { grep -A30 -E '^error|✖' "$WORK/out/translated.log" | head -150; exit 1; }

echo "== our definitions mean the same in both builds"
roots=YangMills.UpstreamExistence,YangMills.UpstreamFullExistence,YangMills.YangMillsMassGapFor,YangMills.YangMillsMassGap,YangMills.YangMillsMassGapStrong,YangMills.Upstream.Realizes,YangMills.WilsonFamily.SeedAlongCouplings,YangMills.su2_massGap
packages=$(cd "$PACKAGES" && for p in *; do printf ':/work/translated/.lake/packages/%s/.lake/build/lib/lean' "$p"; done)
sandbox translated lean --run Compare.lean "/work/original-build$packages" \
  "/work/translated/.lake/build/lib/lean:/work/published/.lake/build/lib/lean$packages" \
  MassGap.AssemblySU2,MassGap.GoalStrong $roots \
  Hierarchy=OurHierarchy,WilsonRegularity=OurWilsonRegularity,JointExistence=OurJointExistence | tee "$WORK/out/compare.txt"

echo "== the kernel checks our proofs again"
sandbox translated lake env leanchecker Translation.Basic Translation.Full Translation.SU2 PlugIn && echo "replayed"

echo "== axioms, applied to $theorem"
sandbox translated lake env lean Translation/Axioms.lean | tee "$WORK/out/axioms.txt"
sandbox translated lake env lean PlugIn.lean | tee "$WORK/out/plugin.txt"
[ "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' "$WORK/out/axioms.txt")" = 3 ] || { echo "FAIL: unexpected axioms"; exit 1; }
if [ -n "${SOLUTION:-}" ] && grep -q sorryAx "$WORK/out/plugin.txt"; then echo "FAIL: sorryAx"; exit 1; fi
echo "OK: (a) and (b) are proved"
