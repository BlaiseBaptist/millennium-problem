#!/bin/sh
# ./check.sh          the project builds and only the final theorem uses sorry
# ./check.sh --final  the final theorem is proved from the standard axioms
set -eu
cd "$(dirname "$0")"
goal=YangMills.existenceAndMassGap

shasum -a 256 -c third_party/openai-ym/SHA256SUMS
lake build
out=$(lake env lean Audit.lean)
printf '%s\n' "$out"

want=$(grep -c '^#print axioms' Audit.lean)
printf '%s\n' "$out" | awk -v goal="$goal" -v want="$want" -v mode="${1:-}" '
  # Join wrapped axiom lists. Anything not recognised is a failure.
  /^\047/ { n++; line[n] = $0; next }
  n > 0   { line[n] = line[n] " " $0; next }
          { print "FAIL: unexpected audit output: " $0; bad = 1 }
  END {
    if (n != want) { print "FAIL: audited " n+0 " of " want " theorems"; bad = 1 }
    for (i = 1; i <= n; i++) {
      split(line[i], q, "\047"); name = q[2]; list = line[i]; sorry = 0
      if (list ~ /does not depend on any axioms *$/) list = ""
      else if (!sub(/^.* depends on axioms: \[/, "", list) || !sub(/\] *$/, "", list)) {
        print "FAIL: cannot read: " line[i]; bad = 1; continue
      }
      m = split(list, ax, /[, ]+/)
      for (j = 1; j <= m; j++) {
        if (ax[j] == "" || ax[j] == "propext" || ax[j] == "Classical.choice" || ax[j] == "Quot.sound") continue
        if (ax[j] == "sorryAx" && name == goal) { sorry = 1; continue }
        print "FAIL: " name " uses " ax[j]; bad = 1
      }
      if (name == goal) { seen = 1; open = sorry }
    }
    if (!seen) { print "FAIL: " goal " was not audited"; bad = 1 }
    if (bad) exit 1
    if (open) { print "NOT PROVED: " goal " still uses sorry"; exit (mode == "--final") }
    print "PROVED: " goal " uses only the standard axioms"
  }'
