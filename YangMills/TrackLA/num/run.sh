#!/bin/bash
# Rebuilds stiff.txt. About a minute.
cd "$(dirname "$0")" && rustc -O -C target-cpu=native -o /tmp/la-stiff stiff.rs || exit 1
/tmp/la-stiff check
for b in 2 4 8; do for a in "4 $b 0 20000" "6 $b 0 12000" "8 $b 0 8000" "12 $b 0 2400"; do /tmp/la-stiff $a; done; done
for j in -0.05 -0.1 -0.15 -0.2 -0.3 -0.5 -0.8; do /tmp/la-stiff 8 2 $j 6000; done
