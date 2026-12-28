#!/bin/sh
# usage: run.sh  (arguments of ring: n of O(n), cutoff, ring size, g2, vectors per sector)
rustc -O -o /tmp/wg-ring ring.rs || exit 1
for g in 0.8 1.4; do for n in 2 3 4 5; do /tmp/wg-ring 2 3 $n $g 30; done; /tmp/wg-ring 2 2 6 $g 30; done
for g in 1.0 1.4 2.0; do for n in 2 3; do /tmp/wg-ring 3 3 $n $g 40; done; /tmp/wg-ring 3 2 4 $g 40; done
/tmp/wg-ring 3 2 5 2.0 16
