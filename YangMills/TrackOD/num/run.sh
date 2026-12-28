#!/bin/sh
# usage: run.sh   (prints everything in out.txt)
for p in gauss align glue; do rustc -O -o /tmp/od-$p $p.rs 2>/dev/null || exit 1; echo "== $p"; /tmp/od-$p; done
