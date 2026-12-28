#!/bin/sh
# build: rustc -O -C target-cpu=native -o /tmp/si_tori tori.rs ; rustc --edition 2021 -O -C target-cpu=native -A warnings -o /tmp/si_si si.rs
# Monte Carlo: ./run.sh "su2 16000" "hk 14000" "u1 16000" "loop16 9000" "loop4 8000" "loop1 8000" "nl8 8000" "su2_5d 1200" (writes theory.csv here)
# columns: theory,beta, then for L=1/2 and L=1: D,error,beta dD/dbeta,error; then on (4)^4: <t>, <(4t^2-1)/3>, beta^2 Var/plaquettes
# search: cd here, /tmp/si_si > search.txt
cd "$(dirname "$0")"
for a in "$@"; do set -- $a; s=$(date +%s); /tmp/si_tori $1 $2 > $1.csv; echo "$1 sweeps $2: $(( $(date +%s)-s )) s"; done
