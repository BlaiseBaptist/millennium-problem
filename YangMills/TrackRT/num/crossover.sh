#!/bin/zsh
# Track RT (evidence only). Tuned step at the crossover kappa = 2.25 (n = 22 plain steps from beta = 8), slack M:
# g_M on N = 8 against f on 2N = 16, gradient-flow coupling of Track OS's program. 2 threads.
# Usage: crossover.sh <work dir> > crossover.txt
P=${0:A:h}; mkdir -p $1; cd $1
sed 's/let mx=f\[0\];/if let Ok(z)=std::env::var("ZLAST") {f=decim(\&f,z.parse().unwrap());} let mx=f[0];/; s/(0\.\.4u64)/(0..2u64)/' $P/../../TrackOS/num/step.rs > stepz.rs
rustc -O -C target-cpu=native stepz.rs -o stepz 2>/dev/null && rustc -O $P/../../TrackTD/num/flow.rs -o flow 2>/dev/null || exit 1
n=22
for M in 0 1 2 3 5 10; do z=($(./flow z $n $M)); echo "z M $M : $z"; echo "g$M $n 8 $(ZLAST=$z[1] ./stepz gf 4 8 $n 8 300 500 3 5$M)"; done
echo "f $n 8 $(./stepz gf 4 8 $n 8 300 500 3 61)"
for s in 71 72 73; do echo "f $n 16 $(./stepz gf 4 8 $n 16 200 90 4 $s)"; done
