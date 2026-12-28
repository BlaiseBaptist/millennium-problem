#!/bin/zsh
# Track TD (evidence only). Scale mismatch of one tuned step, from Track OS's gradient-flow program.
# f = n plain steps from beta = 8, g = tuned step of f with slack M. Prints g(size N) and f(sizes N, 2N); mismatch.py reads it.
# Usage: mismatch.sh <work dir> > gf.txt     (3 threads, about 25 minutes in all)
P=${0:A:h}; mkdir -p $1; cd $1
sed 's/let mx=f\[0\];/if let Ok(z)=std::env::var("ZLAST") {f=decim(\&f,z.parse().unwrap());} let mx=f[0];/; s/(0\.\.4u64)/(0..3u64)/' $P/../../TrackOS/num/step.rs > stepz.rs
rustc -O -C target-cpu=native stepz.rs -o stepz && rustc -O $P/flow.rs -o flow || exit 1
for n in 12 16 20; do
 for N in 4 6; do
  cf=3000; [[ $N == 6 ]] && cf=700
  echo "f $n $N $(./stepz gf 4 8 $n $N 300 $cf 3 11)"
  for M in 0 5 20; do z=$(./flow z $n $M | cut -d' ' -f1); echo "g$M $n $N $(ZLAST=$z ./stepz gf 4 8 $n $N 300 $cf 3 1$M)"; done
 done
 for s in 1 2; do echo "f $n 8 $(./stepz gf 4 8 $n 8 300 250 4 $s)"; done
 for s in 1 2 3; do echo "f $n 12 $(./stepz gf 4 8 $n 12 200 45 4 $s)"; done
done
