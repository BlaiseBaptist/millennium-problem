#!/bin/zsh
# usage: run.sh <binary> <outfile>
B=$1; O=$2; : > $O
for n c in 4 300 6 150 8 80; do for b in 2.6 3.0; do $B su2 $n $b 0 $c 300 1 0 >> $O; $B higgs $n $b 1.5 $c 300 2 0 >> $O; done; $B u1 $n 2.0 0 $c 300 3 0 >> $O; done
for n c in 4 300 8 80; do $B su2 $n 2.4 0 $c 300 4 0 >> $O; done
for b in 2.6 3.0; do $B su2 12 $b 0 30 200 5 0 >> $O; $B higgs 12 $b 1.5 30 200 6 0 >> $O; done
$B u1 12 2.0 0 30 200 7 0 >> $O; $B su2 12 2.4 0 30 200 8 0 >> $O
echo done >> $O
