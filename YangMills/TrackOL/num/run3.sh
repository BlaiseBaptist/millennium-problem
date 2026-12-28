#!/bin/zsh
# usage: run3.sh <binary> <outfile>   modes five (criterion H) and four (criterion G)
B=$1; O=$2; : > $O
for n c in 6 200 8 100 12 35; do $B higgs $n 2.6 1.5 $c 200 21 5 >> $O; $B su2 $n 2.6 0 $c 200 22 5 >> $O; done
$B higgs 16 2.6 1.5 12 150 23 5 >> $O
for b in 2.6 3.0; do $B su2 8 $b 0 200 200 24 4 >> $O; $B su2 12 $b 0 60 200 25 4 >> $O; done
echo done >> $O
