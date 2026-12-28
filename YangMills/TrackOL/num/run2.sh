#!/bin/zsh
# usage: run2.sh <binary> <outfile>   trial lifts, both sides
B=$1; O=$2; : > $O
for b in 2.4 2.6 3.0; do $B su2 4 $b 0 150 300 11 1 >> $O; $B su2 8 $b 0 50 300 12 1 >> $O; done
echo done >> $O
