#!/bin/sh
# usage: run.sh <binary> <outfile>
for b in 2.2 2.4 2.6; do $1 su2 4 $b 20 300 1; $1 su2 8 $b 10 300 2; $1 su2 16 $b 5 250 3; done > $2
for n in 4 8 16; do $1 u1 $n 1.1 5 300 4; done >> $2
for b in 2.2 2.4 2.6; do $1 ident 4 $b 20000 300 5; $1 ident 6 $b 4000 300 6; done >> $2
