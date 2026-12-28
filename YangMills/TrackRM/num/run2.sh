#!/bin/sh
# usage: run2.sh <binary> <outfile>   (score of covariant shifts, C7 to C9)
B=$1; O=$2; : > $O
$B score 4 2.4 400 200 11 1 1.0 >> $O
$B score 4 6 200 200 12 1 1.0 >> $O
$B score 8 2.4 120 200 13 1 2.0 >> $O
$B score 8 6 60 200 14 1 2.0 >> $O
$B score 8 2.4 60 200 15 1 0.0 >> $O
$B score 12 2.4 24 200 16 1 3.0 >> $O
