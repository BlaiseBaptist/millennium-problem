#!/bin/sh
# usage: run3.sh <binary> <outfile>   (more statistics for C7 to C9, new seeds)
B=$1; O=$2; : > $O
$B score 8 2.4 400 200 21 1 2.0 >> $O
$B score 12 2.4 160 200 22 1 3.0 >> $O
