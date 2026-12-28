#!/bin/sh
# independent scalar code against jobs_check.txt (4^4 and 2 x 4^3)
for x in "su2 1.8 0" "su2 2.3 0" "su2 3 0" "hk 2.2 0" "nl8 2 0" "nl8 6 0" "u1 0.9 0" "u1 1.5 0" "z2 0.4 0" "z2 0.6 0" "higgs 1.5 2" "higgs 2.5 2"; do set -- $x
 ./ref $1 $2 $3 $((${N:-20000})) 11 4 4 4 4; case $1 in nl8|z2) ;; *) ./ref $1 $2 $3 $((2*${N:-20000})) 12 4 4 4 2;; esac; done; echo REFDONE
