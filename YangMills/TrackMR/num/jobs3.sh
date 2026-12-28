#!/bin/bash
# Third list: couplings fitted to typical and rough fields together, then tested on single links.
cd ~/agent-work/ym-gpu/MR2; M=target/release/mr; O=out; K="c=0.8 or=3"
r() { n=$1; shift; [ -s $O/$n.done ] && return; $M "$@" > $O/$n.txt 2> $O/$n.err && echo ok > $O/$n.done; echo "$(date +%T) $n $(nvidia-smi --query-gpu=temperature.gpu --format=csv,noheader) $(sensors | grep Tctl)" >> $O/log; }
r A_mix25 force beta=2.5 p=60 $K l=16 nv=8 n=600 eq=400 kind=mix sub=0.5 save=$O/Kmix25.txt
r A_typmix25 force beta=2.5 p=60 $K l=16 nv=2 n=600 eq=400 sub=0.5 load=$O/Kmix25.txt
r O_mix25 osc beta=2.5 p=60 $K l=32 n=400 eq=100 nt=6 load=$O/Kmix25.txt seed=4
r O_mixflip25 osc beta=2.5 p=60 $K l=32 n=300 eq=300 nt=6 kind=flip load=$O/Kmix25.txt seed=5
echo end > $O/END3
