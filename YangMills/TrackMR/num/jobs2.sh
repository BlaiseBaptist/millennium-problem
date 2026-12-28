#!/bin/bash
# Second job list (program version with the smeared basis and the gain mode). Runs beside jobs.sh.
cd ~/agent-work/ym-gpu/MR2; M=target/release/mr; O=out; K="c=0.8 or=3"
r() { n=$1; shift; [ -s $O/$n.done ] && return; $M "$@" > $O/$n.txt 2> $O/$n.err && echo ok > $O/$n.done; echo "$(date +%T) $n $(nvidia-smi --query-gpu=temperature.gpu --format=csv,noheader) $(sensors | grep Tctl)" >> $O/log; }
r G_25 gain beta=2.5 p=60 $K l=8 n=60000 nv=6
r G_u20 gain group=u1 beta=2.0 p=48 $K l=8 n=40000 nv=4
r G_10 gain beta=1.0 p=24 $K l=8 n=40000 nv=4
r G_23 gain beta=2.3 p=55.2 $K l=8 n=40000 nv=4
r G_30 gain beta=3.0 p=72 $K l=8 n=40000 nv=4
r G_haar25 gain beta=2.5 p=60 $K l=8 n=40000 nv=3 kind=haar
r FH_typ25 force beta=2.5 p=60 $K l=16 nv=2 n=1000 eq=300 fat=1 sub=0.5 kind=flip load=$O/F25.txt
echo end > $O/END
