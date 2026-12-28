#!/bin/bash
# Track MR production. Run by systemd-run --user on the GPU machine. Every output ends with its own time line; out/END marks the end.
cd ~/agent-work/ym-gpu/MR; M=target/release/mr; O=out; K="c=0.8 or=3"
r() { n=$1; shift; [ -s $O/$n.done ] && return; $M "$@" > $O/$n.txt 2> $O/$n.err && echo ok > $O/$n.done; echo "$(date +%T) $n $(nvidia-smi --query-gpu=temperature.gpu --format=csv,noheader) $(sensors | grep Tctl)" >> $O/log; }
r A_typ25 force beta=2.5 p=60 $K l=16 nv=8 n=1000 eq=500 save=$O/K25.txt
for k in haar flip noise flux cold; do r A_${k}25 force beta=2.5 p=60 $K l=16 nv=2 n=1000 kind=$k load=$O/K25.txt; done
r A_10 force beta=1.0 p=24 $K l=16 nv=4 n=1000 eq=500 save=$O/K10.txt
r H_25 hess beta=2.5 p=60 $K l=16 n=20000
r H_10 hess beta=1.0 p=24 $K l=16 n=20000
r H_u20 hess group=u1 beta=2.0 p=48 $K l=16 n=20000
r H_flux25 hess beta=2.5 p=60 $K l=16 n=10000 kind=flux
for b in 2.5:60 1.0:24 2.3:55.2 2.7:64.8 3.0:72; do r M_${b%:*} mcrg beta=${b%:*} p=${b#*:} c=0.8 l=16 levels=2 n=40000; done
r M_u20 mcrg group=u1 beta=2.0 p=48 c=0.8 l=16 levels=2 n=40000
for x in 2 4 6; do
 r I_25_$x infl beta=2.5 p=60 $K l=16 box=$x n=6000 nv=4
 r I_u20_$x infl group=u1 beta=2.0 p=48 $K l=16 box=$x n=6000 nv=4
 r I_10_$x infl beta=1.0 p=24 $K l=16 box=$x n=6000 nv=2
done
r I_23_4 infl beta=2.3 p=55.2 $K l=16 box=4 n=6000 nv=4
r I_haar25_4 infl beta=2.5 p=60 $K l=16 box=4 n=6000 nv=2 kind=haar
r I_flux25_4 infl beta=2.5 p=60 $K l=16 box=4 n=6000 nv=2 kind=flux
r O_typ25 osc beta=2.5 p=60 $K l=32 n=800 eq=100 nt=8 load=$O/K25.txt
r A2_typ25 force steps=2 beta=2.5 p=60 $K l=32 nv=2 n=600 eq=300 save=$O/K25s2.txt
r H2_25 hess steps=2 beta=2.5 p=60 $K l=32 n=6000
r M32_25 mcrg beta=2.5 p=60 c=0.8 l=32 levels=3 n=6000
for b in 2.3:55.2 2.7:64.8 3.0:72; do r A_${b%:*} force beta=${b%:*} p=${b#*:} $K l=16 nv=4 n=1000 eq=500; done
r O_flip25 osc beta=2.5 p=60 $K l=32 n=600 eq=300 nt=8 kind=flip load=$O/K25.txt
r M32_23 mcrg beta=2.3 p=55.2 c=0.8 l=32 levels=3 n=6000
r A_u20 force group=u1 beta=2.0 p=48 $K l=16 nv=2 n=1000 eq=500
echo end > $O/END
