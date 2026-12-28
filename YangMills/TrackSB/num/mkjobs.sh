#!/bin/sh
# production job list; order = priority. half boxes have twice the replicas (same number of links).
W="2.0,2.1,2.2,2.3,2.4,2.5,2.6,2.7,2.8,3.0"; H="1.9,2.0,2.1,2.2,2.3,2.4,2.5,2.7"; U="1.05,1.1,1.3,1.6,2,3"; K="2,2.5,3,3.5"
F="flow=25 plaq=5"
# D at S=4, S=8
D4="1.0,1.1,1.2,1.3,1.4,1.5,1.6,1.65,1.7,1.75,1.8,1.85,1.9,1.95,2.0,2.05,2.1,2.15,2.2,2.25,2.3,2.4,2.5,2.6,2.7,2.8,2.9,3.0"
D8="1.8,1.9,2.0,2.05,2.1,2.15,2.2,2.25,2.3,2.35,2.4,2.45,2.5,2.55,2.6,2.65,2.7,2.8,2.9,3.0"
for t in full half tw; do r=1; [ $t = half ] && r=2
 echo "th=su2 S=4 box=$t b=$D4 reps=$((96*r)) therm=500 blocks=20 sweeps=400 plaq=40"
 echo "th=su2 S=8 box=$t b=$D8 reps=$((12*r)) therm=1000 blocks=40 sweeps=800 plaq=40"
done
# flow observables
echo "th=su2 S=8 b=$W reps=32 therm=500 blocks=10 sweeps=250 $F"
echo "th=su2 S=8 box=half b=$W reps=64 therm=500 blocks=10 sweeps=250 $F"
echo "th=su2 S=16 b=$W reps=4 therm=1000 blocks=25 sweeps=200 flow=25 plaq=10"
echo "th=su2 S=16 box=half b=$W reps=8 therm=1000 blocks=15 sweeps=200 flow=25 plaq=10"
for b in 2.5 2.6 2.7 2.8 3.0 2.4 2.3; do echo "th=su2 S=32 b=$b reps=1 therm=1500 blocks=50 sweeps=100 flow=50 plaq=20"; done
echo "th=u1 S=8 b=$U reps=32 therm=1000 blocks=10 sweeps=250 $F"
echo "th=u1 S=8 box=half b=$U reps=64 therm=1000 blocks=10 sweeps=250 $F"
echo "th=u1 S=16 b=$U reps=4 therm=2000 blocks=25 sweeps=200 flow=25 plaq=10"
echo "th=u1 S=16 box=half b=$U reps=8 therm=2000 blocks=15 sweeps=200 flow=25 plaq=10"
echo "th=u1 S=32 b=$U reps=1 therm=2000 blocks=40 sweeps=100 flow=50 plaq=20"
echo "th=higgs kap=2 S=8 b=$K reps=32 therm=1000 blocks=10 sweeps=250 $F"
echo "th=higgs kap=2 S=8 box=half b=$K reps=64 therm=1000 blocks=10 sweeps=250 $F"
echo "th=higgs kap=2 S=16 b=$K reps=4 therm=2000 blocks=25 sweeps=200 flow=25 plaq=10"
echo "th=higgs kap=2 S=16 box=half b=$K reps=8 therm=2000 blocks=15 sweeps=200 flow=25 plaq=10"
echo "th=hk S=8 b=$H reps=32 therm=500 blocks=10 sweeps=250 $F"
echo "th=hk S=8 box=half b=$H reps=64 therm=500 blocks=10 sweeps=250 $F"
echo "th=hk S=16 b=$H reps=4 therm=1000 blocks=25 sweeps=200 flow=25 plaq=10"
echo "th=hk S=16 box=half b=$H reps=8 therm=1000 blocks=15 sweeps=200 flow=25 plaq=10"
# D for the other theories
DU="0.6,0.7,0.8,0.85,0.9,0.94,0.97,0.99,1.0,1.01,1.02,1.04,1.07,1.1,1.15,1.2,1.3,1.4,1.6,1.8,2,2.5,3"
DK="0.6,0.8,1.0,1.1,1.2,1.3,1.35,1.4,1.45,1.5,1.55,1.6,1.7,1.8,2,2.25,2.5,3,3.5"
DH4="0.8,1.0,1.1,1.2,1.3,1.4,1.5,1.55,1.6,1.65,1.7,1.75,1.8,1.85,1.9,1.95,2.0,2.1,2.2,2.3,2.4,2.5,2.7"
DH8="1.7,1.8,1.85,1.9,1.95,2.0,2.05,2.1,2.15,2.2,2.25,2.3,2.35,2.4,2.5,2.6,2.7"
for t in full half; do r=1; [ $t = half ] && r=2
 echo "th=u1 S=4 box=$t b=$DU reps=$((96*r)) therm=1000 blocks=20 sweeps=400 plaq=40"
 echo "th=u1 S=8 box=$t b=$DU reps=$((12*r)) therm=2000 blocks=40 sweeps=800 plaq=40"
 echo "th=higgs kap=2 S=4 box=$t b=$DK reps=$((96*r)) therm=1000 blocks=20 sweeps=300 plaq=40"
 echo "th=higgs kap=2 S=8 box=$t b=$DK reps=$((12*r)) therm=2000 blocks=40 sweeps=400 plaq=40"
 echo "th=hk S=4 box=$t b=$DH4 reps=$((96*r)) therm=500 blocks=20 sweeps=400 plaq=40"
 echo "th=hk S=8 box=$t b=$DH8 reps=$((12*r)) therm=1000 blocks=40 sweeps=800 plaq=40"
 for s in 4 8 16; do echo "th=z2 S=$s box=$t b=0.3,0.38,0.42,0.46,0.5,0.6 reps=$((s==4?512*r:s==8?32*r:2*r)) therm=2000 blocks=20 sweeps=1000 plaq=20 loops=20 poly=20"; done
 for s in 4 8 16; do echo "th=nl8 S=$s box=$t b=2,3,5,6,8 reps=$((s==4?256*r:s==8?32*r:4*r)) therm=3000 blocks=20 sweeps=200 flow=50 plaq=10 eps=0.35"; done
done
# D at S=16
A="2.4,2.45,2.5,2.55,2.6,2.65,2.7"; B="2.75,2.8,2.85,2.9,2.95,3.0,2.35"
for q in 1 2; do for b in $A $B; do for t in full half; do r=2; [ $t = half ] && r=4; echo "th=su2 S=16 box=$t b=$b reps=$r therm=1000 blocks=50 sweeps=180 plaq=60 seed=$((10+q))"; done; done; done
for b in $A $B; do echo "th=su2 S=16 box=tw b=$b reps=2 therm=1000 blocks=50 sweeps=120 plaq=60 seed=13"; done
# large boxes
for b in 1.1 1.3 2; do echo "th=u1 S=64 b=$b reps=1 therm=400 blocks=30 sweeps=20 flow=20 c=0.1,0.15,0.2,0.3 plaq=10"; done
for b in 2.5 3 2; do echo "th=higgs kap=2 S=32 b=$b reps=1 therm=1500 blocks=40 sweeps=100 flow=50 plaq=20"; done
for b in 2.2 2.3 2.4 2.5 2.7; do echo "th=hk S=32 b=$b reps=1 therm=1500 blocks=50 sweeps=100 flow=50 plaq=20"; done
