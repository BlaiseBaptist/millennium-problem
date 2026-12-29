#!/bin/bash
# go.sh <name>: runs jobs/<name> with 6 threads at nice 19; k10temp is read each minute; two readings in a row above 90 C stop the job
cd ~/agent-work/ym-nm; n=$1; h=$(grep -l k10temp /sys/class/hwmon/hwmon*/name); h=${h%/name}/temp1_input
nice -n 19 ./nm run jobs/$n $n.csv ${2:-6} > $n.log 2>&1 & p=$!; hot=0; i=0
while kill -0 $p 2>/dev/null; do if [ $((i%12)) = 0 ]; then t=$(($(cat $h)/1000)); echo "$(date +%T) $n $t C load $(cut -d' ' -f1 /proc/loadavg)" >> temp.log
  if [ $t -gt 90 ]; then hot=$((hot+1)); else hot=0; fi; if [ $hot -ge 2 ]; then echo "STOPPED $n: too hot" | tee -a temp.log; kill $p; exit 1; fi; fi; i=$((i+1)); sleep 5; done
wait $p; touch done_$n; echo "$n exit $? max $(grep " $n " temp.log | awk '{print $3}' | sort -n | tail -1) C"; cat $n.log
