#!/bin/bash
# go2.sh: production, nm with 4 threads and gf with 1; k10temp each minute; two readings in a row above 90 C stop both
cd ~/agent-work/ym-nm; rm -f done_prod; h=$(grep -l k10temp /sys/class/hwmon/hwmon*/name); h=${h%/name}/temp1_input
nice -n 19 ./nm run jobs/prod prod.csv 4 > prod.log 2>&1 & p=$!; nice -n 19 ./gf run jobs/b3 b3.csv 1 > b3.log 2>&1 & q=$!; hot=0; i=0
while kill -0 $p 2>/dev/null || kill -0 $q 2>/dev/null; do if [ $((i%12)) = 0 ]; then t=$(($(cat $h)/1000)); echo "$(date +%T) prod $t C load $(cut -d' ' -f1 /proc/loadavg)" >> temp.log
  if [ $t -gt 90 ]; then hot=$((hot+1)); else hot=0; fi; if [ $hot -ge 2 ]; then echo "STOPPED prod: too hot" >> temp.log; kill $p $q; touch done_prod; exit 1; fi; fi; i=$((i+1)); sleep 5; done
wait $p; a=$?; wait $q; echo "nm exit $a gf exit $?" > done_prod
