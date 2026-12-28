#!/bin/bash
# queue.sh jobfile outfile : runs "tr run <line>" one after the other, nice 10; threads: 3 if load < 12, 2 if < 20, else 1
while read -r j; do [ -z "$j" ] && continue
  l=$(sysctl -n vm.loadavg | awk '{print int($2)}'); t=3; [ "$l" -ge 12 ] && t=2; [ "$l" -ge 20 ] && t=1
  echo "## $(date +%H:%M) load $l threads $t: $j"
  /usr/bin/time -l nice -n 10 /tmp/trk run $j $t 2>&1 | grep -vE "page|swaps|block|messages|signals|switches|instr|cycles|average|footprint"
done < "$1" >> "$2"
echo "## END" >> "$2"
