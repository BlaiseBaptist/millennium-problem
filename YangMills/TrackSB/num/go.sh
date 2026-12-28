#!/bin/sh
# runs jobs.txt with a temperature guard: CPU above 90 C or GPU above 80 C for a minute pauses the run until 60 s below 84 C / 72 C
./target/release/sb ${1:-jobs.txt} data.csv 2>>run.log & p=$!; hot=0; cool=0; st=run
while kill -0 $p 2>/dev/null; do sleep 10
 c=$(cat /sys/class/hwmon/hwmon*/temp1_input 2>/dev/null | sort -n | tail -1); g=$(cat /sys/class/drm/card1/device/hwmon/hwmon1/temp1_input)
 if [ $st = run ]; then if [ $c -gt 90000 ] || [ $g -gt 80000 ]; then hot=$((hot+1)); else hot=0; fi; [ $hot -ge 6 ] && { kill -STOP $p; st=stop; cool=0; echo "$(date +%T) paused cpu $c gpu $g" >>run.log; }
 else if [ $c -lt 84000 ] && [ $g -lt 72000 ]; then cool=$((cool+1)); else cool=0; fi; [ $cool -ge 6 ] && { kill -CONT $p; st=run; hot=0; echo "$(date +%T) resumed" >>run.log; }; fi
done; wait $p; echo "exit $?" >>run.log; echo "ENDMARK ${1:-jobs.txt} $(date)" >>run.log
