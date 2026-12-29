#!/bin/sh
# go.sh <jobs> <out.csv>: runs the job list; finished lines are in <out.csv>.done and are skipped after a restart. End marker: <out.csv>.end
# CPU (k10temp) above 90 C or GPU above 80 C for a minute pauses the run until both have been below 84 C / 72 C for a minute.
cd "$HOME/agent-work/ym-gd" || exit 1; rm -f "$2.end"; L="$2.log"; H=$(grep -l k10temp /sys/class/hwmon/hwmon*/name); H=${H%/name}/temp1_input; G=$(ls /sys/class/drm/card1/device/hwmon/hwmon*/temp1_input)
nice -n 10 ./target/release/gd run "$1" "$2" 2>>"$L" & p=$!; hot=0; cool=0; st=run; n=0
while kill -0 $p 2>/dev/null; do sleep 5; n=$((n+1)); c=$(cat $H); g=$(cat $G); [ $((n%60)) = 0 ] && echo "$(date +%T) cpu $c gpu $g" >>"$2.temp"
 if [ $st = run ]; then if [ $c -gt 90000 ] || [ $g -gt 80000 ]; then hot=$((hot+1)); else hot=0; fi; [ $hot -ge 12 ] && { kill -STOP $p; st=stop; cool=0; echo "$(date +%T) paused cpu $c gpu $g" >>"$L"; }
 else if [ $c -lt 84000 ] && [ $g -lt 72000 ]; then cool=$((cool+1)); else cool=0; fi; [ $cool -ge 12 ] && { kill -CONT $p; st=run; hot=0; echo "$(date +%T) resumed" >>"$L"; }; fi
done; wait $p; echo "exit $? $(date)" >>"$L"; [ -n "$3" ] && sh -c "$3"; date > "$2.end"
