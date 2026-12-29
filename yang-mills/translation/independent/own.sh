#!/bin/bash
# own.sh THREADS [LIST]   checks the theorems of LIST (default own.txt); needs tools.sh done and our source in ~/agent-work/ym-kernel/own-src
# (git archive COMMIT yang-mills). Start it with systemd-run --user, see OWN.md. The result is out/own.log.
K=$HOME/agent-work/ym-kernel; S=$K/scripts; T=$1; L=$S/${2:-own.txt}; cd $K; rm -f out/own.end; exec > out/own.log 2>&1
say() { echo "$(date +%T) $*"; }
finish() { say "$1; $(cat out/own.peak)"; echo "$1" > out/own.end; kill $W; exit; }
watch() { local hot=0 i=0 max=0 low=99999999 t m d
  while sleep 10; do i=$((i+1))
    t=$(sensors | awk '/Tctl/{gsub(/[^0-9.]/,"",$2); print int($2+0.999)}'); m=$(awk '/MemAvailable/{print $2}' /proc/meminfo); d=$(df --output=avail -k $K | tail -1)
    [ "$t" -gt $max ] && max=$t; [ $m -lt $low ] && low=$m; echo "at most $max C, at least $((low/1048576)) GB memory available" > out/own.peak
    [ $((i%6)) = 0 ] && { if [ "$t" -gt 90 ]; then hot=$((hot+1)); else hot=0; fi; }
    if [ $hot -ge 2 ] || [ $d -lt 9437184 ] || [ $m -lt 2097152 ]; then say "WATCHDOG STOP temperature $t memory $m disk $d"; echo stopped > out/own.end
      kill -9 $(cat /sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)/cgroup.procs); fi
  done; }
watch & W=$!
export1() { nice -19 $S/own-box.sh 1 bash -c '/tools/lean4export "$1" -- "$2" > "/out/$3.ndjson" 2> "/out/$3.export.err"' _ "$2" "$3" "own_$1" && [ ! -s out/own_$1.export.err ]; }
# a run that needs too much memory or 10 minutes is ended, without a verdict
run() { rm -f out/own_$1.done; ( ulimit -v 22000000; DRIVER=$3 timeout 600 $S/check.sh own_$1 $T $2 ); }
say "negative tests"; $S/tests.sh > out/own-tests.log 2>&1; grep -E "^==|TESTS" out/own-tests.log; grep -q "TESTS OK" out/own-tests.log || finish "TESTS FAILED"
say "build"; nice -19 $S/own-box.sh 1 python3 -I /scripts/own-build.py $T $(awk '{print $2}' $L) MassGap.Main || finish "BUILD FAILED"
bad=0
while read -r id mod thm <&3; do
  say "=== $id $thm"
  export1 $id $mod $thm || { cat out/own_$id.export.err; bad=1; continue; }
  $S/box.sh 1 /tools/compare $thm /out/own_$id.ndjson | grep -vF '"meta"'
  if run $id $thm driver; then echo "ACCEPTED by nanoda unchanged"
  else echo "no acceptance by nanoda unchanged:"; tail -3 out/own_$id.log | cut -c1-400; cp out/own_$id.log out/own_$id.plain.log
    if run $id $thm driver-order; then echo "ACCEPTED by nanoda with order.py"; else echo "NOT ACCEPTED"; bad=1; fi; fi
  sha256sum out/own_$id.ndjson; cat out/own_$id.statement.txt
  if [ $id = fluxPaths ] || [ $id = iff ]; then  # control: the same proof, claimed for the statement of propext
    X=$(grep -m1 '^{"axiom".*' out/own_$id.ndjson | grep -o '"type":[0-9]*')
    { head -n -1 out/own_$id.ndjson; tail -1 out/own_$id.ndjson | sed -E "s/\"type\":[0-9]+/$X/"; } > out/own_tampered.ndjson
    cmp -s out/own_$id.ndjson out/own_tampered.ndjson && { echo "CONTROL NOT CHANGED"; bad=1; }
    run tampered $thm driver && { echo "CONTROL ACCEPTED"; bad=1; } || echo "control: rejected as it must"; rm out/own_tampered.ndjson
  fi
  rm out/own_$id.ndjson
done 3< $L
say "=== control: the goal with sorry"
export1 goal MassGap.Main YangMills.existenceAndMassGap || bad=1
run goal YangMills.existenceAndMassGap driver && { echo "SORRY ACCEPTED"; bad=1; }; rm out/own_goal.ndjson
[ $bad = 0 ] && finish "OWN OK" || finish "OWN FAILED"
