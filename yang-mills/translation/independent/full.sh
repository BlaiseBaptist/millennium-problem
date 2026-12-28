#!/bin/bash
# full.sh size|run|check [THREADS]   start with: systemd-run --user --unit=ym-kernel-full -p MemoryMax=26G bash .../full.sh run 3
# A watchdog stops everything after two readings a minute apart above 90 C, below 9 GB of free disk or below 1.5 GB of free memory.
K=$HOME/agent-work/ym-kernel; S=$K/scripts; T=YangMills.jointExistence; cd $K; rm -f out/full.end
log() { echo "$(date +%T) $*" | tee -a out/full.progress; }
watch() { local hot=0 i=0 max=0 mem=99999999 t m d
  while sleep 10; do
    t=$(sensors | awk '/Tctl/{gsub(/[^0-9.]/,"",$2); print int($2+0.999)}'); m=$(awk '/MemAvailable/{print $2}' /proc/meminfo); d=$(df --output=avail -k $K | tail -1)
    [ "$t" -gt $max ] && max=$t; [ $m -lt $mem ] && mem=$m
    echo "max temperature $max C, lowest available memory $((mem/1048576)) GB" > out/full.peak
    i=$((i+1)); [ $((i%6)) = 0 ] && { if [ "$t" -gt 90 ]; then hot=$((hot+1)); else hot=0; fi; }
    if [ $hot -ge 2 ] || [ $d -lt 9437184 ] || [ $m -lt 1572864 ]; then
      log "WATCHDOG STOP temperature $t memory $m disk $d"; echo stopped > out/full.end; kill -9 -- -$$ $(cat /sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)/cgroup.procs); fi
  done; }
watch & W=$!
finish() { kill $W; log "$1 $(cat out/full.peak)"; echo "$1" > out/full.end; [ "$1" = OK ]; exit; }
if [ "$1" = size ]; then
  log "size start"
  n=$(nice -19 $S/box.sh 1 /tools/lean4export Comparators.Existence.Solution -- $T 2> out/size.err | tee >(wc -l > out/size.lines) | wc -c)
  log "size of the export: $n bytes, $(cat out/size.lines) lines, messages: $(wc -c < out/size.err) bytes"; finish OK
fi
if [ "$1" = check ]; then
  log "check with ${2:-3} threads, driver ${DRIVER:-driver-order}, deferred: $DEFER"; DRIVER=${DRIVER:-driver-order} $S/check.sh solution ${2:-3} $T >> out/full.progress 2>&1 || finish FAILED; finish OK
fi
# start from nothing: a leftover export or list of accepted declarations would be reused
rm -f out/solution.ndjson out/challenge.ndjson out/solution.done
log "export"; $S/export.sh Comparators.Existence.Challenge $T challenge >> out/full.progress 2>&1 || finish FAILED
$S/export.sh Comparators.Existence.Solution $T solution >> out/full.progress 2>&1 || finish FAILED
sha256sum out/solution.ndjson out/challenge.ndjson >> out/full.progress
log "compare"; nice -19 $S/box.sh 1 /tools/compare $T /out/solution.ndjson /out/challenge.ndjson > out/compare.log 2>&1 || finish FAILED
log "check with ${2:-3} threads"; DRIVER=${DRIVER:-driver-order} $S/check.sh solution ${2:-3} $T >> out/full.progress 2>&1 || finish FAILED
finish OK
