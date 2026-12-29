#!/bin/bash
# [DRIVER=driver|driver-order [DEFER=i,j]] check.sh NAME THREADS CONSTANT...   runs nanoda on out/NAME.ndjson and prints the statements of the constants
K=$HOME/agent-work/ym-kernel; N=$1; T=$2; shift 2
pp=$(printf ',"%s"' "$@"); 
cat > $K/out/$N.config.json <<J
{"export_file_path":"/out/$N.ndjson","use_stdin":false,"num_threads":$T,"stack_size_bytes":2147483648,
 "permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,
 "nat_extension":true,"string_extension":true,"pp_declars":[${pp:1}],"pp_output_path":"/out/$N.statement.txt",
 "pp_to_stdout":false,"pp_options":{"proofs":false,"indent":2,"width":110},"print_success_message":true}
J
rm -f $K/out/$N.statement.txt; touch $K/out/$N.statement.txt
s=$(date +%s); nice -19 $K/scripts/box.sh 1 $([ -n "$DRIVER" ] && echo "/tools/$DRIVER /out/$N.config.json $T /out/$N.done $DEFER" || echo "/tools/nanoda_bin /out/$N.config.json") > $K/out/$N.log 2>&1; r=$?
grep -E "Checked|ACCEPTED|COMPLETE|REJECTED|^accepted|slow|panicked|rror|Elapsed|Maximum" $K/out/$N.log | cut -c1-300; echo "$N EXIT $r after $(($(date +%s) - s)) s"; exit $r
