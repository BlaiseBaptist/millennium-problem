#!/bin/bash
# tests.sh   the small tests; all must come out as expected
K=$HOME/agent-work/ym-kernel; S=$K/scripts; mkdir -p $K/out/lib; bad=0
nice -19 $S/box.sh 2 lean --root=/scripts/tests -o /out/lib/Small.olean /scripts/tests/Small.lean || exit 1
want() { local w=$1 n=$2; shift 2; if $S/check.sh $n 3 "$@"; then r=pass; else r=reject; fi; echo "== $n: $r, expected $w"; [ $r = $w ] || bad=1; }
for t in good quotient evil evilNat usesExtra; do $S/export.sh Small $t $t || bad=1; done
want pass good good; want pass quotient quotient
want reject evil evil; want reject evilNat evilNat; want reject usesExtra usesExtra
M=intervalIntegral.integral_eq_sub_of_hasDerivAt
$S/export.sh Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus $M medium || bad=1
want pass medium $M; cat $K/out/medium.statement.txt
# the same Mathlib proof, claimed for another statement: point its type at the type of `propext`
L=$(tail -1 $K/out/medium.ndjson); X=$(grep -m1 '^{"axiom".*' $K/out/medium.ndjson | grep -o '"type":[0-9]*')
{ head -n -1 $K/out/medium.ndjson; sed -E "s/\"type\":[0-9]+/$X/" <<< "$L"; } > $K/out/tampered.ndjson
cmp $K/out/medium.ndjson $K/out/tampered.ndjson; want reject tampered $M
$S/box.sh 1 /tools/compare $M /out/medium.ndjson /out/medium.ndjson
if $S/box.sh 1 /tools/compare $M /out/medium.ndjson /out/tampered.ndjson | tail -3; then :; fi
# both drivers must agree
for DRIVER in driver driver-order; do export DRIVER; rm -f $K/out/{good,evil,evilNat,usesExtra,medium,tampered}.done
want pass good good; want reject evil evil; want reject evilNat evilNat; want reject usesExtra usesExtra; want pass medium $M; want reject tampered $M
done
rm -f $K/out/medium.ndjson $K/out/tampered.ndjson
[ $bad = 0 ] && echo "TESTS OK" || echo "TESTS FAILED"
