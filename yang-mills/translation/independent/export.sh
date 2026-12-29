#!/bin/bash
# export.sh MODULE CONSTANT NAME   writes out/NAME.ndjson: the constant and all it depends on.
# lean4export calls importModules without loadExts, so no initializer of any module runs.
K=$HOME/agent-work/ym-kernel
nice -19 $K/scripts/box.sh 1 bash -c '/tools/lean4export "$1" -- "$2" > "/out/$3.ndjson" 2> "/out/$3.export.err"' _ "$1" "$2" "$3" || { echo "EXPORT FAILED $3"; cat $K/out/$3.export.err; exit 1; }
# a missing constant makes the exporter print a panic and go on, so any message is a failure
[ -s $K/out/$3.export.err ] && { echo "EXPORT MESSAGES $3"; head $K/out/$3.export.err; exit 1; }
ls -l $K/out/$3.ndjson | awk '{print "exported",$NF,$5,"bytes"}'
