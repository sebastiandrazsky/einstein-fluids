#!/bin/bash
# run_quick.sh [JOBS]: one file (m030a, m=0.3) with both programs and with the tests of program 2.  About ten minutes of processor time.
cd "$(dirname "$0")" || exit 2
bash run_all.sh "${1:-2}" program1 m030a; a=$?; bash run_all.sh "${1:-2}" program2 m030a; b=$?
grep -h "ALL COND\|NOT ALL\|ALL CERT\|NOT CERT" results/m030a_program1.log results/m030a_program2.log; exit $((a+b))
