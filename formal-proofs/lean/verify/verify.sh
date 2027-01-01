#!/bin/bash
# Checks the formal proof. Run it in the directory lean/ after "lake exe cache get":
#     bash verify/verify.sh [OUT]          (OUT: directory for the logs, default verify/out)
# Steps: 1 checksums, 2 build, 3 axioms and search for gaps, 4 replay by Lean's kernel, 5 second kernel (nanoda),
# 6 controls: planted gaps and a planted false theorem have to be found.
# THREADS (default 2) limits the number of threads. Exit code 0: every step passed.
set -u -o pipefail
cd "$(dirname "$0")/.." ; OUT=${1:-verify/out}; mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd); LOG=$OUT/summary.txt; : > "$LOG"
THREADS=${THREADS:-2}; export LEAN_NUM_THREADS=$THREADS; bad=0
say() { echo "$*" | tee -a "$LOG"; }
step() { # step NAME LOGFILE COMMAND... : runs the command, records exit code, time and largest memory of one process
  local n=$1 f=$2 c t; shift 2; t=$(date +%s)
  if [ -x /usr/bin/time ] && /usr/bin/time -v true 2>/dev/null; then
    /usr/bin/time -v -o "$OUT/time.tmp" "$@" > "$f" 2>&1; c=$?
    m=", largest process $(awk '/Maximum resident/{printf "%.1f GB", $6/1048576}' "$OUT/time.tmp")"
  else "$@" > "$f" 2>&1; c=$?; m=""; fi
  say "$n: exit $c, $(( $(date +%s)-t )) s$m"; return $c
}
SHA="sha256sum"; command -v sha256sum > /dev/null || SHA="shasum -a 256"
say "== 1. checksums of the source files"
$SHA -c SHA256SUMS > "$OUT/checksums.txt" 2>&1 && say "$(grep -c ': OK' "$OUT/checksums.txt") files OK" || { say "FAILED"; bad=1; }
say "== 2. build"
step "lake build" "$OUT/build.txt" lake build || { bad=1; say "The build failed, see $OUT/build.txt"; exit 1; }
PREFIX=$(lake env lean --print-prefix); BIN=$PREFIX/bin; export LEAN_PATH=$(lake env printenv LEAN_PATH)
say "== 3. axioms of the main theorems"
lake env lean MainTheorems.lean > "$OUT/axioms.txt" 2>&1 || bad=1
python3 - "$OUT/axioms.txt" <<'P' | tee -a "$LOG" ; [ ${PIPESTATUS[0]} = 0 ] || bad=1
import re, sys
t = open(sys.argv[1]).read(); want = re.findall(r"^#print axioms (\S+)", open("MainTheorems.lean").read(), re.M)
got = {n: set(re.split(r",\s*", a.strip())) for n, a in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", t)}
for n in re.findall(r"'([^']+)' does not depend on any axioms", t): got[n] = set()
ok = {"propext", "Classical.choice", "Quot.sound"}; wrong = [n for n in want if n not in got or not got[n] <= ok]
print(f"{len(want)} theorems, {len(want)-len(wrong)} with at most the three standard axioms"); print("WRONG:", wrong) if wrong else None
sys.exit(bool(wrong))
P
lake env lean Flex/Scan.lean > "$OUT/scan.txt" 2>&1 || bad=1
# The scan has to see every module of Flex.lean except the four that only print (Axioms, LocalAxioms, AllAxioms, Scan).
MODS=$(sed -n 's/^import //p' Flex.lean | grep -v -E '\.(Axioms|LocalAxioms|AllAxioms|Scan)$'); K=$(echo "$MODS" | wc -l | tr -d ' ')
n=$(grep -c -E '^(OPEN|AXIOM|OTHER AXIOM)|: (OPEN|AXIOM|OTHER AXIOM) ' "$OUT/scan.txt"); s=$(grep -o 'SCANNED.*' "$OUT/scan.txt")
say "search for sorry and other axioms: $n found; $s"; [ "$n" = 0 ] || bad=1
echo "$s" | grep -q "in $K modules" || { say "the search did not see all $K modules"; bad=1; }
say "== 4. replay of every module by the kernel of Lean (leanchecker)"
for N in $MODS; do
  step "leanchecker $N" "$OUT/leanchecker.tmp" "$BIN/leanchecker" "$N" || { bad=1; cat "$OUT/leanchecker.tmp"; }
done
say "== 5. the main theorems, with everything they use, in a second kernel (nanoda)"
T=$(sed -n 's/^#print axioms //p' MainTheorems.lean); W=$OUT/work; mkdir -p "$W"
"$BIN/leanexport" $(sed -n 's/^import //p' MainTheorems.lean) -- $T > "$W/main.ndjson" 2> "$OUT/export.txt" || bad=1
say "export: $(du -m "$W/main.ndjson" | cut -f1) MB"
conf() { echo "{\"export_file_path\":\"$1\",\"permitted_axioms\":[\"propext\",\"Classical.choice\",\"Quot.sound\"],\"unpermitted_axiom_hard_error\":true,\"num_threads\":$THREADS,\"nat_extension\":true,\"string_extension\":true,\"print_success_message\":true}"; }
conf "$W/main.ndjson" > "$W/main.json"; step "nanoda" "$OUT/nanoda.txt" "$BIN/nanoda_bin" "$W/main.json" || bad=1
say "$(tr -s ' \n' ' ' < "$OUT/nanoda.txt")"
grep -q 'Unable to print axioms' "$OUT/nanoda.txt" && say "(The last message is about the printed list of axioms, not about the check of the proofs.)"
grep -q -E 'Checked [1-9][0-9]* declarations with no typechecker errors' "$OUT/nanoda.txt" || bad=1
say "== 6. controls: planted gaps have to be found, a planted false theorem has to be rejected and its true twin accepted"
# The scan again, with a private theorem with sorry outside the namespace and a new axiom written into a copy of Scan.lean.
awk '!/^import /&&!d{print "private theorem plantedGap : False := sorry\naxiom plantedAxiom : False\ntheorem plantedUse : False := plantedAxiom"; d=1} {print}' \
  Flex/Scan.lean > "$W/ScanControl.lean"
lake env lean "$W/ScanControl.lean" > "$OUT/scan_control.txt" 2>&1
# The twin differs only in the statement, True in place of False. A rejection counts only if the twin passes and the message
# is that of a failed type check, so that a missing or empty file cannot be taken for a rejection.
mkdir -p "$W/Control"; export LEAN_PATH=$LEAN_PATH:$W; : > "$OUT/controls.txt"
cp verify/PlantedError.lean "$W/Control/PlantedError.lean"
sed 's/type := mkConst ``False/type := mkConst ``True/; s/plantedError/plantedTruth/' verify/PlantedError.lean > "$W/Control/PlantedTruth.lean"
printf 'theorem plantedSorry : False := sorry\n' > "$W/Control/PlantedSorry.lean"
control() { # control MODULE THEOREM : compiles, exports, runs both checkers; sets LC, NA (exit codes) and MLC, MNA (messages)
  rm -f "$W/Control/$1.olean" "$W/$1.ndjson"
  (cd "$W" && "$BIN/lean" -o "Control/$1.olean" "Control/$1.lean") >> "$OUT/controls.txt" 2>&1
  "$BIN/leanexport" "Control.$1" -- "$2" > "$W/$1.ndjson" 2>> "$OUT/controls.txt"; conf "$W/$1.ndjson" > "$W/$1.json"
  if [ ! -s "$W/Control/$1.olean" ] || ! grep -q "$2" "$W/$1.ndjson"; then say "$1: could not be compiled or exported"; bad=1; fi
  MLC=$("$BIN/leanchecker" "Control.$1" 2>&1); LC=$?; MNA=$("$BIN/nanoda_bin" "$W/$1.json" 2>&1); NA=$?
  printf '%s\n' "== $1, leanchecker: exit $LC" "$MLC" "== $1, nanoda: exit $NA" "$MNA" >> "$OUT/controls.txt"
}
verdict() { if [ "$2" = 1 ]; then say "$1: as it should be"; else say "$1: WRONG, see controls.txt"; bad=1; fi; }
g() { grep -q -E "$1" "$OUT/scan_control.txt"; }
verdict "planted gap and planted axiom found by the search" $(g '(^|: )OPEN .*plantedGap' && g '(^|: )AXIOM .*plantedAxiom' && g 'OTHER AXIOM .*plantedUse' && echo 1 || echo 0)
control PlantedTruth plantedTruth
verdict "true twin accepted by leanchecker" $([ $LC = 0 ] && echo 1 || echo 0)
verdict "true twin accepted by nanoda" $([ $NA = 0 ] && echo "$MNA" | grep -q -E 'Checked [1-9][0-9]* declarations with no typechecker errors' && echo 1 || echo 0)
control PlantedError plantedError
verdict "false theorem rejected by leanchecker" $([ $LC != 0 ] && echo "$MLC" | grep -q -i 'mismatch' && echo 1 || echo 0)
verdict "false theorem rejected by nanoda" $([ $NA != 0 ] && [ -s "$W/PlantedError.ndjson" ] && echo 1 || echo 0)
control PlantedSorry plantedSorry
verdict "theorem with sorry rejected by nanoda (axiom that is not permitted)" $([ $NA != 0 ] && echo "$MNA" | grep -q -i 'axiom' && echo 1 || echo 0)
rm -f "$OUT/time.tmp" "$OUT/leanchecker.tmp"
[ $bad = 0 ] && say "ALL STEPS PASSED" || say "SOMETHING FAILED"; exit $bad
