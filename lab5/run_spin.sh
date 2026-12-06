#!/usr/bin/env bash
set -u

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
MODEL="${1:-$HERE/model_spin.pml}"
RESULTS="${RESULTS_DIR:-/results}"

for t in spin gcc; do
  command -v "$t" >/dev/null || { echo "error: '$t' not found in PATH (e.g. sudo apt install spin gcc)"; exit 2; }
done
[ -f "$MODEL" ] || { echo "error: model file not found: $MODEL"; exit 2; }

if ! mkdir -p "$RESULTS/logs" "$RESULTS/traces" "$RESULTS/build" 2>/dev/null; then
  RESULTS="$HERE/results"
  mkdir -p "$RESULTS/logs" "$RESULTS/traces" "$RESULTS/build" || exit 2
fi

M="$(basename "$MODEL")"
cp "$MODEL" "$RESULTS/build/$M"
cd "$RESULTS/build" || exit 2

{ echo "# $(date -u +%FT%TZ)"; spin -V; gcc --version | head -1; echo "model: $MODEL"; } > "$RESULTS/logs/environment.log" 2>&1

spin -a "$M"                    > "$RESULTS/logs/spin_generate.log" 2>&1 || { echo "spin -a failed, see $RESULTS/logs/spin_generate.log"; exit 1; }
gcc -O2 -DNXT -o pan pan.c      > "$RESULTS/logs/gcc.log" 2>&1           || { echo "gcc failed, see $RESULTS/logs/gcc.log"; exit 1; }

PROPS=$(grep -oE '^[[:space:]]*ltl[[:space:]]+[A-Za-z_][A-Za-z0-9_]*' "$M" | awk '{print $2}')
[ -n "$PROPS" ] || { echo "no ltl properties found in $M"; exit 1; }

echo "property,mode,verdict,errors,states_stored,transitions,memory_MB,time_s" > "$RESULTS/spin_results.csv"
{
  echo "# Spin results for \`$M\`"
  echo
  echo "| property | mode | verdict | errors | states | transitions | memory (MB) | time (s) |"
  echo "|---|---|---|---|---|---|---|---|"
} > "$RESULTS/spin_results.md"

first_num() { awk -v pat="$2" '$0 ~ pat {print $1; exit}' "$1"; }

run_pan() {
  local name="$1" mode="$2" flags="$3" log="$RESULTS/logs/$1.$2.log"
  rm -f "$M.trail"
  ./pan -a $flags -N "$name" > "$log" 2>&1
  local errors verdict states trans mem secs
  errors=$(grep -oE 'errors: +[0-9]+' "$log" | awk '{print $2}' | head -1)
  states=$(first_num "$log" 'states, stored')
  trans=$(first_num "$log" 'transitions \(= stored\+matched\)')
  mem=$(first_num "$log" 'total actual memory usage')
  secs=$(grep -oE 'elapsed time [0-9.e+-]+' "$log" | awk '{print $3}' | head -1)
  if   [ "${errors:-x}" = "0" ]; then verdict=HOLDS
  elif [ -n "${errors:-}" ];     then verdict=VIOLATED
  else                                verdict=ERROR; fi

  if [ "$verdict" = VIOLATED ] && [ -f "$M.trail" ]; then
    cp "$M.trail" "$RESULTS/traces/$name.$mode.trail"
    if ! spin -t -p -N "$name" "$M" > "$RESULTS/traces/$name.$mode.trace.txt" 2>&1 \
       || ! grep -q 'spin: trail ends' "$RESULTS/traces/$name.$mode.trace.txt"; then
      ./pan -r -N "$name" > "$RESULTS/traces/$name.$mode.trace.txt" 2>&1
    fi
  fi
  echo "$name,$mode,$verdict,${errors:--},${states:--},${trans:--},${mem:--},${secs:--}" >> "$RESULTS/spin_results.csv"
  echo "| \`$name\` | $mode | **$verdict** | ${errors:--} | ${states:--} | ${trans:--} | ${mem:--} | ${secs:--} |" >> "$RESULTS/spin_results.md"
  printf '%-28s %-6s %s\n' "$name" "$mode" "$verdict"
}

for p in $PROPS; do
  run_pan "$p" plain ""
  if awk -v n="$p" '$0 ~ "ltl[ \t]+" n "[ \t]*\\{" {f=1} f{print} f&&/\}/{exit}' "$M" | grep -q '<>'; then
    run_pan "$p" fair "-f"
  fi
done

echo
echo "results written to $RESULTS  (see spin_results.md)"