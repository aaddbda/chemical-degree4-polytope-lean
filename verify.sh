#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -f SHA256SUMS.txt ]]; then sha256sum -c --quiet SHA256SUMS.txt; fi
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=2
python3 -c 'import sys; sys.exit(0 if __debug__ else 1)'
g++ -O3 -std=c++17 -Wall src/jdm.cpp -o "$d/jdm"
g++ -O3 -std=c++17 -Wall src/alternate.cpp -o "$d/alt"
python3 src/limit.py "$d" > "$d/limit.log"
python3 src/check_limits.py "$d/limit_examples.json"
python3 src/signs.py "$d/jdm" "$d/signs.json"
python3 src/supplement.py "$d/jdm" "$d/alt"
python3 src/archive.py check "$d/jdm" data/vectors.txt.gz
python3 src/witness.py "$d/jdm" "$d/graphs.jsonl.gz"
python3 src/indices.py "$d/indices.csv" > "$d/indices.log"
python3 src/stable.py "$d/stable.csv"
python3 src/persist.py "$d" > "$d/lifts.log"
for f in "$d"/*.json "$d"/*.csv;do cmp "$f" "data/$(basename "$f")";done
cmp <(gzip -dc "$d/graphs.jsonl.gz") <(gzip -dc data/graphs.jsonl.gz)
tail -n +2 data/fast/counts.csv | while IFS=, read -r k n total rest;do
 test "$("$d/jdm" "$n" "$k" | "$d/alt" "$n" "$k")" = "$k $n $total"
done
echo 'Two integer enumerators agree on every vector.'
if [[ ${1:-} != --quick ]];then
 python3 src/cells.py "$d"
 for i in 0 1 2;do cmp "data/cells$i.json" "$d/cells$i.json";done
 python3 src/hulls.py "$d/jdm" "$d/fast" > "$d/forward.log"
 diff -rq "$d/fast" data/fast
 echo 'V -> H exact replay OK'
 python3 src/check_finite.py "$d/jdm" > "$d/reverse.log"
 diff "$d/reverse.log" logs/reverse.log
 echo 'H -> V and facet ranks OK'
fi
if [[ ${SKIP_LEAN:-0} != 1 ]];then
 (cd lean && lake build && python3 ../src/audit.py)
fi
echo "verification passed (mode=${1:-full}, SKIP_LEAN=${SKIP_LEAN:-0})"
