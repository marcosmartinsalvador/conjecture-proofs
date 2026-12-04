#!/bin/bash
# runs every instance (two seeds); output in out/
cd "$(dirname "$0")"
{
for seed in 7 8; do for c in 1 2 4; do for nm in "1 2" "1 3" "2 2" "2 3" "1 4" "3 2"; do
  set -- $nm; echo "python3 dp.py $1 $2 $c $seed > out/n$1_M$2_c${c}_s$seed.txt 2>&1"
done; done; done
for nm in "2 4 1" "2 4 2" "3 3 1" "4 2 1"; do
  set -- $nm; echo "python3 dp.py $1 $2 $3 7 > out/n$1_M$2_c$3_s7.txt 2>&1"
done
} | xargs -P 4 -I{} bash -c "{}"
