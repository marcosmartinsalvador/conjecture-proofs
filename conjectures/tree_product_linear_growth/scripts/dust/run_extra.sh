#!/bin/bash
# Second batch: smaller delta, larger n; exact up to ~400k vertices, sampled beyond.
cd "$(dirname "$0")"
run() { echo "=== $*"; ./dust "$@" | grep -v '^profile'; }
for a in "2 2 128 128" "2 2 512 512" "2 3 192 192" "3 2 128 128" "5 2 2 2" "4 2 32 32" "3 3 48 48" "5 2 8 8" "2 4 256 256" "3 2 512 512"; do run $a exact; done
for a in "3 3 192 192" "4 2 128 128" "3 4 16 16" "4 3 12 12" "2 6 96 96" "3 4 64 64"; do run $a sample 20000 1; done
