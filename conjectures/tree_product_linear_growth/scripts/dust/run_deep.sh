#!/bin/bash
# Third batch: n-dependence at M=2 with small delta (sampled), plus a sampled-vs-exact calibration.
cd "$(dirname "$0")"
run() { echo "=== $*"; ./dust "$@" | grep -v '^profile'; }
run 4 2 32 32 sample 20000 1
run 3 3 48 48 sample 20000 1
run 5 2 16 16 sample 20000 1
run 5 2 32 32 sample 20000 1
run 6 2 8 8 sample 20000 1
run 6 2 32 32 sample 20000 1
