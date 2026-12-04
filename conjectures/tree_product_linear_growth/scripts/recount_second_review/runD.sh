#!/bin/bash
# Part D driver: generate partitions into scratch, test them, outputs into out/.
S=${S:-scratch}
cd "$(dirname "$0")"; mkdir -p out $S/parts; rm -f $S/parts/*.txt
g++ -O2 -o $S/tptest tptest.cpp || exit 1
: > out/partgen.txt
for nm in "1 2 60 11" "1 3 80 12" "2 2 90 13" "2 3 90 14" "3 2 90 15"; do set -- $nm
  python3 partgen.py $1 $2 $3 $4 $S/parts >> out/partgen.txt 2>&1
done
for nm in "1_2" "1_3" "2_2" "2_3" "3_2"; do
  $S/tptest $S/parts/p_${nm}_*.txt > out/tptest_${nm}.txt 2>&1 &
done
wait; echo DONE >> out/partgen.txt
