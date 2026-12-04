#!/bin/bash
# Part A driver. Binaries are built into $BIN (scratch); outputs into out/.
BIN=${BIN:-build}
cd "$(dirname "$0")"; mkdir -p out $BIN
g++ -O2 -o $BIN/facts facts.cpp && g++ -O2 -fopenmp -o $BIN/growth growth.cpp || exit 1
INST="1 2;2 2;3 2;4 2;5 2;6 2;1 3;2 3;3 3;4 3;1 4;2 4;3 4;1 5;2 5;3 5;1 6;2 6;1 7;2 7;1 8;2 8;1 9;1 10;1 11;1 12;1 13;1 14;1 15"
: > out/facts.txt; : > out/growth.txt
IFS=';'; for p in $INST; do IFS=' ' read n M <<< "$p"
  t0=$SECONDS; $BIN/facts $n $M >> out/facts.txt 2>&1; echo "  time $((SECONDS-t0))s" >> out/facts.txt
done
for p in $INST; do IFS=' ' read n M <<< "$p"
  V=$(python3 -c "
M=$M;n=$n;N=2**M;rho=3*N//2+2;s=[M*rho**g for g in range(n+1)]
print(s[n]+1+sum(N**(n-g)*(s[g]-1) for g in range(n+1)))")
  if [ $V -le 420000 ]; then mode=all; else mode=sample; fi
  t0=$SECONDS; $BIN/growth $n $M $mode 2000 >> out/growth.txt 2>&1; echo "  time $((SECONDS-t0))s" >> out/growth.txt
done
echo DONE >> out/growth.txt
