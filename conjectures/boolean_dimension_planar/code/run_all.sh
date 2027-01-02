#!/bin/sh
# Runs every test for about 50 seconds and writes its last lines to out/. Needs python3 with networkx.
cd "$(dirname "$0")"; S=${1:-50}
python3 full3.py $S 91 "(3,8)" "(3,14)" .25 .33 2>&1 | tail -4 | cut -c1-900 > out/full3_small.txt &
python3 full3.py $S 92 "(8,20)" "(15,45)" .1 .5 2>&1 | tail -4 | cut -c1-900 > out/full3_large.txt &
python3 nasty.py $S 93 2>&1 | tail -4 | cut -c1-900 > out/nasty.txt &
python3 e2e.py $S 94 2>&1 | tail -4 | cut -c1-900 > out/e2e.txt & wait
python3 own54.py $S 95 40 2>&1 | tail -4 | cut -c1-900 > out/own54.txt &
python3 grown.py $S 96 45 2>&1 | head -1 | cut -c1-900 > out/grown.txt &
cd second
python3 ref.py $S 97 3 20 2>&1 | tail -4 | cut -c1-900 > ../out/second_ref.txt &
python3 lem12.py $S 98 6 16 2>&1 | tail -4 | cut -c1-900 > ../out/second_lem12.txt & wait
python3 lem2.py $S 99 2>&1 | tail -4 | cut -c1-900 > ../out/second_lem2.txt &
python3 l11b.py $S 100 5 40 2>&1 | tail -4 | cut -c1-900 > ../out/second_l11b.txt &
python3 l11bw3.py $S 101 40 2>&1 | tail -4 | cut -c1-900 > ../out/second_l11bw3.txt & wait
cd ../short_proof
python3 rule.py $S 102 2>&1 | tail -4 | cut -c1-900 > ../out/short_rule.txt &
python3 ax.py $S 103 r 2>&1 | tail -4 | cut -c1-900 > ../out/short_ax.txt &
python3 arms.py $S 104 2>&1 | tail -4 | cut -c1-900 > ../out/short_arms.txt & wait
