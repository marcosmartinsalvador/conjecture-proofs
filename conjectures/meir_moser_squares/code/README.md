# The start: squares 1/2 to 1/(2^33 − 1), with an exact account of what is left

| file | what |
|---|---|
| `trace.txt` | for each of the squares 2 to 1999: the free box, the corner cut and the order |
| `replay.py` | replays `trace.txt` with exact numbers, writes `part1_boxes.txt` (1995 free boxes) |
| `place.cpp` | places the squares 1/2000 to 1/(2^33 − 1), writes `account.txt` |
| `verdict.py` | checks the conditions of Theorem A on `account.txt`, with whole numbers |
| `scalar_bounds.py` | checks the 51 inequalities between numbers used in Sections 1 to 8 of the proof |

```
python3 -I replay.py trace.txt part1_boxes.txt            # 0.1 s
g++ -O2 -march=native -std=c++17 -Wall -Wextra -o place place.cpp
./place part1_boxes.txt account.txt                       # 8 minutes, one core, 1 GB of memory
python3 -I verdict.py account.txt                         # less than 1 s
python3 -I scalar_bounds.py                               # less than 1 s
```

`replay.py`, `place.cpp` and `verdict.py` were written from a plain description of the placement and of the conditions, by a session
that had seen no other program for this or for the twin question.

## Result

| condition | value | limit |
|---|---|---|
| largest load, over all ℓ ≥ J | 0.835323 (at ℓ = 287398) | 0.87 |
| long sides of all ends | 0.010379 | 0.011 |
| short sides of all ends | 0.005567 | 0.006 |
| short side of the reservoir, times √M | 0.622438 | at least 0.4 |
| long side of the reservoir, times √M | 0.622772 | at most 2 |
| area of the reservoir, times M | 0.387637 | at most 0.55 |

`verdict.py` ends with `ALL CONDITIONS HOLD`. All free area together, times M, is 1.000000000058, which agrees with M·Σ_{n ≥ M} 1/n²
(an extra test, in floating point).

`place` always gives the same result; SHA-256:

```
8966022a1aef77e1721144fdd47fb9ee9b49c0d1448a18a7dbc3bcfc20f39899  trace.txt
11f5ce1238b05a9de29ae9552a524a0afe3239106ab7ad589cee3758e745e6ff  replay.py
d32ab36a230de0af07ca114d4dfbcde9c314c056506ab7c72b85c35afd45f3a1  place.cpp
c5ebf0bbf6b2b885a769cb233789e79f51f61b9d5e747012657115680560afd6  verdict.py
83c66c029292e72ed63da2ba28443ae5e50032318a83728c561f7c701a840e14  part1_boxes.txt
6e60f829677cf61ef04876e207eb615a4d6b8bbe92467b1d4c14a18025a813f1  account.txt
```

`account.txt` has 13.4 MB and is not kept here.

## How the placement works

**`replay.py`.** Every length is kept exactly as p + q·b with rational p, q, where a·b = π²/6 − 1. π is enclosed between rational numbers by
Machin's formula 16 atan(1/5) − 4 atan(1/239), with 80 terms (width below 10^−100). A comparison is accepted only when the enclosure decides it;
otherwise the program stops. At the end, "areas of the free boxes plus Σ 1/n² = ab" is checked exactly, as a polynomial in b. The boxes are written
as multiples of 2^−112, rounded outward.

**`place.cpp`.** Lengths are 128-bit whole numbers in units of 2^−112, each kept as an interval [lo, hi].

1. The largest box is the reservoir. Boxes more than 1000 times as long as high are cut into 64 parts, and each part into two rows of different heights.
2. Every other box waits for its *due* label, the first n for which 1/n is smaller than the height by about 0.14 to 0.21 %. Out of 8 random choices
   the program takes the one whose gaps will have the heights that are rarest so far. This keeps the load even.
3. Labels are taken in order. A due box takes consecutive labels as a row. Labels that no box needs are collected and put in staggered grids of at most
   32 rows, cut from the short side of the reservoir.
4. A box that would be due only at 2^33 or later is counted at once: as an initial row in its bin, or as an end piece.

## Why the choices do not matter for the proof

Floating-point numbers are used only to choose (due labels, sizes of grids, a first guess of a bin) and for the extra area test. The rest is tested with whole numbers:

- a square is placed in a row only if the upper ends of the widths add up to at most the lower end of the row's width, and the upper end of 1/n is at most the lower end of its height;
- in a grid, the first row fits across the strip, the first column fits in its height, the strip fits in the reservoir, and every gap has a side that is certainly not negative;
- exactly 2^33 − 2000 squares are placed, each label once;
- a row is counted in bin j only if its height certainly lies in bin j; the account adds up upper ends only; overflow is tested.
