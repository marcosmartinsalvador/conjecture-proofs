# Outputs of the third set of programs

Recorded on 2026-11-29, during the second review. Each file holds the output of one
program of `scripts/second_review/`, with the command before each run. Each program's
header says what it tests and how to run it.

- `rv2_points.txt`: the points of the tilted Richardson variety over a finite field,
  counted flag by flag from the rank conditions that define it, against the path
  formula, for several reflection orderings. Every pair of permutations for n = 3
  and 4 over the fields with 2, 3, 5 and 7 elements, and for n = 5 over the field
  with 2 elements.
- `rv2_affine.txt`: He and Yu's polynomial, computed from their definition, against
  the path formula. The one example He and Yu computed themselves (their Example
  4.16), every pair for n = 3 and 4, and 400 random pairs for n = 5.
- `rv2_lemmas.txt`: Lemmas 1, 2, 6 and 7 of `PROOF.md` as stated, the rank formula of
  C3 and the remark on lengths in C1, for n = 3 and 4 in full and a sample at n = 5.

A line of output is a count of failures or mismatches. Every count is 0.

The quick ones were run again from this folder after the programs were copied here,
with the same output byte for byte: `rv2_points.py` for n = 3 with p = 2, 3, 5, 7 and
for n = 4 with p = 2, 3; `rv2_affine.py` for the example and for n = 3, 4;
`rv2_lemmas.py` for n = 3, 4. The longer runs were not repeated.
