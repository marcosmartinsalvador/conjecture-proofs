# Outputs of the second set of programs

Recorded on 2026-11-29. Each file holds the output of one program of
`scripts/independent/`. The file name gives the program and the size `n` (for
`rv_points`, also the field size `q`). The first line of each output states the sample
sizes, and each program's header says how to run it.

A line of output is a count of failures or mismatches. Every count is 0, except in
`rv_sanity.txt`, where the four deliberate errors (a) to (d) must give counts above 0,
and do.

The quick ones were run again from this folder after the programs were copied here,
with the same output byte for byte: `rv_main.py` for n = 2, 3, 4; `rv_steps.py` and
`rv_cited.py` for n = 3, 4; `rv_ybe.py` for n = 3, 4; `rv_affine.py` for n = 2, 3, 4;
`rv_sanity.py` for n = 4; `rv_points.py` for n = 2, 3 with q = 2, 3. The longer runs
(n = 5 and 6, and `rv_points.py` for n = 4) were not repeated.
