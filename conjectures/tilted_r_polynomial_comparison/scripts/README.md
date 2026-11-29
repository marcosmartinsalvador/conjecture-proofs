# Programs for tilted_r_polynomial_comparison

Python 3, standard library only. Each program loads `tilt.py` from its own directory.
What each one tests is in the table of section 6 of `../PROOF.md` and in the header of
the file. A line of output is a count of failures; every count below is 0, except the
line of `lemmas.py` that shows the sum over paths of **all** weights depends on the
reflection ordering (that is expected, and is why the proof works with minimal weight
only).

Run times on a 4-core machine: `tilt.py 6` about 4 minutes, `tilt.py 7 12`
about 45 seconds, `steps.py 5 2 150` about 35 seconds, everything else a few seconds.

## Output of 2026-11-29

```
$ python3 tilt.py 2
n=2 start points u=2 pairs=4 mismatches=0 a_dependent=0
$ python3 tilt.py 3
n=3 start points u=6 pairs=36 mismatches=0 a_dependent=0
$ python3 tilt.py 4
n=4 start points u=24 pairs=576 mismatches=0 a_dependent=0
$ python3 tilt.py 5
n=5 start points u=120 pairs=14400 mismatches=0 a_dependent=0
$ python3 example.py
l(u,v) = 8  wt(u,v) in simple coroots = (1, 1, 0, 0, 0)
path formula (lexicographic reflection order): (1, -6, 17, -30, 36, -30, 17, -6, 1)
recurrences with a = (3, 5, 5, 1, 1, 1): (1, -6, 17, -30, 36, -30, 17, -6, 1)
recurrences with a = (5, 5, 5, 1, 1, 3): (1, -6, 17, -30, 36, -30, 17, -6, 1)
expected                                     : (1, -6, 17, -30, 36, -30, 17, -6, 1)
OK
$ python3 steps.py 3
n=3: sequences a: 27; orders with a simple root last that were tested: 2; instances: case D 84, case A1 6, case A2 78
       0 failures  S0a every edge of the tilted Bruhat graph has minimal weight
       0 failures  S0b l(u,v) = l_a(v) - l_a(u)
       0 failures  S0c flatten(a) exists when Des_a(v) is empty and u != v
       0 failures  S0d u <~_flatten(a) v when Des_a(v) is empty
       0 failures  S0e key identity <alpha_i, wt(u,v)> = br(v) - br(u)
       0 failures  S0f l_a(v s_i) = l_a(v) - 1
       0 failures  S0g v s_i <~_a v with weight omega(v s_i)
       0 failures  S0h case D: us <~_a vs
       0 failures  S0i case D: s d = d + omega(us) - omega(vs) = wt(us,vs)
       0 failures  S0j case D: wt(us,v) = d + omega(us)
       0 failures  S0k case D: l(us,vs) = l(u,v)
       0 failures  S0l case A: u <~_a vs and us <~_a v
       0 failures  S0m case A: wt(u,vs) = d - omega(vs)
       0 failures  S0n case A: s d = d - omega(vs) - omega(u)
       0 failures  S0o case A: l(u,vs) = l(u,v) - 1
       0 failures  S0p case A1: wt(us,vs) = s d and l(us,vs) = l(u,v) - 2
       0 failures  S1 the conjugate order is a reflection order
       0 failures  S2a split of the paths of the order with alpha last
       0 failures  S2b split of the paths of the order with alpha first
       0 failures  S2c right multiplication by s matches the alpha-free paths of the two orders
       0 failures  S2d minimal-weight part is the same for the two orders
       0 failures  S3A0 P_{u,vs} = F_{u,vs}[d - omega(vs)]
       0 failures  S3A1 P_{u,v} = P_{us,vs} + z P_{u,vs}
       0 failures  S3A1 P_{us,vs} = F_{u,v}[d] and no path through u
       0 failures  S3A2 F_{u,v}[d] = 0
       0 failures  S3A2 P_{u,v} = z P_{u,vs}
       0 failures  S3D1 F_{u,vs}[d - omega(vs)] = F_{us,v}[d + omega(us)]
       0 failures  S3D2 P_{u,v} = P_{us,vs}
       0 failures  S4 minimal-weight paths = paths of the tilted Bruhat interval graph
TOTAL FAILURES 0
$ python3 steps.py 4
n=4: sequences a: 256; orders with a simple root last that were tested: 16; instances: case D 34128, case A1 4232, case A2 29896
       0 failures  S0a every edge of the tilted Bruhat graph has minimal weight
       0 failures  S0b l(u,v) = l_a(v) - l_a(u)
       0 failures  S0c flatten(a) exists when Des_a(v) is empty and u != v
       0 failures  S0d u <~_flatten(a) v when Des_a(v) is empty
       0 failures  S0e key identity <alpha_i, wt(u,v)> = br(v) - br(u)
       0 failures  S0f l_a(v s_i) = l_a(v) - 1
       0 failures  S0g v s_i <~_a v with weight omega(v s_i)
       0 failures  S0h case D: us <~_a vs
       0 failures  S0i case D: s d = d + omega(us) - omega(vs) = wt(us,vs)
       0 failures  S0j case D: wt(us,v) = d + omega(us)
       0 failures  S0k case D: l(us,vs) = l(u,v)
       0 failures  S0l case A: u <~_a vs and us <~_a v
       0 failures  S0m case A: wt(u,vs) = d - omega(vs)
       0 failures  S0n case A: s d = d - omega(vs) - omega(u)
       0 failures  S0o case A: l(u,vs) = l(u,v) - 1
       0 failures  S0p case A1: wt(us,vs) = s d and l(us,vs) = l(u,v) - 2
       0 failures  S1 the conjugate order is a reflection order
       0 failures  S2a split of the paths of the order with alpha last
       0 failures  S2b split of the paths of the order with alpha first
       0 failures  S2c right multiplication by s matches the alpha-free paths of the two orders
       0 failures  S2d minimal-weight part is the same for the two orders
       0 failures  S3A0 P_{u,vs} = F_{u,vs}[d - omega(vs)]
       0 failures  S3A1 P_{u,v} = P_{us,vs} + z P_{u,vs}
       0 failures  S3A1 P_{us,vs} = F_{u,v}[d] and no path through u
       0 failures  S3A2 F_{u,v}[d] = 0
       0 failures  S3A2 P_{u,v} = z P_{u,vs}
       0 failures  S3D1 F_{u,vs}[d - omega(vs)] = F_{us,v}[d + omega(us)]
       0 failures  S3D2 P_{u,v} = P_{us,vs}
       0 failures  S4 minimal-weight paths = paths of the tilted Bruhat interval graph
TOTAL FAILURES 0
$ python3 steps.py 5 2 150
n=5: sequences a: 150; orders with a simple root last that were tested: 8; instances: case D 74620, case A1 11304, case A2 63316
       0 failures  S0a every edge of the tilted Bruhat graph has minimal weight
       0 failures  S0b l(u,v) = l_a(v) - l_a(u)
       0 failures  S0c flatten(a) exists when Des_a(v) is empty and u != v
       0 failures  S0d u <~_flatten(a) v when Des_a(v) is empty
       0 failures  S0e key identity <alpha_i, wt(u,v)> = br(v) - br(u)
       0 failures  S0f l_a(v s_i) = l_a(v) - 1
       0 failures  S0g v s_i <~_a v with weight omega(v s_i)
       0 failures  S0h case D: us <~_a vs
       0 failures  S0i case D: s d = d + omega(us) - omega(vs) = wt(us,vs)
       0 failures  S0j case D: wt(us,v) = d + omega(us)
       0 failures  S0k case D: l(us,vs) = l(u,v)
       0 failures  S0l case A: u <~_a vs and us <~_a v
       0 failures  S0m case A: wt(u,vs) = d - omega(vs)
       0 failures  S0n case A: s d = d - omega(vs) - omega(u)
       0 failures  S0o case A: l(u,vs) = l(u,v) - 1
       0 failures  S0p case A1: wt(us,vs) = s d and l(us,vs) = l(u,v) - 2
       0 failures  S1 the conjugate order is a reflection order
       0 failures  S2a split of the paths of the order with alpha last
       0 failures  S2b split of the paths of the order with alpha first
       0 failures  S2c right multiplication by s matches the alpha-free paths of the two orders
       0 failures  S2d minimal-weight part is the same for the two orders
       0 failures  S3A0 P_{u,vs} = F_{u,vs}[d - omega(vs)]
       0 failures  S3A1 P_{u,v} = P_{us,vs} + z P_{u,vs}
       0 failures  S3A1 P_{us,vs} = F_{u,v}[d] and no path through u
       0 failures  S3A2 F_{u,v}[d] = 0
       0 failures  S3A2 P_{u,v} = z P_{u,vs}
       0 failures  S3D1 F_{u,vs}[d - omega(vs)] = F_{us,v}[d + omega(us)]
       0 failures  S3D2 P_{u,v} = P_{us,vs}
       0 failures  S4 minimal-weight paths = paths of the tilted Bruhat interval graph
TOTAL FAILURES 0
$ python3 lemmas.py 3
n=3 reflection orders: 2
L1 (depth formula) failures: 0   L2 (edge weight >= QBG weight) failures: 0
IND: orders tested 2, start points 6; min-weight part differs: 0 ; full weighted series differs: 6
DBG: double Bruhat graph, weights up to 2 in each coordinate: counts differ between reflection orders: 0
$ python3 lemmas.py 4
n=4 reflection orders: 16
L1 (depth formula) failures: 0   L2 (edge weight >= QBG weight) failures: 0
IND: orders tested 16, start points 24; min-weight part differs: 0 ; full weighted series differs: 336
DBG: double Bruhat graph, weights up to 2 in each coordinate: counts differ between reflection orders: 0
$ python3 tilt.py 6
n=6 start points u=720 pairs=518400 mismatches=0 a_dependent=0
$ python3 tilt.py 7 12
n=7 start points u=12 pairs=60480 mismatches=0 a_dependent=0
```

The runs for n = 6 and n = 7 were made at 20:07 to 20:13 UTC, before a comment-only edit
of the header of `tilt.py`; the code is unchanged.

Reading the last two lines: for n = 6 all 518,400 pairs (u, v) were compared, each with
one or two sequences a (the two extreme choices, which sometimes coincide); for n = 7 the 12 random starting permutations u were
compared with all 5,040 permutations v.
