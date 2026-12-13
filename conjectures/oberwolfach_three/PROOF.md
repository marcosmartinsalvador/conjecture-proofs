# Three tables at Oberwolfach: the construction in words

This is the description of the construction written by OpenAI's GPT-6.3 Astra
on 12 December 2026, followed by its guide to the Lean files (Section 7).
**It was not reviewed line by line.** The whole theorem is checked by Lean
(see the [README](README.md#machine-check)), and the Lean proof is the
argument that counts; this text is here to help a reader follow it. The
programs it names were run again in the review, with the results given on
the [README](README.md#machine-check). The text is GPT-6.3 Astra's; only
this paragraph is new, and Section 7 was put together from its separate
note on the Lean proof.

**Claim.** For integers $3\le a\le b\le c$, put $n=a+b+c$. A decomposition
into spanning copies of $C_a\sqcup C_b\sqcup C_c$ exists for $K_n$ when
$n$ is odd, and for $K_n$ less a 1-factor when $n$ is even, except that
there is no decomposition for $(3,3,5)$. Any prescribed 1-factor can be
used, by relabelling.

The main idea is to rotate a graph built from two strips of paths. In
each strip two paths go in, turn around and come back. Moving the turn
changes the division of their lengths between two tables. The edges on
the two strips jointly account for four kinds of differences. Each strip
has its own share of these differences, independent of where it turns.
The parts left over at the ends have bounded size. We give their edges
in a finite certificate.

## Reproduction

Run in this directory with Python 3.11 or later, with assertions enabled.
Only the standard library is needed.

```sh
python construct.py 3 4 95
python exception.py
python test.py --hi 100 --random 0
python verify.py
python test.py
```

The first command prints one JSON array per night. Each inner list is a
cyclic order of diners, numbered from 0 to $n-1$. The next three commands
perform the finite parts of the proof. The last is a further test of the
implementation. It checks all 83,795 admissible unordered triples through
order 150 and 100 seeded random cases of orders 151 to 1200, including
cases with one or two small tables.

## 1. Rotation

Write $m=\lfloor(n-1)/2\rfloor$, $h=\lfloor m/2\rfloor$. Use two rows of
$m$ diners, with coordinates in $\mathbb Z_m$. Diner $im+x$ has row $i$
and coordinate $x$. The remaining one or two diners are fixed. Translation
adds the same amount to both rows.

An edge within a row has **pure difference** equal to its shorter cyclic
distance, with the row specified. An edge between rows has **mixed
difference** equal to the coordinate in row 1 minus that in row 0, modulo
$m$. For a fixed diner and a specified row there is also one class of
edges. Each such class is a single orbit of length $m$, except for pure
difference $h$ when $m$ is even. Each of those two antipodal classes has
length $h$, since translation by $h$ interchanges the endpoints.

For $n\not\equiv1\pmod4$ take a 2-factor of the required shape with one
edge of every listed class, subject to the following omissions. Never use
an edge between fixed diners.

* For odd $n$ omit nothing.
* For even $n$ and odd $m$ omit mixed difference 0.
* For even $n$ and even $m$ omit both pure antipodal classes.

The $m$ translates partition the required graph. In each even case the
omitted edges together with the edge between fixed diners form a matching
covering everyone.

### Two half-periods

For $n\equiv1\pmod4$ start with a 2-factor on the two rows alone. Use
every pure difference once per row, including both antipodal edges.
When $h$ is even use each mixed difference once. When $h$ is odd use a
mixed difference $k$ twice and omit $k+h$ modulo $m$, using all others
once. The repeated edges must be translates by $h$ of one another.

For translations $0,\ldots,h-1$ insert the fixed diner into the row 0
antipodal edge. For translations $h,\ldots,2h-1$ instead insert that diner
into the row 1 antipodal edge and, if $h$ is odd, exchange the row 1
endpoints of the repeated edges before translating. **Both base nights
must have the required cycle sizes.** This is checked separately.

Each antipodal class is used for one half-period, hence covered once.
The two translated ends of the subdivided edge exhaust its row once in
that half-period. The two edges of difference $k$ cover that class once
in the first half, and the exchanged pair has difference $k+h$ and does
the same in the second. All other classes have the ordinary full orbit.

The exchange addresses a parity obstruction. For even $m$ the sum of
coordinate differences modulo 2 around all cycles on the rows is zero.
The two lists of pure differences cancel in pairs. A complete list of
mixed differences sums to $h$ modulo 2, which explains the change for odd
$h$. This change can alter the cycles, so checking just the differences
would be insufficient.

## 2. Small orders and the exception

For $n\le100$ the proof is by the actual nights. Each line of
[small.txt](small.txt) gives $n$, three lengths and a hex string with
one byte per diner, split at those lengths into cyclic orders. For
$n\equiv1\pmod4$ the first length is short by one, ready for insertion.
[small.py](small.py) uses these 23,427 entries and gives four more cases
directly. For $(3,3,3)$ it takes the parallel classes of the affine plane
of order 3. Three cases of order 13 have two starting nights each and a
permutation of order 3. The search used swaps and reversals of segments
to reduce repeated differences, and an orbit search for the latter cases.
Its success or reproducibility is immaterial to checking the witnesses.

[test.py](test.py) enumerates all 23,431 triples in this range other
than the exception. [check.py](check.py) reads only the resulting nights.
It verifies the lengths and vertex set on each night, the number of nights
and absence of repeated unordered pairs. Thus each diner meets every
other diner, or misses exactly one in the even case.

For $(3,3,5)$ we include a separate exhaustive verification of the known
exception. Relabel any first night to the one in [exception.py](exception.py).
Choose the five diners of the pentagon. Choose the two partners of the
least remaining diner in its triangle. This specifies both triangles.
Start the pentagon at its least label and take the other four in every
order up to reversal. Discard nights meeting the first in an edge.
There are 4,680 candidates. For the least uncovered edge branch over
every remaining candidate containing it, discarding intersecting nights.
Every completion would survive some branch until no edge remained.
The search finds none.

## 3. The two strips

All remaining orders use [ends.txt](ends.txt) and [blocks.jsonl](blocks.jsonl).
Here and below the small starting graphs in that data set may themselves
have order below 101. Their purpose is growth.

Take a line of the end data. Its fields are three **ordered** base
lengths $A,B,C$, a zero-based pattern index, $p,t,e$, an assignment
string, and the end edges in hex (two bytes per edge). At width $w=4$
use $n_0=A+B+C$. For $r\ge0$ set

$$
w=4+2r,\quad n=n_0+16r,\quad D=t+2w,\quad q=h+e.
$$

We check $t\ge3$, $h=D+p$ and $D<q<m-D$ at the base. The last two
relations persist since $m,h,D,q$ increase by $8,4,4,4$ per step.
The strips have starts $s=0,q$. In a strip, layer $i$ consists of
four positions, denoted in the data by $4i+u$.

| $u$ | row | coordinate |
|---|---|---|
| 0 | 0 | $s+i$ |
| 1 | 1 | $s+i$ |
| 2 | 0 | $s+D-i$ |
| 3 | 1 | $s+D-i$ |

Call the first two positions left and the other two right.
A block of width $v$ uses layers $0,\ldots,v-1$ in full and two extra
positions $x+4v,y+4v$, with $0\le x<4\le y<8$. Its two paths have four
endpoints $x,y,x+4v,y+4v$, in that order numbered 0 to 3. A straight
block has width 2 and pairs $03,12$. A turn has width 4 and pairs $01,23$.
The two paths are disjoint and exhaust exactly the indicated vertices.
The pattern line gives one pair [straight, turn] for each strip. Each
block lists its two paths in order, starting at the first named endpoint.

Translate each successive block by the total preceding width in layers.
Consecutive blocks now share exactly the two identified endpoints,
with no other overlap. Indeed the two extra positions of a block are
in the first two layers of the next. The gap $t\ge3$ keeps even the
two innermost possible extra positions on opposite sides distinct.
Thus the strip uses all positions in layers $0,\ldots,w-1$ and the
two extra positions at the end. Only its four endpoints need one
additional incident edge.

### Differences, including misaligned turns

For a left-to-right edge from row $i$ in layer $a'$ to row $j$ in
layer $b'$ record $(i,j,a'+b')$. For the two straight blocks together
the records are exactly

$$
\{0,1\}^2\times\{0,1,2,3\}.
$$

Within **each** strip the turn has the records of its straight block
plus another copy with the last coordinate increased by 4, with
multiplicity. These statements and the path conditions are checked
on all 56 pattern pairs by `check_blocks` in [verify.py](verify.py).

A translation of a block by $l$ layers adds $2l$ to its last coordinates.
Consequently replacing a turn by two straights preserves the records
on that strip. Regardless of alignment, the two full strips account for
every row pair once for each sum $0,\ldots,2w-1$. The coordinate difference
from left to right is $D$ minus the sum. Hence at every distance
$t+1,\ldots,D$ we have each pure row once and each of the two opposite
mixed differences once. The inequalities above give $D<h$.

## 4. End graphs for every width

The end graph joins the remaining vertices and the four endpoints of
each strip. The only other vertices available to it are the fixed diners,
except for the one inserted later in the two-half construction.

Here is the transport rule in `Template.lift`. In a row at width 4
put cuts immediately before the columns

$$
4,\quad D_0-3,\quad q_0+4,\quad q_0+D_0-3,
$$

where subscript 0 denotes the base. Add $(w-4)$ times the number of
cuts passed (including one at the column) to the coordinate, keeping
the row. Fixed diners retain their indices relative to $2m$.

To see why this accounts for exactly the required vertices, in each row
the four full intervals of the strips are the first and last $w$ columns
of $[0,D]$ and $[q,q+D]$. The gaps between and after them have constant
lengths $t+1,q-D-1,t+1,m-q-D-1$. Each is translated by $w-4$ times
the number of preceding full intervals. The initial ports at layers 0
and 1 stay on their respective outer ends, and the final ports at layers
$w,w+1$ move with the inner gaps. This is precisely the cut rule.
Thus all end incidences and all unused vertices correspond bijectively.

For two ordinary endpoints let $d$ be the larger coordinate minus the
smaller at the base. The number of cuts between them is its slope per
unit increase of $w$. We check this table edge by edge.

| Base difference | Required slope | Quantity preserved |
|---|---:|---|
| $0\le d\le t$ | 0 | $d$ |
| $m_0-t\le d<m_0$ | 4 | $m-d$ |
| $D_0<d<m_0-D_0$ | 2 | $d-h$ |

There are no other cases in the end data. The coordinate order is
preserved, so the signed mixed difference also follows the table.
In particular the high interval translates by $h-h_0$ and the small
differences keep their signed representatives. For every template
`check_template` checks the combined difference counts with Section 3
at the base, including incidences of fixed diners. The table proves
those counts persist outside the growing middle interval. In the case
of a repeated mixed difference the two pairs of corresponding endpoints
remain antipodal. This is checked at $r=0,1$ on affine coordinates.
Adding $h$ modulo $m=2h$ interchanges a low and a high difference,
so the omission remains the required one. Subdivision and exchange
therefore act on the same end edges at every width.

## 5. Lengths

For a four-digit assignment the two digits per strip name the tables
using the outer and inner paths, with 0, 1, 2 denoting $A,B,C$. Each
strip includes digit 2. At width 4 put one turn in each strip.
The verifier traverses the actual cycles and checks their lengths and
these assignments, separately for both base nights if needed. This uses
the path endpoints to identify the cycles even when lengths coincide.

Precede a turn by $j$ straights and follow it by $r-j$ straights.
Each additional straight extends the corresponding path by 8 edges
in total, since both of its strands are used. The order of the strands
can reverse without changing the paired endpoints. The two table
increments from this strip are thus $8j$ and $8(r-j)$, added together
if their owners coincide. Every other incidence in the cycles persists.
The choices of $j$ on the strips are independent by Section 3.

For assignment `-` use two straights per strip at the base. Both
swap the strands, so their product preserves the order. The four paths
are checked to lie on table 2. We use only even $r$, adding $r$
straights per strip. The pairing persists and table 2 grows by $16r$.

This proves the growth rule for the 4,209 turning and 390 straight
templates. The widths are unbounded. The only computations in this
step concern the fixed templates.

## 6. Coverage

Call a realization suitable if every one of the first two tables whose
target length is at least 20 appears in the assignment. In particular
a straight template is allowed only if $b<20$.

The finite check `check_cover` runs through the following sorted triples
with each part at least 3.

* For $101\le n\le116$ take all triples.
* For $117\le n\le132$ take all triples with $b<20$.

All 16,483 have suitable realizations. For each, the checker recomputes
the increments from the selected template and the numbers of straights
on the two sides. There is no need to trust the search that found the
certificates.

Proceed by induction on $n$. For $b<20$ and $n\ge133$, subtract 32
from $c$. The parts stay ordered, since $a,b\le19$. Restore 32 by
adding two straights to each strip on table 2, also valid for `-`.

For $b\ge20$ and $n\ge117$ use one of three reductions.

1. If $c-b\ge16$, subtract 16 from $c$. Add one straight on table 2
   in each strip to restore it.
2. Otherwise, if $b\ge\max(a,20)+8$, subtract 8 from both $b,c$.
   The reduced middle table is still at least 20. Use a straight on
   that table in one strip and on table 2 in the other.
3. Otherwise $a\ge28$, since $a\le27$ would give $b\le34$, $c\le49$
   and $n\le110$. Subtract 8 from both $a,b$. Both reduced lengths are
   at least 20, so their digits occur on different strips. Add one
   straight on each of them.

Each reduction preserves order and leaves at least 101 diners.
The restored realization remains suitable. This proves coverage.

The program can skip the reductions. It tries the templates with the
right residues modulo 16 for the sum and modulo 8 for the first two
lengths. At a fixed $r$ each turning strip can assign any number from
0 to $r$ of its straights to its one possible owner other than 2.
Taking as many as still needed on each successive eligible strip
therefore succeeds whenever a suitable realization exists. The remaining
length must be $c$ by the sum. This proves that [construct.py](construct.py)
outputs the required schedules for all the claimed orders.

## 7. The Lean proof

The Lean files can be read in smaller groups. The section numbers below
refer to the sections above.

| Part | Files and main facts |
| --- | --- |
| §1 | [Counting](Counting.lean) proves exactness from coverage and the number of seats. [Rotation](Rotation.lean) proves the half-period rule. [Differences](Differences.lean) derives `OP` from two base nights and representatives for the required differences. |
| §2, positive | [Marks](Marks.lean), [Small](Small.lean) and [Decode](Decode.lean) prove the bit-mask tests sound. [Initial](Initial.lean) includes the four direct schedules. [Ranges](Ranges.lean), the Orders files and [Finite](Finite.lean) cover all admissible orders through 100. |
| §3 | [Links](Links.lean) and [Strip](Strip.lean) construct the two paths at arbitrary widths. [TileCheck](TileCheck.lean) and [Patterns](Patterns.lean) check 56 pairs. `Complement.cover` works with independent turn locations. |
| §4 | [Geometry](Geometry.lean) and [Seating](Seating.lean) place the paths and cover the diners. [Transport](Transport.lean) proves the equations for all widths. [EndCheck](EndCheck.lean) checks a witness for every remaining orbit, including the antipodal partners where needed. |
| §5 | [Routes](Routes.lean) and [Frames](Frames.lean) replace four labelled steps by paths in either direction. [Assembly](Assembly.lean) yields a decomposition. [Families](Families.lean) proves each certified family can grow whenever the specified steps are available. |
| §6 | [Cover](Cover.lean) and [AllBases](AllBases.lean) join the Seeds and Bases files. [Induction](Induction.lean) and [Positive](Positive.lean) extend the 16,483 base triples to all orders above 100. |
| §2, negative | [Exclude](Exclude.lean) and [Options](Options.lean) enumerate 4,680 masks. [Relabel](Relabel.lean), [Symmetry](Symmetry.lean), [Orbits](Orbits.lean) and [Impossibility](Impossibility.lean) rule out a completion. |

Several details differ from the written verification.

1. Lean generally proves coverage and obtains uniqueness by counting.
   The proof therefore needs only one witness per required orbit. The
   half-period criterion allows a common edge in both starts or a pair
   of edges a half-period apart in one start.
2. The end checks use two equations for each ordinary edge. The first is
   its oriented column difference at width four, allowing a wrap. The
   second equates the coefficients of the growth parameter, with the same
   wrap. `stable_gap` proves that these imply the required difference at
   every width. `anti_spin` handles half-period partners.
3. Only 3,154 of the 4,599 templates in `ends.txt` are used by the chosen
   realizations. Each has two explicit lists of closed routes. In a route
   a step `8*y+i` ends at diner `y`. Tags 0–3 stand for the four paths
   and tag 4 for a permanent edge. A vector `Counts` records the uses of
   the four paths and the number of permanent edges. Its dot product with
   their lengths gives the size of the table.
4. The proof of impossibility first relabels the first night. For each
   possible second mask it checks an explicit permutation preserving the
   first mask and sending the second to one of eight representatives.
   For each representative, no three further masks are pairwise disjoint
   while avoiding the first two. No unproved symmetry classification or
   external search result is assumed.

### Regenerating the data

Run in this directory with Python 3.11 or later and assertions enabled.

```sh
python lean_data.py
python lean_frames.py
```

The default compares the generated text with the files on disk. Pass
`--write` to replace the generated sections. The two encoders are aids to
inspection. All certificate values are ordinary Lean literals checked by
the kernel with proved verification lemmas.

* `lean_data.py` reproduces the cases in Initial, the Orders batches, the
  Patterns file and the two exception data files. It packs small nights
  using seven bits per diner, least significant digit first. It adjusts
  one row for the omitted mixed difference when n is divisible by four.
* `lean_frames.py` reproduces Seeds, Bases and AllBases. For each exterior
  difference it supplies two seven-bit columns. Lean constructs the target
  list itself, reads those columns in order and checks actual edges.
  The initial allocation may give both strips' increments to one table.
  The subsequent induction uses the separate growth rules in `room_sound`.
