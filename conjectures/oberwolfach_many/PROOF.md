# Four tables at Oberwolfach: the construction in words

This is the description of the construction written by OpenAI's GPT-6.3 Astra
on 13 December 2026, followed by its guide to the Lean files (Section 6).
**It was not reviewed line by line.** The whole theorem is checked by Lean
(see the [README](README.md#machine-check)), and the Lean proof is the
argument that counts; this text is here to help a reader follow it. It extends
the [three-table construction](../oberwolfach_three/PROOF.md). It uses a finite
certificate checked in Python; the Lean proof uses explicit paths around turns
and a different finite cutoff. The text is GPT-6.3 Astra's; only this paragraph
is new, a few references to working notes were taken out, and Section 6 was put
together from its separate note on the Lean proof.

**Claim.** Given any four lengths at least 3, the complete graph on
their sum, with a perfect matching removed if the sum is even, has a
decomposition into spanning unions of four disjoint cycles of those
lengths, except for four triangles. Any prescribed missing matching
can be obtained by relabelling.

The main change is to put two growing tables on one strip at the same
time. Each gets four new edges per step. After one turns back, the
other gets all eight. Each of three turns can take place at a variable
position. Together with the total number of steps this gives four
parameters. Short tables and nearly equal lengths sometimes need
different arrangements of the paths. We certify coverage by splitting
the region of possible lengths into cones and checking their starting
points and directions.

## How to check

Run here with Python 3.11 or later, standard library only, assertions on.

```sh
python exception_four.py
python finite.py
python verify.py
python cover.py
python test_four.py
python four.py 9 9 9 130
```

The first four commands perform the finite checks in the proof. The
fifth checks output schedules for orders 77 through 100, four regression
cases and 100 larger or mixed-size random cases. Together with the small
check this tests all 132,451 admissible quadruples through order 100.
The last command illustrates the construction, one JSON array of cycles
per night, diners numbered from zero. The data are witnesses. No search
heuristic or external database is used for verification.

An optional faster replay for orders 101 through 150 takes the unshifted
base nights from Python. It enumerates the target quadruples, translates
the nights and checks the pairs independently in C++17.

```sh
g++ -std=c++17 -O3 replay.cpp -o /tmp/replay-four
python test_four.py --bases | /tmp/replay-four
```

This adds 603,178 cases for a total of 735,629 through order 150.
The same range can be tested using only Python with
`python test_four.py --lo 101 --hi 150`.

## 1. Small orders

[finite.py](finite.py) enumerates all unordered quadruples at orders
13 through 76, checking the actual nights from [starters.txt](starters.txt).
Each line there gives the order, a period, four lengths and the seating as
base64, one byte per diner. Period zero uses the two-row construction of
Section 2, half-period rule included; at orders 1 modulo 4 the first length
listed is one less than the target. For a positive period, cut the data into
full nights and use all translates of each under simultaneous rotation of
consecutive groups of that size, fixing the last diner. The independent
[pair checker](../oberwolfach_three/check.py) sees only the lengths
and the nights. Every diner has two distinct neighbours on every night,
with no pair repeated. There are exactly $\lfloor(n-1)/2\rfloor$
nights, so each diner misses zero or one other diner as required.

At order 12 fix the four triangles on night one. Regard the omitted
matching as a loopless cubic multigraph on the four triangles.
Opposite edge multiplicities are equal by summing degrees on each side
of a two-against-two partition. Up to permuting triangles the three
multiplicities are $(3,0,0),(2,1,0)$ or $(1,1,1)$. Each determines
the matching up to permutations within triangles. [exception_four.py](exception_four.py)
takes one matching of each type and lists all partitions into triangles
using only available pairs, by choosing both companions of the least
remaining diner recursively. There are 324, 316 and 326 choices for
night two respectively. To cover the remaining edges, some night must
contain the least remaining edge. Recursing over all such choices finds
no completion in any of the three cases.

## 2. Rotation and differences

Write $m=\lfloor(n-1)/2\rfloor$ and $h=\lfloor m/2\rfloor$.
Use two rows of $m$ diners, with cyclic coordinates modulo $m$, and
one or two fixed diners. Translate the two rows together. We use
[the rotation lemma](../oberwolfach_three/PROOF.md#1-rotation) and
its [implementation](../oberwolfach_three/rotate.py). Here are all
the conditions we need.

* Ordinary edges within a row have classes labelled by the row and
  the shorter distance $1,\ldots,h$. Mixed edges have classes labelled
  by the coordinate in row 1 minus that in row 0 modulo $m$. An edge
  at a fixed diner has class labelled by that diner and the ordinary
  row. No edge joins two fixed diners.
* Use one representative of each class. At $n=2\pmod4$ omit distance
  $h$ in both rows. At $n=0\pmod4$ omit mixed difference zero. In
  these cases the omitted pairs and the pair of fixed diners form a
  perfect matching. Except for $n=1\pmod4$ all used orbits have length
  $m$ and the $m$ translates suffice.
* At $n=1\pmod4$, initially omit the fixed diner. For the first $h$
  translations subdivide the row 0 distance-$h$ edge with this diner,
  and for the last $h$ subdivide the row 1 distance-$h$ edge instead.
  At $n=5\pmod8$ additionally use two representatives for a mixed
  difference $j$, translates of one another by $h$, omitting $j+h$
  modulo $m$. Exchange their row 1 endpoints before the second half.
  Each such pair of edges covers its own class in half a period. Each
  pure antipodal class has period $h$ and is present for half a period.
  The subdivided edges supply every neighbour of the fixed diner once.
  Both resulting base nights must have the prescribed cycle lengths.

## 3. Two strips

A frame specifies the starting order $n_0$, the number $k$ of mandatory
steps, a parameter $t\ge3$, an offset $e$, and the list of end edges.
For $r\ge0$ additional steps take $n=n_0+16r$. Put

$$
w=2(k+r),\qquad D=t+2w,\qquad q=h+e.
$$

We check $D<q<m-D$ at the start. The slacks remain unchanged since
$m,h,D,q$ increase by $8,4,4,4$ per step. Strip $s=0,1$ uses the interval
from $sq$ to $sq+D$. Local code $4i+u$, $0\le u<4$, denotes row
$u\bmod2$ and coordinate $sq+i$ for $u<2$, or $sq+D-i$ otherwise,
reduced modulo $m$. Call these sides left and right. A step at position
$b$, starting with 0, adds $8b$ to all its local codes.

A piece lists paths on both strips. Each edge runs from left to right
when suitably oriented. Record the left row, the right row and the sum
of the two local layer indices $i$. [verify.py](verify.py) checks that
the two strips together give the sixteen records for all row pairs and
sums 0 through 3, once each. At position $b$ the unsigned coordinate
gap is $D-4b$ minus this sum. Thus the strips supply, for each
$t<g\le D$, both pure classes at $g$ and mixed classes $g,m-g$.
Here $D<h$ in the frames used for even $m$, and $D\le h$ otherwise.
This accounts for exactly the middle interval whatever pieces are used.

### Ports and paths

At a cut, the preceding part normally supplies degree two on all earlier
layers and zero on later ones including the cut layer. It supplies degree
one at each named port instead. A two-port cut uses one port at layer 0
and one at layer 1 relative to the cut. A four-port cut uses three at
layer 0 and one at layer $-1$. The last case permits a vertex immediately
outside the initial interval. Its coordinate is taken modulo $m$.

For a step, start with degree two at codes 0 through 7 and zero elsewhere.
At each incoming port subtract one for a nonnegative code and add one
for a negative code. At each outgoing port do the opposite at its code
plus 8. The verifier checks these degrees, and checks that the endpoints
of the paths are exactly these distinct ports. The corrections cancel at
adjacent cuts. The paths therefore concatenate at the indicated ports.
The interiors of the two strips are disjoint, including their two
sides since $t\ge3$. At the initial cut a negative port must be in a
gap. The verifier checks this and injectivity of the strip vertices
at $n_0$. These gaps have constant lengths.

A program alternates optional repeatable pieces (loops) and mandatory
steps. Use one loop any nonnegative number of times at its cut. With
no repeats the verifier traces each path of the entire strip, checking
that its ends are on the two external boundaries and that no separate
cycle is left over. A path may return to its starting boundary. Each
path meets a given cut in at most two ports. A loop takes each port to
a port of the same path by a bijection. If there is one port, this
just lengthens that path. If there are two, the path crosses the cut
twice. The portion between crossings joins the two ports on one side,
with the two tails on the other. Exchanging the crossings reverses the
middle portion and still gives a single path between the same ends.
These statements persist for every cut after insertion, since the path
keeps all its old ports at other cuts and uses the same labelled ports
at both copies of this cut. Thus any sequence of repeats preserves the
end pairing. Its contribution to each path is the sum of the lengths
of its loop strands, additively over the repeats.

## 4. Transport of the end graph

Use subscript 0 for starting quantities. In increasing order the cuts are

$$
w_0,\quad D_0-w_0+1,\quad q_0+w_0,\quad q_0+D_0-w_0+1.
$$

Move a column $x$ forward by $2r$ times the number of these cuts
at or before $x$, keeping its row. Fixed diner labels move forward
by $16r$. This is an order-preserving embedding on each row.
It carries the gaps, both central intervals and the external ports
to the new positions by the strip formula. The inserted layers fill
the new space, with the same boundary degrees. Hence the end graph
attaches to exactly the same paths.

For each end edge with ordinary endpoints the verifier measures the
absolute column difference $\delta$ and its change per step. It requires

| Initial range | Change |
| --- | ---: |
| $0\le\delta\le t$ | 0 |
| $m_0-t\le\delta<m_0$ | 8 |
| $D_0<\delta<m_0-D_0$ | 4 |

The change is linear by the embedding. Thus the low signed differences
remain fixed, and the central interval of high differences moves
forward by $4r$, preserving its offsets from $h$. This holds also for
the reverse sign since $m$ grows by $8r$. Together with Section 3
this gives exactly the class counts for every $r$ once checked at zero.
Antipodal edges stay antipodal. For a repeated mixed class the verifier
also checks the antipodal relation between its two representatives
at zero and one step. The signed differences are affine with constant
sign, so this persists, and the missing class remains the one obtained
by adding $h$ modulo $m$.

For each rule, construct the actual graph at zero repeats. Check
simplicity, degrees and cycles, applying both half-period operations
where needed. Label each cycle by its length and its gains at **all**
loop slots. Compare the multiset of these tuples with the prescribed
tuples. This permits equal lengths but never reassigns owners separately
for different loops. The two half-period operations involve only end
edges. By the path argument the checked labels therefore predict both
base nights for every choice of repeat counts.

## 5. Rules and the unbounded cover

The lines of [pieces.jsonl](pieces.jsonl) are pairs of lists of paths.
Each line of [frames.txt](frames.txt) gives $n_0,k,t,e$ and consecutive
pairs of endpoint labels in hex, one byte per label. Each line of
[rules.txt](rules.txt) gives four starting lengths in role order,
a form number, a reversal bit, the frame index and piece indices.
Indices start at 0. For forms 0 to 2 there are three mandatory steps
and four loops. Forms 3 to 7 use the first and last loops only, ignoring
the middle loop of a two-step program. Form 9 gives one mandatory step
and a final loop. The reversal bit reverses the order of the loop counts.
The local checks cover 6,268 pieces, 20,471 frames and 53,534 rules.

For instance in form 0 the columns of gains in roles $A,B,C,D$ are

$$
(4,4,8,0),\quad(0,8,8,0),\quad(0,0,8,8),\quad(0,0,0,16).
$$

First $A,B$ share a strip while $C$ takes the other. Then $A$ turns
back, then $B$, then $C$. Forms 1 and 2 change the turn order to
$A,C,B$ and $C,A,B$. The other forms cover special configurations,
including some fixed lengths. All gain columns appear in `GROWTH`
in the verifier. A rule covers its starting vector plus arbitrary
nonnegative integer combinations of its columns, in any one common
permutation of the roles.

Here is the finite reduction used by [cover.py](cover.py). For sorted
target $a,b,c,d$, the following lists give nonnegative integer
coefficients of the indicated rays. Direct multiplication returns
the target in each case.

| Region | Rays in order | Coefficients |
| --- | --- | --- |
| $c\ge a+b$ | 1122, 0111, 0011, 0001 | $a,b-a,c-a-b,d-c$ |
| $2a\le c\le a+b$ | 1122, 0111, 1222, 0001 | $c-b,c-2a,a+b-c,d-c$ |
| $c\le2a$ | 1111, 1222, 1122, 0001 | $2a-c,b-a,c-b,d-c$ |

Each digit is one coordinate. Take strides $(8,16,16,16)$ for the
first two regions and $(8,16,8,16)$ for the last. Enumerate every
coefficient residue vector modulo the strides. A cell consists of
its current point plus arbitrary nonnegative multiples of the active
stride-scaled rays. Initially all four rays are active.

To certify a cell find one rule and one permutation that realize its
point and can absorb **every active direction**. Verify the proposed
nonnegative loop counts by adding the actual gain columns separately
for the point and each direction. Addition proves coverage of the
entire cell. The inverse coordinate formulas in [four.py](four.py)
only help locate witnesses. If the test fails, split on one active
direction. Either its multiplier is zero, removing it, or it is at
least one, advancing the point by the scaled ray and keeping it active.
These two cells exhaust the original one. Below $a=3$ we split only
on directions increasing $a$, discarding the cell if there is none.
Singletons through order 76 use Section 1.

The three runs finish with 67,764, 62,184 and 48,468 cells certified
by rules respectively, plus the small singletons and the exception.
No unresolved cell is allowed. This proves coverage without any
upper bound on the order. The constructor searches the same rules by
residue and solves for loop counts using the coordinates and strides
in `four.py`. Applying each coordinate map to its listed gain columns
gives the corresponding nonzero diagonal steps, with fixed coordinates
unchanged. Thus the search recovers the required counts. Developing
the resulting graph by Section 2 finishes the construction.

## 6. The Lean proof

The order of the argument follows Sections 1 to 5. Some
implementation details differ.

1. [Counting](Counting.lean), [Rotation](Rotation.lean) and
   [Differences](Differences.lean) give the rotation criterion for two
   possibly different base nights. A difference may have one common
   representative or two representatives half a period apart in one
   base night. Counting turns coverage into exactness.
2. [Marks](Marks.lean), [Small](Small.lean), [Decode](Decode.lean) and
   [Ranges](Ranges.lean) check 3,773 positive cases through order 45
   in the Orders files. Eleven require explicit schedules. The others
   use one or two starters. [Finite](Finite.lean) joins the ranges.
3. [Exclude](Exclude.lean) lists every partition into triangles
   disjoint from a normalized first night, by taking the companions
   of the first remaining diner. [Relabel](Relabel.lean) and
   [Symmetry](Symmetry.lean) justify permutations of masks.
   [Orbits](Orbits.lean) checks a permutation for each of the 1,296
   second nights, preserving the first night and sending the second
   to one representative. A further search rules out three pairwise
   disjoint nights avoiding both. [Impossibility](Impossibility.lean)
   derives the contradiction without prescribing a missing matching.
4. [Links](Links.lean), [Shell](Shell.lean) and [Caps](Caps.lean)
   construct a path from a turn and successive pairs of arms. A pair
   can be used once or repeated. In a repeat it must preserve or swap
   the two port labels. A swap reverses the enclosed path. A separate
   operation appends one straight strand to a path crossing the strip.
   [Timing](Timing.lean) gives each stage a duration of one or one of
   four independent natural numbers. `Form` stores the coefficients
   of these variables followed by the constant term.
5. [Records](Records.lean) uses two groups of 16 bits per stage, for
   the vertices and for the differences. The local label for strip
   `b` and code `z` of the written proof is `2*(z+4)+b`. This includes
   the negative layer at the first cut. [Geometry](Geometry.lean),
   [Band](Band.lean) and [Seating](Seating.lean) place the resulting
   arcs on the two rows, cover the middle differences and account for
   all diners. [Transport](Transport.lean) and [EndCheck](EndCheck.lean)
   check both the constant and growth coefficients of every required
   remaining difference, including wraps and antipodal partners.
6. [Bundle](Bundle.lean) obtains paths with the required endpoints
   and lengths, jointly covering all the records. [Routes](Routes.lean)
   and [Frames](Frames.lean) insert them into closed table routes.
   A step `8*y+i` ends at label `y` via path `i` in either direction.
   Tag 7 is used for permanent edges. [Assembly](Assembly.lean) proves
   the resulting `Family` for every choice of the four loop counts.
   Both base nights must give the same four affine lengths.
7. [Reorder](Reorder.lean) permutes tables without changing the
   decomposition. [Cones](Cones.lean) checks the inclusion of an
   affine cell in a family by substituting nonnegative affine functions
   for the four loop counts and checking one permutation of the four
   resulting forms. A split sets a multiplier to zero or advances it
   by one. [Cover](Cover.lean) proves soundness of these trees.
   [Residues](Residues.lean) covers the initial residue boxes by a
   mixed-radix enumeration. [Sectors](Sectors.lean) proves that the
   three cones suffice for every ordered quadruple.
8. The AllSeeds files give the programs and routes for 53,424 rules.
   The FarPart, MiddlePart and NearPart files certify all 81,920
   residue vectors. There are 184,615 family leaves, 13,984 empty
   leaves, 2,559 leaves using the initial range and 229 additional
   singleton leaves for 207 distinct quadruples above order 45.
   Some boundaries occur in two sectors. [AllCover](AllCover.lean)
   combines the runs to prove `allOrders`.

The written check uses starters through 76. The Lean version uses a
smaller initial range and supplies individual extra starters at leaves
where necessary. This changes the number of cells.

### Data

Run from this directory, with Python 3.11 or later and assertions enabled.

```sh
python lean_data.py
python lean_cover.py --full
```

These commands compare regenerated files with the checked-in text.
Use `--write` to replace the generated files. [lean_data.py](lean_data.py)
packs the small schedules and calculates the permutations for the
exception. [lean_rules.py](lean_rules.py) traces the paths and assembles
the routes and end-edge witnesses. [lean_cover.py](lean_cover.py)
chooses the rules and encodes the subdivision. The Lean checker uses
the resulting numbers and path expressions directly.
