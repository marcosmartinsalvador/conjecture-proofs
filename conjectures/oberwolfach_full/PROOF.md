# A constructive average-size bound for Oberwolfach

*About this text.* This is GPT-6.3 Astra's description of its construction, as of 22 December 2026, followed by its guide to the
Lean files ("Lean scope"). The final version was not reviewed line by line. The theorem of [the page](README.md), average size
at least 44 or every size at least 23, is checked by Lean (see [machine check](README.md#machine-check)), and the Lean
proof is the argument that counts; this text is here to help a reader follow it. What the list of bounds below adds to that
theorem (number 3, and a few seats in numbers 6 and 7) is not in Lean and is not claimed by the page. Only this paragraph
is new; a few references to working notes were taken out.

Let $n$ be the sum of a nonempty multiset of integers at least three.
There is an explicit Oberwolfach schedule if **the average is at least
44**. In particular there is no restriction on the number, parity or
multiplicity of the individual sizes. The conclusion also holds if
**all sizes are at least 23**.

Here are the precise bounds proved below. Let $s$ count sizes below 32
and $k$ count the other sizes. Any of the following suffices.

1. $s=0$ and the largest size is at least 49.
2. $n\ge60k+48s+9$.
3. The largest size is at least $57+29s$.
4. $n\ge44k+48s+5$ and the largest size is at least 49.
5. $n\ge48(k+s)$.
6. $s=0$ or $n\ge44k+48s-12$.
7. $n\ge44(k+s)-8$.
8. Every size is at least 23.

Sections 6 to 8 give successively stronger average bounds. The simpler allocation
in Section 5 is also useful for one long host.
The proof gives a base graph of linear size and prints the nights in
quadratic time apart from integer arithmetic. It uses finite certificates.
The Lean proof covers the two headline statements, including
all the required data and assembly steps. The additional inequalities
in the list above describe the scope of the written construction.

Run from this directory, with standard Python and assertions enabled.

~~~sh
python3 verify.py
python3 verify_carriers.py
python3 verify_windows.py
python3 test_plans.py
python3 construct.py 33 35 37 39 49
python3 construct.py 3 4 5 228
~~~

The first three programs check the certificates for the proof. The fourth
checks 86,714 multisets through order 150 satisfying the bounds
and 176 further examples. It calls the independent [seating
checker](../oberwolfach_three/check.py) on the actual nights. The
last two commands print schedules, one night per line.

## 1. Rotating a base graph

We recall the rotation used in [the three-table
construction](../oberwolfach_three/PROOF.md). Write $n=2m+e$ with
$e=1$ or $2$. Put two rows of $m$ diners in cyclic order with
coordinates in $\mathbb Z/m$, and keep $e$ other diners fixed.
A translation adds the same number to both rows. A pure edge has
both endpoints in row $r$, and class $(r,\{\pm d\})$ for coordinate
difference $d$. A mixed edge has class $(2,d)$ where $d$ is the
coordinate in row one minus that in row zero. An edge at a fixed
diner has class given by that diner and the row at its other end.

Each such class is one orbit. The $m$ translations of one representative
give all its edges exactly once, except for pure edges of difference
$h=m/2$ when $m$ is even. These antipodal edges have period $h$.
Two fixed diners are never joined.

For $n\bmod 4$ equal to 3, 0, 2, respectively, use a base graph on
all diners with one edge of each class, with the following omissions.

* For 3, omit nothing.
* For 0, omit the mixed class 0.
* For 2, omit the antipodal class in each row.

In the even cases the omitted pairs match the two fixed diners to
each other and all row diners either across the rows or to their
antipodes. Thus all $m$ translations give exactly the required pairs.

For $n\equiv1\bmod4$, start without the one fixed diner. Include each
pure class once in each row, including the antipodal classes. Include
each mixed class once when $h$ is even. When $h$ is odd, one mixed
class $d$ occurs twice, on edges which are translates of each other
by $h$, and $d+h$ is absent. In this last case switch the row-one
endpoints of this pair for the second half of the schedule. The new
edges represent $d+h$ and are again translates by $h$.

For translations $0,\ldots,h-1$ insert the fixed diner into the
antipodal edge of row zero, subdividing that edge. For translations
$h,\ldots,m-1$ instead subdivide the antipodal edge of row one.
Each row's antipodal edges run through one full period when present.
When subdivided, their endpoints give every diner of that row once
as a neighbour of the fixed diner. In the switch case the two edges
in each exceptional mixed class run through the whole class in half
a period. The remaining edges are unchanged before translation and
give their usual full orbits. This proves pair coverage. We must
still ensure the cycles have the right lengths on both base nights.
The code for this operation is [rotate.py](../oberwolfach_three/rotate.py).

## 2. A strip with four velocities

Take $1\le g\le16$ and $n=16T+g$. Then $m=8T+c$ with
$c=\lfloor(g-1)/2\rfloor$. Use the following tracks $(s,v)$,
indexed from zero, in the indicated order.

| Row | Tracks |
|---|---|
| 0 | $(2,-2),(2,2),(6,-2),(6,2)$ |
| 1 | $(1,-1),(2,-1),(2,1),(3,1),(5,-1),(6,-1),(6,1),(7,1)$ |

For track $i$ with offset $B_i$, slot $(i,z)$ has coordinate
$s_iT+B_i+\operatorname{sgn}(v_i)z$ in its row. In step $b$ take
$z=|v_i|b+j$ for $0\le j<|v_i|$. Each step has 16 diners.
Use steps $\ell\le b<T-u$, where $\ell,u$ are the fields **lo, hi**
of the certificate. Write $M=T-\ell-u$. We will always have $M\ge1$.
Two distinct slots specified by **port** in local coordinates
$(i,j)$ are the ports at each cut $b$, including the final cut
$T-u$. The latter two slots are outside the steps.

There are two certificate families [patterns.jsonl](patterns.jsonl)
and [supplement.jsonl](supplement.jsonl), one row per $g$ in each.
**shift** gives $B$. Each entry $(k,p,a)$ of **records** gives one
edge class for every step $b$. With $(r,d,v)$ the $k$th triple below,
use row or mixed type $r$ and difference

$$dT+a+v\big((1-p)b+p(T-b)\big).$$

The triples in order are
$(0,0,4),(1,0,2),(1,4,-2),(2,0,1),(2,4,-3),(2,4,3),(2,0,-1)$.
Pure differences are taken up to sign. This is the data in
[layout.py](layout.py). Edges between the two rows can change
difference at speeds 1 and 3. This allows both parities of gaps,
overcoming the bipartite restriction in the earlier two-speed strip.

### Local pieces

A piece of width $w$ occupies $w$ consecutive steps together with
the two ports at the following cut. Number local slots starting at
zero by increasing track index and then $0\le z<w|v_i|$, followed by
the two ports in order at $w$. Add $|v_i|b$ to local $z$ for a
piece placed at cut $b$.

An entry $[w,x,P,Q]$ in **pieces** gives two disjoint paths on these
indices, covering all slots. Only ports at the two cuts are endpoints.
A pass ($x=0$) connects the incoming ports to the outgoing ones in
some order. A turn ($x>0$) joins the incoming pair by $P$ of length
$x$, and the outgoing pair by $Q$ of length $16w-x$. Length always
counts edges. Each family has a pass of width one. The second family
also uses [small.jsonl](small.jsonl) with entries $[g,w,0,P,Q,Z]$.
Here the pass leaves a disjoint cycle $Z$ of size $l$ and the paths
have combined length $16w-l$. There is one for every $3\le l<32$,
with $w\le3$ and $16w-l\le29$.

The finite check **piece** in [verify.py](verify.py) checks these
statements and compares the multiset of all edges, including each
closing edge of $Z$, with the records of the $w$ steps. It uses
triples of coefficients of $T,b,1$. Reducing the first coefficient
by $8q$ and the constant by $cq$ preserves the value modulo $m$.
Taking the smaller of the normalized triples for the two directions
of a pure edge preserves its undirected class. Thus the checked
equalities work for every placement and every $T$.

### End graph

The field **cap** is a list of triples $(r,s,a)$ denoting vertex
$sT+a$ in row $r$ or, for $r=2$, fixed diner $a$ with zero-based
numbering. The first four entries are the two initial and the two
final ports, in that order. The field **edges** gives pairs of
indices. The check **cap_paths** verifies that the end graph consists
of two paths from the initial to the final ports covering the list.
When a switch is called for, the first two edges are the special
pair and the switched graph has the same path property. Subdivision
preserves this property. After any subdivision the paths together
have length
$$C=g+16(\ell+u)=n-16M,$$
since the strip contributes $16M$ edges and the inventories below
give all $n$ vertices with degree two after joining. Both port
identifications are checked by equality of affine coefficients modulo
$m$.

## 3. Why finitely many inventory checks suffice

We need two vertex and three edge inventories. Each must give every
residue modulo $m$ exactly once. The routine **inventory** makes
the following lists.

* For each row, take all step slots and all end vertices there except
  the two initial ports, which are already counted in the steps.
  The final ports are counted in the end graph. Check the list of
  fixed diners directly.
* For each pure row take both signs of every pure record and of each
  ordinary pure end edge. Adjoin zero. For even $m$ also adjoin $h$
  once, **excluding** actual antipodal end edges from this list.
  Check separately that there is exactly one such end edge per row
  when $g\equiv1\bmod4$ and none otherwise. Their identities hold
  by affine equality. Bijectivity of this inventory forbids any
  further antipodes, loops or duplicate pure classes.
* For mixed edges use all records and end edges once. Adjoin zero
  for $g\equiv0\bmod4$. When $g\equiv5\bmod8$, first verify the
  half-period translation by coefficients, then replace the second
  special edge in the inventory by one of the switched edges. Thus
  the test is for one occurrence each of $d$ and $d+h$.
* Check the fixed-diner incidences directly before any subdivision.

Here is the finite test used for each inventory. In general let $m=aT+c$
and let $M=T-b_0$ be a nonnegative integer. The inventory consists
of singletons and progressions $sT+b+vj$, $0\le j<M$, modulo $m$.
Choose $D$ divisible by all absolute step sizes, here 12. Reverse
negative steps by using the last term as first. This still gives
the empty multiset when $M=0$.

Subtract the translate by $D$ from the inventory as signed multisets.
For a positive step let $w=D/v$. The contribution of a progression to
this difference is
$$
\sum_{j=0}^{w-1}\big([sT+b+vj]-[sT+b+v(M+j)]\big).
$$
Indeed, adding the translated length-$w$ or length-$M$ tail to
the appropriate unshifted sum gives the same sum of length $M+w$.
This also works when $w>M$. Each singleton contributes itself minus
its translate. Normalize all terms by reducing a slope by $qa$ and
its constant by $qc$. [inventory.py](inventory.py) checks that the
net coefficients are all zero. Thus multiplicity is invariant under
adding $D$ for every $T$.

The orbits of this addition are the residue classes modulo
$d=\gcd(D,m)$. For each $T$ residue modulo $D$, the number $d$ is
fixed and every progression contributes an affine count in each
orbit. Increasing $T$ by $D$ keeps all initial residues modulo $d$
unchanged and adds exactly $D$ terms, a whole number of periods.
Hence it suffices to check that each orbit gets $m/d$ terms at
two consecutive values of $T$ in that residue. The code checks
$T=b_0+1,\ldots,b_0+2D$. Therefore each orbit has average multiplicity
one for all $T\ge b_0$, and invariance makes the multiplicity exactly
one throughout. This proves the claimed inventories.

## 4. Fitting the tables

Identify the outgoing ports of each piece with the incoming ports
of the next. At each join the two degrees one combine to degree two.
By the vertex inventory there are no other identifications. The
initial and final ports join to the end graph in the same way.

First use only plain passes and turns, and put a mark $x$ edges
into each turn, measuring distance along the strip by the total
number of edges in the preceding pieces. Require at least one mark.
Between consecutive marks the outgoing path of the first turn and
the incoming path of the next are joined by two paths through the
intervening passes. This gives a single cycle of length exactly the
gap between the marks, even when a pass exchanges the strands.
Similarly the two remaining paths close through the end graph to
give one cycle of length the sum of the two end gaps plus $C$.
The same reasoning applies to either base night.

For each residue $i$ modulo 16 select the certified turn with
$x_i\equiv i$ and put $y_i=16w_i-x_i$. The routine **placement**
checks the following inequalities for the two families, with
$H=49$ or $57$ respectively.

* For all $i,j$, $y_i+x_j$ is at most the smallest integer at
  least 32 congruent to $j-i$ modulo 16.
* For each $H\le L<H+16$ there is some $i$ with
  $C+x_i+y_{i+g-L}\le L$, indices taken modulo 16.

The latter remains true for all $L\ge H$ by adding multiples of 16.
Choose $L$ as the end cycle and take any sequence of the other
sizes, each at least 32. Place the first mark at $x_i$ as in the
second check, and one further mark after each size in that sequence.
The last mark has residue $i+g-L$. At each mark of residue $j$ place
its turn starting $x_j$ edges earlier. Its start and end are multiples
of 16. The first inequality prevents overlap, and the second leaves
room for the last turn since the available length is $n-C$. All
unused intervals are filled by width-one passes. This also proves
$M\ge1$, even with just one turn. In **programs** the code may
choose the earliest ending available turn at each mark. This can
only leave more space for the next turn. It tries the certified
first offset unless an earlier trial already succeeds.

## 5. Paying for short tables

Use the second family when $s>0$. Each short size $l$ has a pass
of width $w$ carrying that cycle. Charge its two paths, a cost
$d=16w-l\le29$, to one of the $k$ other tables, called its host.
Keep at least 57 on the designated largest host and 32 on every
other host. Bound 3 lets the largest host take every charge.

For bound 2 there is at least one host, and the largest has at least
57 since the short sizes sum to at most $31s$. Assign each charge
to any host with room. If the first failure occurs after $r<s$
assignments, each host has at most 28 spare seats after its reserve.
The sum of charges already assigned plus the sizes of their short
tables is at most $48r$. Each remaining short size is at most 31.
Consequently
$$
n\le60k+25+48r+31(s-r)\le60k+48s+8,
$$
a contradiction. This proves the allocation.

Temporarily remove all short cycles and subtract the charges from
their hosts. This reduces $n$ by a multiple of 16, preserving $g$.
Use Section 4 on the reduced list with the designated host as end
cycle. Insert the charged passes immediately after the turn that
begins the corresponding gap, using the last turn for the end cycle.
This restores the correct number of steps. Evaluate **all** slots
and end vertices at the restored $T$ and the new cut positions.
The local checks and the inventories apply there too. Each new
cycle stands alone and its two paths restore the charge to the
host. Both base nights therefore have exactly the prescribed sizes.
Section 1 finishes the construction for both parities.

## 6. Carrying a short table in a turn

Here we strengthen the allocation. If
$$
n\ge 44k+48s+5 \quad\text{and the largest size is at least 49},
$$
we can fit all the tables. The anchor is again the largest host.
Use the first family of end graphs. In addition to its plain
width-one pass use [carriers.jsonl](carriers.jsonl), one line
$[g,B,\text{pieces}]$ per residue. As for the short passes, a turn
may now have a fifth field giving an isolated cycle of size $d$.
Its right path then has length $16w-x-d$. This cycle takes no part
in the joins.

The idea is to bound the length $y$ right of the most recent mark by
$B$. This refers to the outgoing path only. For each short size $d$
we have a pass containing a $d$-cycle whose two paths cost
$\delta_d\le48-d$. In a gap we can also use an *option* ending with
a turn. An option contains either no short table ($d=0$) or one
of size $d$. It consists of a turn, with the cycle either in that
turn or in a pass immediately before it. Its prefix length $x$
counts the incoming path and both paths of any preceding pass.
The verifier [verify_carriers.py](verify_carriers.py) checks all
pieces by Section 2 and the following conditions.

1. For each $d$, every residue of $x$ occurs with outgoing length at
   most $B$, and with $x+B\le47$ for $d=0$, $x+B\le60$ otherwise.
2. Write $C$ for the length of the end graph. For every $49\le L<65$
   there is an initial plain turn with incoming length $a$ and
   outgoing length at most $B$ such that
   $C+a+B-((B+a+C-L)\bmod16)\le L$.

The second check holds for all $L\ge49$ by periodicity. The first
check suffices for any gap of size $v\ge32$ without a short table
or $v\ge45$ with one. Indeed choose $x\equiv v-y\bmod16$. Then
$y+x\le v+15$, so $y+x\le v$ by congruence. Fill the space before
the option with plain passes. This leaves the outgoing length at
most $B$ again.

### Allocation

Process short tables in any order. Keep a balance for each host
initially equal to its size, subtracting $\delta_d$ whenever we
assign a job $d$.

* On a host other than the anchor require a balance of at least
  **45 before** accepting a job. Pay for every job except the last
  by passes in that gap. This leaves at least 45 for the last
  job and the remainder of the gap, so use the option just proved.
  A host with no jobs needs only 32.
* On the anchor require at least **49 after** accepting a job.
  Pay for all its jobs by passes.

If a job $d$ fails on all hosts, the balances sum to at most
$44(k-1)+48+\delta_d$. The sizes of all jobs already assigned
plus their deductions sum to at most 48 per job. The failing job
has $d+\delta_d\le48$ and any further ones have size at most 31.
Thus $n\le44k+48s+4$, a contradiction.

Let $L$ be the final anchor balance. Start with the plain turn from
condition 2. Carry out the other gaps in order, then use the anchor
passes. If the last outgoing length is $y$, then
$y\equiv L-C-a\bmod16$. Indeed the strip used so far has a multiple
of 16 edges. Relative to the target strip length $n-C$, it lacks
exactly $L-C-a-y$ edges, counting all the short cycles in both
totals. Since $y\le B$, the congruence and condition 2 give
$C+a+y\le L$. Thus the remaining space is filled by plain passes.
All heights are integral and there is at least one turn. The
inventories of Section 3 and the joins of Section 4 apply unchanged.

### Equality cases and the average

Suppose $n\ge48(k+s)$. There is at least one host. If every table
has size 48 use the special construction below. Otherwise the
largest size is at least 49. For $k\ge2$ the new allocation bound
holds, as it does for $k=1$ unless $n=48(s+1)$.

Both remaining cases have $g=16$. The additional certificate
[uniform48.json](uniform48.json) has $C=32$, a plain unit pass,
a unit turn and a pass of width at most three for each short size.
It is checked by the same inventory and piece tests. For equal
tables use the same turn once per table with two plain passes
between consecutive turns. Every gap has length $16+32$ and
the two end paths together add 16 to $C$. For just one host use
one turn and all short passes, filling unused steps by unit passes.
There are $3(s+1)-2=3s+1$ steps available, so everything fits.
The only cycle besides the short ones has the required length
by subtraction. This proves the average-size assertion.

## 7. Closing each end separately

We now dispense with the large anchor. This proves both
$$
s=0 \qquad\text{and (as a separate sufficient condition)}\qquad
n\ge44k+48s-12.
$$
First suppose there is more than one table. Either condition implies
$k\ge1$ since $n\le31s$ if $k=0$. Keep the first family's tracks,
passes and turn options. Replace only the end graph, including the
cutoffs, by [split.jsonl](split.jsonl). Each row gives
$[g,a,b,\mathrm{lo},\mathrm{hi},\mathrm{cap},\mathrm{edges}]$.
Here the first two ports are connected to **each other** by a path of
length $a$, and the last two to each other by a path of length $b$.
These lengths include any edge subdivision. The verifier traces the
paths, verifies they cover the end graph, and repeats this after any
switch with the subdivision on the other row. It checks the inventories
as in Section 3 and the inequalities
$$
a\le B,\qquad b+B\le47.
$$

Put one host last. Use the same allocation as in Section 6 but reserve
only 32 on this host. If $s=0$ nothing needs assigning. On failure
at job $d$ the sum of balances would now be at most
$44(k-1)+31+\delta_d$, hence $n\le44k+48s-13$.

Start with $y=a$ and no initial turn. Use Section 6 for the first
$k-1$ hosts and put the passes assigned to the last host at the end.
The initial path closes the first gap, and the final one closes
the last gap. If $k=1$ the two paths and the two strands through the
passes form a single host cycle, regardless of strand exchanges.
Write $L$ for the last balance and $y$ for the outgoing length now
available, still $a$ if there was no turn. The unfilled length is
$L-b-y$. It is a multiple of 16 since the total required strip length
is $n-a-b$, and every piece used, counting isolated cycles too, has
length a multiple of 16. It is at least $32-47=-15$, so nonnegative.
Fill with plain passes. At least one step is used, since there is
either a turn or a short cycle. This justifies using the inventories
on a nonempty interval.

For a single table we include Walecki's construction for completeness.
Fix diner $n-1$, followed in cyclic order by $0,-1,1,-2,2,\ldots$
until all residues modulo $n-1$ are used. Translate just the residues
by $i=0,\ldots,\lfloor(n-1)/2\rfloor-1$. Consecutive finite diners
before translation have alternating sums $-1,0$. They give every
distinct unordered pair with those sums. Indeed for modulus $2r$
the two counts are $r,r-1$, and for modulus $2r-1$ both are $r-1$,
by counting fixed points of $x\mapsto s-x$. Translation adds $2i$
to the sums. They consequently cover all sums for odd $n$ and all
except $-2$ for even $n$. The fixed diner's neighbours start at
$0,-r$ for modulus $2r$ and $0,r-1$ for modulus $2r-1$. Their
translates cover every residue once in the former case and omit only
$-1$ in the latter. The missing pairs for even $n$ therefore form a
perfect matching.

## 8. Pairing short cycles

The next bound is $n\ge44(k+s)-8$. It includes every list of
average at least 44. Section 7 covers $s=0$, so suppose $s>0$.
There is a host of size at least 36 by averaging.

Call a short size expensive if its pass in Section 6 has width three.
Take the cheaper sizes first, then the expensive sizes in increasing
order. Use the allocation of Section 6 with reserve **36** on the
last host and a bookkeeping deduction of **$44-d$** per short table
of size $d$. As before an ordinary host accepts another job whenever
its balance is at least 45. On failure at size $d$ the sum of balances
is at most $44(k-1)+35+44-d$. Thus $n\le44(k+s)-9$.

We justify these deductions using [pairs.jsonl](pairs.jsonl). Each
piece has two isolated short cycles, one per field after the paths.
The checks in [verify_carriers.py](verify_carriers.py) give the
following two properties for **every** pair $d\le e$ of expensive
sizes, repetitions allowed.

* There is a pass of width at most five carrying both cycles.
* For each prefix residue there is an option ending in a turn with
  both cycles included, outgoing length at most $B$, and prefix $x$
  satisfying $x+B\le89-d+15$. The function **double** tries a turn
  with both cycles, a double pass followed by a plain turn, and a
  single pass followed by a one-cycle option, in either order of the
  cycle sizes.

For $r$ jobs paid entirely by passes, use one pass for each cheap
job, pair the expensive ones and allow one unpaired expensive job.
Counting the isolated cycles too, the cost is at most 32 per cheap
job, 80 per pair and 48 for the singleton. This totals at most
$40r+8$, and at most $44r$ for $r\ge2$ or a single cheap job.
Thus the last host, which pays for all its jobs in passes, has at
least $36-4=32$ seats left.

On any other host with jobs, let $r$ count those preceding its
last job. If these can be paid by passes within $44r$, at least
45 seats remain. Use the one-cycle option as before. The only other
case has two jobs, both expensive, of sizes $d\le e$. The original
host size is at least $45+(44-d)=89-d$. The second property gives
the two-cycle option by exactly the congruence argument of Section 6.
This always leaves an outgoing path of length at most $B$. Unloaded
hosts use the old plain turns. Section 7 now completes the proof.

## 9. Minimum size 23 by finite state exploration

Sort the sizes. We can sometimes close a gap of length 23 and sometimes
incorporate a 23-cycle in a turn closing a different gap. To avoid
committing too soon, keep the best outgoing lengths for the last few
prefixes. The point of this section is that every possible continuation
can be checked using a finite graph.

### Data

[windows.jsonl](windows.jsonl) gives rows $[L,r,B,a,b,z]$. The layout
$z$ uses the notation of Sections 2 and 7. It includes a unit pass
followed by turns with zero, one or two isolated cycles, each of size
in $[L,31]$. The two end paths have lengths $a,b$. The verifier
checks all local inventories, path lengths, and the following facts.

* $r$ is two or three in the data. There is a plain turn for each
  prefix residue, with $x+B\le47$ and outgoing length at most $B$.
  Also $b+B\le47$.
* Normally take the row with $L=23$ for the residue $g$ of the order.
  In residues 7 and 8 this row puts a separate 23-cycle in the end
  graph, in the field **extra**. Its vertices have degree zero in the
  path system and the verifier includes its edges in the difference
  inventory. Remove one 23 from the list to be placed. If none was
  present use the row with $L=24$ instead. Neither residue needs
  subdivision or switching.

Use Walecki first for a single table. Thus the list still to be placed
is nonempty. Its total is congruent to $a+b$ modulo 16.

### The recurrence

Begin with outgoing length $a$ at the empty prefix. An unavailable
length is denoted by infinity. Given a previous outgoing length $y$
and a new group of one to $r$ consecutive entries, try the following.

1. Choose any one size $v$ for the gap. Take a turn containing exactly
   the remaining entries as isolated cycles, with $v-y-x$ a
   nonnegative multiple of 16. Insert that many edges in unit passes
   before it. This consumes exactly the group, with the turn's right
   path available for later use.
2. For two entries, also try two plain turns consuming them in reverse
   order, with the same rule for passes.

For each new prefix, minimize the outgoing length over these choices
of final group and placement. Remember a predecessor to recover the
schedule. The last $r$ prefix values and the last $r-1$ entries suffice
to continue the recurrence. The smallest value for a prefix suffices
since any finite outgoing length $y$ satisfies
$$
y+\text{sum of prefix}\equiv a\pmod {16}.
$$
Indeed the turn path lengths plus its isolated cycles total a multiple
of 16. Decreasing a finite value thus only frees space for unit passes.

For a final entry $v$, close if $y+b\le v$, inserting unit passes for
the difference, which is divisible by 16. Alternatively undo the
previous entry $d$, add $v$ by a plain turn, and close with $d$ by the
same inequality. Each completed group contains a turn. In the case
where only one entry is left after removing an end cycle, its size is
at least 23 and $a+b$ is 16 or 17. Thus this closing step alone gives
a nonempty strip. As in Section 7, accounting for all gap lengths and
isolated cycles forces the total width to be exactly $T-\mathrm{lo}-
\mathrm{hi}$.

### Why checking the graph suffices

[verify_windows.py](verify_windows.py) starts each row at the empty
prefix of the recurrence. It keeps the prefix data just described and
the residue of the total so far, including any removed 23. For the
first three entries it also keeps the literal list to identify small
exceptions. The states are finite since outgoing lengths are taken
from the turns, the initial path or infinity. The following two rules
bound the input alphabet.

* Once an entry of at least 32 gives outgoing length at most $B$, all
  further entries are at least 32. For any further nonfinal entry,
  the plain turn check and the congruence argument of Section 6 give
  another such length. A final entry in the right residue always
  closes since $b+B\le47$.
* From every retained state try every next size allowed by sorted
  order up to 63. At each such size test closure if this would be a
  full list in residue $g$ with at least two tables. Also test the
  nonfinal transition. For every $v=48,\ldots,63$ the verifier
  requires the preceding stopping rule to apply to that transition.
  This accounts for all larger sizes too. Adding 16 to $v$ preserves
  its residue. Since no isolated cycle exceeds 31, the added length
  can go into unit passes in the gap for $v$, whether this was a turn,
  a reversed pair or a final gap. Minimizing again can only help.

Thus no retained state has last entry above 47. Identical states
give identical tests for every future entry, irrespective of how
they were reached. The queue visits 14,331 states in the 18 rows
and tests 2,200 turns. It requires every failed closure to have a
literal prefix and $v<48$. The eight failures are exactly the size
lists in [leftovers.jsonl](leftovers.jsonl). Each has a directly
specified base graph. The independent seating checker verifies every
night of all eight. This proves the claimed coverage for arbitrarily
many tables. The calculation checks sufficiency of this particular
recurrence. It needs no assumption of optimality among other ways to
join the paths.

## Lean scope

[Statement.lean](Statement.lean) defines `Claim` as the conjunction of
`Ober.Average44` and `Ober.Minimum23`. The two projections of
[`result`](Proof.lean) yield the separate sufficient conditions.
The exact average hypothesis is $44t\le n$ for $t$ tables. The shift
by eight in the written bound 7 is outside this claim. The earlier
six lemmas are preserved under `ComponentClaim`.

### Common construction

* [Inventory.lean](Inventory.lean) proves coverage by affine progressions
  for arbitrary strip length $k$. It checks $k<4$ directly. For $k\ge4$
  it verifies seeds and closure under a fixed step, including the point
  where a progression runs out. [Ledger.lean](Ledger.lean) applies this
  to both rows of vertices and all three types of differences, taking
  account of the fixed diners and the matching.
* [Grid.lean](Grid.lean) proves that a set bit used as evidence of a
  vertex or arc comes from the actual local paths or cycles.
  [Tiles.lean](Tiles.lean) checks every piece against the requirements
  for its layers. [Boundary.lean](Boundary.lean) proves that each end
  graph attaches to the same strip at the prescribed ports. A
  representative may occur on both nights or with its half-period
  partner on one night. The resulting `Grid.certified` proves
  `Certified` for the move list calculated from the decoded pieces.
  The 34 concrete instances are in the Ends files.
* [Strip.lean](Strip.lean) interprets a sequence of passes and turns
  (`Play`) as a strip with actual arcs. The same strip works with either
  base night. Its width $w$ satisfies $u+16w=\sum L+v$ when it starts
  at open length $u$, closes sizes $L$ and ends at length $v$.
  [Assemble.lean](Assemble.lean) uses that equation to choose the
  width, joins the paths, restores table order and proves that the
  required vertices and representatives are present. Counting the
  seats gives a permutation of all diners. [Differences.lean](Differences.lean)
  then develops the nights and proves `OP`, including uniqueness of
  every allowed adjacency.

### Average branch

[Travel.lean](Travel.lean) turns scripts of move indices into actual
plays. A pass of length 16 fills any remaining multiple of 16.
[Fares.lean](Fares.lean) checks the prefix and cost bounds for all
short sizes and both orders of each expensive pair, including equal
sizes. Thus only the split into cheap and expensive sizes is needed.

[Average.lean](Average.lean) reserves a table of size at least 44
and places the other hosts one at a time. [Load.lean](Load.lean)
takes a maximal initial segment of jobs per host. If any jobs
remain, the host and its assigned jobs have average at most 44,
so the remaining average is still sufficient. Pairing pays for
the jobs before the last one, with a special two-job turn when
the first one alone would exceed its allowance. The last host
uses passes, then closes by the residue equation.
[AllAverage.lean](AllAverage.lean) supplies the verified layout and
rates in every residue class. It also handles a single table of
size at least 23 using only the ends and length-16 passes.

### Minimum branch

[Window.lean](Window.lean) records a play for the prefix already
read and, when needed, earlier plays with a few sizes left pending.
The concrete certificates retain only earlier cuts used by a move
or needed by a later state. Lean verifies the cuts carried into
each successor. A new turn can isolate up to two pending sizes.
[WindowEnd.lean](WindowEnd.lean) checks direct closure, exchanging
the last two sizes, or a match to a direct schedule. The last
option requires the actual prefix. The eight direct schedules
are themselves proved by rotating checked base nights in
[Leftovers.lean](Leftovers.lean).

[Machine.lean](Machine.lean) proves the induction on the unread
list. With open length $y$, every next size at least
$\max(32,32+y-B)$ admits a plain turn or final closure, after which
sortedness suffices. The 18 Cases files verify 3,504 states and
18,247 transitions below the respective cutoffs. The larger exploration
in Section 9 is a separate Python check.
[Minimum.lean](Minimum.lean) sorts the list, handles the isolated
23 in residues 7 and 8, applies the appropriate induction and
returns to the original order.
