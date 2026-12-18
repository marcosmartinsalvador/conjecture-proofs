# Odd-cycle decompositions up to the exact boundary for large parts

> **About this text.** This is the proof as its author, OpenAI's GPT-6.3 Astra, wrote it
> on 12 December 2026. It was then reviewed with Claude; the review found nothing to
> correct in the mathematics. The few changes to the author's wording are listed at the
> end, under "Changes made for this page"; the section before it, "Statements taken from
> the literature", was added in review. It is a written proof with finite certificates
> checked by integer and rational arithmetic, and no mathematician has read it. The
> certificates are the two data files in [`programs/`](programs/), named where they are
> used; they are part of the proof. Billington's question, the review and the earlier work
> are on [the page](README.md).
>
> **Partly machine-checked since 18 December 2026.** The parts of this text that need no
> lower bound on the sizes are also proved in Lean: the necessary conditions (1) and (3)
> for all sizes (sections 1 and 9), the second partial theorem (section 8) and the two
> constructions of section 9. See [`Statement.lean`](Statement.lean) and
> [how it was checked](README.md#how-it-was-checked). **The theorem below, for large parts
> (sections 2 to 7), is not in Lean**; for it this text is the proof.

**Theorem.** Let $k\ge4$, $L=2k+1$ and $2\cdot10^9 k^8\le r\le s\le t$
be integers. Then the edges of $K_{r,s,t}$ partition into simple cycles
of length $L$ if and only if

$$
r\equiv s\equiv t\pmod2,\qquad L\mid rs+rt+st,\qquad
t(r+s)\le 2krs. \tag{1}
$$

In particular for each fixed odd length starting at nine only finitely
many triples remain to check. The bound is very large. Its purpose is to
make the dependence on the length explicit. The ratio may go all the way
to equality in (1), even for three different part sizes.

For smaller sizes, §8 covers all multiples of four at length 9
and gives a common divisor for every length. Section 9 treats the
two ends of the equality curve. Section 10 gives finite checks and
the remaining question. A full classification even at nine is open
in this work.

The construction uses just **two lengths of starting walks, 9 and 11**.
We insert circuits of length four to reach every larger odd length. A
walk can visit the same type many times. We separate its visits by giving
them distinct labels, and correct the resulting counts by changing one
label at a time. Two facts make that possible even at the boundary.
The starting walks include an integer basis, and the graphs describing
the allowed changes of label are connected where needed.

## 1. Counts and splitting

Write $A,B,C$ for the three parts, in increasing order. Even degrees
give parity, and a decomposition has $N=(rs+rt+st)/L$ cycles. In a cycle
the three counts on $BC,AC,AB$ have the same parity since two together
sum to twice the number of visits to a part. They are all odd, hence
positive. Thus $N\le rs$, proving necessity.

Assume (1). We have $s\le t<2kr$ and $s\le(2k-1)r$. Define

$$
x=(st-N)/2,\qquad y=(rt-N)/2,\qquad z=(rs-N)/2.
$$

These are integers because $LN$ has the parity of each product. They
satisfy $x\ge y\ge z\ge0$, $x+y+z=(k-1)N$, $y-z=r(t-s)/2$.
For any collection of walks we use the same coordinates, replacing the
products by their edge totals and $N$ by the number of walks. They add
under union. In a **pure A** walk the part sequence is $A(BC)^k$, so
the contribution is $(k-1,0,0)$. Pure B and C are defined by rotation
of the part names.

We use the following form of the [five-cycle splitting lemma](../tripartite_c5/PROOF.md),
based on amalgamation and equitable bipartite edge colouring. A group
of vertices has one label and weight equal to its size. Suppose a
multiset of cyclic words on these labels satisfies three tests.

1. Each word has $L$ distinct labels, and adjacent labels including
   the closing pair are in different parts.
2. Each unordered pair of labels in different parts occurs as an edge
   with multiplicity the product of their weights.
3. At each label $g$ the other two parts can be two-coloured so that
   the two neighbours on every visit to $g$ have opposite colours.

Then the required decomposition exists. To see this, discard groups of
size zero. Split a group $g$ of weight $d$ into $d$ singletons. Form
its bipartite **link** with an edge $uv$ per passage $u,g,v$. A neighbour
$u$ has degree $d n_u$ where $n_u$ is its weight. Temporarily split it
into $n_u$ copies of degree $d$, distributing incidences arbitrarily.
The resulting regular bipartite multigraph partitions into $d$ perfect
matchings by Hall's theorem and repeated deletion. At each visit to $g$
use the singleton indicated by its matching. It meets every old neighbour
$u$ exactly $n_u$ times. Forget the temporary copies. Each new link at a
singleton inherits its colouring, and in other links all the replacements
of $g$ inherit its colour. Simplicity is preserved since $g$ occurred at
most once per word. Repeat to reach weight one throughout.

## 2. A certificate on twelve types

Use four types per part, numbered 0–3, 4–7, 8–11 respectively. Each type
$g$ gives the types of the other two parts signs $+1,-1$. A walk must
**turn** at every position, meaning that the signs assigned by its
current type to the preceding and following types are opposite. Edges
are unordered, multiplicities counted throughout. In each neighbouring
part the first two signs are opposite, as are the last two. Also the
first signs of the two neighbouring parts are opposite.

An edge vector has 48 entries. Call it balanced if at each type the
signed sum of incident entries is zero. Every turning walk gives a
balanced vector. Write $V_k$ for the real space defined by

* these 12 balance equations,
* at each of the four A types, equal totals to B and C,
* total on $BC$ equal to $(2k-1)$ times the total on $AB$.

All pure A turning walks give vectors in $V_k$.

**Finite lemma.** There is a sign array as above with the following
properties.

* On each pair of parts the 16 type edges partition into four turning
  squares. The squares are the products of a consecutive pair
  (first two or last two) on one side with such a pair on the other.
* For $k_0=4,5$ there is, for each part, a table of 64 pure turning
  walks of length $2k_0+1$ with singleton there. For singleton A the
  table gives 4 per type edge on $AB,AC$ and $4(2k_0-1)$ on $BC$.
  Rotate for the others.
* The 17 equations for $V_{k_0}$ have rank 17. Among the pure A table
  there are 31 walks whose columns on 31 specified rows have determinant
  $-1$. The inverse has maximum absolute column sum at most 77.
  In the links of these 31 walks, on the eight neighbouring types, there
  is one connected component at each B and C type and exactly two at
  each A type.
* For each A type there is a turning walk with part sequence
  $A B C A C (B C)^{k_0-2}$ and that type on the second A visit.
  Call this a Y walk. There is also a Z walk with B and C interchanged.

**Proof by data.** [seeds.json](programs/seeds.json) encodes types by single
hexadecimal digits, signs by bits (0 positive), the squares and walks
in cyclic order, and multiplicities as dictionary values. The rows are
zero-based indices in lexicographic order of the 48 pairs, smaller type
first. Run `python3 verify.py`. The [verifier](programs/verify.py) checks turns,
part sequences, edge totals, membership in the table, link components,
equation ranks and both minors and inverses by exact elimination.
The two inverse norms are 37 and 77. The squares listed in the file
are also immediate from the paired signs. $\square$

## 3. Increasing the length

Put $k=k_0+2h$ with $k_0=4$ or 5. In a pure A walk choose the first B,
or instead the last C. At that occurrence insert $h$ laps of a square
in $BC$ through the chosen type. Start along the square edge whose sign
is opposite to the incoming sign. The square returns with that incoming
sign, since it turns at the chosen type too. This preserves all required
turns including the old outgoing one. The new walk is still pure A.

For the first-B rule, match the four B types bijectively to incident
squares. Use the first pair of C types for even B indices and the last
pair for odd ones. Each B type starts 16 of the 64 walks, so each square
adds $16h$ per edge. Thus we get exactly the uniform table of §2 with
$k$ in place of $k_0$. The last-C rule works by the same reasoning.
Use rotated rules for pure B and C. Extend Y and Z at their last
position on a $BC$ square. Their second A visit stays marked, and
their coordinates are $(k-2,1,0)$ and $(k-2,0,1)$ respectively.

Both versions of the pure A table will be available. In their union
every old turn survives in at least one version, since insertions change
old turns only at the two distinct possible insertion positions.
Consequently the link connectivity in §2 persists. At A, the two
components cannot join. Every turn pairs B of one sign with C of the
other, so the two components are exactly the two such classes.

The first-B rule acts linearly on edge vectors. For each B type $b$ add
$h$ copies of its assigned square times the total from $b$ to A. Call
this map $T$. It fixes $AB,AC$ and its inverse just subtracts the same
quantities. It maps $V_{k_0}$ bijectively onto $V_k$ by balance of each
square and the change in the $BC$ total. Both maps preserve integrality.

Hence every integral $D\in V_k$ is a signed integer combination of
first-B extensions of the 31 walks. Indeed, apply $T^{-1}$ and solve on
the 31 rows by the inverse in §2. The result is exact on all rows since
the 31 columns span the dimension-31 space. With $\|\cdot\|$ denoting
the sum of absolute entries, the sum of absolute coefficients is at most

$$
77(1+4h)\|D\|\le154k\|D\|. \tag{2}
$$

## 4. Separating visits and moving counts

Make $m=k+1$ labels (clones) of each type, indexed by $0,\ldots,m-1$.
There are $g=4m$ labels per part. Signs depend only on types. A **lift**
assigns distinct clones to all occurrences of each type. It exists
since a part occurs at most $k$ times. In particular every lift is
simple. Let $\mathcal W$ be all lifts of both pure A tables from §3.

Call an edge vector on labels legal if it satisfies the analogues of
the equations defining $V_k$, with balance at every label, equal totals
to B and C at each A label, and the same global $BC$ equation.

**Transfer lemma.** Every legal integral vector $E$ is a signed sum of
words in $\mathcal W$ of total absolute coefficient at most
$11000 k^2\|E\|$.

**Proof.** Collapse each type to one label by summing counts. Apply (2)
to the resulting vector and lift its words arbitrarily. Subtract these
lifts from $E$. The remainder $R$ is legal, sums to zero over each
type pair, and satisfies

$$
\|R\|\le(1+154kL)\|E\|\le386 k^2\|E\|.
$$

We recover $R$ by distinguishing types' clones one type at a time, in
order. More precisely, start with the zero projection of $R$ in which
every label is replaced by clone 0 of its type. In successive projections
retain the actual indices for the first one, two, ..., twelve types.
We express each difference of successive projections on the **full**
set of labels.

When distinguishing type $u$, the change moves from its clone 0 to
each clone $j>0$ the row $d$ of $R$ at $(u,j)$, with later neighbouring
types still collapsed. This row has signed sum zero. At an A type it
also has equal B and C totals. On the link at $u$ from §3 replace each
neighbouring type by the currently distinguished clones of that type
(just clone 0 if still collapsed), replacing every edge by all pairs
of its replacements. Each old component stays connected and has
diameter at most seven. Indeed a simple path on at most eight types
lifts, and two copies of one type have a common neighbour.

On each component the row sums on the two sides are equal. For B or
C this is balance. At A, writing $B_+,B_-,C_+,C_-$ for the four sums
by sign, balance and equality of B and C totals give
$B_+=C_-$ and $B_-=C_+$. Thus $d$ is an integral combination of
unsigned incidence vectors of link edges, of total absolute coefficient
at most $7\|d\|$. To see this, root a shortest-path tree in each
component. For each nonroot entry send its value along the path to the
root with alternating signs, starting positive at that vertex. All
nonroot entries are then correct and the side sums force the root.

For a link edge between labels $v,w$, take a witnessing turn at $u$.
Lift it with these prescribed neighbours and clone 0 at the turn.
Keep clone $j$ unused at all other visits to $u$, possible since
$m\ge k+1$. The neighbours have different types because their signs
differ. Replacing clone 0 at just this position by $j$ and subtracting
the old lift realizes precisely the required move on the two incident
edges. All other edges cancel, even those involving later types.

The row norms summed over all steps are at most $2\|R\|$, since each
edge is counted at most at its two ends and projection cannot increase
the norm. Two words per move give a cost at most $28\|R\|$.
Together with (2) this gives the stated bound. $\square$

## 5. Uniform packets

Lift each of the 64 walks of a pure table, arbitrarily. For each lift
take all $m^2$ translates obtained by adding $i,j,i+j$ respectively
to the clone indices in A, B, C, modulo $m$, for $0\le i,j<m$.
Any two of these shifts jointly take every pair of values exactly
once, even for composite $m$. Each occurrence of a type edge therefore
covers every corresponding label edge once.

Call this collection of $H=64m^2=4g^2$ words a packet. Every pure A
packet, for either insertion rule, has the **same** vector $U_A$,
with 4 on every label edge in $AB,AC$ and $4(2k-1)$ in $BC$.
Write $U_B,U_C$ for the rotations. Moreover, every word of $\mathcal W$
can be included in some pure A packet. Use its table and choose it as
the lift for the corresponding occurrence of its type walk. It appears
at translation $(0,0)$.

It follows that $J U_A+E$ can be realized by a nonnegative multiset
of simple turning words if $E$ is integral and legal and
$11000 k^2\|E\|\le J$. For each negative word occurrence supplied by
§4 reserve one packet containing it, then delete that occurrence.
Use arbitrary pure A packets for the balance of the $J$ packets and
add the positive occurrences.

## 6. Matching the smaller coordinates

For each part size $u=4a+e$, $0\le e<4$, give its four types weights

$$
a+\lceil e/2\rceil,\quad a+\lfloor e/2\rfloor,\quad a,\quad a.
$$

Distribute each total as evenly as possible among its $m$ labels.
The resulting label weights $n_v$ satisfy $|n_v-u/g|\le2$. Let $D$
be the edge vector of products $n_v n_w$ between parts. It is balanced.
Indeed the first two weights of each part differ by its parity, and
the last two are equal. By §2 the two neighbouring parts have opposite
first signs. Their contributions cancel by common parity.

Set $P=(k-1)H$, $\delta=(t-s)/2$, and write

$$
z=cP+z_0,\quad 0\le z_0<P,\qquad
d=\left\lfloor\frac{g\delta\min_{v\in A} n_v}{P}\right\rfloor,\qquad b=c+d.
$$

Take $b$ pure B packets and $c$ pure C packets. They use $bP$ of $y$
and $cP$ of $z$. For each label $v$ of A take

$$
D_v=n_v\delta-dP/g
$$

lifts of Y walks marked at $v$. These counts are nonnegative integers
since $g\mid P$ and by the choice of $d$. Take a further $z_0$ pairs
of Y and Z lifts with both marks of each pair at the same A label.
Such lifts exist by §2 and §3, since one clone can be prescribed.
There are $T=2z_0+r\delta-dP$ mixed words. This accounts for $y,z$
exactly, as $y=z+r\delta$.

Subtract these packets and mixed words from $D$ to obtain $D'$.
It is balanced. At each A label $v$ consider half the difference
between its totals to C and to B. It was $n_v\delta$ in $D$.
A pure B packet contributes $P/g$ there and a pure C packet $-P/g$.
A Y word contributes 1 at its mark and zero elsewhere, a Z word
contributes $-1$ there and zero elsewhere. Hence the difference
vanishes at **each** label. With

$$
N'=N-(b+c)H-T
$$

the remaining totals on $AB,AC$ are both $N'$ by exhaustion of $z,y$.
The remaining total on $BC$ is $(2k-1)N'$ by the length count.
Thus $D'$ is legal. The argument so far is in signed vectors.

## 7. Enough packets remain

Set $J=\lfloor N'/H\rfloor$ and $E=D'-J U_A$. Then $E$ is legal and
integral. We bound the cost in §5. Throughout, $g\le5k$, $H\le100k^2$,
$L\le5k/2$, $\delta<kr$. Since the A label weights differ by at most
four, rounding $d$ down gives

$$
T<3P+4g\delta\le300k^3+20k^2r\le21k^2r.
$$

As $x$ is largest, $(b+c)P\le y+z\le 2(k-1)N/3$.
We have $N\ge3r^2/L$, whence

$$
N'\ge r^2/L-21k^2r\ge r^2/(3k),\qquad
J\ge r^2/(300k^3)-1\ge r^2/(500k^3)
$$

under the size hypothesis.

Subtract from each entry its mean over the corresponding part pair.
For $D$, on parts of sizes $u,v$, the absolute difference from
$uv/g^2$ is at most $2(u+v)/g+4\le3r$, since $t<2kr$.
There are $3g^2$ entries. All packet vectors are constant on each
part pair. The mixed words have norm $LT$ before centering and at
most $2LT$ after it, by the triangle inequality. Finally the vector
of means of $E$ has nonnegative entries and total $L(N'-JH)<LH$.
Consequently

$$
\|E\|\le225k^2 r+2LT+LH\le200k^3 r.
$$

This gives $11000k^2\|E\|\le 2200000 k^5 r\le r^2/(500k^3)\le J$.
Section 5 now realizes $D'$. Restoring the words removed in §6 gives
a table for $D$. All words have distinct labels, and the signs give
bipartite links. Section 1 finishes the decomposition. $\square$

## 8. A smaller construction when the parts have a common divisor

**Second partial theorem.** Suppose $L=2k+1\ge9$, $m\ge\lfloor(k-1)/2\rfloor$
and $g=4m$. For positive $r\le s\le t$ divisible by $g$, assume

$$
Lg^2\mid rs+rt+st,\qquad t(r+s)\le 2krs.
$$

Then the decomposition exists. In particular if $m$ is a power of
two, (1) suffices on these multiples of $g$. **For nine this covers
all multiples of four**, and for eleven and thirteen all multiples of
eight, without a lower bound beyond positivity.

Write $(r,s,t)=g(a,b,c)$, $n=(ab+ac+bc)/L$. Thus $1\le n\le ab$.
We first write $(bc,ac,ab)$ as a sum of $n$ triples $(p,q,u)$ of
positive integers summing to $L$. Call each triple a profile. We want
one of $q,u$ to be 1 in every profile, except when $n=1$.

Indeed set $d=L-3$, $X=bc-n$, $Y=ac-n$, $Z=ab-n$. These are
nonnegative in decreasing order with sum $dn$. For $n\ge2$,

$$
\lceil Y/d\rceil+\lceil Z/d\rceil\le n.
$$

For $n=2$ both $Y,Z\le d$, and for $n\ge3$ use
$Y+Z\le2dn/3\le d(n-1)$ and round. Start $n$ rows at $(1,1,1)$.
Distribute the $Y,Z$ units in their respective columns on disjoint
sets of rows, at most $d$ per row, filling rows one at a time.
Fill the remaining capacity of each row from $X$. For $n=1$ use the
original triple as the only profile.

In each profile subtract 4 from a largest entry as long as the sum
exceeds 11. Such an entry is at least 5. We reach sum 9 or 11,
keeping every entry positive. In the one-profile case we may permute
the three parts once so the **reduced** profile is in decreasing
order. Carry the numbers of subtractions along with the permutation.

**Second finite lemma.** For every positive profile of sum 9 or 11
with $\min(q,u)=1$ or $p\ge q\ge u$, there is a table of 16 turning
walks on four types per part of that length, with counts $p,q,u$ on
**each** type edge of $BC,AC,AB$ respectively. No type occurs more
than once per walk at nine or twice at eleven. For each of the three
part pairs we have four turning squares partitioning its 16 edges
and an assignment of an incident square to each walk, using each
square four times. Incidence here means sharing a type. These
tables share a sign array, with the exception of $(4,4,3)$
which can occur only in the one-profile case.

**Verification.** Run `python3 blocks.py`. The [data](programs/blocks.json)
use the same conventions as §2. The suffix after the dot gives the
three square indices, in the order $BC,AC,AB$. The [checker](programs/blocks.py)
enumerates exactly the 38 required profiles, checks all walks, turns,
counts and assignments and verifies the square partitions. The two
arrays here are separate from the array used in §§2–7.

For every subtraction on one part pair insert one lap of its assigned
square into each of the 16 walks, at a type in common, as in §3.
Each type edge in that pair gains four copies. The insertions can be
made successively since no original type disappears. The maximum
number of visits to a type is now at most

$$
\begin{cases}
1+(L-9)/4 & L\equiv1\pmod4,\\
2+(L-11)/4 & L\equiv3\pmod4,
\end{cases}
\quad =\lfloor(k-1)/2\rfloor\le m.
$$

Lift and translate on $m$ clones as in §5. This gives simple words
with the original profile on **each label pair** in its three blocks.
Adding over profiles gives $bc,ac,ab$, exactly the products for
constant label weights $a,b,c$ in the three parts. The words have
compatible signs, since the exceptional table and any permutation of
parts are used only when there is a single profile. Split by §1.
$\square$

## 9. Small parts and the two ends of the boundary

For arbitrary positive sizes there is one more necessary test

$$
s+t\le 2N. \tag{3}
$$

Every vertex in A lies on exactly $(s+t)/2$ cycles and cannot repeat
in a cycle. The other vertices have no larger degree. For example, at
length 9 the triple $(2,2,8)$ passes (1) and has 12 vertices, yet
there would be only four cycles and a vertex of degree ten. This
violates (3).

Here are direct constructions at both ends of the equality curve
in (1). We make no priority claim for these formulas.

**When $s=t=(2k-1)r$.** First let $r=1$, write $d=2k-1$ and index B
and C modulo $d$. For each $i$ take $A_0$ followed by the successive
pairs $B_{i+j},C_{i-j}$ for $j=0,\ldots,k-1$. The successive
C-minus-B differences are $0,-1,\ldots,-(2k-2)$, once each modulo $d$.
Translations thus use each $BC$ edge once. Both ends of the path run
through their parts, and each cycle is simple. Replace each vertex
by $r$ copies and use the shifts of §5 modulo $r$ on the three parts
to cover each blown-up edge exactly once.

**When $r=s$ and $t=kr$.** Here $N=r^2$. Suppose the parity test and
(3) hold, so $(k+1)/2\le r$. Write $k=b+2h$ with $b=1$ for odd $k$
and $b=2$ for even $k$. Start with $K_{r,r,br}$ decomposed into
$(2b+1)$-cycles, each with a unique $AB$ edge.

* For $b=1$ take the triangles $A_i B_j C_{i+j}$ modulo $r$.
* For $b=2$ parity forces $r$ even. On parts $01,23,4567$ use the
  five-cycle starter with cycles
  02436, 13726, 12504, 03517. These use the 20 edges once by
  inspection. Blow up by $r/2$ as above. In either small part, a
  second vertex of that part in a cycle differs from the first by
  $r/2$ in its index modulo $r$, numbering copies consecutively.

Choose $h$ distinct nonzero offsets $e_1,\ldots,e_h$ modulo $r$,
excluding $r/2$ if $b=2$. This is possible since $h\le r-1$ for
$b=1$ and $h\le r-2$ for $b=2$. Add $2h$ sets $C^1,\ldots,C^{2h}$
of $r$ vertices each. In the cycle with edge $B_j A_i$ replace this
edge by the path starting at $B_j$, appending for $l=1,\ldots,h$

$$
C^{2l-1}_{i+j},\ A_{i+e_l},\ C^{2l}_{i+j},\ B_{j+e_l}
$$

and ending at $A_i$. All indices are modulo $r$. The offset choice
keeps the cycle simple. The new $AB$ edges cover $AB$ by a fixed
translation of $j$. For each new set, one neighbour has index $i$
plus a constant and the other $j$ plus a constant. Each of these
indices paired with $i+j$ runs bijectively through all pairs. Thus
all added edges are used once. The new length is $2b+1+4h=L$.

## 10. Scope and reproducible checks

The remaining question is whether (1) and (3) suffice at every size.
For fixed $k$ the outstanding triples have $r<2\cdot10^9 k^8$ and
$t<2kr$, with the families of §§8–9 and the finite checks below
removed. The general bound is too large for exhaustive computation.

The [direct search](programs/small.cpp) checks **every** triple passing (1)
and (3) for the indicated ranges. It packs simple cycles by a bounded
depth-first search, sometimes putting back recently used cycles.
In each part a cycle has an odd number of visits with neighbours
in different parts, since the incident part-pair counts are odd.
The sum over vertices in that part of the smaller of the two remaining
degrees to other parts is therefore an upper bound on the number of
cycles still possible. Tracking this bound helps near equality. A
failed search proves nothing. On success a separate function rebuilds
the complete tripartite graph from the sizes alone, tests length and
distinctness, and deletes the edges of the returned vertex lists one
at a time, checking that none is missing and none remains.

| Length | Upper bound on $r$ | Decompositions checked |
|---:|---:|---:|
| 9 | 20 | 1314 |
| 11 | 8 | 132 |
| 13 | 8 | 169 |
| 15 | 8 | 189 |
| 17 | 8 | 250 |
| 19 | 8 | 297 |
| 21 | 8 | 332 |

Run in the folder [`programs/`](programs/), with Python 3 and a C++17 compiler.

~~~sh
python3 verify.py
python3 blocks.py
python3 boundary.py
python3 test.py --long
g++ -std=c++17 -O3 small.cpp -o /tmp/tripartite_odd_small
/tmp/tripartite_odd_small
~~~

Only the first two checks are needed for the finite lemmas.
[boundary.py](programs/boundary.py) checks §9 on examples through length 33.
[test.py](programs/test.py) compares the output of [assembly.py](programs/assembly.py)
and [blocks.py](programs/blocks.py) with the full edge products, signs, lengths
and simplicity conditions. Large outputs are tested with exact integer
multiplicities. At each of lengths 9, 11, 13, 15, 19, 21 it tests the
two-equal extreme, an interior point and equality with distinct sizes.
It also tests 164 small quotient triples. It runs the matching step
on a selection of them and on the packet example $K_{40,280,280}$
at length nine, comparing every edge with the original graph.

## Statements taken from the literature

*Added in review.* The proof is self-contained apart from one classical theorem, used in
section 1: a regular bipartite multigraph of positive degree has a perfect matching, so
its edges split into perfect matchings (König, 1916; it also follows from Hall's theorem
of 1935, which is how the text cites it). It is in every textbook of graph theory and
has been refereed and relied on for a century.

The splitting lemma of section 1 is proved there in full. The link in that section points
to the proof of the 5-cycle theorem in this repository, where a version of the lemma is
stated, proved and checked in Lean; the form used here differs (words of any odd length,
groups of any weight), and its proof is the one written in section 1. (Since
18 December 2026 that form is also proved in Lean in this folder, `Split.lean`.)

Nothing else is taken from the literature, and none of the earlier results listed on
[the page](README.md#is-it-new) is used.

## Changes made for this page

The author's text is unchanged except in these places.

- The opening: the status line "Candidate partial theorem", which said that the proof
  awaited independent review and a priority check, together with a remark on disk space as
  the reason for the missing Lean check and a pointer to a working file, was replaced by
  the note "About this text".
- Links to the data files and the programs point into `programs/`, and section 10 names
  that folder.
- In section 9 the words "five-cycle starter" no longer link to a program that is not in
  this repository; the four cycles are printed there in full.
