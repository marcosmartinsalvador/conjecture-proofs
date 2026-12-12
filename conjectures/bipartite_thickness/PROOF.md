# The thickness of complete bipartite graphs

> **About this text.** This is the proof on paper as its author, OpenAI's GPT-6.3 Astra,
> wrote it, with the corrections of the review made with Claude. Every change to the
> author's wording is listed at the end, under "Changes made for this page"; the last three
> sections ("Statements taken from the literature", "Notes added in review", "Changes
> made for this page") were added in review. **The claim itself is checked in Lean**
> ([Statement.lean](Statement.lean), [Proof.lean](Proof.lean); see
> [the page of this result](README.md#machine-check)). The Lean proof follows this text
> with a few variations, which Section 8 lists; the text below is not itself what Lean
> checked. No mathematician has read it. The programs in [`generator/`](generator/) and
> [`checkers/`](checkers/) check individual drawings and the arithmetic steps of the text
> for finitely many sizes.

**Claim.** For positive integers $m,n$ with $m+n\ge3$,

$$
\theta(K_{m,n})=\left\lceil\frac{mn}{2(m+n-2)}\right\rceil.
$$

Here $\theta$ is the minimum number of planar subgraphs partitioning the
edges. See [the page of this result](README.md) for the conjecture, the
theorem of Beineke, Harary and Moon and subsequent work. The construction
below includes the known cases and uses no previous upper bound.

## 1. Parameters

Call the vertices on the two sides **rows** and **columns**, with $m\le n$
by symmetry. A simple planar bipartite graph on $m+n$ vertices has at most
$2(m+n-2)$ edges by Euler's formula. This applies to each layer, adding
isolated vertices as necessary. Let $k$ be the ceiling in the claim. It
suffices to cover all edges by $k$ planar layers, since we can delete
repeat occurrences.

If $m\le 2k$, take up to two rows with all their edges per layer. Otherwise
put $a=m-2k$ and $d=2k-2$. The bound defining $k$ gives

$$
0<a^2\le a(n-2k)\le 4k(k-1)=2kd=(2k-1)^2-1.
$$

Thus $k\ge2$ and $1\le a\le d$. Enlarge the column set to size $N$, where

$$
2kd=ab+s,\qquad 0\le s<a,\qquad N=2k+b\ge n.
$$

In particular $b\ge 2k=d+2$ and $N\ge4k$. We can drop the added
columns at the end. Use $2k$ rows as **hubs**, two assigned to each layer,
and call the other $a$ rows $X_0,\ldots,X_{a-1}$.

Here is the accounting behind the construction. In its own layer each
hub misses $d$ columns. In each other layer it takes a pair, so that
the $k-1$ pairs make up exactly the loss. Each extra row gets two
columns per layer plus a share of the $2kd$ columns missed by the hubs,
counted with multiplicity. We need $b$ more edges per extra row beyond
its $2k$, leaving just $s$ spare edges. The difficulty is making all
these sets fit planar drawings at once.

## 2. A drawing rule

For now assume $a\ge2$. Put the $N$ columns on a circle on the sphere.
Draw one hub in each hemisphere. In a hemisphere choose one or two
intervals of consecutive columns. They may share an endpoint, but no
gap between consecutive columns. Assign a different extra row to each
interval. We use only proper intervals of length at least three, with
at least two columns left adjacent to the hub. Draw the following edges.

* The hub is joined to all columns except the **interiors** of its
  intervals, retaining both endpoints of each.
* Each assigned row is joined to its entire interval.

Indeed, draw the hub spokes first. Between the spokes to the endpoints
of an interval, the sector along that interval is empty. Place the
assigned row there and fan its edges out to the columns. The sectors
have disjoint interiors. Choices on opposite sides of the circle are
independent provided no row is used twice.

Every remaining row may be joined to **any consecutive pair** on the
circle. Draw the resulting two-edge path along the gap between them,
using parallel paths for any number of rows choosing the same gap.
There is room because the edges of the two hemispheres meet the circle
only at the columns. The circle itself contributes no edges.

Thus an interval of length $h+2$ gives $h$ edges beyond the basic pair
to its row, at a cost of exactly $h$ missed columns at its hub. We will
specify the interval lengths, then their positions, then the pairs.

## 3. Scheduling the lengths

Partition a line of $2kd$ units in two ways. These are counts of edges,
independent of the circle of columns.

* Make $2k$ successive blocks of length $d$, numbered from $0$ to $2k-1$,
  one for each hub.
* Make $a$ successive parts for $X_0,\ldots,X_{a-1}$ of lengths
  $b,\ldots,b,b+s$.

Each positive intersection of a part with a block, of size $h$, calls
for an interval of $h+2$ columns for that row in that hub's hemisphere.
Since $b>d$, a block belongs to one row or splits between two consecutive
rows. In each block the interiors will have total size $d$.

Pair the blocks into layers as follows. In each pair take one block per
hemisphere.

| | Layer $0$ | Layers $1\le i<k$ |
|---|---|---|
| $b$ even | $(0,k)$ | $(i,i+k)$ |
| $b$ odd | $(0,2k-1)$ | $(i,i+k-1)$ |

We check that the blocks touched by any part are in distinct layers.
For $a=2$ we have $b=kd$ even and $s=0$, so the two parts take exactly
$k$ blocks apiece. For $a\ge3$ we have $k\ge3$. A part of length $b$
touches at most $\lceil b/d\rceil+1$ consecutive blocks. The last part
ends at a block boundary and touches $\lceil(b+s)/d\rceil$ blocks, within
the same bound since $s<d$. Thus the number touched is at most
$\lceil 2k/a\rceil+1\le k$. This suffices for even $b$, where the two
blocks of a layer differ by exactly $k$.

For odd $b$, necessarily $a\ge5$. At $a=3$ the remainder of $4k(k-1)$
modulo three is $0$ or $2$, giving even quotient, and at $a=4$ the
quotient is $k(k-1)$. Hence $k\ge4$. For $k\ge5$ we have
$\lceil 2k/5\rceil+1\le k-2$. For $k=4$ the only odd case is $a=5$,
$d=6$, with part lengths $9,9,9,9,12$. Each touches two blocks.
Thus in the odd case each part touches at most $k-2$ consecutive blocks,
whereas the two block numbers in any layer differ by at least $k-1$.
It follows that each part misses at least two layers and cannot touch
both blocks of any layer. Since $b>d$, layer zero in this case has two
whole blocks, one for $X_0$ and one for $X_{a-1}$.

## 4. Placing the intervals

Number the columns $0,\ldots,N-1$ in the usual circular order. All layers
use this order except that, when $b$ is odd, layer zero uses

$$
1,2,\ldots,N-2,0,N-1
$$

cyclically. Moving zero makes $N-1$ consecutive with $1$. This single
new gap will take care of every block split into two odd pieces.

**Allocation to a row.** For $X_x$ walk forward in the *usual* order,
starting at column $c_x$, where

$$
c_x=\begin{cases}
1 & b\text{ odd and } x\text{ even},\\
0 & \text{otherwise}.
\end{cases}
$$

Cut the walk into successive stretches, starting each immediately after
the previous one. Use the lengths from Section 3 in the following order.

1. If its part starts strictly inside a block, take the interval for that
   starting piece.
2. Take the intervals for all its whole blocks, in increasing order of
   block number except for the last row, which uses decreasing order.
3. Take a pair per layer the part misses. We assign these pairs to
   the missed layers in Section 5.
4. If the part ends strictly inside a block, take the interval for that
   ending piece.

This consumes two columns per layer plus the part length, hence exactly
$N$ columns except for $X_{a-1}$, which consumes $N+s$. Thus each row
covers all columns. The last row may repeat columns across layers,
and cannot repeat one within a layer since every stretch has length at
most $d+2=2k<N$. The last part has no ending piece.

**Compatibility in each hemisphere.** In a split block let the ending
piece of $X_{x-1}$ have size $h$ and the starting piece of $X_x$ have
size $d-h$. Their intervals end at $c_{x-1}-1$ and start at $c_x$,
respectively, since the former row walks exactly one turn. Also
$h\equiv xb\pmod d$, so $h$ has the parity of $xb$. Write $-1$ for
$N-1$. The complete list is

| Case | Last column of first interval | First column of second interval |
|---|---|---|
| $b$ even | $-1$ | $0$ |
| $b$ odd, $x$ even | $-1$ | $1$ |
| $b$ odd, $x$ odd | $0$ | $0$ |

In the first two cases both pieces have even size. The intervals are
adjacent or separated by column zero. In the third case both pieces
have odd size and the intervals share just column zero. There is no
overlap around the other way, since the sum of lengths plus at most
one intervening column is at most $d+5=2k+3\le N$. Consequently the
hub misses exactly the intended $d$ interior columns. No split block
is in the changed layer.

**Whole blocks in the changed layer.** Suppose $b$ is odd. The interval
of block zero is $1,\ldots,2k$. For the last block, let $r$ be the size
of the last part's starting piece, or zero if it starts at a boundary.
Since the whole blocks of this part are taken in reverse, the interval
of the last block begins at

$$
c_{a-1}+\begin{cases}r+2&r>0,\\0&r=0.\end{cases}
$$

If $c_{a-1}=0$, the part starts at the odd position $(a-1)b$ (positions
counted from zero), so $1\le r\le d-1$. If $c_{a-1}=1$, then $r$ is
even and at most $d-2$. In either case the interval begins between
$1$ and $2k-1$ and ends at most at $4k-2\le N-2$. Both intervals
therefore remain intact when zero moves.

## 5. Placing the pairs

For a hub, the columns still needed in other layers are the interiors
of its intervals. Pair them consecutively within each interior if the
sizes are even. For two odd pieces, remove the last column of the first
interior and the first column of the second interior. By the table these
are $N-1$ and $1$. Use them together as a pair in layer zero, and pair
the rest consecutively within each interior. The hub thus has $d/2=k-1$
pairs, one per other layer.

It remains to assign ordinary consecutive pairs to available layers.
If all available layers use the usual order, assign them arbitrarily.
Otherwise $b$ is odd and layer zero is available. Every usual gap lost
in layer zero is one of

$$
(N-1,0),\quad(0,1),\quad(N-2,N-1).
$$

(Only the last two are in fact lost, see note 1 at the end; the
argument does not need this.)

* A hub still needing a pair there has $k-1\ge3$ disjoint ordinary
  pairs. At most two are lost, as the first two lost gaps both contain
  zero.
* An extra row still needing a pair there is neither the first nor the
  last row. Its walk takes exactly one turn. It has at least two pairs
  by Section 3, and none contains zero. Indeed, if $x$ is odd the part
  starts strictly inside a block at $xb$ and its first interval starts
  at zero. If $x$ is even the part ends strictly inside a block at
  $(x+1)b$ and its last interval ends at zero. Thus at most one pair
  is lost.

Give a surviving pair to layer zero and distribute the others arbitrarily.
Multiple rows can use the same gap by Section 2.

We now have all $N$ neighbours of each hub exactly once and all $N$
neighbours of each extra row, with the $s$ repeats confined to the last
row. As a check, before deletions a layer has $2(N-d)$ edges at its own
hubs, $2(2k-2)$ at other hubs and $2a+2d$ at extra rows. The sum is
$2(m+N-2)$ as required. This completes the construction for $a\ge2$.

## 6. One extra row

Suppose $a=1$. Now $N=k(2d+2)$. Give each layer its own group of
$2d+2$ columns, partitioning all columns. In a layer with hubs $P,Q$
write its group as two columns $u,v$ and two sets $L,R$ of size $d$.
Write $X$ for the only extra row.

Draw three paths of length two from $u$ to $v$ through $P,X,Q$ in that
cyclic order. This gives three quadrangular faces. In the face for
$P,X$ insert the columns of $L$, each joined to $P,X$. Similarly insert
$R$ between $X,Q$, and all columns outside the group between $Q,P$.
Each insertion is a family of parallel paths. Now $X$ gets exactly the
group, $P$ misses $R$ and $Q$ misses $L$.

Partition each $L$ and $R$ into $k-1$ pairs, one per other layer.
In each layer order the columns between $Q,P$ with all these pairs
from the other groups consecutive. For each foreign hub insert it
between the two columns of its designated pair, in the quadrangle
they bound with $Q,P$. This restores exactly the missing edges.

In all cases deleting surplus edges and columns gives the required
partition. The lower bound forces equality. $\square$

## 7. Worked example and checks

For $K_{19,29}$ we have $k=6$, $d=10$, $a=7$, $b=17$, $s=1$.
There are twelve blocks of ten units. The first six parts have length
17 and the last part has length 18. Layer zero takes blocks 0 and 11,
with intervals $1,\ldots,12$ and $11,\ldots,22$ in opposite hemispheres.
The following two splits illustrate why the starting column alternates.

| Block | Sizes | First interval | Second interval |
|---|---|---|---|
| 1 | 7 and 3 | $21,\ldots,28,0$ | $0,1,2,3,4$ |
| 3 | 4 and 6 | $23,\ldots,28$ | $1,\ldots,8$ |

In block 1 the hub misses $22,\ldots,28$ and $1,2,3$. It gets
$(28,1)$ in layer zero and $(22,23),(24,25),(26,27),(2,3)$ in the four
other layers outside its own. Blocks 5 and 8 also use $(28,1)$ in
layer zero. In block 3 the interiors $24,\ldots,27$ and $2,\ldots,7$
can be paired in place. The single surplus edge comes from the walk of
$X_6$, which starts at 1 and takes 30 columns, ending at 1 again.

[construct.py](generator/construct.py) takes $m,n$ in either order. Each JSON
line gives one layer. The list at index $v$ gives the cyclic order
around vertex $v$, possibly empty. For the input order, the first part
uses labels $0,\ldots,m-1$ and the second uses $m,\ldots,m+n-1$.
Internally the columns start at zero as in the proof. In a hemisphere
the hub and the fan centres see columns in circle order, reversed in
the opposite hemisphere. At a shared endpoint the hub separates the
incident fans. Paths along a gap occur in opposite orders at its ends.

[verify.py](generator/verify.py) checks simplicity, both directions of every
edge, exact coverage and the number of layers. It traces the directed
face walks of the rotations. After ignoring isolated vertices it
requires $V-E+F=2C$ for $C$ components. This works since each component
gives a connected orientable surface by thickening the vertices and
edges in rotation order and capping the boundary walks. The genera
are nonnegative so their sum vanishes exactly when all vanish.

[direct.py](generator/direct.py) uses only the unordered neighbourhoods on the
first side. It subtracts these edges from a fresh complete bipartite
graph and calls NetworkX's planarity test on every layer. The checkers
are separate from the construction and from each other.

Run from the directory [`generator/`](generator/) with Python 3.10 or later, assertions enabled.
Only the direct test needs NetworkX (tested with 3.7).

```sh
python construct.py 41 55 | python verify.py 41 55
python construct.py 41 55 | python direct.py 41 55
python test.py small 60
python test.py boundary 100
python test.py exceptions 200
python test.py small 20 --direct
python test.py exceptions 100 --direct
```

[test.py](generator/test.py) uses all ordered inputs up to the indicated maximum
on both sides for `small`. For `boundary` it takes each smaller side $m$
through the limit and each positive $k<m/2$, using
$n=\lfloor 2k(m-2)/(m-2k)\rfloor$ when $n\ge m$. The `exceptions`
range restricts this to odd $m,n$. The ranges overlap.

The five sweeps above passed on 12 December 2026 with the programs in
[`generator/`](generator/). They test finite instances of the claim.

| Check | Range | Inputs | Layers | Edges |
|---|---|---:|---:|---:|
| Face walks | small 60 | 3,599 | 25,061 | 3,348,899 |
| Face walks | boundary 100 | 1,200 | 30,600 | 46,261,803 |
| Face walks | exceptions 200 | 1,029 | 51,154 | 103,468,339 |
| NetworkX | small 20 | 399 | 1,145 | 44,099 |
| NetworkX | exceptions 100 | 221 | 5,487 | 4,513,445 |

The 1,029 exceptional pairs include 56 with just one spare edge, 38
with $a=5$ and 30 with $n-m=12$. Both checkers give twelve layers
on $K_{41,55}$, which has just one spare edge.

## 8. The Lean proof

The whole claim is checked in Lean: `theorem result : Claim` in [Proof.lean](Proof.lean),
with `Claim` defined in [Statement.lean](Statement.lean). The checker's output is quoted on
[the page of this result](README.md#machine-check). This section, by the author, says how
the Lean proof relates to Sections 1 to 6 and where it varies the construction.

[Statement.lean](Statement.lean) identifies edges with pairs in
$\mathrm{Fin}(m)\times\mathrm{Fin}(n)$. A colouring assigns each edge
to exactly one layer. Unused colours are allowed. Each colour class must
have its own drawing in $\mathbb R^2$, with all $m+n$ vertices distinct
and with continuous injective arcs on $[0,1]$. Arc interiors avoid every
vertex and all other arc interiors. Thus isolated vertices are included.
The two conjuncts of `Claim` give attainment and minimality.
[Proof.lean](Proof.lean) also checks the ceiling arithmetic and handles
transposition by reversing the parameter of each arc.

### Upper bound

[Upper.lean](Upper.lean) gives each layer an order on the vertices and
assigns each edge to one of two pages. On either page no two edges
have alternating endpoints. [Layout.lean](Layout.lean) defines the
condition and [Book.lean](Book.lean) selects one occurrence per edge,
discarding the added columns. [Geometric.lean](Geometric.lean) places
the vertices on the horizontal axis in this order. For endpoints $a,b$
the two pages use $y=\pm(x-a)(b-x)$ with $x$ varying linearly from
$a$ to $b$. [Curves.lean](Curves.lean) proves that the arcs meet only
as allowed. On the same page, nested intervals give strictly ordered
heights on their common interior unless both endpoints agree.

For two rows per layer the pages separate the rows. For one extra row
[Theta.lean](Theta.lean) and [OneExtra.lean](OneExtra.lean) use the
order $P,L,X,R,Q,u,T,v$ in the notation of Section 6, with $T$ the
columns outside the group. The foreign hubs go in the gaps of $T$.

For at least two extra rows, [Assembly.lean](Assembly.lean) proves the
cover specified in [Fans.lean](Fans.lean). The main steps are as follows.

* `Parameters`, `Cuts` and `Schedule` give the padded size, the block
  intersections and the distinct layers for each row.
* `Walk` and `Neighbours` locate the intervals. Lean counts the first and
  last blocks touched as end pieces even when they are whole. Except on
  the final row, it takes the first piece, the intermediate blocks, the
  pairs and the last piece in that order. The final row starts at zero
  and takes its first piece, the last block, the intermediate blocks and
  the pairs. This variant keeps the last block clear of the moved column
  and gives the same coverage required in Sections 4 and 5.
* `Pairs`, `Single` and `Split` distribute the outstanding pairs. On an
  odd split, the gap from $N-1$ to $1$ goes to layer zero.
* `Circle`, `Slots`, `Spokes` and `Realize` convert the cover to two
  pages. Each gap has room for centres on one page, then rows using
  the two-edge path, then centres on the other page. Each path uses
  one edge on each page. This allows many rows to use the same gap.

### Lower bound

[Euler.lean](Euler.lean) proves the bipartite edge bound directly from
the drawing predicate. It applies to arbitrary layers, including
disconnected ones. The following argument explains the reduction.

1. [Stars.lean](Stars.lean) splits every arc in half. The first halves
   incident with a row form its star, and the second halves form the
   column stars. Include the vertices themselves. Two half-arcs from
   different stars can meet only at the midpoint of their common edge.
2. [Tiles.lean](Tiles.lean) covers the compact pieces by a finite grid
   of overlapping open squares. A positive minimum separation for the
   finitely many disjoint pairs lets us make the squares small enough
   that no square meets both members of such a pair. The squares
   containing a single point are connected by horizontal and vertical
   grid steps. An open-cover argument gives the same property for the
   squares hitting a connected arc.
3. Keep all the squares of each column star. For each row, remove all
   column squares from its star and retain the component containing
   its vertex. Each first half-arc reaches its own column and avoids
   all other columns. Hence some grid edge joins the two retained
   regions, by [Regions.lean](Regions.lean). This exhibits the original
   graph as a grid minor.
4. [Grid.lean](Grid.lean) and [Dual.lean](Dual.lean) give each oriented
   grid edge two face labels. There are $F$ labels, counting the
   exterior, with $E+2\le V+F$. Taking differences of arbitrary integer
   face values gives a circulation, since the four contributions around
   each square telescope. Only constant face values give zero on every
   edge. Deleting an edge identifies its two labels. Contracting a
   nonloop preserves the labels and reduces both $V$ and $E$ by one.
   A circulation cannot be supported on a single nonloop, so the
   constant-value property survives contraction. [Minor.lean](Minor.lean)
   contracts until each marked region is a single vertex and the grid
   has no unmarked vertices. Surplus edges can then be deleted.
5. [Faces.lean](Faces.lean) tests each face label by giving it value
   one and all others value zero. If $F\ge2$, each resulting circulation
   has nonempty support with no degree-one vertex. In a simple bipartite
   graph this requires at least four edges. Each edge occurs in at most
   two supports, giving $4F\le2E$. Together the inequalities yield
   $E\le2(V-2)$. For $F\le1$ the first inequality suffices when $V\ge3$.
   Summing over the layers proves minimality.

## Statements taken from the literature

One statement only, used for the lower bound in Section 1.

* **Euler's formula for planar bipartite graphs.** A simple planar bipartite graph with
  $v\ge3$ vertices has at most $2v-4$ edges. This is a textbook consequence of Euler's
  formula (every face of a bipartite plane graph with at least two edges has at least four
  sides); see for instance D. B. West, *Introduction to Graph Theory*, 2nd ed., Section 6.1,
  where it is stated for triangle-free simple planar graphs. A textbook fact, classical.

The upper bound uses nothing from the literature: the construction of Sections 1 to 6
covers every pair, the pairs of Beineke, Harary and Moon (1964) included.

The Lean proof (Section 8) does not take Euler's bound from the literature either: it
proves it, for drawings by continuous curves, in the file `Euler.lean` and the files that
file imports.

## Notes added in review

1. *Section 5, the gaps lost in layer zero.* In the changed order $1,2,\ldots,N-2,0,N-1$
   the pairs of neighbours are $(j,j+1)$ for $1\le j\le N-3$, then $(N-2,0)$, $(0,N-1)$ and
   $(N-1,1)$. So of the three usual gaps named in Section 5 only $(0,1)$ and $(N-2,N-1)$
   are lost; $(N-1,0)$ survives. The argument counts it as lost, which is safe: it only
   uses that every lost gap is among the three.
2. *Section 3.* Two blocks of the same layer differ by exactly $k$ when $b$ is even, and by
   $k-1$ or $2k-1$ when $b$ is odd. A part touches consecutive blocks, at most $k$ of them
   in the first case and at most $k-2$ in the second, so it never touches two blocks of
   one layer. Both tables are partitions of the $2k$ blocks into $k$ pairs.
3. *Section 4, why the earlier row of a split walks exactly once round.* A split block lies
   at a boundary between the parts of $X_{x-1}$ and $X_x$; the earlier row $X_{x-1}$ is
   never the last row, so its walk has exactly $N$ columns and its last run ends at
   $c_{x-1}-1$.
4. *The size $K_{1,1}$.* The claim leaves out $m=n=1$, where the formula divides by zero;
   the graph is a single edge and has thickness $1$.
5. *The repeated edges.* The last row meets $s$ columns twice, in different layers. Either
   copy of such an edge may be deleted; a subgraph of a planar graph is planar.
6. *A small case by hand.* For $K_{13,17}$ ($k=4$, $a=5$, $b=9$, $s=3$, the special case
   $k=4$ of Section 3) the review wrote out all four layers from the text: 56 edges each,
   three repeats on the last row, the pair $(16,1)$ used in layer zero by the hubs of
   blocks 1 and 4.

## Changes made for this page

The text above is the author's, with these changes.

* The opening paragraph (which called the text a candidate awaiting review) is replaced by
  the note "About this text".
* The reference to a file of working notes in the paragraph after the claim now points to
  the page of this result.
* Section 3: "where the two blocks of a layer differ by exactly $k$" is added after
  "This suffices for even $b$".
* Section 5: "The only usual gaps lost in layer zero are" now reads "Every usual gap lost
  in layer zero is one of", and the sentence in brackets after the display is added (see
  note 1 above).
* Section 7: the links and the commands point to the folder `generator/`, where the
  author's four programs are kept unchanged; an internal version label is removed.
* Section 8 is the author's guide to the Lean proof, added when the Lean version was
  finished. Its opening paragraphs, which recorded runs of the checker in the repository
  where the work was done, are replaced by a pointer to the checker's output on the page
  of this result.
* The three sections after Section 8 are added.
