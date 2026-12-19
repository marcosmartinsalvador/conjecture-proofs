# White's conjecture on the orientable genus of complete tripartite graphs

> **About this text.** This is the proof as its author, OpenAI's GPT-6.3 Astra, wrote it,
> with the corrections of the review made with Claude. Every change to the author's
> wording is listed at the end, under "Changes made for this page"; the last three
> sections (Appendix A, "Statements taken from the literature", "Notes added in review")
> were added in review. It is a written proof, not machine-checked as a whole (a large part
> is, since 18 December 2026: see the next paragraph), and no mathematician has read it. The finite data it uses (tables, starting
> maps, 28 small embeddings) are in the program files in [`generator/`](generator/),
> named where they are used; those files are part of the proof.
>
> **Partly machine-checked since 18 December 2026.** A large part of this text is also
> proved in Lean: the lower bound, for all sizes, and the upper bound whenever $n$ is odd
> (sections 2 to 5, 7 and 8, partly by other constructions), except for $n=1$ with $m$ even,
> $m\ge4$ and $l\equiv2\pmod 4$. See [`Statement.lean`](Statement.lean) and
> [how it was checked](README.md#how-it-was-checked). **The cases with $n$ even (sections 9
> to 12) and those exceptions are not in Lean**; for them this text is the proof. The paragraph below on why there is no Lean check is the author's and
> describes the state before that.

**Theorem (White's conjecture).** For all integers $l\ge m\ge n\ge1$,
$$\gamma(K_{l,m,n})=W(l,m,n)=\left\lceil (l-2)(m+n-2)/4\right\rceil.$$

The lower bound is classical. For the upper bound we give explicit
families of rotations, finite starting maps and extensions by diamond
sum. The following table locates the construction for each pair.

| Smaller parts | Sections |
|---|---|
| Both odd | 2–6 |
| Even $m$, odd $n$ | 7–8, using Kurauskas for the even singleton starts |
| Odd $m$, $n\equiv2\pmod4$ | 9 and 11 |
| Odd $m$, $4\mid n$ | 10 and 11 |
| Both even | 12 |

Several of these families were already known or announced. The page of this result
lists them: see [Is it new?](README.md#is-it-new).

This is a written argument with executable rotation systems. There is no
Lean check. Formalizing the orientable embedding theorem for rotations,
the local surgeries and the constructions would require substantial
additional infrastructure: Lean's library Mathlib has no embeddings of graphs in
surfaces. All finite data needed below are in [`generator/`](generator/).

## 1. What to construct

Write $s=m+n$. Use $l$ **rows** as one vertex class $A$, and $s$ **symbols**
as the other side $S=B\cup C$ of $K_{l,s}$, with sizes $m,n$ respectively.
A row is the cyclic order of all symbols around that vertex. We use the
standard orientable rotation convention. At each vertex follow the incoming
neighbor by its cyclic successor. The resulting directed facial walks give a
cellular embedding, by gluing a disc along each walk with opposite directions
on the two sides of each edge. A single cyclic order at each vertex gives a
disc neighborhood. The graph is connected, and $2-2g=V-E+F$.

Deleting the $BC$ edges and applying Ringel's bipartite genus theorem gives
the lower bound $W$. We need an upper bound. For odd $m,n$ we first construct $l=m$ and
$l=m+1$. Every further increase by two follows by the **diamond sum** with
a quadrangular $K_{4,s}$ at a row. Its cost is $(s-2)/2$, exactly the increase
in $W$ since $s$ is even.

Here and below the diamond sum deletes the centers of two embedded stars of
equal degree and identifies their neighbors in reverse cyclic order. Take a
thin disc around each star, with the neighbors on its boundary and all their
other edges outside. Glue the complements along these circles reversing
boundary orientation. This gives an orientable surface of the sum of the
genera. At an identified vertex concatenate the two lists cut at the
deleted centers. The graphs we glue have no overlapping edges after deletion.
For the two-row extension the function extend in rotations.py keeps row $X$,
adds a copy $I$ and reverse copy $J$, and replaces $X$ at successive symbols
of $X$ alternately by $I,J,X$ and $X,J,I$. This is the sum with the usual
alternating rotations of $K_{4,s}$ (two copies of the symbol list and two
reversals, with the four row names in alternating forward and reverse order
at successive symbols). Tracing gives only quadrangles in that auxiliary map.

### Pairing transitions

A **step** $u\to v$ in row $r$ stands for the path $u,r,v$. Pair all steps
with reverse steps, keeping track of occurrences. A pair with $v\to u$ in
row $t$ gives the quadrangle $u,r,v,t$. Thus at $v$ the successor of $r$
must be $t$, and at $u$ that of $t$ must be $r$. These prescriptions define
a permutation at each symbol, called its link here. For tracing links we
often follow its **inverse**. From the visit in a row take the outgoing step
and go to the row of its reverse, arriving at the same symbol.

We require at least one pair on every $bc$ with $b\in B,c\in C$. We may
then put the diagonal $bc$ in one such square. At its ends this just
subdivides one arrow of each link. The diagonals add $mn$ edges and $mn$
faces. With all links single cycles we get
$$V=l+s,\qquad E=ls+mn,\qquad F=ls/2+mn,$$
so $g=(l-2)(s-2)/4$.

We also use a system with exactly **one** link in two cycles. If the
unrounded bound is half-integral this suffices. First draw the diagonals,
treating the two cycles as separate vertices. Concatenate the two cycles,
i.e. interchange two successors, one from each. The affected facial walks
are distinct since every square or triangle visits the given symbol at
most once. They join into one. This produces a rotation of the required
graph with one fewer face than the display, hence exactly the ceiling. For
the step from $m$ to $m+1$ we will instead repair this link while adding
the row, before drawing any diagonals.

### How to read the replacement tables

A useful way to track the inverse link at a fixed symbol is to give
each visit an entrance (the row step ending there) and an exit (the
step beginning there). Join the entrance to the exit within the row.
From each exit draw the arrow to the entrance paired with it. For
a triple of steps bounding a hexagon the arrow instead goes to the
preceding step of the triple. Following these two kinds of connections
alternately gives exactly the inverse link.

When changing rows, keep the arrows belonging to old pairs, identified
by **occurrence** even when the row containing a step changes. Cut the
diagram at all these arrows. The remaining connections in the changed
part should give disjoint paths from the old entrances to the old exits.
It suffices to check their endpoints and that they use every visit once.
If the endpoint correspondence stays the same, gluing back the retained
arrows recovers the old cycles with the paths substituted. If two exits
are interchanged, gluing back swaps successors at the corresponding
places, joining two cycles when those places were separated. When a
triple is removed, compare with the paths obtained by making the same
cuts in the old diagram, leaving the three triple arrows in place.
This accounts for tables in which a path starts and ends with different
old row names even without a switch.

In all applications with one triple and otherwise pairs, the number
of faces before diagonals or joining a split is $(ls-3)/2+1$.
Thus the genus after adding diagonals is
$$ (l-2)(s-2)/4 + T/4 + B'/2, $$
where $T$ is 1 if there is a triple and 0 otherwise, and $B'$ counts
the split joined as above (0 or 1). In particular we need only count
these two corrections when taking ceilings.

## 2. A translated system of m rows

In Sections 2–6 both smaller parts are odd. For now $n\ge3$. Put $B=\mathbb Z/m$, $h=(m-1)/2$, $k=(m-n)/2$. First
suppose $k\ne1$, so $0\le k\le h-1$. Use the cyclic list
$$P=(0,1,\ldots,h,\ m-1,m-2,\ldots,h+1).$$
Number steps by their tails' **positions** starting at zero. There are $h$
steps of size $+1$, a jump of size $h$, then $h-1$ steps of size $-1$ and
a closing jump of size $h$. Row $r$ uses $P+r$. Leave steps at positions
$$1,\ldots,k\qquad\text{and}\qquad h+1,\ldots,h+k$$
bare. At every other position insert a different symbol of $C$ between
tail and head, using the same assignments in all rows. There are exactly
$n$ such marks. Each row visits every symbol once.

For a fixed mark $c$ of step size $d$, the paths through it are exactly
$b,c,b+d$ for all $b$. Pair the two orientations of each $bc$. The
inverse link at $c$ moves between these paths by addition of $d$, a unit
modulo $m$, so it is one cycle. For bare steps match the $j$th positive
position to the $j$th negative position, for each undirected edge
$\{b,b+1\}$, $1\le j\le k$.

At any fixed $b$, label visits by their positions in $P$. Translation
gives one visit for each position. The inverse link sends position $i$
to the next position after its partner, where a marked position partners
itself and bare positions partner as just specified. Indeed the outgoing
step must match a step ending at $b$. Suppressing all marked positions
when $k>0$ leaves the permutation
$$j\longmapsto j+k+1 \pmod {2k}$$
on the bare positions in cyclic order. There are no cycles lost in
suppression, since a marked position simply advances one place. For $k=0$
the link is the original cyclic shift. Thus even $k$ gives one cycle,
and odd $k$ gives two cycles distinguished by the parity of the
**index in the cyclic list of bare positions**.

For odd $k\ge3$, take the matching
$$(3,4),(5,6),\ldots,(m-2,m-1),(0,1)$$
of consecutive residues omitting 2. On each matched edge interchange the
partners of the first **two** positive bare positions. At the tail this
interchanges images of two visits in opposite cycles. At the head it
interchanges images of the corresponding two negative positions, also
in opposite cycles. Each operation therefore joins the two cycles at
both ends. The matching leaves only 2 split. At 2 the rows $X=0,Y=1$
visit in positions 2 and 1, in different cycles.

For odd $k$ the unrounded genus at $l=m$ is half-integral ($s\equiv0$
modulo four), so Section 1 applies. Importantly, the two rows have the
following pattern, with local symbol names used only in this display and
Section 4. Local $0,1,2,3$ mean respectively residue 0, the first mark,
residue 1, residue 2. Local 7 is the closing mark. Name the last two
symbols before 7 in $X$ by 5 and 6.
$$X=(7,0,1,2,3,[4],5,6),\qquad Y=(7,2,1,3,\ldots).$$
Here $[4]$ is the entire intervening list of $s-7\equiv1\bmod4$ symbols.
It is nonempty. The split is at local 3.

## 3. The narrow gap m − n = 2

Here there is only one bare pair, so the partner switch is unavailable.
For $m=5,7,9$ use the six complete rotation certificates in Section 5.
For odd $m\ge11$ use the same $P$ with the turning position changed to
$h=(m-3)/2$. Both jumps now have size $(m+1)/2$, still a unit. The
positive run has one bare step, position 1 as before. There are at least
five negative steps. Give the first five negative positions a variable
assignment of four distinct marks and a bare step. Leave every other
step marked as in Section 2.

Use the cyclic word $T$ of length $m$, indexed from zero, whose entries
are permutations of the digits $0,\ldots,4$. The word is

    31204 14203 13204 14203 42301 12304 43102 (31204 41203)^((m-7)/2)

For a negative step from $u$ to $u-1$ in slot $i$ (numbered 0 through
4), use digit $T_{3-u}[i]$. Zero means bare. The other digits name the
four marks. For fixed $u$ all five digits occur, so every mark has all
the paths $u,c,u-1$ and the remaining step pairs with the positive bare
step on that edge. The possible strings along a **row** are
$T_j[0]T_{j+1}[1]\cdots T_{j+4}[4]$. They are

    12304  13204  14302  31204  34201  41203  42103

as one checks by sliding along the word. The alternating tail has length
at least four. Windows meeting its beginning or end need at most four
tail entries, and windows inside it give the two alternating possibilities.
Thus every row uses each mark once.

Here is the link check at $u$. Put $x=T_{2-u}$ (incoming), $y=T_{3-u}$
(outgoing). First treat the two bare positions as if separately marked,
one in each direction. Suppress everything except the five negative
slots and one position 5 representing the intervening run, which
includes the positive bare position. The inverse link is then
$$i\mapsto 1+x^{-1}(y[i])\quad(0\le i<5),\qquad 5\mapsto0,$$
using zero-based positions for $x^{-1}$. Now pair the two bare positions
to each other. This swaps the outgoing images at the positive bare
position and slot 3, since zero is always in slot 3. The cycles **before**
that swap are below. Parentheses list cycles, with digits denoting positions.

    x      y      cycles
    12304  43102  (05)(1342)
    13204  14203  (015)(234)
    14203  13204  (015)(234)
    14203  42301  (025)(134)
    31204  14203  (023415)
    31204  41203  (05)(1234)
    41203  31204  (05)(1234)
    42301  12304  (05)(1234)
    43102  31204  (025)(134)

Only $31204,14203$, at $u=2$, gives a single cycle before the swap.
All others have 5 and 3 in different cycles. Thus after the swap only
2 is split. There the old arrow from the positive bare position 1
to its successor 2 in the full list has been cut, so these two visits
lie in opposite cycles. The same $X,Y$ pattern holds as in Section 2.

## 4. One more row

For even $k$, $s\equiv2\bmod4$, so the ordinary diamond sum with a
quadrangular $K_{3,s}$ suffices. For odd $k$ that graph would cost an
extra half relative to its unrounded bound, on top of the half already
paid at $l=m$. We instead operate on the system with the split link.
The following replacement is the key step.

First let $[4]$ consist of one letter. Rewrite the two lists and add $W$.

    old X    7 0 1 2 3 4 5 6      new X    0 1 7 2 5 6 3 4
    old Y    7 2 1 3 ...          new Y    7 1 2 3 ...
                                  new W    7 0 4 5 2 1 3 6

Read cyclically, with the rest of $Y$ unchanged. Keep every old step
with its old mate, moving the occurrence as follows.

    old row    steps                      new rows in that order
    X          70 01 12 23 34 45 56 67    W X Y Y X W X W
    Y          72 21 13                   X W W
    Y          all others                 Y

The new pairs are $04/40$, $17/71$, $25/52$, $36/63$. For the link
check, start at an old incoming step and follow the inverse link through
the new pairs until reaching an old outgoing step. The table gives
the rows visited, then the old owner of that outgoing step. Only the
changed segment of $Y$ is included.

    symbol    enter from old X    enter from old Y
    0         WX -> X
    1         XY -> X             W  -> Y
    2         Y  -> X             XW -> Y
    3         Y  -> Y             WX -> X
    4         XW -> X
    5         WX -> X
    6         XW -> X
    7         W  -> X             YX -> Y

These paths partition the affected visits, leaving no extra cycle. This
is a subdivision of the old inverse links everywhere except 3, where
the two exits are interchanged. Since the visits there belonged to
different cycles, this joins them.

### Expanding a letter

The following substitution explains the brackets and also constructs
the even-$k$ extension directly. A letter $a$ stands for an interval
of the old row. It occurs in two new lists $I,J$ with old entry in
$I$, old exit in $J$ and a matched pair going from $a$ to some $z$
in $I$ and from $z$ to $a$ in $J$. To lengthen the interval by four,
replace the single visit in each list as follows.

    old interval     a b c d e
    in I             a d e b c
    in J             c d a b e

The pair with $z$ is now at $c$. The old interval steps $ab,bc,cd,de$
occur in $J,I,J,I$ and retain their old mates. Pair $ad/da$ and $eb/be$.
At each of $a,b,c,d,e$ the old entry reaches the old exit through both
visits, respectively $IJ,JI,IJ,JI,IJ$. The position of $e$ again has
entry in $I$, exit in $J$, and a reverse pair with $b$. Iteration therefore
works for every length $1\bmod4$. All letters of the interval are distinct,
and in each active row the rest of the list is disjoint from the interval.
Visits to the same letters in other rows stay in place.

Apply this to 4, with $I=X,J=W,z=0$. Precisely the required $s-7$ symbols
fit. In the table $34$ then enters the first letter, $45$ leaves the
last, and the pair with 0 uses the letter $c$ of the first expansion
(or 4 itself for a single letter).

For the even-$k$ case split the old row as $(z,[a])$ with $s-1$ letters
in the bracket. Start with two copies of $(z,a)$, assign the old $za$ to
the first and $az$ to the second, and match the remaining $az/za$. Expand
$a$ as above. At $z$ the two visits also form a single path (second to
first). This accounts for the non-split branch of add_one.

No old diagonal opportunity has been lost, since each old pair survives.
For odd $k$ this yields single links now with even $l=m+1$. For either
parity the unrounded genus is integral at $m+1$ and the counts in
Section 1 finish the construction.

## 5. Finite starting maps

For the three excluded values in Section 3, [seeds.json](generator/seeds.json)
contains the following six complete rotation systems. The key is the
pair $l,m$ and $n=m-2$. Lists are indexed from 0, with $B,C,A$ numbered
in that order. The face counts are reproducible by the elementary
algorithm below.

| $l$ | $m$ | $n$ | $V$ | $E$ | $F$ | $g$ |
|---:|---:|---:|---:|---:|---:|---:|
|5|5|3|13|55|34|5|
|6|5|3|14|63|39|6|
|7|7|5|19|119|76|13|
|8|7|5|20|131|83|15|
|9|9|7|25|207|134|25|
|10|9|7|26|223|143|28|

Check each list contains exactly the vertices in the other parts,
once each. Form every ordered adjacent pair $(u,v)$ and cross it off
as it is visited, advancing to $(v,w)$ where $w$ follows $u$ in list
$v$. Count a face each time a fresh walk returns to its starting dart.
The check function uses just the final lists. Section 1 extends each
map in increments of two. This finishes $n\ge3$.

## 6. Turning a part of size three into a singleton

For $n=1,m\ge5$ again take $l=m$ or $m+1$. Start with
$K_{l-2,m-2,3}$, whose symbol count is still $s=m+1$. Call its three
special symbols $p,q,r$. We need a row where they are pairwise
nonconsecutive. In Sections 2–4 an untouched row exists (at most two
old rows changed), and marks there always have a residue between them.
For the two seeds with $(m-2,3)=(5,3)$, take row vertex 8 for $l-2=5$
and 9 for $l-2=6$ in the numbering of Section 5.

The three intervening gaps count the ordinary symbols in that row.
Their sum $s-3$ is odd. Start at a special symbol so the last gap is
odd, and name the special symbols in order $p,q,r$. The first two gaps
are then both odd or both even. Delete all edges from $q,r$ to the
ordinary symbols. This costs no genus. It remains to add $pq,pr$ and
two rows. The new middle part will consist of the ordinary symbols
together with $q,r$.

Use an auxiliary embedding of $K_{4,s}$ with the two edges $pq,pr$
added. At a distinguished row the special symbols must have exactly the
prescribed spacing in **reverse** order. To see that this exists, start
with the two small rotations CAPS in [rotations.py](generator/rotations.py).
For $t=6,8$ they are $K_{4,t}$ on symbols $0,\ldots,t-1$ and four rows,
plus edges from $0$ to $d,2d$ for $d=t/2-1$. The last row is in reverse
numerical order. The same face check as in Section 5 gives respectively
$(V,E,F)=(10,26,14),(12,34,18)$, hence genera 2 and 3. In forward order
the three gaps are $(1,1,1)$ and $(2,2,1)$. Choose the appropriate parity.
Within any gap, a diamond sum at an ordinary symbol with a quadrangular
$K_{4,4}$ replaces it by three consecutive symbols in the distinguished
row and adds one handle. Thus all required gap sizes are possible, at
genus $(s-2)/2$.

Now perform the diamond sum at the chosen and distinguished rows.
Align $0,d,2d$ with $p,q,r$ and the ordinary symbols in the gaps by
reversed order. Both desired edges are supplied, with no duplicates.
The genus is at most
$$W(l-2,m-2,3)+(s-2)/2=W(l,m,1).$$
The deletion and relabeling in single implement exactly this operation.

For $m=1$ the graph is a family of length-two paths with common endpoints
plus the edge between them, hence planar. For $m=3$ take the four
translates of $(0,1,3,2)$ modulo four. Pair steps at position 0 with
their reverses at position 2 and those at position 1 with their reverses
at position 3. The inverse link on positions advances by 3. All symbol
pairs occur, so draw the three diagonals incident to symbol 3. This gives
genus one for $l=4$ and deleting one row gives the bound for $l=3$.
The two-row extension again finishes. This proves the odd-pair
case.

## 7. Even middle part and the whole singleton problem

### An auxiliary map with an even number of rows

Suppose $m=2h\equiv2\bmod4$ and $3\le n\le m-5$ is odd. Then $h\ge5$
is odd. Write $j=(m-n-3)/2$, so $1\le j\le h-3$. As in Section 2 take
all translates of a cyclic list on $\mathbb Z/m$, now
$$P=(0,1,\ldots,h-1,\ h+1,\ 2h-1,2h-2,\ldots,h+2,\ h).$$
Its steps in order are $h-1$ copies of $+1$, then $+2$, then $h-2$,
then $h-3$ copies of $-1$, then $-2$ and finally $h$.

Leave the last $j$ positive unit steps and the first $j$ negative
unit steps bare, and also the steps $+2,-2,h$. Insert a distinct mark
in each of the remaining $n$ slots. All marked steps are units, since
$\gcd(h-2,2h)=\gcd(h-2,4)=1$. Match the unit steps as in Section 2,
and match $+2$ with $-2$ in the same way. Match the last step with
the last step of the row translated by $h$. At a symbol in $B$ this
last position leads to its ordinary successor in the inverse link,
exactly as a marked position would.

Suppress the positions that simply advance. The remaining positions are
two lists of size $j+1$. Match entry $i$ to entry $i$ counting forward
in each list, with $+2$ and $-2$ last. So if $j+1$
is even, all the links are single cycles. If $j+1$ is odd then $j\ge2$.
Switch the partners at the first two bare positive unit positions along
the perfect matching $(0,1),(2,3),\ldots,(m-2,m-1)$. The argument of
Section 2 joins both cycles at every symbol of $B$. This gives the desired
map with $l=m$, and the three-mark case has all marks separated in every
row. For $(m,n)=(6,3)$ use SEED_663 in rotations.py. It has 15 vertices,
72 edges and 45 faces, genus 7, and its first row has separated marks.

For $n=m-1$ and $n=m-3$, $h$ odd and $h\ge5$, there is a simpler
translated list. Use respectively
$$
(0,h-2,h-1,1,\ldots,h-3,2h-1,2h-2,\ldots,h)
$$
and
$$
(0,h-2,h-3,\ldots,1,h+1,h+2,\ldots,2h-1,h-1,h).
$$
The first visits the intervals $[1,h-3]$ and $[h,2h-1]$ in opposite
directions. Its only half-turn is the closing step. The second has
three half-turns, from $1,2h-1,h$ respectively. All other differences
in either list are among $\pm1,\pm(h-2)$, hence units. Mark all those
positions. Match each half-turn to its reverse **in the same position**
of the row translated by $h$. Even where three pairs use the same
two symbols these are distinct occurrences. The inverse link on
positions now advances one place everywhere. The mark links are single
cycles by the unit condition.

The remaining starting map $K_{6,6,5}$ uses SEED_ROWS_65 in rotations.py.
These are the six rows on eleven symbols, with the first six symbols
in $B$. Each directed step occurs once on the edges of $K_{6,5}$ and
the three pairs $03,14,25$, and nowhere else. Pair each with its unique
reverse. The eleven links are single cycles, as may be checked by the
rule in Section 1 or by verify.py. After the thirty diagonals this gives
17 vertices, 96 edges and 63 faces, hence genus 9.

Since $(m-2)(s-2)/4$ is integral, all $l>m$ follow by diamond sum with
a minimum map of $K_{l-m+2,s}$, of genus $\lceil(l-m)(s-2)/4\rceil$
by Ringel. This auxiliary family is within the 2003 announcement.
Cases with $n=m/2$, including $(6,3)$, are already in the literature.

### The missing starting map for n = 1

Return to the original variables with $m$ a positive multiple of four
and $s=m+1$. We construct $l=m+2$, where the lower bound is integral.
For $m=4$ use SEED_641 in rotations.py, with 11 vertices, 34 edges and
19 faces, genus 3.

For $m\ge8$ start with the preceding map for $K_{m-2,m-2,3}$. Apply
the idea of Section 6 at its first row, keeping the edges from just
one of the three marks to the ordinary symbols. We now have to add
**four** rows and two edges. The auxiliary map needed is $K_{6,s}$
with edges $pq,pr$ in the symbol part and a row with the prescribed
spacing of these three symbols.

Start with CAPS[6] from Section 6. Increase its four rows to six by
the two-row extension at a row other than the distinguished last one.
This gives genus $2+2=4$ and the three gaps in the distinguished row
are still $(1,1,1)$. At any ordinary symbol take a diamond sum with
$K_{6,3}$ at a vertex of degree six (SIX_THREE in rotations.py, nine
quadrangles). This adds one symbol in that gap and one handle. Hence
any three positive gaps are possible, at genus $4+(s-6)=s-2$.

The final diamond sum at the two chosen rows adds four rows, and supplies
$pq,pr$ as in Section 6. Its genus is at most
$$W(m-2,m-2,3)+(s-2)=W(m+2,m,1).$$
Every larger $l$ follows by Ringel and the same integral-start argument.

For clarity about the remaining inputs to the singleton conclusion,
[Kurauskas, Theorem 1.1 and the paragraph after it](https://arxiv.org/abs/1612.07888)
gives $l=m$ for even $m$ and also $l=m+1$ for $m$ divisible by four.
Indeed the latter step adds $\lceil(m-1)/4\rceil$ with no rounding loss.
For $m\equiv2\bmod4$ his $l=m$ already has an integral bound, so applies
to all $l\ge m$ by diamond sum. This includes $m=2$, also immediate by
planarity at $l=m=2$. With Section 6 this exhausts $n=1$.

For odd $m$ the singleton result also follows from Lv and Chen (2019)
at $l=m$ and Ellingham and Stephens (2009), Corollary 3.2, at $l\ge m+1$.
When $4\mid m$ only part of the singleton case was in print; see
[Is it new?](README.md#is-it-new).

As a consequence, using Pulgam and Malavadkar's Corollary 3.2 in
[arXiv:2611.32318](https://arxiv.org/abs/2611.32318), the lower bound
of their Proposition 4.4 is attained. For connected $G$ of order $N$
and $p\ge q\ge1$, $p\ge2$,
$$\gamma(G\circ K_{p,q})=\gamma(G)+N\left\lceil(p-2)(q-1)/4\right\rceil.$$
This uses their reduction. The new input proposed here is the graph
genus formula for the remaining $K_{p,q,1}$.

*(Added in review: this consequence rests on a reduction in a preprint that is not
refereed, and its proofs were not reviewed for this page. It is not part of the theorem
claimed here.)*

## 8. Middle part divisible by four, odd smallest part

Take $m=2h$ with $h$ even, $3\le n<m$ odd, and $k=(m-n-1)/2$.
Thus $0\le k\le h-2$. We need the three starts $l=m,m+1,m+2$.
The unrounded bound is half-integral at the first and integral at the
last. For $l>m+2$ take the diamond sum at the last start with a
minimum-genus $K_{l-m,s}$. Its genus is $\lceil(l-m-2)(s-2)/4\rceil$,
so there is no rounding loss.

### A split at a mark

For $k\ne1$ develop
$$P=(0,1,h+1,h+2,\ldots,2h-1,h,h-1,\ldots,2)$$
as in Section 2. This means $(0,1,3,2)$ at $h=2$. Leave the half-turn
$1\to h+1$ bare and match it in the same position as in Section 7.
Also leave bare the first $k$ unit steps within the increasing interval
$[h+1,2h-1]$ and the first $k$ within the decreasing interval from $h$
to 2. Pair the $i$th of the former with the $i$th of the latter,
counting forward in both runs. All other positions receive fixed
distinct marks. The jump from $2h-1$ to $h$ has size $h+1$ modulo $m$, a unit.

The half-turn simply advances the inverse link at a residue. Thus at
$B$ we have exactly the calculation of Section 2 with $k$ pairs. If
$k$ is odd, switch the first two partners on the matching
$(0,1),(2,3),\ldots,(m-2,m-1)$ to join the two cycles at **every**
residue. This is possible since then $k\ge3$.

For $k=1$ we have $h\ge4$. Use instead
$$P=(0,1,h,h+1,\ldots,2h-1,h-1,h-2,\ldots,2).$$
The jump $1\to h$ has unit size $h-1$. Leave bare the half-turn
$2h-1\to h-1$, the **second** positive step in the increasing interval
starting at $h$, and the first negative step starting at $h-1$. Pair
as above. In the increasing interval exchange the marks of its first
and third steps whenever the translated tail of the first is even.
The two tails differ by two, so this is a row permutation and exchanges
the assignments at exactly those two slots for each fixed even tail.
Each exchanged mark still gives all paths $u,c,u+1$.

Here is why this repairs the links at $B$. Before the exchange, at any
residue the inverse link is the cyclic shift with the two bare unit
images swapped. Its two cycles are the intervals from just after each
bare unit position through the other such position. At an even tail
the exchange swaps the images at the two marks flanking the positive
bare step. These lie in opposite intervals. At the odd head the swap
interchanges the two **targets** immediately after those marks,
again in opposite intervals. In zero-based positions in $P$, the
images of 2 and 4 change from 3 and 5 to 5 and 3. Thus each link
becomes one cycle.

In both constructions, the closing step $2\to0$ is marked. Its mark
has exactly two link cycles, corresponding to translation indices of
each parity since its step is $-2$. All other marks have unit sizes.
This proves the bound for $l=m$ by joining the closing link as in
Section 1. We next use the system **before** that join.

### Repair while adding rows

Let $X,Y$ be translates 0 and 1. Relabel the symbols locally so that
$$X=(0,1,2,3,4,5,\ldots,s-1),\qquad Y=(1,4,3,0,\ldots).$$
Indeed, the first five symbols of the rotated $X$ are residue 2, closing
mark, residue 0, first mark, residue 1. The first mark is fixed.
Thus the split at local 1 separates $X$ from $Y$.

In the tables below we keep all old pairs. A string of row names gives
the new locations of the old steps in order, starting at the first
symbol displayed above. Only the first three steps of $Y$ are listed.
Its exterior stays in $Y$, including both boundary steps. As in Section 4
a path records the new visits from an old entry up to an old exit.
The exit has the same old owner as the entry, **except at 1**, where
the two exits are interchanged. A dash omits the untouched visit in
$Y$. In particular the paths at each symbol account for every changed
or added visit. These rules both preserve all old diagonal choices
and join the split without changing the other cycle counts.

For $l=m+2$, put $t=s-1$, even and at least 6. Use

    X    0 4 3 1 2 t (t-1) ... 5
    Y    1 3 4 0 ...
    W    0 5 6 ... t 2 1 4 3
    Z    0 1 2 ... t

    old X    Z X Z Y    then Z at even tails, W at odd tails
    old Y    W W W

The remaining steps pair in reverse on $04,05,12,13,2t,34$ and all
$i(i+1)$ for $5\le i<t$. Following these pairs gives

    symbol           from X    from Y
    0                Z         WXY
    1                ZW        YX
    2                XWZ       -
    3                ZXY       W
    4                YXZ       W
    odd i >= 5       ZXW       -
    even i >= 6      WXZ       -

This gives quadrangles throughout before diagonals, as required.

For $l=m+1$ and $s\equiv1\bmod4$ take a diamond sum from $l=m$ with
a minimum $K_{3,s}$. The two rounding costs are $1/2$ and $1/4$,
exactly the available $3/4$.

For $l=m+1$ and $s\equiv3\bmod4$ only $1/4$ is available. Use a single
triple of steps $u\to v\to w\to u$ as one hexagonal face, tracing
the inverse link from each outgoing step to the preceding step of the
triple. This lowers the face count by $1/2$ relative to $ls/2$ and
increases the genus by $1/4$. We need no diagonal in this face.

First take $s=7$.

    X    0 1 4 5 6 2 3
    Y    1 4 3 0 ...
    W    0 3 4 5 1 2 6

    old X    X W X W W X W
    old Y    X Y Y

Pair the remaining steps on $03,26$ and take the triple $14,45,51$
in $Y,X,W$ respectively. The paths are

    symbol    from X    from Y
    0         WX        Y
    1         X         YW
    2         WX        -
    3         XW        Y
    4         W         XY
    5         WX        -
    6         XW        -

Expand 6 to the interval $6,\ldots,s-1$ of length $s-6\equiv1\bmod4$
by Section 4 with $I=X,J=W,z=2$. This gives the last required start.

## 9. Odd middle part with smallest part two modulo four

Take $n\equiv2\pmod4$ with $n\ge10$, or take $n=6$ with $m\equiv1\pmod4$.

Here $m(m+n)$ is odd. Start with one triple as in Section 8, since
$(m-2)(m+n-2)\equiv3\pmod4$. To reach an integral start we will
**remove** the hexagon while adding one or three rows.

### The short part of a row

The first two tables in [oddstart.py](generator/oddstart.py), keyed by residues
$(m,n)$ modulo four, are transcribed here. In row $r$, digits 0 through
6 stand for $r$ through $r+6$ modulo $m$. Letters a,b are digits 10,11.
Digits starting at 7 name the first marks, independent of $r$.
Starting with $r=0$, read down and repeat the **last two lines** in order.
The codes to the right give the matching of bare steps. Code $ijk$
means that the step from offset $i$ to offset $j$ has its reverse
ending at offset $k$, i.e. in row $r+i-k$.

    m = 1 mod 4                     m = 3 mod 4
    0392817456   031 453            07395b1824a6   241
    0821743956   211 435            07495b2831a6   314
    0174285396   011 423            07291b5834a6
    0827549136   132 362 544        07394b1852a6
    0734185296   344 413 526        07395b1824a6
    0349281756   031 342 564        07493b1852a6   524
    0854173296   324 413 546        07295b3814a6   142

The three unmatched bare steps are the directed triple on residues
$(5,6,7)$ in rows $(0,1,2)$ on the left, and $(5,6,8)$ in rows
$(2,4,3)$ on the right, with rows in order of departure. As usual match
the steps incident with a mark by their opposite directions.

### Completing each row from offset 6 back to 0

Write $t=n-3$ on the left and $t=n-5$ on the right. This many marks
remain. Put $e=(m-6-t)/2$, nonnegative and even by the residues and
$m>n$. If $e=0$ use the increasing path from 6 to $m$ and mark every
step. Here $m$ represents 0. For $e>0$ and $t\ge5$ put $D=(m-1)/2$. Use
$$6,7,\ldots,A,\quad A+D,A+D-1,\ldots,A+1,\quad A+D+1,\ldots,m.$$
For $t\ge7$ take $A=6+e$. There are $m-7-D\ge e$ positive unit
steps, $D-1\ge e$ negative unit steps and two jumps of size $D$.

For $t=5$ take $A=6+e-1$ and exchange the second and third entries
of the descending interval. Here $m=2e+11\ge15$. We have $A+D+1=m$.
Three negative unit steps become $-2,+1,-2$. Now there are $e$
positive and $e+1$ negative unit steps. The jumps $D$ are unchanged.

Leave the first $e$ positive and first $e$ negative unit steps bare
and pair them in order as in Section 2. In the $t=5$ case the last
positive one occurs before the first remaining negative one. Mark
all other positions, using the same assignments in every row. The
marked differences are units. In an inverse link at a residue this
whole interval gives a single passage from offset 6 to offset 0.
Indeed, temporarily join the end back to the beginning in the link.
After suppressing marked steps we have the shift by $e+1$ on $2e$
positions of Section 2, a single cycle. Cutting back open gives the
passage, also immediate if $e=0$.

For $t=3$ and $e>0$, set $H=(m+7)/2$ and use
$$6,\quad m-2,m-3,\ldots,H,\quad 7,8,\ldots,H-1,\quad m-1,m.$$
Mark the first step (size $-8$ modulo $m$), the last step within
the increasing interval, and the final step. These are units.
There are $e-1$ negative unit steps followed by a jump of $7-H$,
then $e-1$ bare positive unit steps and, after the intervening mark,
a jump of $m-H=H-7$. Pair the two lists in order. Thus the same
shift argument applies. This also covers $n=6$ on the left.

### Verification of the short tables for arbitrary m

At each $b$ the visits to check are the seven offsets $i=0,\ldots,6$
in rows $b-i$. Set $6\mapsto0$. Each code $ijk$ at row $b-i$
gives $i\mapsto k$, and its reciprocal code must be
$(k+j-i),k,j$ in row $b-k$.
At a triple departure use the offset of $b$ in the preceding row of
the triple. For each mark there must be exactly one departure from $b$
towards the mark and one arrival from the mark at $b$. Map the former
offset to the latter. These rules give a single seven-cycle.

Here and below are details for reproducing the bounded calculations.
It suffices to do these offset checks for $9\le m\le43$ odd,
using the appropriate table. Indeed the seven rows ending at $b$
are the only ones involved, including for the reciprocal code. For
$m\ge 17$ the windows that meet the initial five rows and those at
the triple have stabilized, since $m$ is odd. Every other window is
one of two alternating windows. Require each occurrence of a bare
step in the short part to be covered exactly once by the codes or
the triple. A directed pair of residues can occur in multiple rows.

For the first marks follow the inverse link from row $r$ via the
residue immediately **after** the mark to the row having this residue
immediately **before** the mark. On the same finite range each gives
one cycle. To extend this check, the following are the increments of
the row index in increasing order of the marks. They apply away
from the seam $m-1\mid 0$, wherever the row and its six neighbors
on each side belong to the repeating part without wrapping.
The first entry of each pair is for odd $r$, the second for even $r$.

    left     (4,2) (1,3) (-2,4)
    right    (4,2) (4,-2) (1,1) (4,2) (-2,-2)

They follow by reading the two repeating rows. More explicitly, if
the offset after a mark is $j$, the increment $d$ must give offset
$j-d$ before that mark in row $r+d$. All increments have magnitude
at most six by the offsets. In fact to confirm a displayed increment
it suffices that $r$ and the predicted $r+d$ both lie in the repeating
part, by uniqueness of the arrival and departure. There the displayed
increments have magnitude at most four, so no such step can skip
a block of four rows. For $m\ge45$ remove indices 18 through 21,
closing up the numbering. All possible sources within four rows
of that block and their six neighbors on both sides are in the
repeating part, even with eight initial rows as in Section 10.
Rows 12 and 13 also obey the displayed rule since their predicted
targets are at least 8. Thus they cannot reach the deleted rows.
In each link suppress these visits, connecting the entry to the next
retained visit. This gives exactly the rule for $m-4$. For even
increments each parity class moves in a fixed direction with step
of absolute value 2 or 4. A crossing traverses two deleted visits
or one, respectively.
For $(1,1)$ this is immediate. For $(1,3)$ two successive steps
advance by four. Thus every crossing of the cut is lengthened by four
in the larger list, and no cycle is wholly inside the removed block.
The steps near the ends are unchanged under renumbering since they
use only the six neighboring rows on either side. This proves the
mark check by induction. The routine odd_starts checks the original
links directly, including the outside passage and every diagonal.

### Consuming the triple

Suppose the step $uv$ in row $X$ is in the triple $uv,vw,wu$.
We keep all old pairs. In a replacement first treat $uv$ as an old
step, then turn its designated copy into $uw,wv$, pairing these with
the old $wu,vw$. The new visit at $w$ subdivides the old inverse
link arrow from the row of $wu$ to the row of $vw$. At $u,v$ the
roles of the old $uv$ are unchanged. For this to work the row receiving
the designated copy must lack $w$ before this last operation.

On the left take $X=1$, rotated to begin with $u=6,v=7$. The third
residue $w=5$ has position $s-3$, even, with positions starting at zero.
Temporarily contract the two steps through $w$ to one step, retaining
the information about their old mates. The length is now $s-1\equiv2$
modulo four. Use the ordinary two-list expansion of Section 4 with
$z=u$. Old steps starting at even positions go to the first list,
those at odd positions to the second, by the alternating allocation
in the expansion. Thus $uv$ goes to the first and the contracted
step to the second. Restore $w$ in the second and perform the
operation just described in the first. This gives $l=m+1$.

On the right use $X=2$. In temporary names its order is
$0,1,2,3,[4]$, where $0,1,3$ stand for $u=5,v=6,w=8$.
The bracket has length $s-4\equiv1$ modulo four. First use one letter.
Rewrite $X$ and add $A,B,C$ (row names only in this display).

    X    0 1 4 2       old steps   01 12 23 34 40
    A    0 3 1 2 4     new owners   X  A  B  C  A
    B    0 4 1 2 3
    C    0 2 1 3 4

The remaining steps pair on $02,03,04,12,13,14,24$. As in Section 4
the paths from old entry to old exit at $0,1,2,3,4$ respectively are
$ABCX,XBCA,AXCB,BAC,CBXA$.
The missing visit at 3 in $X$ is precisely where we insert it into
the designated $01$.

To expand 4 we need the following four-list rule. Suppose a letter
has path $IJKL$, so the three outgoing steps in $I,J,K$ pair to
the incoming steps in $J,K,L$. Expand it as follows.

    old    a b c d e
    I      a b c d e
    J      e a b c d
    K      d a e c b
    L      b a d c e

The old internal steps have owners $J,I,J,I$. The three boundary
pairs are retained at $e,d,b$ respectively. Pair the unused internal
steps on $ab,cd,ae,bc,ad,ce$. The paths at $a,b,c,d,e$ are respectively
$ILKJ,JKLI,ILKJ,JKLI,IJKL$. Thus the last letter can be expanded
repeatedly with the same rule. Apply this with $(I,J,K,L)=(C,B,X,A)$.
All new lists are cyclic orders once the designated insertion is made.
This supplies $l=m+3$ with only pairs.

In this right-hand case $s\equiv1\pmod4$. The intermediate starts
$l=m+1,m+2$ follow directly from $l=m$ by diamond sums with $K_{3,s}$
and $K_{4,s}$ respectively. The rounding costs $1/4+1/4$ and $1/4+1/2$
are exactly the available slack. Both tables now reach an integral
start, proving the result for all larger $l$.

## 10. Odd middle part and $4\mid n$, $n\ge8$

Keep the notation and exterior of Section 9, including its $t=3$
variant. The two tables here have a single split as well as a triple.
This costs the available $3/4$ at $l=m$. The joining argument of
Section 1 applies since the hexagon also visits each of its symbols
just once.

    m = 1 mod 4                     m = 3 mod 4
    07395a1842b6   423              0174382596   011 251 436
    07495a2813b6   132              0385274196   032 415 524
    07291a5843b6                    0821437596   142 211
    07394a1825b6                    0192854376   011 541
    07395a1842b6                    0729513486   341 514
    07493a1852b6   524              0418273956   041 413 563
    07295a3814b6   142              0374952186   031 214 523
                                    0174382956   014 436 563
                                    0374952186   032 211 523
                                    0174382956   011 436 563

On the right the words and codes both repeat from the last two
displayed lines. Use the same rule for all the tables. On the left
$t=n-5$, on the right $t=n-3$. The triple and split data are

    table   triple    rows      split          separated rows
    left    5 8 6     3 4 2     first mark     3 and 4
    right   5 7 6     4 3 2     residue 4      0 and 2

The bounded check of Section 9 applies with the initial length increased
to eight, starting at $m=9$ on the left and $m=11$ on the right.
The increments for the periodic portions of the marks are respectively

    left    (4,2) (4,-2) (1,1) (-2,-2) (4,2)
    right   (1,3) (1,3) (1,3)

Consequently the same four-index suppression works, preserving also
the separation of the two indicated visits. To check a split, test that
the indicated link has two cycles with the specified rows separated
and all other links have one. The function odd_starts performs these
tests as well as the ones below. Here and below a joined rotation
needed for a particular $l$ does not change the inputs for other $l$.

### Left table

Attain $l=m+1$ by a joint replacement. Use letters $a,b,c,d,e$ in
order for the five marks. Digits now mean actual residues modulo $m$.
In particular 9 is residue 0 for $m=9$. Use rows $X=3,Y=4,Z=2$
and add $W$. Write $p$ for the remaining $s-12\equiv1$ letters of
$X$. First treat it as one.

    old X   3 a 6 c 7 d 4 b 5 8 e 9 p
    old Y   4 a 7 c 9 d 5 b 8 6 e ...
    new X   3 5 b 8 a 6 e 9 c 7 d 4 p
    new Y   4 a 8 7 c 9 d b 5 6 e ...
    new W   3 a 7 8 e 6 c 9 p 4 b d 5

    old X step owners   W X W X X X W Y - W X W X
    old Y step owners   Y W Y Y Y W X X - Y Y

Dashes remove the two triple steps, the last $Y$ entry retains the
step leaving the segment, and all exterior steps in $Y$ stay there.
Pair the remaining triple step $65$ in $Z$ to $56$ in $Y$. The
other new pairs are on $35,a8,6e,c9,78,db,4p$. The following
paths give the visits from old entry to old exit. At triple symbols
start with the old entry in the row formerly **leaving** on the
triple and finish at the old exit of the row formerly **entering**
on it. This combines the visits that were consecutive in the old
inverse link. The other paths link like owners, except at $a$ where
the two exits are interchanged.

    symbol    paths (old entry owner, new visits, old exit owner)
    3         X XW X
    a         X W Y     Y YX X
    6         X XW X    Z ZY Y
    c         X WX X    Y Y Y
    7         X X X     Y WY Y
    d         X X X     Y YW Y
    4         X XW X    Y Y Y
    b         X WY X    Y X Y
    5         X YZ Z    Y WX Y
    8         Y XYW X
    e         X WX X    Y Y Y
    9         X XW X    Y Y Y
    p         X WX X

Other visits, including the ordinary visit in $Z$ at 8, are unchanged.
Expand $p$ by Section 4 with $I=W,J=X,z=4$. Thus all links are joined
and no triple remains, giving an integral start.

### Right table

First remove the triple by the one-row method of Section 9 with
$X=4,u=5,v=7,w=6$. The position of $w$ when starting at $u$ is $s-3$,
even. This leaves the split at residue 4, with rows 0 and 2 untouched.
Joining it gives the half-integral start $l=m+1$.

For the other two starts, use the split system before joining. In
rows $X=0,Y=2$ the same step $4\to3$ occurs, in different cycles at
4. Give the symbols new local names in order in $X$, beginning with
that step, so it is now $01$. In both constructions keep every old
pair, moving the old $Y$ step $01$ to $X$. All other $Y$ steps stay.

For $l=m+2$ first take seven letters, then expand 6.

    new X    0 1 4 5 2 3 6
    new Y    0 1 ...
    new W    0 1 2 5 6 3 4
    old X step owners    W W X W X W X

Use new pairs on $25,36$ and the triple $01,14,40$ in $Y,X,W$.
From old $X$ the paths at $0,1,\ldots,6$ are
$X,W,WX,XW,WX,XW,WX$. From old $Y$ at $0,1$ they are $YW,XY$.
The exits swap only at 0. Expand 6 with $I=W,J=X,z=3$ to $s-6$
letters as before. This gives the required quarter correction.

For $l=m+3$ let $h=s-1$ and let $P=(3,2,5,4,\ldots,h-1,h-2)$.
Use

    new X    0 1 P h
    new Y    0 1 ...
    new W    0 h reverse(P) 1
    new Z    0 1 2 ... h

The old $X$ steps at tails 0 and 1 belong to $Z$, then alternate
$W,Z$ starting at 2 up to $h-1$, with the closing step in $X$.
Pair on $01,0h,13$, on each $i(i+1)$ for even $2\le i<h$,
on $i(i+3)$ for even $2\le i<h-2$, and on $(h-2)h$.
At 0 the paths from $X,Y$ are $X,YWZ$, at 1 they are $Z,XWY$.
At even interior indices the path is $ZXW$, at odd ones $WXZ$,
and at $h$ it is $ZWX$. Again only the exits at 0 swap, and now
all steps pair. This is the integral start. Section 7 finishes both
tables by diamond sum.

## 11. The small even values of n with odd m

Here are the remaining ranges for the repeating construction.

| table | $m\bmod4$ | $n$ | first $m$ |
|---|---:|---:|---:|
|left|1|2|13|
|left|1|4|21|
|right|3|2|11|
|right|3|4|15|
|right|3|6|11|

The smaller exceptions have finite certificates below. For $n=6$ and
$m\equiv1$ use Section 9.

### Nine offsets with two passages

Use TABLE in [sparse.py](generator/sparse.py), printed in Appendix A below, with the
conventions of Section 9,
now on offsets 0 through 8 with two marks 9 and a. The key is $m\bmod4$.
Each entry specifies the words, the triple (symbols and row indices),
and the matching codes. The word and code lists each repeat their own
last two lines. All words end at 0, start at 1, and have 8 followed by 7.
Reserve the two steps $01$ and $87$. The codes are for the other bare
steps, apart from the triple.

Write $H=(m+5)/2$, $D=(m-7)/2$ and $e=(m-5-n)/2$. For the two reserved
steps use, in order, the paths
$$
(0,1),\qquad (8,9,\ldots,H,\ m-1,m-2,\ldots,H+1,\ 7)
$$
in **offsets**, including the indicated endpoints. This accounts for
the remaining residues exactly once. Taken together, the paths have
$D-1$ positive unit steps, a jump $+D$, then $D-1$ negative unit steps
and a jump $-D$.

Except at $(m,n)=(11,6)$, leave bare both jumps and the first $e-1$
unit steps of each sign, with the following adjustment. On the right
for $n=4$, skip $8\to9$ when choosing the positive steps. Mark all the
remaining steps with the $n-2$ new marks in order. This works since
$e=D-(n-2)/2$, and each new mark has unit size. For $(11,6)$ mark
all four steps, of sizes $1,2,-1,-2$.

Pair the positive bare steps $P_0,\ldots,P_{e-1}$ with the negative
ones $N_0,\ldots,N_{e-1}$ in order, including the jumps last.
The following computation explains the effect at any fixed residue.
Temporarily connect the output at offset 1 to the input at 8 and
the output at 7 to the input at 0. For $e>0$ the suppressed inverse
link on the bare positions is the shift by $e+1$ on $2e$ letters in
the order $P_0,\ldots,P_{e-1},N_0,\ldots,N_{e-1}$. The two connections
are cut just before $P_1$ and $P_0$ respectively, ignoring any initial
marked step. Every case here with $e>0$ has $e\ge2$.

* Even $e$ gives one cycle. Cutting gives **parallel** passages
  $0\mapsto1,8\mapsto7$. This also holds directly for $e=0$.
* Odd $e$ gives two cycles distinguished by index parity, with the
  two cuts in different cycles. This gives **crossed** passages
  $0\mapsto7,8\mapsto1$.

We want crossed passages on the left and parallel on the right. For
$n=2,6$ this is already the case. For $n=4$ the parity is reversed.
Let $b_*=10$ on the left and $b_*=5$ on the right. On the matching
$(b_*+1,b_*+2),\ldots,(b_*+m-2,b_*+m-1)$ modulo $m$ make the
following partner switches, exactly as in Section 2.

* On the right $e\ge3$ is odd. Swap the partners of $P_0,P_1$.
  This joins the two cycles at each endpoint (at the head the swap is
  at $N_0,N_1$), so the passages become parallel.
* On the left $e\ge6$ is even. Swap the partners of $P_2,P_3$.
  The two cuts now lie in different cycles. Indeed, numbering visits
  in the original cycle starting at $P_0$, the visit to $P_1$ is at
  $e+1$. The switched sources at the tail are at $2,e+3$, and those
  at the head at $e+2,3$, by the shift formula. In either case
  they separate $P_0$ from $P_1$ in the circular order.

Thus there is no internal cycle, and we have the prescribed passages
except at $b_*$, where the exits are interchanged.

### Checking the two tables

In the offset check of Section 9 use the nine rows $b-i$ for
$0\le i\le8$ and the two prescribed passages above instead of the
single one. With these passages every link is a cycle. For $n=4$
the interchange at $b_*$ splits that link. The following visits are
in opposite cycles.

    left     residue 10    rows 4 and 5     offsets 6 and 5
    right    residue  5    rows 5 and m-4   offsets 0 and 9

For the second line, offset 9 in the long passage is reached directly
from offset 8 via its initial marked step. Hence the two visits represent
the two cut paths. For the first line the separation is a nine-offset
check at 10 using the parallel passages.

As before, verify through $m=43$ for the indicated residues. The
initial nonrepeating portions have length at most seven. Windows of
nine rows are constant at the seam once $m\ge 19$ in each class,
and both alternating interiors occur. The triple and the exceptional
passages use fixed residues. The two mark increments, odd row first,
are

    left     (-2,-2) (1,3)
    right    (4,-2)  (-5,3)

For the last pair use a slight variation on Section 9. In the interior
group the odd row $j$ and its successor $j-5$ into a block. Its next
block starts at $j-2$. Remove the blocks starting at 25 and 27.
That deletes odd indices 25 and 27 and even indices 20 and 22.
Renumber each parity separately in increasing order. The surviving
blocks still step down by two and still have internal step $-5$.
For instance block 29 becomes block 25 and is followed by 23.
No cycle has disappeared. To check the boundaries, for
$12\le r\le m-4$ the predicted destination $r-5$ or $r+3$ and
the source both lie in the repeating rows, so direct lookup proves
the rule. For sources below 12 the possible destinations within
eight steps are below 20 or at the very end. For sources above $m-4$
they are at the beginning or above 27, since $m>43$. Hence the
boundary arrows are unchanged after the natural renumbering.
This proves the same induction under $m\mapsto m-4$.

### Using the triple

For $n=2$ on the left, use row 4, with $u=7,v=8,w=9$. Starting at
$u$, the position of $w$ is 6. Apply the one-row construction of
Section 9.

For $n=2,6$ on the right use row 4, with $u=10,v=8,w=7$. The
position of $w$ is 7. At $(11,6)$ use instead row 1 with $u=8,v=7,w=10$,
where the position is 15. In the three-row construction of Section 9
both positions 2 and 4 can be expanded. Their paths are $AXCB$ and
$CBXA$ respectively. If the third residue has position $k\equiv3$
modulo four, expand 2 to $k-2$ letters and 4 to $s-k-1$ letters.
Both lengths are 1 modulo four. An edge paired between the two
positions retains its pairing when either end is expanded.
The intermediate starts again follow by diamond sums as in Section 9.

For $n=4$ on the right first use row 1 with $u=8,v=7,w=10$.
The position of $w$ is 12, since $8\to9$ in offsets is marked.
The one-row rule applies, leaving the split at residue 5. The two
separated rows $5,m-4$ are untouched, and share the step $5\to6$
at offsets 0 and 9. Use exactly the shared-step constructions of
Section 10, calling the rows $X,Y$ respectively and this step $01$.
As there, joining a split costs $1/2$ when needed.

### Left table with four marks

Take $X=4,Y=3,Z=5$ and add $W$. Write $a,b$ for the two initial
marks. The numbers below are residues, separated by spaces. The triple
is $7\to8\to9\to7$ in $X,Y,Z$. Write $p$ for the first $s-12$
symbols inserted between 12 and 11 in $X$, and $t$ for the remaining
one. Treat $p$ as one letter first.

    old X    5 9 b 12 p t 11 10 7 8 6 a 4
    old Z    12 8 9 7 a 5 6 10 b 11 ...
    new X    4 t 11 8 9 5 6 10 7 b 12 p a
    new Z    12 7 a 5 9 8 6 10 b 11 ...
    new W    4 5 9 b 7 12 8 11 10 6 a p t

    old X step owners    W W X X W X W X - Z W X W
    old Z step owners    W X - Z Z X X Z Z Z

Keep $Y$ unchanged and pair its triple step $8\to9$ to $9\to8$
in $Z$. Pair the other unused steps on the following unordered pairs.

    5 9     b 7     12 7     p a     t 4     11 8     10 6

As in Section 10, trace from the old entry to the old exit, combining
two visits where the old triple connected them. Omit untouched visits.

    symbol    (old entry owner, new visits, old exit owner)
    4         X XW X
    5         X W X      Z ZX Z
    6         X ZW X     Z X Z
    7         X XWZ Z
    8         Y YZ X     Z WX Z
    9         X W X      Z XZY Y
    10        X WZ Z     Z X X
    11        X XW X     Z Z Z
    12        X X X      Z ZW Z
    a         X WX X     Z Z Z
    b         X WX X     Z Z Z
    p         X XW X
    t         X WX X

Only at 10 are exits interchanged relative to the old inverse links.
This joins the split there. Expand $p$ using $I=X,J=W,z=a$ in
Section 4. The symbol $t$ or part of $p$ can occur in the unchanged
exterior of another row. The expansion uses only $X,W$, and the
pair at $a$ remains between these two rows. This attains $l=m+1$.

### Finite exceptions

The file [small_even.json](generator/small_even.json) contains 28 full rotations
indexed by $l,m,n$ in the numbering of Section 5. The following table
specifies every key, writing $d=l-m$.

| $m$ | $n$ | $d$ |
|---|---|---|
|3|2|0,1,2,3|
|5|2,4|0,1|
|7|2,6|0,3|
|7|4|0,1,2,3|
|9|2,4|0,1|
|11|4|0,1,2,3|
|13,17|4|0,1|

For each list use the algorithm in Section 5. The face count is
$$2-2W(l,m,n)-(l+m+n)+l(m+n)+mn.$$
The function odd_starts verifies each certificate twice, tracing in
both conventions, and checks that no key is missing or unused.
The only intermediate starts omitted have $s\equiv1$ modulo four
and $n\equiv2$ modulo four. The diamond sums of Section 9 supply them.
This exhausts the small even values.

## 12. Both smaller parts even

We give a direct construction, independent of the disputed attribution
to Hartsfield and Ringel discussed under [Is it new?](README.md#is-it-new).
Let $m=2h$. For $n=m$ develop the increasing cycle on $m$ residues
and mark every step. For $n<m$ develop
$$(0,1,\ldots,h-1,2h-1,2h-2,\ldots,h).$$
Leave both half-turns bare and also the first $j=(m-n-2)/2$ steps
in each unit run. Mark everything else. Pair the opposite unit steps
in order. When $j$ is even, pair each half-turn in the same position
of the row translated by $h$. This simply advances the inverse link,
so Section 2 gives one cycle at each residue. For odd $j$, the same
rule would leave two cycles, distinguished by parity on the $2j$
unit positions. The two half-turns have successors leading to the
first positions of the two runs, in opposite cycles. Pair each half-turn
with its reverse in the **other** half-turn position instead. This
swaps these two images at every residue, joining the cycles. All
mark links are single cycles. Thus $l=m$ is an integral start and
all larger sizes follow. This completes the proof.

## Reproduction

Run from the folder [`generator/`](generator/) with Python 3 and assertions enabled.

    python rotations.py 10 9 7
    python rotations.py 18 15 10
    python rotations.py 122 74 1
    python rotations.py --test 45
    python verify.py

The generator takes any three ordered positive part sizes $l,m,n$.
It verifies the final rotations by tracing their faces before printing
JSON. The lists are in vertex order, with $B,C,A$ numbered consecutively
from 0. Each list gives the cyclic order of that vertex's neighbors.
The test command checks every $1\le n\le m\le45$ and $m\le l\le m+4$.
The last command checks the certificates, link rules, periodic
increments, suppressions, auxiliary maps and larger samples. These
are finite tests of the written argument. No solver or external data
is needed.

For the cases obtained by existence theorems in the proof, the
generator implements the extensions in [extendall.py](generator/extendall.py).
The even singleton start cones the Hamilton face of Kurauskas,
Theorem 1.1. The function singleton_start uses the four cyclic lists
of special faces in his proof to order each bipartite factor as in his
Lemma 4.1. It glues the common quadrangles when $m\equiv2$ modulo four
and concatenates lists at the consecutive Hamilton neighbors. The
singleton goes between those neighbors and its own list is the reversed
Hamilton cycle. The planar case $m=2$ has a separate rotation.

For the diamond sums one can realize any required row increment by
its residue modulo four followed by increments of four. The small
bipartite maps on parts from 3 to 5 are SMALL and FOUR. Their genera
are checked by tracing. Build $K_{6,s}$ from $K_{6,3}$ by repeated
sums with another $K_{6,3}$, adding one vertex on the other side
and one handle each time. This gives genus $s-2$. Thus either part
of any of the small maps can grow by four at exactly the increase in
its unrounded lower bound. This implements the minimum bipartite
maps invoked above.

## Appendix A. The table of Section 11

*(Added in review. Section 11 uses these data from `TABLE` in
[`generator/sparse.py`](generator/sparse.py); they are printed here, by a program, so that
the text carries them. The conventions are those of Sections 9 and 11: the digits 0 to 8
are offsets, 9 and a are the two marks; the word list and the code list each repeat
their own last two lines.)*

**Key $m\equiv1\pmod4$** (left table).

Words, one per row, in order:

    15a68734290
    145a8763290
    156a8734290
    14a56873290
    15a87634290
    15a68734290
    145a8763290

Triple: symbols 7, 8, 9, in the rows with indices 4, 3, 5 (the words are read in base 16, so 10 is the mark a).

Matching codes, one line per row, in order:

    153 346 428 682 735
    143 325 452 634 766
    153 346 428 566 735
    143 325 682 735
    153 428 634 764
    153 342 682 735
    143 324 452 634 764
    153 346 428 682 735
    143 325 452 634 764

**Key $m\equiv3\pmod4$** (right table).

Words, one per row, in order:

    152649387a0
    1432a598760
    124587693a0
    12698743a50
    193287645a0
    129873a5640
    14928735a60
    152649873a0

Triple: symbols 7, 10, 8, in the rows with indices 2, 4, 1 (the words are read in base 16, so 10 is the mark a).

Matching codes, one line per row, in order:

    153 263 380 524 644
    142 322 432 608
    122 244 452 765
    123 260 432 508 744
    280 325 456 766
    123 406 566 645 735
    144 280 354 608 736
    153 263 524 645 735
    142 280 354 608 736

## Statements taken from the literature

*(Added in review.)* The proof uses four statements that it does not prove.

1. **Rotation systems.** A cyclic order of the neighbours at every vertex of a connected
   graph defines a drawing of the graph on a closed orientable surface in which every
   face is a disc; the faces are the closed walks obtained by the rule of Section 1, and
   the genus $g$ is given by $2-2g=V-E+F$. A drawing of smallest genus is of this kind.
   This is a textbook theorem (J. W. T. Youngs, 1963; see Gross and Tucker, *Topological
   Graph Theory*, or Mohar and Thomassen, *Graphs on Surfaces*). Refereed.
2. **Ringel's theorem.** For $p,q\ge2$ the orientable genus of $K_{p,q}$ is
   $\lceil(p-2)(q-2)/4\rceil$ (G. Ringel, 1965). Refereed. It gives the lower bound
   (delete the edges between the two smaller parts), and the embeddings of smallest
   genus of complete bipartite graphs used in the diamond sums. For the latter the
   programs also build explicit embeddings ([`generator/extendall.py`](generator/extendall.py)).
3. **The diamond sum.** Described and justified in Section 1; the operation goes back to
   A. Bouchet (1978) and is used in this form by Kawarabayashi, Stephens and Zha (2004)
   and by Ellingham, Stephens and Zha (2006). Refereed. Section 1 contains its short
   proof.
4. **Kurauskas's theorem,** used only when the smallest part has one vertex and the
   middle part is even. V. Kurauskas, "On the genus of the complete tripartite graph
   $K_{n,n,1}$", Discrete Math. 340 (2017), [arXiv:1612.07888](https://arxiv.org/abs/1612.07888),
   Theorem 1.1: for every even $n$ the graph $K_{n,n}$ has a drawing with disc faces
   on the orientable surface of genus $\lceil(n-1)(n-2)/4\rceil$ in which one face is
   bounded by a Hamilton cycle. A new vertex placed in that face gives $K_{n,n,1}$ at
   that genus, which is $W(n,n,1)$. The paragraph after the theorem remarks that one
   more diamond sum gives $l=m+1$ when $4\mid m$; Section 7 repeats that argument in
   full. Refereed; read in the arXiv version, not in the journal.

Section 7 also mentions, for comparison, results of Lv and Chen (2019) and of Ellingham
and Stephens (2009); the proof does not depend on them. The consequence stated at the
end of Section 7 depends on a preprint that is not refereed and is not part of the
theorem.

## Notes added in review

1. In "Finite exceptions" (Section 11) the stored embeddings for $(m,n)=(3,2)$ at
   $l=4$ and $l=5$ are not needed: the diamond sums give those two cases.
2. In one of the classes of Section 11 the windows of nine rows already repeat from
   $m=17$; the text says 19. Nothing depends on the difference.
3. For $n=4$, $m\equiv3\pmod4$ and $m\ge15$ the embedding with $l=m$ has one face with
   seven sides. It is the face made when the split link is joined (Section 1): a
   triangle and a quadrangle merge. The genus is $W$, as the text says.
4. Where the text says that a finite check suffices (Sections 9 to 11), the argument is
   the one written there: links see a bounded window of rows, the rows repeat with
   period two, and removing four rows of the repeating part gives the system for
   $m-4$. The programs test the finite part; they do not replace the argument.

## Changes made for this page

Apart from the three sections above and the note at the top, the author's text is
unchanged except in these places.

- The opening: the status line "Candidate full resolution, awaiting independent
  review" and a paragraph on the state of the review were replaced by the statement of
  the theorem and one sentence pointing to the page.
- Two closing sentences lost the words "subject to review" (end of Section 6) and
  "candidate" (end of Section 12).
- The sentence on why there is no Lean check now gives the reason that applies (no
  embeddings of graphs in surfaces in Mathlib) instead of a remark about disk space.
- Links to the program files point into `generator/`; three references to a working
  file that is not on this page point to the page's section "Is it new?".
- Section 11 now says that its table is printed in Appendix A.
- A note in italics was added after the consequence at the end of Section 7.
- "Reproduction" names the folder to run from.
