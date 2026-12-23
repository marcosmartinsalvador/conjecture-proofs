# A fixed-power lower bound for queue-number at bounded treewidth

> **About this text.** This is the proof as its author, OpenAI's GPT-6.3 Astra, wrote it
> on 19 December 2026. **The theorem is checked in Lean in full**: the checker accepts
> [`Statement.lean`](Statement.lean) with no hypotheses (Section 7 and
> [the page](README.md#machine-check)). Section 6 is a written remark outside the checked
> statement. The text was then reviewed with Claude: the Lean statement was compared with
> the open problem and with the textbook definitions, the checker was run again, and this
> text was read once in full, with no hole found. It was not reviewed line by line, because
> the kernel checks the proof; no mathematician has read it. The proof uses no statement
> from the literature. Every paragraph the review added begins "*Added in review.*"; the
> other changes to the author's wording are listed at the end, under "Changes made for
> this page". The open problem, the review and the earlier work are on
> [the page](README.md).

**Theorem.** For all sufficiently
large integers $k$, there is a finite simple bipartite graph of
treewidth at most $k$ whose queue-number is at least
$$
 \frac{k^2}{120\lceil\log_2 k\rceil}.
$$
In particular $Q(k)\ge k^{1+\varepsilon}$ eventually for each fixed
$0<\varepsilon<1$, where $Q(k)$ is the maximum queue-number at
treewidth at most $k$. Whether $Q(k)$ has a polynomial upper bound
remains open.

*Added in review.* It has since been answered: there is no such bound; see
[the third page](../queue_quadratic/).

*Added in review.* "Sufficiently large" can be made exact. The Lean statement gives the
bound for all $k$ and $m$ with $m\ge2$, $k\ge20$, $4(2m+2)\le k$ and $k\le2^m$; with
$m=\lceil\log_2 k\rceil$ these hold exactly when $k\ge56$. So the theorem holds for every
$k\ge56$. The bound is larger than the published lower bound $k+1$ (Wiechert, 2017) for
every $k\ge1321$ and not before: at $k=56$ it gives only five queues.
[`checkers/thresholds.py`](checkers/thresholds.py) computes these numbers. The graphs are
contained in $k$-trees, and adding edges cannot lower a queue-number, so the theorem also
gives $k$-trees with this queue-number.

## 1. Two orders and edge ranks

Call the parts of a bipartite graph rows and columns. Given a linear
order on each part, a chain is a list of edges $(x_i,y_i)$ with rows
$x_i$ strictly decreasing and columns $y_i$ strictly increasing.
Its length is the number of edges. Write $w$ for the largest length
in the given orders.

For any vertex order, restrict it to the two parts. In a chain, split
the edges according to which endpoint comes first in the vertex order.
For $i<j$ in the row-first class we have $x_j<x_i<y_i<y_j$.
For $i<j$ in the other class we have $y_i<y_j<x_j<x_i$.
Thus each class consists of strictly nested edges and requires as
many queues as it has edges. Any lower bound on $w$ valid for
**all** pairs of orders gives half that lower bound on queue-number.
The two parts may interleave arbitrarily.

Give an edge its **rank**, the length of a longest chain ending there.
This uses ranks from $1$ to $w$. We only need two properties.

1. In a fixed row, ranks are nondecreasing in column order. A chain
   ending at one column can use any later edge in the row instead.
2. On two edges of the same rank, strictly increasing columns imply
   weakly increasing rows. A strict reversal would extend a chain.

These properties persist on restriction to any subgraph. We always
keep the assigned ranks when passing to a subgraph.

The approach uses ordered incidences and repeated branches, related to
notes 04, 05, 25 and 27 of
[123dd114514/queue-number-treewidth](https://github.com/123dd114514/queue-number-treewidth/tree/f03136d/docs/derivations).
The key here is an induction counting ranks
inside a single interval of columns.

## 2. A recursive bipartite graph

Fix positive integers $g,a,d,U$ with
$$
 r=2g,\qquad 2^a>U,\qquad dg\le U.
 \tag{1}
$$
Use $M=2(r+1)U^2+1$ branches per step. Define $F_0$ to consist of
one column and no rows. To make $F_h$ for $1\le h\le d$, introduce
a set $K$ of $r$ rows. Make $M$ branches sharing just $K$. In each
branch introduce a row $z$ private to that branch. For **each**
ordered $a$-tuple from $K$, with repetition allowed, take a separate
copy of $F_{h-1}$. Keep its edges and join **every column** of this
copy to $z$ and all distinct rows in the tuple. There are no other
edges. In particular no edges within $K$ are needed. Each column has
degree at most $h(a+1)$.

**Decomposition.** Use a single bag containing the column for $F_0$.
For $F_h$ use a root bag $K$, with one child bag $K\cup\{z\}$ per
branch. Attach the root of each copy's decomposition to its branch
bag, adding $z$ and the rows in the tuple to every bag of that copy.
The new edges are covered wherever their column occurs. The bags of
each row of $K$ and of each $z$ stay connected, and all other vertices
occur in just one attached decomposition. This is a tree decomposition
of width at most $r+h(a+1)$, by induction.

## 3. Finding a branch

Suppose $h\ge1$. Give $F_h$ any two orders and ranks in
$\{1,\ldots,U\}$ satisfying properties 1 and 2. Give the columns
arbitrary **labels** in $\{1,\ldots,U\}$ nondecreasing in column
order. Equivalently, partition the column list into at most $U$
nonempty intervals.

Order the branches by their $z$ rows. Inside any branch, give each
column $y$ a **layer** equal to the rank of the edge $(z,y)$. This
is nondecreasing inside the branch by property 1. For a fixed layer
$L$, all its columns in any earlier branch precede all its columns
in any later branch, by property 2 and distinctness of the columns.

Record the following types occurring in each branch, using only
columns in that branch.

* $(L,*,j)$ if some column in layer $L$ has label $j$.
* $(L,x,t)$ if some column in layer $L$ has an edge of rank $t$ to
  the row $x\in K$.

There are at most $(r+1)U^2$ types. For each type that occurs, mark
the first and last branch in which it occurs. There is an unmarked
branch $B$. Each type occurring in $B$ occurs both earlier and later.

**Refinement.** Each nonempty layer in $B$ lies in one label interval.
Indeed if label $j$ occurs in layer $L$ in $B$, it occurs in that
layer both earlier and later. Those two columns bracket the whole
layer in $B$, so monotonicity forces label $j$ throughout it.

**Ranks used by the old rows.** For a layer $L$ in $B$ let $P_L$
be the set of its neighbours in $K$. Choose one incident rank $t_x$
in this layer for each $x\in P_L$. Then every edge of rank $t_x$
in this layer in $B$ has row $x$. Indeed there are edges of rank
$t_x$ to the very same row $x$ in layer $L$ in an earlier and a
later branch. Their columns bracket the layer in $B$. By property 2,
any intervening edge of that rank has row between $x$ and $x$.
Thus the $t_x$ are distinct and none can be used in the layer by
a row outside $K$.

## 4. Induction inside one interval

**Claim.** For $0\le h\le d$, in *every* pair of orders of $F_h$
with ranks satisfying Section 3 and for *every* nondecreasing assignment
of labels as there, some label occurs on columns whose incident edges
use at least $hg$ distinct ranks.

The claim holds for $h=0$ since there is a column. For $h\ge1$
choose $B$ as in Section 3. A set $P_L$ of size at most $g$ contains
all entries of at most $g^a$ tuples. Since
$$
 U g^a < (2g)^a,
$$
choose a tuple contained in none of these small sets. In its copy of
$F_{h-1}$ in $B$, every column belongs to a layer with more than $g$
old neighbours, since every entry of the tuple is joined to it.

Restrict to the two orders and the ranks of the internal edges of
this copy. **Use the current layers as its new labels.** These are
nondecreasing by property 1 at $z$. By induction some single layer
$L$ occurring in the copy has at least $(h-1)g$ distinct internal
ranks. None of the internal rows are in $K$. By Section 3 the same
layer in $B$ supplies at least $g$ further distinct ranks from $P_L$.
They may come from columns of other copies in $B$. All these columns
have the same original label by refinement. This proves the claim.

## 5. Bound

For $F_d$, if $w>U$ we have $w\ge dg$ by (1). Otherwise assign
the longest-chain ranks and give all columns the same label. The
claim yields at least $dg$ ranks, hence $w\ge dg$. Section 1 gives
queue-number at least $dg/2$.

For sufficiently large $k$ take
$$
 m=\lceil\log_2 k\rceil,\quad U=k^2,\quad a=2m+1,\quad
 g=\lfloor k/4\rfloor,\quad
 d=\left\lfloor\frac{k}{2(a+1)}\right\rfloor.
$$
Then $2^a>U$, $dg\le U$ and $2g+d(a+1)\le k$. Also $g\ge k/5$
and $d\ge k/(4(a+1))\ge k/(12m)$, using $k\ge4(a+1)$ and
$m\ge2$. The decomposition and lower bound give the stated theorem.

There are $(Mr^a)^d$ columns. Each internal node of the recursion
adds $r+M$ rows and has $Mr^a$ children. Thus the whole graph has
$2^{O(k\log k)}$ vertices for these parameters.

*Added in review.* For these graphs the bound is right up to a constant factor, so this
family cannot give a bound of order $k^2$. For each node of the decomposition of
Section 2 take all vertices in the bags on the way from the root to that node, and list
these sets in depth-first order. This is a path decomposition of $F_d$ with at most
$d(2g+1)+1$ vertices in a set: the way to a column passes, at each of the $d$ levels, the
$2g$ rows of $K$ and one row $z$. Queue-number is at most pathwidth (Wood, 2002). So
$F_d$ has queue-number at most $d(2g+1)$, about four times the $dg/2$ proved above,
whatever the number of branches. [`checkers/limit_check.py`](checkers/limit_check.py)
checks this path decomposition on 90 small cases. This remark is not part of the proof
and is not checked in Lean.

For an explicit fixed power, take $k\ge 2^{32}$. Then
$m=\lceil\log_2 k\rceil\ge32$ and
$$
 (120m)^2\le 2^{m-1}<k.
$$
The first inequality holds at 32 and persists since
$(m+1)^2\le2m^2$. Hence $k\ge4(2m+2)$ and any layout of the graph
with $q$ queues satisfies $k^3\le q^2$. This gives
$Q(k)\ge k^{3/2}$, with no unspecified threshold.

## 6. Size refinement (written only)

The construction can also use just $2^{O(k)}$ vertices. This optional
refinement changes only the list of tuples per branch. For the parameters
of Section 5, fix a list of $rU+1$ tuples such that for every sequence
of $U$ subsets of $K$ of size at most $g$, some listed tuple has its
entries contained in none of the subsets. For a deterministic choice
take the lexicographically first such list after numbering $K$.

To see existence, draw each tuple independently and uniformly. For any
fixed sequence of subsets, a tuple is covered with probability at most
$U/2^a\le1/2$. All tuples are covered with probability at most
$2^{-(rU+1)}$. There are at most $2^{rU}$ sequences. The union bound
therefore gives the desired list. In Section 4 use the sets $P_L$
of size at most $g$, padding with empty sets. The rest of the proof
is unchanged. There are now only $M(rU+1)$ children per node, a
polynomial in $k$, and the depth is $O(k/\log k)$.

## 7. Verification

The theorem in [Statement.lean](Statement.lean) is the conjunction
of two finite graph statements. In each, a bipartite graph is an
incidence relation on finite row and column types. The disjoint sum
of the types is the vertex set. A decomposition has a rooted parent
map with depth decreasing towards the root. Each vertex occurs at
a home node and the parent of every other occurrence also contains
the vertex. Thus its occurrences form a connected subtree. The queue
condition uses the minimum and maximum endpoint positions, so either
orientation of every edge is allowed.

* `QueuePower.Bound` gives $k^2\le120mq$ for every $q$-queue layout
  of a witness graph, assuming $m\ge2$, $k\ge20$, $4(2m+2)\le k$
  and $k\le2^m$. Take $m=\lceil\log_2 k\rceil$.
* `QueuePower.Power` gives the same kind of witness with $k^3\le q^2$
  for all $k\ge2^{32}$. The proof includes the dyadic choice of $m$.

[Model.lean](Model.lean) defines the recursion and proves the
counting lemmas. [Induction.lean](Induction.lean) proves Sections 3
and 4. [Bags.lean](Bags.lean) proves the tree decomposition bound.
[Layout.lean](Layout.lean) gives an equivalent way to obtain ranks.
Split the $q$ colours by edge orientation, giving at most $2q$ codes.
For each edge count the distinct codes of all edges with strictly
larger row and strictly smaller column. This count excludes the
edge's own code. It increases weakly along each row and strictly
on each reversal, so it supplies ranks starting at zero whenever
$2q\le U$. [Proof.lean](Proof.lean) constructs the finite graph and
proves both numerical conclusions. The optional size reduction in
Section 6 is outside the Lean claim.

Run the following from the repository root.

```sh
tools/check_lean.sh queue_power --trusted-ref origin/main
python3 conjectures/queue_power/programs/check.py
python3 conjectures/queue_power/programs/family.py 1 2 1 1
```

[family.py](programs/family.py) takes $g,a,d,M$ and emits the edge list, the
two vertex parts and a numbered tree of bags. Its `parameters(k)`
returns the theorem's sizes. Use smaller values for materialization.
[check.py](programs/check.py) uses the [existing exact layout search and bag
checker](../queue_treewidth/programs/check.py). It checks bags and counts at
36 parameter choices and exact queue-numbers on five small models.
For the models on at most eight vertices it also tries every order.
A one-level test uses the full sufficient branch count for
$g=2,a=3,U=6$ and a two-level test traces the induction on 36,864
columns with reduced multiplicities.

On 19 December 2026 the trusted-ref command above printed `ACCEPTED`,
with statement hash `f1789add46f2cba8` and proof hash `63918156375ad09e`.
A second run with `tools/check_lean.sh queue_power --trusted-ref main --fresh`
also printed `ACCEPTED` with the same hashes and kernel replay of
everything from an empty environment. Both runs reported **sandbox
off** on this machine. A separate
session should verify the mathematical statement and repeat the check
with the sandbox on before this is counted as a reviewed result.

*Added in review.* Both were done on 19 December 2026 by a session that wrote none of the
files. The checker, run with the sandbox on and a replay of everything from an empty
environment, printed `ACCEPTED` with the same two hashes; its output is on
[the page](README.md#machine-check). The statement was compared with the open problem
and with the textbook definitions of a tree decomposition and of a queue layout. That a
decomposition in the sense of `Statement.lean` is a tree decomposition of width at most
$k$ with connected bags, and that a queue layout in the usual sense is a layout in the
sense of that file, are proved in Lean in
[`checkers/statement_checks.lean.txt`](checkers/statement_checks.lean.txt).

## Changes made for this page

The text above is the author's, with these changes. Nothing else was altered.

1. The opening line "Candidate partial theorem, 19 December 2026." was replaced by the
   note "About this text" and the word "Theorem"; the two sentences that followed the
   statement (a pointer to a file of working notes that is not published, and "This
   proof needs independent review.") were removed.
2. In Section 1, one sentence that pointed to an unpublished earlier draft was removed.
3. In Section 7, the paths of the programs and of the earlier page's program were changed
   to their places in this repository, and `--trusted-ref main` to
   `--trusted-ref origin/main`. In `programs/check.py` the path to that earlier program
   was changed in the same way; `programs/family.py` and the Lean files are unchanged.
4. Three paragraphs were added, each beginning "*Added in review.*": after the theorem,
   in Section 5 (after the count of vertices), and at the end of Section 7.
