# A lower bound for queue-number at fixed treewidth

> **About this text.** This is the proof as its author, OpenAI's GPT-6.3 Astra, wrote it
> on 18 December 2026. It was then reviewed with Claude, twice; the second review was
> made without sight of the first. Neither found a hole. **The proof as a whole is not
> machine-checked.** Three of its steps are checked in Lean: the score step of Section 3,
> the matching behind inequality (3), and the arithmetic of Section 6 (see
> [Scope of verification](#scope-of-verification)). The construction, the selection of
> copies, the game and the derivation of the inequalities are a written argument only, and
> no mathematician has read it. Every paragraph the reviews added begins "*Added in
> review.*"; the other changes to the author's wording are listed at the end, under
> "Changes made for this page". The section before it, "Statements taken from the
> literature", was added in review. The open problem, the reviews and the earlier work
> are on [the page](README.md).

**Theorem.** For every integer
$k\ge 2$ there is a finite simple graph of treewidth at most $k$ with

$$
\operatorname{qn}(G)\ \ge\ k+\left\lceil\frac{k+1}{16}\right\rceil.
$$

This exceeds the reported $k+2$ bound starting at $k=32$. It leaves
open both polynomial boundedness and the existence of a superlinear
lower bound. The repository checker accepted three parts
in Lean, listed [below](#scope-of-verification).

*Added in review.* For $2\le k\le15$ the bound is $k+1$, which is Wiechert's theorem
of 2017, so the statement is new from $k=16$ on. "The reported $k+2$ bound" is the claim,
for every $k\ge3$, of the public repository named in the next section. That claim is not
refereed and was not checked for this page; nothing below uses it. For $16\le k\le31$ the
bound here equals it. The graphs built below are subgraphs of $k$-trees, and adding edges
cannot lower a queue-number, so the theorem also gives $k$-trees with this queue-number.

## Idea

A rainbow consists of edges with endpoints
$a_1<\cdots<a_s<b_s<\cdots<b_1$ in the vertex order. It costs $s$
queues. Conversely, if no rainbow has size greater than $q$, colour each
edge by the length of a longest rainbow with that edge innermost. Strict
containment forces different colours. We can therefore work with orders.

We use the homogeneous copies and layer weights from the November
[queue-number-treewidth project](https://github.com/123dd114514/queue-number-treewidth/tree/f03136d/docs/derivations)
(notes 25 and 27). We give the needed argument below. We also use the
idea of reserving children on each side of a chosen child, as in
Dujmović, Morin and Wood, Theorem 7.4, for track layouts.

*Added in review.* Note 28 of the same project (13 November 2026, like notes 25 and 27)
should be named as well. It treats four queues and treewidth 3 only and reaches a
reduction, not a bound, but it has small cases of four steps used below: a count of the
layers next to a given layer by a chain of pairs of layers (compare (1)); the weight of a
pair of layers read off a complete bipartite piece (compare
$w(X_i,X_j)\ge\max(r_i,r_j)$); forcing a child to stay in a layer and then building a hard
graph inside that layer (compare the step $m\ge2$ of Section 4); and a reversed matching
around one middle vertex with spare vertices on both sides, which is (3) for $t=1$.

The point here is to keep arbitrary weights. We fill a clique in groups,
one layer per group. We limit the number kept in a layer by its actual
rainbow size plus one. Once at this limit we can replace an endpoint of
the group, shrinking its span. This lets us fill the clique while keeping
the limit. Then we release most of the clique and fill it again. Keeping
some vertices of a later group fixed makes it expensive to revisit an
earlier layer. Keeping vertices at the two extremes bounds the number
of other layers that can take part. Each of these costs comes
out of the excess over $k$.

## 1. Finite graphs and bags

Put $n=k+1$. For $k=2,3,4,5$ the claim follows from
[Wiechert, Theorem 3](https://arxiv.org/pdf/1608.06091), since the extra
term is 1. Take $k\ge6$ henceforth. We define $F_q$ for integers
$0\le q<k+n/16$ and prove by
induction that every order of $F_q$ contains a rainbow of size $q+1$.
Use $F_{\lceil k+n/16\rceil-1}$ for the theorem. Let $F_0$ be a single
edge, rooted at one end, with bags consisting of the root singleton and
then the whole edge. This settles the base case.

For $q\ge1$ put $f=|V(F_{q-1})|$ and set
$$
L=n(2q+3),\quad P=(1+n(2q+2))^n,\quad h=(P+1)L+f,
\qquad b=(2q+1)(2n+n(n+1)+f).
$$

Build a rooted graph $H$ along a tree of bags of height $h$. Start with
a single vertex in the root bag. At every node of depth less than $h$,
for **each** nonempty subset $S$ of the bag of size at most $k$, make
$b$ children. Each gets one fresh vertex $x$, adjacent to exactly $S$
among earlier vertices, and bag $S\cup\{x\}$. This includes the option
of forgetting the last vertex introduced. Different nodes use distinct
fresh vertices.

Write $m=|V(H)|$, $c=(2m+1)!$, $u=q+2$, $a=c(u-1)+1$.
Take $(m+1)! (c+1)^a$ disjoint copies of $H$ and join their roots to
one new common vertex $z$. This is $F_q$, rooted at $z$. Start its
decomposition with $\{z\}$ and attach each copy through a bag consisting
of $z$ and the root of that copy, then the copy's own decomposition.
There is an edge bag for each new edge to $z$. Inside $H$ each edge
appears when its later endpoint is introduced. Occurrences of each
vertex start at its introduction and propagate only from a parent
containing it, so they are connected. Every bag has size at most $n$.
One may contract the redundant singleton at each copy root, so that
each nonroot bag introduces one vertex. This description also gives a
construction by requests for subsets of the current bag.

*Added in review.* Every bag is also a clique: a child's bag is a subset $S$ of its
parent's bag together with one new vertex joined to all of $S$. This is used below
whenever retained vertices of one bag are matched to each other or a span is treated as
an edge.

## 2. Layers and their prices

Suppose an order of $F_q$ has no rainbow of size $q+1$. Label the roles
in $H$ identically in all copies. First keep copies with the same order
of roles and $z$ (at least $(c+1)^a$ copies), then colour each pair of
copies by the order of the two labelled copies and $z$, using their
original indices to tell them apart. There are at most $c$ colours. We can keep $u$ copies with all
pairs alike. Indeed from $(c+1)^a$ indices one can pick $a$ indices,
each time restricting the remaining set to one colour from the chosen
index. From $(c+1)^j$ candidates at least $(c+1)^{j-1}$ remain. Of the
$a$ chosen indices at least $u$ have the same chosen colour.

*Added in review.* The index chosen last has no candidates left and so imposes no
colour; give it any.

Each role increases or decreases with the copy index. Opposite directions
on adjacent roles would give nested copies of that edge, since its
orientation in each copy is fixed. By connectedness we may number the
kept copies so all roles increase. For roles $v<w$ in one copy either
all $v$ precede all $w$, or $v_i<w_i<v_j<w_j$ for all $i<j$. Call the
second case being in the same layer. This relation is convex and
transitive. For transitivity on $v<w<y$ use $y_1<w_2<v_3$ and pair
homogeneity. Convexity follows from $y_i<v_j$ for $i<j$ when the
extremes are together. Thus we have ordered layers, each containing
a block per copy in increasing copy order. The vertex $z$ is outside
each layer.

*Added in review.* In detail: by the first selection, $z$ stands on the same side of a
given role in every kept copy. If $z$ were inside a layer whose first role is $v$ and
whose last role is $w$, it would come after $v$ in the last copy and before $w$ in the
first copy; but $w$ in the first copy does not come after $v$ in the last one. So $z$ is
before or after each whole layer. The one-layer case at the end of this section uses
this.

For a layer $X$ let $D_X$ be the maximum rainbow size within $X$ in
one copy. For distinct layers $X,Y$ let $w(X,Y)=w(Y,X)$ be the maximum
size of a rainbow of edges between them in one copy. These numbers
are zero for empty edge sets. Use $D_X$ as the weight of $[X,X]$
and $w(X,Y)$ for the interval with ends $X,Y$.

**Chain rule.** Any chain of distinct layer intervals under inclusion
has total weight at most $q$. Otherwise discard zeroes and use at most
$q+1$ intervals to exceed $q$. Use one different copy per interval,
taking its witnessing rainbow. For consecutive intervals from outside
in, a shared left end requires the inner copy index to be larger, and
a shared right end requires it to be smaller. Both cannot occur at once.
These constraints orient a path, so distinct indices satisfying them
exist. Nonconsecutive equal ends impose the same inequalities by
transitivity. This gives a strict rainbow on actual vertices.

Each layer therefore has at most $q$ neighbouring layers on either side.
Also $D_X\le q-1$ for every layer. If there are several layers, use
connectedness of $H$ and one incident interval. With just one layer,
an edge from $z$ to a root in another copy can enclose a whole copy
by choosing the indices on the appropriate side.

## 3. Playing inside one copy

For each request $S$ in the tree of $H$, all $b$ possible children
are adjacent to one fixed vertex of $S$. They occupy at most $2q+1$
layers, counting the layer of that fixed vertex. Pick a layer
containing at least $2n+n(n+1)+f$ of them. Allow
as responses the vertices of this group except its first and last $n$
in layer order. Thus each response has at least $n$ siblings on either
side adjacent to all of $S$. The group also contains $n$ vertices in a
single gap relative to any specified set of at most $n$ old vertices
in its layer, by pigeonholing into at most $n+1$ gaps. The vertices
specifying the gaps need not belong to $S$. Play down one branch by
choosing a request and an allowed response at each step. Siblings remain available
as witnesses in the graph even when their branches are never visited.

Put $c_X=D_X+1$. Keep at most $c_X$ vertices of a clique in $X$.
If there are already $c_X$ retained vertices there and a response to
a request containing them is in $X$, it must be strictly inside their
span. Otherwise $c_X$ siblings beyond them match to them in reverse
order and give a rainbow larger than $D_X$. This also rules out such
a response when $c_X=1$.

Here is a bounded integer measuring how far the span $I$ of a group
of at least two vertices has shrunk. Let $e$ be the longest chain of
edges of $X$ strictly enclosing $I$ and strictly nested in each other.
Set the score to $2e+1$ if some such chain admits one further edge
strictly inside all its edges, containing $I$ and sharing exactly one
end with $I$. Otherwise set it to $2e$. Use score zero for a singleton.
Scores are between zero and $2q+1$. At capacity, after an inside
response we can replace one extreme by the response and increase the
score. For odd score drop the shared extreme, so the extra edge now
strictly encloses the new span. For even score drop either extreme.
The old span itself is a clique edge and supplies the extra edge if
$e$ has not already increased.

In particular, starting with a nonempty retained part of a bag obeying
all capacities, we can fill to size $n$ in at most $L$ steps. Request
exactly the retained vertices while their number is below $n$. Add the
response if possible. Otherwise do the replacement just described.
Between increases in size the sum of scores increases and is at most
$n(2q+1)$, but we need a bound on the **whole** run. For each layer
its score can reset only on an addition there. Charge each run of
replacements in a layer at one fixed size to the vertex that first
brought it to that size, or to one initially retained vertex if it
started at that size. At most $n$ charges of at most $2q+1$ replacements
and at most $n$ additions suffice. Each request is permitted because
the retained set stays inside the current bag.

*Added in review.* A shorter way to the same bound: a replacement happens only in a
layer that is at capacity, such a layer stays at capacity, and each replacement raises
its score, which is at most $2q+1$. So each layer sees at most $2q+1$ replacements, at
most $n$ layers hold retained vertices, and with at most $n$ additions a filling takes at
most $n(2q+2)\le L$ steps.

## 4. Freezing the first clique

At the end of a play take any subset of the current bag consisting
of allowed responses on the branch, subject to the capacities. List it
by birth time, grouping consecutive vertices of the same layer. Record
for each group the pair (size, score), in that order. Compare these
lists lexicographically, padding to length $n$ by $(0,0)$. There are
at most $P$ possible records. At the time bounds
$0,L,2L,\ldots,PL$ take the largest record achievable in **at most**
that many steps, allowing the empty set. These maxima do not decrease.
Two consecutive ones agree. Fix a play and selection attaining the
earlier maximum. No improvement is possible even with $L$ more moves.
The selection is nonempty since a first request at the root is possible.

*Added in review.* For the same reason the two equal maxima are not the ones at the
bounds $0$ and $L$. So the fixed play has at most $(P-1)L$ steps, and a continuation by
$L$ steps, or by the $f$ levels used at the end of this section, stays within the height
$h$.

No layer occurs twice in the list of groups. If it did, delete the
intervening groups and truncate after the second occurrence. The first
occurrence has grown, and deletion preserves the capacities.

If fewer than $n$ vertices are selected, request them all. A response
in a fresh layer appends a positive pair. For a response in a selected
layer, truncate the selection just after that layer and add the
response to it. This improves the size, or at capacity we can replace
an extreme and improve the score. In each case all earlier pairs are
unchanged and the new selection is a subset of the new bag. Thus the
maximal selection has size $n$.

Write the distinct layers in birth order as $X_1,\ldots,X_m$ (here
$m$ now counts groups), with sizes $r_i$, and $R=r_1$. Dropping one
group and truncating after the next shows $r_i\ge r_{i+1}$. In any
continuation by at most $L$ steps, a selection obeying the capacities
in the final bag has at most $R$ response vertices per layer, by taking
just that layer as its first group.

We must have $m\ge2$. Otherwise the full bag lies in one layer $X$
with $D_X\ge k$. For any request of size $k$ there, a response outside
$X$ gives an interval of weight at least $k$ by matching the requested
vertices to siblings. Together with the diagonal this costs at least
$2k>q$. Thus every such request gives at least $f$ children in $X$
and again a full bag there. There are at least $f$ levels left. We can
embed $F_{q-1}$ in $X$ by its rooted construction, mapping its root to
a bag vertex and padding each requested subset to size $k$ in the
current full bag. Choose different children even when requests coincide
after padding. At most $f$ are needed at any node, and extra edges do
no harm. By induction $D_X\ge q$, against Section 2.

*Added in review.* In this paragraph "a response outside $X$" means that the large
group of children chosen for the request, as in Section 3, lies in another layer.

## 5. The cost of returning

We have
$$
D_{X_i}\ge r_i-1,\qquad
w(X_i,X_j)\ge\max(r_i,r_j)\quad(i\ne j).
$$
The first inequality is the capacity bound. For $i<j$ the first
vertex of group $j$ had all of group $i$ in its request, since they
survived together to the selected bag. Use its siblings to obtain
the second inequality. The maximum is $r_i$ by the
order of group sizes.

*Added in review.* Here and in (3) one uses that all of an earlier group is born before
all of a later one: the selection is listed by birth time, and no layer occurs twice.

Write $d=q-k$. For any chosen group $i$ and either side in layer order,
$$
\sum_{j\text{ on that side}}(w(X_i,X_j)-r_j)\le d. \tag{1}
$$
For example, for the right side, start with the whole interval of
selected layers and move its left end in one selected layer at a time
until it reaches $X_i$. Each interval before a move pays at least the
size of the group being dropped. Now move the right end in to $X_i$,
taking the indicated row weights, and finish with the diagonal. This
chain costs at least $n-1$ plus the displayed excess. Reflect for
the other side. Thus $d\ge0$, and applying (1) on both sides to
group 1 gives
$$
\sum_i(R-r_i)=mR-n\le 2d. \tag{2}
$$

For any integer $1\le t\le R$ take the prefix of groups of size at
least $t$, ending in layer $B$. Write
$T(t)=\sum_{r_i<t} r_i$. Call the leftmost and rightmost layers of
the prefix $A,C$ respectively, in **layer order**. Retain exactly $t$
vertices in each distinct layer among $A,B,C$ as fixed vertices.
Discard all others. Fill back to $n$ by the rule of Section 3 applied
to the **fresh vertices only**, starting empty and including all fixed
vertices in every request. The bound $L$ still applies, since fixed
vertices use up places and need no replacements. If all $n$ are fixed
there is nothing to do. Each final layer has at most $R$ fresh vertices
by Section 4, using just those vertices as the selection. In particular
there is no need to replace a fixed vertex, even if the combined count
of fresh and fixed vertices in its layer exceeds the capacity.

**Return to an earlier group.** If the new play ever receives a vertex
in a prefix layer $Y$ earlier than $B$ in birth order, then
$$
w(Y,B)\ge r_Y+t, \tag{3}
$$
where $r_Y$ denotes the old size in $Y$. Indeed we have $t$ fixed
vertices of $B$. Before the first and after the last of these in
layer order within $B$, we have at least $n$ reserve siblings on
each side, all adjacent to the entire old group in $Y$. Use the
siblings of the corresponding extreme fixed vertex for each side.
The new response in $Y$ supplies at least $t$ children in a single
gap among the $r_Y$ old vertices, all adjacent to the $t$ fixed
vertices. The gap argument of Section 3 works even for old vertices
no longer retained, since none of them is a new child. Match the
children in reverse order to the fixed vertices. Match the old
vertices before the gap to reserves after the fixed vertices and
those after the gap to reserves before, each in reverse order.
This is one reversed matching of size $r_Y+t$. By (1) at $B$, at
most $\lfloor d/t\rfloor$ earlier layers on each side can receive
a fresh vertex.

*Added in review.* The "children" of this paragraph are the members of the response's
group: children of the requesting node, hence siblings of the response, all in $Y$.

**Layers outside the prefix.** Each such layer receiving a fresh
vertex has weight at least $t$ to each of $A,C$, by their fixed
vertices and the new siblings. Count those to the right of $A$
using the row from $A$ to the right, ending on its diagonal. The
other prefix groups and the diagonal already cost at least
$n-T(t)-1$. Thus there are at most $\lfloor(d+T(t))/t\rfloor$
such layers. Count the rest by the row from $C$ to the left.
This works also for a one-group prefix.

Allowing one more layer for $B$, we obtain for **every** $t$ as above
$$
n\le 3t+R\left(1+2\left\lfloor d/t\right\rfloor
          +2\left\lfloor(d+T(t))/t\right\rfloor\right). \tag{4}
$$
The three fixed groups need not be distinct. We have overcounted
whenever they coincide.

## 6. Arithmetic

Suppose $n>16d$. Write $a=n/R$, $b=d/R$ and list the sizes divided by
$R$ in **increasing** order as $x_1,\ldots,x_m$. Equation (2) gives
$$
\sum_i(1-x_i)=m-a\le2b<a/8.
$$

**Case $a<7$.** If all sizes exceed $d$, take $t=d+1$ in (4). It
gives $n\le R+3(d+1)$, hence $n\le8d+6$ since $2R\le n+2d$.
This contradicts $n\ge7$ for $d=0$ and $n>16d$ for $d\ge1$.
Otherwise the least size is at most $d$, so $d\ge1$ and $R\le3d$.
Since $m<9a/8<8$, we have $n\le6R+d$, hence $15d<6R$.
The two least sizes sum to at least $2R-2d$ by (2), so the second
exceeds $2d$. At $t=2d+1$ both floors in (4) vanish. This gives
$n\le R+6d+3\le9d+3$, again impossible.

**Case $a\ge7$.** Put $U(x)=\sum_{x_i<x} x_i$ for $0<x\le1$.
In (4) take $t=\lceil xR\rceil$, so $T(t)=RU(x)$. Dropping the
floors and multiplying through by $t/R^2$ gives
$$
x(a-1-3x)\le 4b+2U(x)<a/4+2U(x). \tag{5}
$$
Indeed $y(a-1-3y)$ is increasing up to 1, so we may decrease
$y=t/R$ to $x$ on the left.

For $7\le a<14$ the following table gives strict upper bounds on
the first two or three $x_i$. Decimal entries are exact rationals.

| $a$ | $x_1$ | $x_2$ | $x_3$ | lower bound on $m-a$ |
|---|---:|---:|---:|---:|
| $[7,8)$ | .36 | .58 | | 1.06 |
| $[8,9)$ | .34 | .49 | | 1.17 |
| $[9,12)$ | .32 | .44 | .62 | 1.62 |
| $[12,14)$ | .30 | .37 | .45 | 1.88 |

To check each entry $z$ in a row starting at $A$, let $S$ be the sum
of the preceding entries. Substitution gives
$z(A-1-3z)\ge A/4+2S$. This persists for $a\ge A$ as $z>1/4$.
If $x_i\ge z$, only earlier entries can contribute to $U(z)$, so
$U(z)\le S$, contradicting (5). Summing the deficits gives the last
column, always greater than $a/8$.

Finally for $a\ge14$,
$$
U(1/3)+\tfrac12 U(1/2)+\tfrac12 U(2/3)\le m-a.
$$
Indeed each $x_i$ contributes at most $1-x_i$ by checking the four
ranges cut out by these thresholds. But (5) gives a strict lower
bound of $5a/24-55/48$ for the left side, which exceeds $a/8$
when $a\ge14$. This finishes the contradiction in all cases and
the induction.

## Where this approach stops

There is a limit to improving the arithmetic alone. Take six groups of
size $R$ and $d=R$, so $n=6R$. Equation (2) holds with left side zero.
In (4), $T(t)=0$ throughout. For $t\le R/2$ each floor is at least
two, and for $t>R/2$ both floors are one and $3t+5R>6R$. Thus these
constraints alone permit $d=n/6$ for arbitrarily large $n$. This is
a numerical example only. We have no layout realizing it. A possible
next step would be to use several fillings in succession and track
the order of **all** layers visited, since (4) charges a return only
against one later layer and discards the relative order of the rest.

*Added in review (found by the second review).* The limit is lower than this example
shows. Take four groups of size $2s$ and two of size $s$, with $d=s$, so that $n=10s$
and $R=2s$. Then (2) holds with equality, and (4) holds for every $1\le t\le 2s$. For
$t\le s$ both floors are at least one. For $s<t\le 3s/2$ we have $T(t)=2s$, the first
floor is zero and the second is two. For $t>3s/2$ the second floor is one and
$3t+6s>10s$. So (2) and (4) alone permit $d=n/10$ for arbitrarily large $n$: by
themselves they cannot give more than about $k+(k+1)/10$. This too is a numerical
example only. [`checkers/profile_check.py`](checkers/profile_check.py) checks it for
$s\le399$.

## Scope of verification

[Statement.lean](Statement.lean) defines the graph target as
`QueueTreewidth.GraphGoal`. Here $k+\lfloor k/16\rfloor$ is one less
than the asserted lower bound. **The checked theorem `result : Claim`
is partial.** It proves the following three statements.

* [Span.lean](Span.lean) proves the score improvement in Section 3
  given the bound on strict enclosing chains. Positions are natural
  numbers and $E$ records the layer's edges from left to right.
* [Return.lean](Return.lean) proves the reversed matching for (3)
  given the indicated batches and adjacencies. Take $r=r_Y$,
  $(r+1)t$ new children, and $r$ reserve siblings on each side.
  The two position sequences run in opposite directions, giving a
  strict rainbow because the layers are separated.
* [Bounds.lean](Bounds.lean) and [Proof.lean](Proof.lean) prove
  $n\le16d$ from the integer group data satisfying (2) and (4).
  The groups are indexed from zero in increasing order in Lean.
  The witnesses $u,v$ in `Profile.refill` can be the two floors.

The construction, Ramsey extraction, selection of groups, application
of the local lemmas, and derivation of the numerical hypotheses are
written arguments. The full graph proof has not been formalized. The
first checker run on the combined claim on 18 December 2026 returned
`ACCEPTED` with kernel replay and sandbox off. Run at the repository root
with the pinned Lean tools and the trusted main ref available.

```sh
tools/check_lean.sh queue_treewidth --trusted-ref origin/main
```

*Added in review.* The checker was run again with its sandbox on, on 18 and 19 December
2026, the last time in this repository. It printed `ACCEPTED` with the same fingerprints
each time; the output is on [the page](README.md#how-it-was-checked).

For small tests run the following in the folder [`programs/`](programs/) with Python 3.11
or later and assertions enabled. Only the standard library is needed.

```sh
python test.py
python family.py 6 6 1 1 | python check.py 6
python family.py 3 3 1 1 | python check.py 3 --exact
```

[family.py](programs/family.py) takes $k$, height, children per request and
number of copies. It writes JSON with the edges and bags of Section 1.
Vertex $i$ is introduced in bag $i$. The first example checks a
3,998-vertex graph of bag width 6. The second computes queue-number 2
on 19 vertices. [check.py](programs/check.py) searches by inserting vertices
in every gap, pruning only when a rainbow already meets the best
upper bound. The exact option is factorial in the worst case.

[test.py](programs/test.py) compares that search with direct enumeration on tiny
graphs, checks bag counts and connectedness, compares layer chain costs
with actual strict rainbows for every ordered graph on up to four
vertices and every cut into layers, and tests the replacement and
return lemmas. It also checks 89,681 integer profiles through $n=160$
against (4), taking the largest integer $d<n/16$ and using monotonicity
in $d$. These are checks on the method. The proof sizes in Section 1
are far too large to generate in full beyond the base case.

## Statements taken from the literature

*Added in review.* For $k\ge6$ the proof is self-contained: it is an induction that
starts from a single edge, and it proves each tool it uses. The table lists what it
names from elsewhere.

| Statement | Where | Refereed? | How it is used |
|---|---|---|---|
| For each $k\ge2$ there is a $k$-tree with queue-number at least $k+1$ | V. Wiechert, "On the queue-number of graphs with bounded tree-width", Electron. J. Combin. 24(1) (2017), #P1.65, Theorem 3 ([arXiv:1608.06091](https://arxiv.org/abs/1608.06091)) | Yes | Taken as it stands, for $k=2,3,4,5$ only. For $6\le k\le15$ the proof here gives $k+1$ again without it |
| A set of $s$ pairwise nested edges needs $s$ queues; and a vertex order without $q+1$ pairwise nested edges has a layout on $q$ queues | L. S. Heath, A. L. Rosenberg, "Laying out graphs using queues", SIAM J. Comput. 21 (1992), 927–958 | Yes | Only the first half is needed, and it is immediate. The second half is proved in the first paragraph of "Idea" |
| Many copies of a graph glued at a common part can be thinned to copies that are all alike, and these are ordered layer by layer; the largest rainbow of such a layout is the heaviest chain of layer intervals | Notes 25 and 27 of the public repository [`123dd114514/queue-number-treewidth`](https://github.com/123dd114514/queue-number-treewidth/tree/f03136d/docs/derivations) (13 November 2026) | No: an AI-assisted project, not refereed and not checked for this page | The source of Section 2. Section 2 proves again all that it uses, with one common vertex $z$ in place of a common clique, so nothing is taken on trust |
| Small cases (four queues, treewidth 3) of four later steps, listed in the note added to "Idea" | Note 28 of the same repository (13 November 2026) | No, as above | Credit only. The general steps are proved in Sections 4 and 5 |
| Keeping spare children on both sides of a chosen child | V. Dujmović, P. Morin, D. R. Wood, "Layout of graphs with bounded tree-width", SIAM J. Comput. 34 (2005), 553–579, Theorem 7.4 on track layouts ([arXiv:cs/0406024](https://arxiv.org/abs/cs/0406024)), as the author cites it | Yes | An idea, not a statement. Nothing is taken on trust |
| Every graph of treewidth at most $k$ with at least $k+1$ vertices is a spanning subgraph of a $k$-tree | Standard | Yes | Only for the remark on $k$-trees after the theorem |

The repository's own bound $k+2$ for every $k\ge3$ is not used anywhere in the proof.

## Changes made for this page

The author's text is unchanged except in these places.

- The opening: the status line "Candidate partial theorem, 18 December 2026", the sentence
  that the draft needed independent review and a pointer to a working file on prior work
  were replaced by the note "About this text" and the word "Theorem".
- Every paragraph that begins "*Added in review.*" was added by the two reviews: the range
  in which the bound is new and the remark on $k$-trees (after the theorem); the credit to
  note 28 (in "Idea"); that bags are cliques (Section 1); the last index of the selection,
  and why $z$ is outside every layer (Section 2); a shorter count of the steps of a filling
  (Section 3); the length of the fixed play, and the meaning of "a response outside $X$"
  (Section 4); the birth order of groups, and the meaning of "children" in (3)
  (Section 5); the example with $d=n/10$ (in "Where this approach stops"); and the later
  runs of the checker (in "Scope of verification"). None of them changes a step of the
  argument.
- In "Scope of verification", the command names the trusted ref as `origin/main`, which is
  how it is run in this repository, and the three programs are linked in the folder
  `programs/`, where they are.
- The two sections above, "Statements taken from the literature" and this one, were added.
