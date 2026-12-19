# A superpolynomial lower bound for queue-number in terms of treewidth

> **About this text.** This is the proof as its author, OpenAI's GPT-6.3 Astra, wrote it
> on 19 December 2026, before anyone else had checked it; that is why it says "would
> answer" and "if the argument stands up to review". **The theorem is checked in Lean in
> full**: the checker accepts [`Statement.lean`](Statement.lean) with no hypotheses
> (Section 7 and [the page](README.md#machine-check)). The text was then reviewed with
> Claude: the Lean statement was compared with the open problem and with the textbook
> definitions, the checker was run again, and this text was read once in full, with no
> hole found. It was not reviewed line by line, because the kernel checks the proof; no
> mathematician has read it. The Lean proof assumes nothing from the literature. Every
> paragraph the review added begins "*Added in review.*"; the other changes to the
> author's wording are listed at the end, under "Changes made for this page". The open
> problem, the review and the earlier work are on [the page](README.md).

**Theorem.** For every integer $D\ge 1$ there is
a finite simple bipartite graph of treewidth at most $256 D^5$ with
queue-number at least $2^{D-2}$. Consequently, for $k\ge 256$,
$$
 Q(k)\ \ge\ 2^{\lfloor(k/256)^{1/5}\rfloor-2}.
$$
Here $Q(k)$ is the maximum queue-number at treewidth at most $k$.
This would answer the polynomial part of Dujmović, Morin and Wood's
problem 4 negatively. It leaves a gap to Wiechert's $2^k-1$ upper
bound.
A Lean proof of the graph bound and the eventual inequality for
every fixed power appears in this folder. Section 7 explains the
two graph constructions.

**Explicit quadratic consequence.** The displayed bound gives
$Q(k)>k^2$ for every $k\ge256\cdot82^5=949\,093\,998\,592$.
Indeed $2^{D-2}>(256(D+1)^5)^2$ at $D=82$ by direct calculation,
and on increasing $D$ the right side grows by a factor at most
$(84/83)^{10}<2$. This threshold is a written corollary. No optimality
is asserted.

*Added in review.* The bound is a step function of $k$: for $256D^5\le k<256(D+1)^5$
it gives $\lceil 2^D/4\rceil$ queues. It says nothing for $k<256$, and at
$k=800\,000$ ($D=5$) it gives only eight queues. It is larger than the published lower
bound $k+1$ (Wiechert, 2017) for every $k\ge17\,752\,052\,992$ ($D\ge37$), and
larger than the bound $k^2/(120\lceil\log_2k\rceil)$ of
[the earlier page](../queue_power/) for every $k\ge345\,632\,027\,392$ ($D\ge67$).
The threshold for $k^2$ above was computed again and is right; for $k^3$ it is
$k\ge10\,259\,108\,462\,592$ ($D\ge132$).
[`checkers/thresholds.py`](checkers/thresholds.py) computes these numbers with exact
arithmetic. Every graph of treewidth at most $k$ is contained in a $k$-tree, and adding
edges cannot lower a queue-number, so the theorem also gives $k$-trees with this
queue-number.

*Added in review.* The author's working notes, which are not published here, say that
the use of ordered incidences and of repeated branches follows notes 04, 05, 25 and 27
of the public project
[`123dd114514/queue-number-treewidth`](https://github.com/123dd114514/queue-number-treewidth),
and two earlier drafts of the author's own, one of which is
[the earlier page](../queue_power/). What that project claims is on
[the page](README.md#is-it-new).

## 1. What a queue layout would give

Call the parts rows and columns. Restrict a vertex order to each part.
Colour each edge by its queue and the bit saying which part comes first
on that edge. For two edges of the same colour we have
$$
 (x,y), (x',y')\quad\text{and}\quad y<y'
 \quad\Longrightarrow\quad x\le x'.                       \tag{1}
$$
Indeed, if $x'<x$, then either $x'<x<y<y'$ or $y<y'<x'<x$.
Both give strict nesting in one queue. In particular we need only
force many colours subject to (1), allowing arbitrary orders on the
two parts. No condition on colours along a fixed row is needed.

The construction will evaluate a full binary tree, left to right.
At each node it keeps a short list of rows, called a packet, to use
at the parent. A column at the end sees only the final packet.
Nevertheless, in any two orders, many earlier rows will each own
a colour throughout an interval. The point of evaluating the left
child first is that its packet stays available while evaluating the
**whole** right subtree. This will order the intervals by inclusion.

## 2. Construction and width

Use the following integers.
$$
 b=16D^3,\qquad N=4Db,\qquad s=N-b,\qquad
 k_0=256D^5,\qquad U=2^D,\qquad M=2k_0 U^2+1 .
$$
Fix a full binary tree of height $D$ with $2^D$ leaves. Process its
nodes in postorder (left, right, parent). Distinguish this fixed tree
from the **tree of choices** below. Each path of choices executes the
entire postorder. Make separate copies of every continuation, even
when choices give the same lists. Every newly created vertex is fresh.

Maintain a stack of packets, each a list of $N$ rows with repetitions
allowed. Start with an empty stack. At a node $v$ do the following.

* At a leaf introduce one row $x_v$ before branching. At an internal
  node the top two packets are the outputs of the two children. Their
  concatenation, of length $2N$, is the input list.
* Make $M$ branches, each with a private new row $z$, its selector.
  The rows on the stack and the new leaf row, if any, are shared
  by all these branches.
* Within each branch, at a leaf use the single list of $s$ copies of
  $x_v$. At an internal node take **all** ordered samples of length
  $s$ from the $2N$ input positions, with replacement, as separate
  choices. In either case prepend $b$ copies of $z$ to the list.
  This is the output packet of $v$.
* For each such choice, remove the two input packets if internal,
  push the output packet and continue with the rest of the postorder.
  Other packets stay unchanged.

After processing the root, create a single column adjacent to the
distinct entries of the one remaining packet. These are all the edges.
In particular there is no promise that an earlier selector meets every
column below it. A branch includes **all** its sample choices and
continuations. Its columns are all the terminal columns below it.

There is a tree decomposition on the tree of choices. Just before
branching use a bag of all stack rows and the new leaf row if present.
For each branch attach a bag adding its selector. Attach the next
pre-branch bag separately for every sample choice, or the final packet
and its column as a terminal bag. A row is introduced once, and once
it disappears on a path it never reappears there. Thus the bags of
each vertex form a nonempty connected subtree. Every edge is covered
in a terminal bag. Evaluating a subtree of height $h$ needs at most
$h+1$ stack slots in addition to those present at its start, by
induction since the right subtree starts with one extra packet.
Hence the largest bag has size at most
$(D+1)N+2\le k_0+1$.

## 3. Intervals and the choice of branch

Fix orders and a colouring satisfying (1) with at most $U$ colours.
With more colours the desired lower bound on colours already holds.
We select one path in the tree of choices. At a step of this path
call the rows in the pre-branch bag shared. There are at most $k_0$
of them. Order the $M$ branches at this step by their selectors.

For each branch $B$ and colour $c$ used on its selector, let
$I(B,c)$ be the closed interval in the **global** column order from
the first to the last column of $B$ meeting its selector in colour
$c$. A singleton is allowed. For fixed $c$, the nonempty intervals
are strictly ordered by branch order. Indeed the selectors are
distinct and the branches have disjoint columns, so (1) excludes any
reversal.

Record a triple $(c,x,t)$ in $B$ when a shared row $x$ has an edge
of colour $t$ at some column **of $B$** in $I(B,c)$. This column
need not meet the selector. Mark the first and last branch recording
each triple. At most $2k_0U^2<M$ branches are marked. Choose an
unmarked branch $B_v$ and write $z_v$ for its selector.

For **every** interval $I=I(B_v,c)$ and every recorded edge $(x,y)$
as above there are columns $y^-,y^+$ of two other branches at this
same step with
$$
 y^- < I < y^+,\qquad (x,y^-), (x,y^+)
                 \text{ both of colour }t.                 \tag{2}
$$
The strict inequalities hold for the entire interval, by the ordering
for fixed $c$. Two consequences will be used repeatedly.

* **Exclusivity.** Every edge of colour $t$ anywhere in $I$ has row
  $x$, by (1) applied to the two bounding edges.
* **Containment.** If $x=z_u$ is a selector from a previous step on
  our path, both bounding columns are in $B_u$, since the entire
  present step lies below that choice. Hence $I\subseteq I(B_u,t)$.

These conclusions use a witness column in the selected branch. The
bounding columns need only belong to the earlier branch $B_u$ in the
second conclusion. They lie outside $B_v$.

## 4. Choosing the sample at an internal node

For any rows in a list, count missing **positions**, with repetition.
A row is present relative to $(B,I)$ if some column of $B$ in $I$
is adjacent to that row. Different rows may use different columns.

At an internal step $v$, consider each $I=I(B_v,c)$. Let $a_I$ be
half the number of input positions missing relative to $(B_v,I)$,
and $m_I$ the number of missing positions of a proposed sample in
the same sense. Crucially, all the sets of missing input positions
are fixed before we choose the sample, since they use the entire
branch. We can choose one sample such that simultaneously
$$
 \beta a_I\le m_I+4D^2,\qquad \beta=1-\frac{1}{2D}.          \tag{3}
$$

To see this take a uniform independent sample with replacement. Put
$\lambda=1/(4D)$. For one interval the missing probability per draw
is $p=a_I/N$ and $s=(1-\lambda)N$. Thus
$$
 \mathbb E e^{-\lambda m_I}
 =(1-p(1-e^{-\lambda}))^s
 \le e^{-sp(1-e^{-\lambda})}
 \le e^{-\lambda\beta a_I}.
$$
Here $1-e^{-\lambda}\ge\lambda/(1+\lambda)\ge
\lambda(1-\lambda)$ and $(1-\lambda)^2\ge\beta$.
By Markov's inequality the probability of violating (3) is at most
$e^{-\lambda 4D^2}=e^{-D}$. There are at most $2^D$ intervals, and
$(2/e)^D<1$. Choose a sample satisfying (3) and continue. At leaves
there is only the branch to choose. This finishes the selection of a
single path, including its terminal column $y_*$.

## 5. Recovering a large set of leaves

Work now from the root of the binary tree down. At the root test its
output packet for presence at $y_*$ alone, so the missing count is
zero. At any reached node $v$ let $m_v$ be its output packet's missing
count in the test it receives. Stop at $v$ if $m_v\ge b$. Otherwise
call it successful. Its selector is present since that row occurs
$b$ times. Pick one witnessing edge on $z_v$ in the test, of colour
$c_v$, and set $I_v=I(B_v,c_v)$.

At a successful internal node $v$ give **both** children the test
for presence relative to $(B_v,I_v)$. Thus for a successful nonroot
node $u$ with parent $v$, the chosen edge on $z_u$ has a column
of $B_v$ in $I_v$. The row $z_u$ was shared at $v$ as part of the
input. Containment in Section 3 gives $I_v\subseteq I_u$.
Moreover the columns witnessing presence in the test received by
$v$ are in $B_v$ and in $I_v$. At the root this follows from the
choice of $c_v$, and elsewhere from the just-proved containment and
the chronological order of branches.

In particular the number of sample positions missing relative to
$(B_v,I_v)$ is at most $m_v$. The input positions missing there are
exactly those counted by the children's tests. Equation (3) yields
$$
 \beta\,\frac{m_{\rm left}+m_{\rm right}}2
       \le m_v+4D^2.                                       \tag{4}
$$
Give each reached node at depth $i$ weight $(\beta/2)^i$.
Multiply (4) by the parent's weight and sum over all successful
internal nodes. The missing counts cancel at intermediate nodes,
the root starts at zero, and successful leaves contribute nonnegative
terms. Since the total weight at each depth is at most one,
$$
 b\sum_{v\ {\rm stopped}}(\beta/2)^{i(v)} \le 4D^3.
$$
By Bernoulli's inequality $\beta^D\ge 1/2$. The fraction of leaves
lost to stopped nodes is therefore
$\sum_{v\ {\rm stopped}}2^{-i(v)}\le 8D^3/b=1/2$.
There are at least $2^{D-1}$ successful leaves.

## 6. Why different leaves cost different colours

For a successful leaf $u$, the $s\ge b$ copies of $x_u$ guarantee
a witnessing edge on $x_u$ in its received test. That edge is in
$B_u$ in $I_u$, as shown above. Denote its colour by $t_u$.
Since $x_u$ was shared at $u$, exclusivity in Section 3 reserves
$t_u$ for $x_u$ throughout $I_u$.

Take any two successful leaves $u,w$ in that left-to-right order.
Let $v$ be their least common ancestor and $l,r$ its left and right
children. The selector edge chosen for $l$ has some column $y$ of
$B_v$ in $I_v$ and colour $c_l$. Consider the step at $w$.

1. The packet of $l$ was on the stack throughout evaluation of the
   right subtree, so $z_l$ was shared at $w$.
2. The column $y$ belongs to $B_w$, since $v$ was processed after
   $w$ on the selected path. Also $y\in I_v\subseteq I_w$ by
   parent-to-child containment along the successful path to $w$.
3. Apply containment at $w$ to this very edge on $z_l$. It gives
   $I_w\subseteq I(B_l,c_l)=I_l\subseteq I_u$.

Thus the edge chosen for $x_w$ lies inside $I_u$. Since $x_w\ne x_u$,
it cannot have colour $t_u$. This proves pairwise distinctness even
when the selectors of leaves have long since left the stack. For this comparison it
suffices that the selector of the left child of their least common
ancestor survives across the right subtree.

There are at least $2^{D-1}$ colours, so Section 1 gives at least
$2^{D-2}$ queues. Taking $D=\lfloor(k/256)^{1/5}\rfloor$ proves
the stated bound. Its logarithm grows faster than any constant times
$\log k$, excluding every polynomial upper bound if the argument
stands up to review.

## 7. Comparison with the Lean proof

[Statement.lean](Statement.lean) uses the disjoint sum of the two parts
as the vertex type. The parent and depth fields of a decomposition give
a finite rooted tree. For each vertex, following parents from any bag
containing it must reach its home bag through bags containing it.
The two strict inequalities in the layout definition exclude nesting,
with no restriction on edges that share an endpoint.

The first conjunct of the claim is $2^D\le4q$ at width $256D^5$.
The second quantifies over integers $C,d\ge0$. For all sufficiently
large $k$ it gives a graph of treewidth at most $k$ requiring more
than $Ck^d$ queues. This excludes real-coefficient polynomial bounds
too. For a polynomial of degree $d$ take an integer $C$ greater than
the sum of the absolute values of its coefficients. At any treewidth
between $0$ and $k$, for $k\ge1$, the polynomial is at most $Ck^d$.

The two proofs make different choices of witness graph. The graph
in [Arena.lean](Arena.lean) provides **all** permitted subsets of rows.
At each node there is a new row and one column adjacent exactly to its
bag of rows. For every subset of fewer than $k_0$ rows in the current
bag there are $M$ children inheriting this subset together with their
own new row. The children are indexed by letters, with a code for the
subset and an index for the copy. A node is a word of length at most
$3\cdot2^D-1$. Deleting the first letter gives its parent. A bag with its
one column has size at most $k_0+1$.

The choice of any sample in this graph can be deferred until the next
step, which keeps its distinct rows. No separate child is needed for
two samples giving the same set. A leaf takes two steps, first for its
shared row and then for its selector. An internal node takes one step
after processing its children. The final selector's own column meets
all the output rows. Extra incidences in the graph are harmless since
the sampling estimate applies to any fixed family of missing sets.

Here is the correspondence between the main arguments.

* [Intervals.lean](Intervals.lean) proves (1) and the bracketing
  property. It stores a span as the columns **of the branch** in the
  interval. Every use of containment concerns such columns.
* [Sampling.lean](Sampling.lean) sums exponential weights over all
  samples. [Lists.lean](Lists.lean) specializes the estimate to
  witnesses in spans. [Count.lean](Count.lean) proves the weighted
  bound on losses by induction.
* [Certificates.lean](Certificates.lean) packages the comparison
  between siblings in Section 6. For a test set of columns $A$, a
  domain $Y$ and a set of rows $T$, take the intersection inside $Y$
  of all spans on rows of $T$ in colours witnessed on $A$. This is
  called $\mathrm{inside}(Y,T,A)$. A subtree starts in domain $Y$ with
  earlier rows $T$ and finishes in the smaller domain $Z$ with output
  packet $p$. Each counted colour has a witness in
  $\mathrm{inside}(Y,T,A)$ and is exclusive to its witness row throughout
  $\mathrm{inside}(Z,\mathrm{rows}(p),A)$. Its row lies in $Y\setminus Z$.
  At a joint test the right child starts in the left child's final
  domain and carries all the left packet's rows. Thus its witness
  columns lie in the left child's region of exclusivity, while its
  witness rows lie outside the left child's set of witness rows.
* [Proof.lean](Proof.lean) evaluates the binary tree, applies the
  certificate to the singleton final column and derives both claims.
  For the second it uses $D=2^n$ at the largest $n$ with
  $256(2^n)^5\le k$. The proof works, for example, from
  $k\ge256(2^{16(C+d+1)})^5$. This threshold was chosen for simple
  arithmetic.

Run the structural tests with
`python3 -B conjectures/queue_quadratic/programs/check_small.py` from the
repository root. These use reduced parameters, including small enough
examples for exact vertex-order search. The tests are not a hypothesis
of the Lean proof.

## 8. Where the method stops, and what the review did

*Added in review.* The author's text ends with a section, and four notes that go with
it, on why this method gives a fifth root in the exponent and no more. They are written
arguments outside the Lean theorem. They were not reviewed and are not published here.
One fact from them was checked in review, for the graph of the Lean proof
([Arena.lean](Arena.lean)). In that graph a row is joined only to columns of nodes at or
below its own node, because the bag of a node contains only rows of that node and of
nodes above it. Put all rows first and all columns after them, both in the same
depth-first order of the nodes, and give each edge the queue numbered by the depth of
its row. Two edges of one queue with different rows have rows at the same depth, so the
subtrees below these rows are disjoint, and the columns come in the same order as the
rows: the edges are not nested. Nodes have depth from $0$ to $3\cdot2^D-1$. So this
graph has a queue layout with $3\cdot2^D$ queues, and its queue-number lies between
$2^{D-2}$ and $3\cdot2^D$. A better count of the queues of the same graphs can therefore
gain at most the factor twelve. A bound of the form $c^k$ would need graphs of much
smaller treewidth for the same number of queues; whether such graphs exist is open, and
the upper bound $2^k-1$ does not exclude them. This remark is not part of the proof and
is not checked in Lean.

*Added in review.* The review was done on 19 December 2026 by a session that wrote none
of the files. The checker, run with the sandbox on and a replay of everything from an
empty environment, printed `ACCEPTED` with the author's two hashes; its output is on
[the page](README.md#machine-check). The statement was compared with the open problem
and with the textbook definitions of a tree decomposition and of a queue layout. Its two
definitions are, character for character, those of [the earlier page](../queue_power/).
That a decomposition in the sense of `Statement.lean` is a tree decomposition of width
at most $k$ with connected bags, that a queue layout in the usual sense is a layout in
the sense of that file, that the first half of the claim gives $2^{D-2}\le q$, and that
the second half contradicts every bound of the form $Ck^d$, are proved in Lean in
[`checkers/statement_checks.lean.txt`](checkers/statement_checks.lean.txt).

## Changes made for this page

The text above is the author's, with these changes. Nothing else was altered.

1. The opening words "Candidate, 19 December 2026." were replaced by the note "About
   this text" and the word "Theorem". Two sentences of the opening paragraph were
   removed: a pointer to a file of working notes that is not published, and "Both the
   statement and priority need independent review."
2. In Section 7, the path of the program was changed to its place in this repository.
   A sentence that pointed to an unpublished note on the cost of the sampling estimate
   was removed, and the sentence after it, "Neither the tests nor the limitation is a
   hypothesis of the Lean proof.", became "The tests are not a hypothesis of the Lean
   proof." In `programs/check_small.py` the path to a program of
   [the first page](../queue_treewidth/) was changed; the Lean files are unchanged.
3. The author's Section 8, "Why the exponent stops here", which summarised four
   unpublished and unreviewed notes, was removed. The Section 8 above replaces it.
4. Four paragraphs were added, each beginning "*Added in review.*": two after the
   theorem, and the two of Section 8.

