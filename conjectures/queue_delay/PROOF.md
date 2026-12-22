# The proof in words

This is an account of the Lean proof in this folder, step by step, written with Claude
from the Lean files. The proof itself is by OpenAI's GPT-6.3 Astra, and what counts as
checked is the Lean version. Each section names the file that contains it.

**Theorem.** For every integer D ≥ 1 there is a finite bipartite graph of treewidth at most
32·D³ in which every queue layout has at least 2^D/4 queues.

Fixed throughout: D ≥ 1, L = 2^D, N = 8·D², k = 32·D³, H = L + 1 and M = 2·k·L² + 1.

## 1. The graph (`Arena.lean`)

Take a rooted tree of height H. Every node t carries a set bag(t) of at most k nodes: t
itself and some of the nodes above it. The root has bag {root}. A node t at depth less
than H has M children for each subset A of bag(t) with fewer than k elements, and each of
these children s has bag(s) = {s} ∪ A.

The graph has one **row** and one **column** for each node, and row x is joined to column y
when x ∈ bag(y). It is finite and bipartite.

*Treewidth at most k.* Use the tree itself, with the rows of bag(t) and the column t
together at the node t. That is at most k + 1 vertices. Column y occurs once. Row x occurs
at x and only at nodes below x, and if x ∈ bag(y) for some y ≠ x, then x also lies in the
bag of the parent of y. So its places are connected.

## 2. From queues to colours, and intervals (`Intervals.lean`)

Suppose the graph has a queue layout with q queues. Colour every edge by its queue and by
which of its two ends comes first: U = 2q colours. From here on look at the order of the
rows and the order of the columns separately. Then

> **(M)** if edges xy and uv have the same colour and column y comes before column v, then
> row u does not come before row x.

Otherwise the two edges would be nested: if rows come first in both, the order is u, x, y,
v; if columns come first, it is y, v, u, x.

Write V(t) for the set of nodes at or below t. For a set Y of columns, a row x and a colour
c, let I(Y, x, c) be the columns of Y that lie between two columns of Y joined to x by the
colour c (these two included). For a node s write J(s, c) = I(V(s), s, c).

Let t be a node, T a set of rows and A a set of columns. Call A **fenced for T at t** if for
every edge xy with x ∈ T and y ∈ A, of colour c say,

1. A ⊆ I(V(t), x, c), and
2. x is the only row joined by the colour c to a column of A.

**Lemma 1.** Let t have depth less than H, let T ⊆ bag(t) have fewer than k elements, and
let U ≤ L. Then t has a child s with bag(s) = {s} ∪ T such that J(s, c) is fenced for T at t
for every colour c.

*Proof.* Look at the M children s with bag(s) = {s} ∪ T, in the order of their rows. For a
fixed colour c, if s comes before s′, then all of J(s, c) comes before all of J(s′, c).
Otherwise some column r below s, joined to s by c, would come after some column l below s′,
joined to s′ by c, against (M). (They are different columns, being in different subtrees.)

For x ∈ T and colours c, d, mark the children s for which some column of J(s, c) is joined
to x by d. For each triple (x, c, d) at most two children are the first or the last marked
one, and there are at most k·U² triples. As M > 2·k·U², some child s is neither first
nor last for any triple. Now let x ∈ T be joined by d to a column of J(s, c). Then there
are marked children before and after s, so there are columns y′ and y″ in V(t), joined to x
by d, with y′ before all of J(s, c) and y″ after it. This gives 1. If a row u is joined by d
to a column of J(s, c), then (M) for y′ and this column, and for this column and y″, says
that u is not before x and x is not before u. So u = x, which is 2. ∎

## 3. Histories (`Bank.lean`)

Walk down the tree from the root. In each move, go from the present node t to the child s
of Lemma 1, for a set T ⊆ bag(t) of **live** rows. The new live set may be any subset of
T ∪ {s} (it lies in bag(s)) with fewer than k elements. How to choose it is section 4. At
the root T is empty.

During the walk keep a family F of **histories**, which are sets of rows visited so far. At
the start F contains only the empty set. When s arrives, choose for each colour c one
history P(c) of F and add P(c) ∪ {s} to F. So after n moves F has at most 1 + n·U members,
and every new history is an old one with the new row added.

> **(V)** For every S ⊆ T and every set A of columns that is fenced for S at the present
> node, there is a P ∈ F such that (a) every row of S joined to a column of A is in P, and
> (b) there are at least |P| colours c for which every row joined to a column of A by the
> colour c is in P.

**Lemma 2.** The histories P(c) can be chosen so that (V) holds all the time.

*Proof.* It holds at the root with P = ∅. Suppose it holds at t. For each c, let P(c) be a
history given by (V) for S = T and A = J(s, c), which is fenced for T at t by Lemma 1. To
prove (V) at s, let S ⊆ T ∪ {s} and let A be fenced for S at s.

*If s ∈ S and s is joined to a column of A*, by the colour c say, then A ⊆ J(s, c) by 1. Take
P = P(c) ∪ {s}. For (a), the other rows of S are in T, and those joined to a column of A are
in P(c). For (b), take the |P(c)| colours belonging to P(c). The colour c is not one of
them, because s is joined by c to a column of J(s, c) and s is not in P(c). Add c to them:
by 2, only s is joined to A by the colour c. So there are |P(c)| + 1 = |P| colours.

*Otherwise* put S′ = S ∩ T. The set A is fenced for S′ at t as well, because intervals taken
in V(s) are contained in those taken in V(t). The history that (V) gives for S′ at t also
works for S at s.

Making the live set smaller afterwards does no harm, because (V) speaks of all subsets. ∎

**Lemma 3.** At a node t of depth less than H some P ∈ F contains all live rows and has at
most U elements.

*Proof.* Use Lemma 1 once more. The column s is joined to the row s, by the colour c say, so
s ∈ J(s, c). By (V) for S = T and A = J(s, c) there is a P that contains every row of T joined
to the column s. These are all rows of T, since T ⊆ bag(s). By (b), |P| ≤ U. ∎

So it is enough to choose the live sets so that after L moves **every history containing all
live rows has at least L/2 elements**. Then 2q = U ≥ L/2, which is the theorem. The live sets
may depend on everything that has happened. We assume 4q < L, for otherwise there is nothing
to prove. Then U ≤ L − 1, so Lemma 1 applies, and at any time during the L moves

> |F| ≤ 1 + (L + 1)(L − 1) = L² = 4^D.

## 4. The live rows: a stack of blocks (`Sampling.lean`, `Weights.lean`, `Merge.lean`)

A **packet** is a list of N rows, with repetitions allowed. A **block** has a level h, a
packet, and a list of **tests** (B, z), where B is a history and z a real number, its score.
The blocks form a stack, the newest first. The live rows are the rows in the packets. For a
packet p and a history B, let p[B] be the number of positions of p whose row is in B.

*Arrival.* When the row s arrives, put a new block on the stack: level 0, a packet of N
copies of s, and a test (B, 0) for every history B of the new family F.

*Merging.* If there are now four blocks of the same level h, call them a, b, c, d from the
newest to the oldest. Choose a **sample** p of the packets of c and d: a packet that has in
each position the entry of c or the entry of d in that position. Replace c and d by one block
of level h + 1 with the packet p and all the tests of c and of d. In the two newer blocks a
and b, replace every test (B, z) by (B, z + Δ(B)), where

> Δ(B) = (2·p[B] − c[B] − d[B]) / (2D) − 1.

If there are now four blocks of level h + 1, go on in the same way. In the end every level
has at most three blocks, and the levels do not decrease from the newest block to the oldest.

This is the new idea: a sample is drawn only when two newer blocks of the same size are
there, and it is the tests of those two blocks that watch it. The tests in them were
recorded after the rows of c and d had arrived and before the sample is drawn.

**Lemma 4.** The sample can be chosen so that the sum of e^z over all the tests of a and b
does not grow.

*Proof.* Toss a fair coin for each position. For a fixed B, one position contributes 0 to
2·p[B] − c[B] − d[B] if B contains both of its entries or neither, and otherwise +1 or −1
with probability 1/2 each. So for λ = 1/(2D) the mean of exp(λ(2·p[B] − c[B] − d[B])) is at
most cosh(λ)^N ≤ exp(N·λ²/2) = e, and the mean of exp(Δ(B)) is at most 1. Hence the mean of
the new sum is at most the old sum, and some outcome is no larger than the mean. ∎

So the sum of e^z over all the tests of the stack grows only at arrivals, each time by
|F| ≤ 4^D. It is never more than L·4^D = 8^D < e^(3D). **Every score is at most 3D.**

## 5. The accounts (`Packets.lean`, `Merge.lean`, `Proof.lean`)

**Lemma 5.** After every move, for every history A ∈ F one can choose from each block i a
test (B_i, z_i), such that B_i and A contain the same rows among those of the older blocks,
and

> **(\*)** Σ_i 2^(h_i)·( p_i[A] − D·(h_i + z_i) ) ≤ N·|A|,

where h_i and p_i are the level and the packet of the block i.

*Proof.* At the start there are no blocks. *Arrival of s.* From the new block choose the test
(A, 0). If A is an old history, keep its old choices. The new block adds p[A] = 0, since s is
not in A. If A = B ∪ {s} with B old, use the choices of B for the old blocks. That is allowed,
since A and B contain the same old live rows. The new block adds N on the left, and the right
side grows by N as well.

*Merging.* The tests chosen in a and b agree with A on the rows of c and d, so both have
their scores raised by Δ(A). From the merged block choose the one of the two tests chosen in
c and d that has the larger score. Both agree with A on the older blocks, whose rows have not
changed, and the rows of a block after a merge are among the rows before it. On the left side
of (\*), leaving out the common factor 2^h, the blocks c and d are replaced by a block of
level h + 1, which changes the sum by

> 2·(p[A] − D(h + 1 + max(z_c, z_d))) − (c[A] + d[A] − D(2h + z_c + z_d)),

and the raised scores of a and b change it by −2D·Δ(A) = −(2·p[A] − c[A] − d[A]) + 2D.
Together this is D·(z_c + z_d − 2·max(z_c, z_d)) ≤ 0. So (\*) still holds. ∎

## 6. The end (`Count.lean`, `Proof.lean`)

*There is always room.* A block of level h accounts for 2^h arrivals, so the sum of the 2^h
is the number of moves so far, at most 2^D. If a block has level D, it is the only one.
Otherwise the levels are below D and there are at most 3D blocks. So there are never more
than 3D·N = 24·D³ < k live rows, as Lemma 1 needs.

*The count.* After L moves take the P of Lemma 3, with at most U = 2q elements, and use (\*)
for A = P. All live rows are in P, so p_i[P] = N for every block. The levels are at most D
and the scores at most 3D, so every bracket is at least 8·D² − D·(D + 3D) = 4·D². The sum of
the 2^(h_i) is L. Hence L·4·D² ≤ 8·D²·|P|, that is, |P| ≥ L/2. So 2q ≥ |P| ≥ L/2 and
q ≥ L/4 = 2^D/4, against the assumption 4q < L. ∎

## Where the numbers come from

There are about D levels with up to three blocks each, and a packet has N = 8·D² positions,
which gives the D³. The length D² of a packet comes from Lemma 4: with shorter packets the
scores could rise faster than the terms D·(h + z) pay for. In
[the earlier proof](../queue_quadratic/) packets have 64·D⁴ positions, because there the
losses at each of the D levels are bounded one by one.
