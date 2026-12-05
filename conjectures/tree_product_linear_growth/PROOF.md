# Tree Product Conjecture, linear-growth case: a disproof

This file is the written proof: the argument a person can read. The whole disproof is
machine-checked in Lean (`Statement.lean`, `Proof.lean` and twelve helper files; the page
of this result quotes the checker's output), and the Lean proof follows the plan of this
file. The statement is in section 0 and the proof in sections 1 to 6. A short account of
the idea is on the page of this result ("Idea of the proof") and in section 7
("Meaning"). How this file was reviewed, what changed between its versions, and the
state before the full Lean check are in section 9.

**What it takes from the literature.** The proof uses no theorem from the literature.
It takes from it only the following.

| Taken from | What | Refereed? | Used in the proof? |
|---|---|---|---|
| R. Campbell, M. Distel, J. P. Gollin, D. J. Harvey, K. Hendrey, R. Hickingbotham, B. Mohar, D. R. Wood, arXiv:2210.13720v1; Electron. J. Combin. 30(3) (2023), #P3.1 | Conjecture 14, the definition of growth, and the convention that $`\mathbb N`$ is the set of positive integers (section 0) | yes | it is the statement that is disproved |
| the same paper, Theorem 13 | a tree-partition of bounded width exists for every graph of linear growth | yes | no; quoted in section 7 only as a consistency check |
| arXiv:2607.03041v1 (Conjecture 1) and arXiv:2608.04659v1 (Conjecture 1.1, case $`d=1`$) | the finite form of the conjecture, with integer-valued $`h`$ | not known to be refereed (arXiv preprints, version 1) | no; cited in section 0 only to say how others state the conjecture |

That a graph is a subgraph of $`T\boxtimes K_g`$ exactly when it has a tree-partition of
width at most $`g`$ on $`T`$ (section 0) is a standard reformulation, and its two-line
proof is the definition of the strong product.

## 0. Statement

Growth: $`f_G(r)=\sup\{|V(H)|:H\subseteq G,\ \mathrm{rad}(H)\le r\}=\max_v|B_G(v,r)|`$.

**Conjecture 14** of Campbell, Distel, Gollin, Harvey, Hendrey, Hickingbotham, Mohar,
Wood (arXiv:2210.13720v1): there are functions $`g,h`$ such that for any $`c\ge1`$ every
graph $`G`$ with $`f_G(r)\le cr`$ is isomorphic to a subgraph of $`T\boxtimes K_{g(c)}`$ for
some tree $`T`$ with $`f_T(r)\le h(c)r`$. The source defines $`\mathbb N`$ as the set of
positive integers (footnote to its first sentence) and $`f_G`$ on $`\mathbb N`$, so all
bounds on growth are statements for integers $`r\ge1`$; this is the source's own
convention, not a reading.

$`G`$ is isomorphic to a subgraph of $`T\boxtimes K_g`$ if and only if there is a map
$`\varphi:V(G)\to V(T)`$ such that adjacent vertices go to equal or adjacent nodes and
$`|\varphi^{-1}(t)|\le g`$ for every node $`t`$ (a *tree-partition of width at most* $`g`$;
the sets $`\varphi^{-1}(t)`$ are the *bags*).

**Theorem.** For every integer $`g\ge1`$ and real $`h\ge1`$ there is a finite graph $`G`$
(planar, of treewidth 2, maximum degree 3) with $`f_G(r)\le45r`$ for all $`r\ge1`$ that has no
tree-partition of width at most $`g`$ on a tree $`T`$ with $`f_T(r)\le hr`$ for all $`r\ge1`$.

**Corollary.** Conjecture 14 is false: if $`g(\cdot),h(\cdot)`$ existed, apply the
Theorem with $`g=g(45)`$ and $`h=\max(1,h(45))`$. The graphs are finite and connected. So the conjecture fails in its finite form, which
is how it is restated as Conjecture 1 of arXiv:2607.03041 and as the case $`d=1`$ of
Conjecture 1.1 of arXiv:2608.04659 (there $`h`$ takes integer values, which changes
nothing). The 2023 wording also allows infinite graphs, and read with disconnected
infinite graphs it fails for a trivial reason (countably many disjoint rays, see
section 7); the result here is about the finite statement.

## 1. The graphs

Parameters: integers $`n\ge1`$, $`M\ge2`$. Put $`N=2^M`$, $`\rho=\tfrac32N+2`$,
$`s_\gamma=M\rho^\gamma`$ for $`\gamma\ge0`$. Write $`v(i)`$ for the 2-adic valuation.

An *atom of generation 0* is a path with $`s_0`$ edges. An *atom of generation*
$`\gamma+1`$ is the path obtained by concatenating, from left to right: a path with
$`s_\gamma`$ edges (*padding*); atoms $`B_1,\dots,B_N`$ of generation $`\gamma`$, where
$`B_i`$ and $`B_{i+1}`$ are joined by a path with $`2^{v(i)}s_\gamma/M`$ edges (the *gap* at
*boundary* $`i`$, of *level* $`v(i)`$); and a path with $`s_\gamma`$ edges (padding). The
row $`B_1,\dots,B_N`$ with its gaps is the *string* of the atom, and the $`B_i`$ are its
*sub-atoms*. Since $`\sum_{i=1}^{N-1}2^{v(i)}=MN/2`$, the gaps have $`Ns_\gamma/2`$ edges
in all and the atom has $`s_\gamma(2+N+N/2)=s_{\gamma+1}`$ edges. All $`s_\gamma`$ are
multiples of $`M`$, so all lengths are positive integers.

Let $`P`$ be an atom of generation $`n`$; its vertices are $`0,1,\dots,s_n`$ (*base
vertices*). It contains atoms of all generations $`0,\dots,n`$ (itself, its sub-atoms,
their sub-atoms, ...); write $`\mathcal A`$ for the set of these. An atom $`A`$ occupies
an interval $`[a,b]`$ of base vertices; $`a,b`$ are its *ends* and $`|A|=b-a`$.
$`G=G_{n,M}`$ is $`P`$ together with, for each $`A=[a,b]\in\mathcal A`$, a new path $`Q_A`$
with $`b-a`$ edges from $`a`$ to $`b`$ (the *rung* of $`A`$), whose internal vertices are new
and of degree 2. Rungs of different atoms are internally disjoint.

Facts used below.
- (laminar) Two atoms are nested or disjoint.
- (ends) Distinct atoms have distinct ends: a proper sub-atom of $`A`$ lies at distance
  at least the padding from the ends of $`A`$, and two atoms of one string are separated
  by a gap with at least one edge. Two atoms that are neither nested nor in one
  string lie in two different sub-atoms of the string of their smallest common atom,
  so they are separated by such a gap as well. So $`Q_A\cap Q_{A'}=\emptyset`$ for $`A\ne A'`$ (as
  vertex sets, ends included), and $`G`$ has maximum degree 3.
- (shape) $`G`$ is planar and series-parallel (the rungs are parallel to a laminar
  family of base intervals), so its treewidth is 2. It is **not** outerplanar when
  $`n\ge1`$: the two ends of a proper sub-atom $`B`$ of $`A`$ are joined by three internally
  disjoint paths (the rung of $`B`$, the base of $`B`$, and the way round through the rung
  of $`A`$). None of this is used in the proof.
- (coverage) The sub-atoms of an atom $`A`$ of generation $`\ge1`$ have total length
  $`Ns_\gamma=|A|\,N/(\tfrac32N+2)<\tfrac23|A|`$.
- (clusters) In the string of an atom with sub-atoms of length $`s`$, a *cluster of
  level* $`j`$ ($`0\le j\le M`$) is the base interval from the left end of
  $`B_{(m-1)2^j+1}`$ to the right end of $`B_{m2^j}`$. It consists of two clusters of
  level $`j-1`$ and the gap of level $`j-1`$ between them, so its length is
  $`c_j=2^js(1+\tfrac j{2M})\in[2^js,\tfrac32 2^js]`$; it has $`2^{j-L-1}`$ gaps of level
  $`L`$ for $`L<j`$, each with $`2^Ls/M`$ edges. The string is the cluster of level $`M`$.

## 2. Lemma 1: $`f_G(r)\le45r`$

(G1) For base vertices $`x,y`$: $`d_G(x,y)=|x-y|`$. A shortest path uses each rung
entirely or not at all (internal rung vertices have degree 2); replacing each rung
$`Q_A`$ by the base segment $`[a,b]`$, which has the same length, gives a base walk of the
same length. Likewise an internal vertex $`w`$ of $`Q_A`$ at distance $`i`$ along $`Q_A`$ from
$`a`$ has $`d_G(w,x)=\min(i+|a-x|,\ |A|-i+|b-x|)`$.

(G2) For every base interval $`W`$ of length $`\ell`$: $`\sum_{A\in\mathcal A,\,A\subseteq
W}|A|\le3\ell`$. By (coverage) and induction the sub-atoms $`j`$ generations below $`A`$
have total length less than $`(2/3)^j|A|`$, so the atoms inside $`A`$ have total length
less than $`3|A|`$; the maximal atoms inside $`W`$ are disjoint.

(G3) Let $`r\ge1`$ and $`W`$ a base interval of length at most $`2r`$. Then at most 6 pairs
$`(A,e)`$ have $`|A|\ge r`$, $`e`$ an end of $`A`$, $`e\in W`$. Proof. Let $`\gamma_0`$ be the
least generation with $`s_{\gamma_0}\ge r`$. (i) Two ends of atoms of different
generations $`\gamma<\gamma'`$, both at least $`\gamma_0`$, are at distance at least
$`s_\gamma\ge r`$: let $`e`$ be an end of $`A`$ (generation $`\gamma`$) and $`e'`$ an end of
$`A'`$ (generation $`\gamma'`$). $`A`$ lies in a unique atom $`A''`$ of generation $`\gamma'`$,
and $`e`$ is at distance at least the padding $`s_{\gamma'-1}\ge s_\gamma`$ from both ends
of $`A''`$. If $`A''=A'`$ this is the claim; otherwise $`A'`$ is disjoint from $`A''`$, so
$`e'`$ is not inside $`A''`$ and is at least as far from $`e`$ as the nearer end of $`A''`$.
(ii) By (i), two ends of atoms
of generations $`\gamma'<\gamma''`$, both above $`\gamma_0`$, are at distance at least
$`s_{\gamma'}\ge\rho r>2r`$. So $`W`$ meets ends of generation $`\gamma_0`$ and of at most
one further generation $`\gamma'`$. (iii) In one generation $`\gamma\ge\gamma_0`$ the two
ends of an atom are $`s_\gamma\ge r`$ apart and different atoms are disjoint, so the
ends in $`W`$, in order, contain no pattern left, right, left, right (length at least
$`2r+1`$); hence at most 4 of them (right, left, right, left); for $`\gamma'>\gamma_0`$
the two ends of an atom are more than $`2r`$ apart, so at most 2. Total at most 6. ∎

(G4) Ball at a base vertex $`x`$. Base vertices: at most $`2r+1`$. By (G1) an internal
vertex of $`Q_A`$ lies in $`B(x,r)`$ only if an end $`e`$ of $`A`$ has $`|e-x|\le r-1`$, and
then at most $`\min(|A|-1,r)`$ internal vertices are reached through $`e`$. Atoms with
$`|A|<r`$ and an end in $`[x-r,x+r]`$ lie in $`[x-2r,x+2r]`$ and contribute at most
$`\sum|A|\le12r`$ by (G2). Atoms with $`|A|\ge r`$: at most 6 pairs $`(A,e)`$ by (G3),
each at most $`r`$. So $`|B(x,r)|\le2r+1+12r+6r\le21r`$.

(G5) Ball at an internal vertex $`w`$ of $`Q_A`$, at distances $`i,i'`$ along $`Q_A`$ from
$`a,b`$: $`B(w,r)\subseteq(\text{at most }2r+1\text{ vertices of }Q_A)\cup B(a,r-i)\cup
B(b,r-i')`$, where $`B(a,r-i)`$ is needed only if $`i<r`$ and $`B(b,r-i')`$ only if $`i'<r`$
(otherwise the ball does not leave the rung on that side); by (G4) at most
$`2r+1+42r\le45r`$ vertices. A subgraph of radius at most $`r`$ lies
in a ball of radius $`r`$. ∎

## 3. Tree-partitions of $`G`$: basic facts

Fix $`g\ge1`$, $`h\ge1`$, put $`K=gh`$, and suppose $`\varphi:V(G)\to V(T)`$ is a
tree-partition of width at most $`g`$ with $`f_T(r)\le hr`$ for all $`r\ge1`$.

$`T`$ may have nodes with empty bags; they count in $`f_T`$ like all others.

(T1) $`D(u,v):=d_T(\varphi u,\varphi v)\le d_G(u,v)`$: a path of $`G`$ maps to a walk.

(T2) For a node $`t`$ and an integer $`m\ge1`$, at most $`Km`$ vertices $`v`$ of $`G`$
have $`d_T(\varphi v,t)\le m`$ (at most $`hm`$ nodes, at most $`g`$ vertices each).

(T3) For $`A=[a,b]\in\mathcal A`$ let $`P_A`$ be the path of $`T`$ from $`\varphi(a)`$ to
$`\varphi(b)`$ and $`\ell(A)`$ its number of edges. **Every node of $`T`$ lies on $`P_A`$ for
at most $`g`$ atoms $`A`$.** Proof: $`\varphi(Q_A)`$ is a walk from $`\varphi(a)`$ to
$`\varphi(b)`$, so it visits every node of $`P_A`$; thus each node $`t`$ of $`P_A`$ has a
vertex of $`Q_A`$ in its bag. The $`Q_A`$ are pairwise disjoint (section 1, ends). ∎

(T4) Let $`\pi`$ be a path of $`T`$. Removing the edges of $`\pi`$ from $`T`$ leaves one
component $`C_q`$ for each node $`q`$ of $`\pi`$; write $`\mathrm{proj}(t)=q`$ for $`t\in C_q`$.
Then $`q`$ is the node of $`\pi`$ nearest to $`t`$. (i) If $`t,t'`$ are equal or adjacent and
$`\mathrm{proj}(t)\ne\mathrm{proj}(t')`$, then $`tt'`$ is an edge of $`\pi`$. (ii) For nodes
$`y,z`$ the path from $`y`$ to $`z`$ runs inside $`C_{\mathrm{proj}(y)}`$ to
$`\mathrm{proj}(y)`$, along $`\pi`$ to $`\mathrm{proj}(z)`$, and inside
$`C_{\mathrm{proj}(z)}`$ to $`z`$; so the edges of $`\pi`$ on it are exactly those between
the two projections.

## 4. Lemma L: gaps cannot carry an atom along a tree path

Constants: $`k=\lceil\log_2(528K)\rceil`$, and $`M`$ with $`M\ge32k`$ and $`M\ge24kK`$.

Setting. $`A=[a,b]`$ is an atom of generation at least 1, with sub-atoms
$`B_i=[a_i,b_i]`$ ($`1\le i\le N`$) of length $`s`$, so $`s\ge s_0=M`$ (used in Step 3 for
$`\lambda_j\ge1`$); $`\pi`$ is a sub-path of $`P_A`$ with at
least one edge, its nodes numbered $`0,\dots,|\pi|`$ starting at the end nearer to
$`\varphi(a)`$ along $`P_A`$. For a base vertex $`x\in[a,b]`$ let $`p(x)`$ be the number of
$`\mathrm{proj}(\varphi x)`$ and $`d(x)=d_T(\varphi x,\pi)`$.

(P0) $`p(a)=0`$ and $`p(b)=|\pi|`$, because $`\varphi(a),\varphi(b)`$ are the ends of
$`P_A\supseteq\pi`$.

(P1) $`|p(x+1)-p(x)|\le1`$, and $`p(x+1)\ne p(x)`$ only if $`d(x)=d(x+1)=0`$, by (T4)(i).
Also $`|d(x+1)-d(x)|\le1`$.

(P2) $`|p(b_i)-p(a_i)|`$ is the number of edges of $`\pi`$ that lie on $`P_{B_i}`$, by
(T4)(ii).

(P3) A *tile* is a maximal set of consecutive vertices of $`[a,b]`$ with $`d>0`$. By (P1)
$`p`$ is constant on a tile. A tile is not all of $`[a,b]`$ (else $`p(a)=p(b)`$), so it has
a neighbour in $`[a,b]`$ with $`d=0`$, and $`d(x)\le`$ (number of vertices of the tile) for
$`x`$ in it. Hence a vertex with $`d(x)>\lambda`$ lies in a tile with more than $`\lambda`$
vertices.

**Lemma L.** In this setting let $`0\le\eta\le1/(32K)`$ and suppose
$`|p(b_i)-p(a_i)|\le\eta s`$ for all $`i`$. Then
```math
|\pi|\le\Bigl(\eta N+\frac{3kN}{2M}+2\Bigr)s\le\Bigl(\eta+\frac kM+\frac2N\Bigr)|A|.
```

Proof. The second inequality holds because $`|A|=(\tfrac32N+2)s\ge\tfrac32Ns`$. For a
set $`I`$ of consecutive base vertices of $`[a,b]`$ write $`|I|`$ for the number of its
vertices and $`R(I)=\max_Ip-\min_Ip`$. (Careful: $`|I|`$ counts vertices, while $`|A|`$,
$`s`$ and $`c_j`$ count edges; a cluster of level $`j`$ has $`|I|=c_j+1`$.)

*Step 1 (count).* For every integer $`\lambda\ge1`$:
$`\#\{x\in I:d(x)\le\lambda\}\le K(R(I)+2\lambda)`$. Indeed the nodes $`\varphi(x)`$ in
question are within $`\lambda`$ of the segment of $`\pi`$ with numbers in
$`[\min_Ip,\max_Ip]`$. That segment has $`R(I)+1`$ nodes and is covered by at most
$`\lceil(R(I)+1)/(2\lambda+1)\rceil\le R(I)/(2\lambda+1)+1\le R(I)/(2\lambda)+1`$
sub-segments of at most $`2\lambda+1`$ consecutive nodes; the nodes within
$`\lambda`$ of such a sub-segment are within $`2\lambda`$ of its middle node. By (T2) at
most $`2K\lambda`$ vertices map there. Total at most $`(R(I)/(2\lambda)+1)2K\lambda`$.

*Step 2 (range).* A *gap step* is a pair $`\{x,x+1\}`$ with $`b_i\le x<a_{i+1}`$. For a
cluster $`I`$ of level $`j`$ let $`W(I)`$ be the number of gap steps in $`I`$ with
$`p(x+1)\ne p(x)`$. Then $`R(I)\le W(I)+\eta s2^j+2s`$. Indeed for $`x<y`$ in $`I`$,
$`p(y)-p(x)`$ is the sum of the increments over the steps between them; the steps
inside a sub-atom lying wholly between $`x`$ and $`y`$ add up to $`p(b_i)-p(a_i)`$, at most
$`\eta s`$ in absolute value; the at most two sub-atoms containing $`x`$ or $`y`$ contribute
at most $`s`$ each by (P1); the gap steps contribute at most $`W(I)`$.

*Step 3 (swallowing).* Put $`\lambda_j=\lfloor c_j/(16K)\rfloor`$ ($`\ge1`$, as
$`c_j\ge s\ge M\ge16K`$). Call a cluster $`I`$ of level $`j`$ *good* if at most $`|I|/4`$ of
its vertices have $`d\le\lambda_j`$. By Step 1, **$`I`$ is good whenever
$`R(I)\le|I|/(8K)`$** ($`KR(I)\le|I|/8`$ and $`2K\lambda_j\le c_j/8<|I|/8`$).
Claim: if $`I`$ is good and $`j\ge k`$, then at most $`2^{k-1}`$ of the $`2^k`$ sub-clusters
of level $`j-k`$ of $`I`$ are not contained in a single tile.
Proof. Let $`u=c_{j-k}+1`$ be the number of vertices of such a sub-cluster. From
$`c_j\ge2^kc_{j-k}`$ and $`2^k\ge528K`$: $`\lambda_j\ge33c_{j-k}-1\ge16u`$. Call a tile
*big* if it has more than $`\lambda_j`$ vertices. By (P3) and goodness the big tiles
contain at least $`\frac34|I|`$ vertices of $`I`$. At most $`|I|/\lambda_j`$ big tiles lie
inside $`I`$ and at most 2 others meet $`I`$. For a big tile $`E`$, the vertices of $`E\cap
I`$ that are not in a sub-cluster contained in $`E`$ lie in one of at most two
sub-clusters that contain an end of $`E`$ (at most $`2u`$ vertices; a sub-cluster of $`I`$
that meets $`E`$ and is not inside $`E`$ contains an end of $`E`$, also when $`E`$ sticks out
of $`I`$) or in the gaps
between the sub-clusters. Those gaps have $`k2^{j-1}s/M\le k|I|/(2M)\le|I|/64`$ edges in
all, hence fewer than $`|I|/64`$ vertices strictly between sub-clusters. So the sub-clusters contained in big tiles have at least
```math
\tfrac34|I|-2u\bigl(|I|/\lambda_j+2\bigr)-\tfrac1{64}|I|\ \ge\
|I|\bigl(\tfrac34-\tfrac18-\tfrac1{64}-\tfrac1{64}\bigr)>\tfrac12|I|
```
vertices, using $`4u\le8c_{j-k}\le8c_j/2^k\le|I|/64`$. Each has $`u`$ vertices and
$`|I|\ge2^ku`$ ($`I`$ contains its $`2^k`$ pairwise disjoint sub-clusters), so at least
$`2^{k-1}`$ sub-clusters are contained in a big tile. ∎

*Step 4 (induction on the level).* Let $`t_1=\lceil\log_2(64K)\rceil`$ ($`<k\le M`$).
Claim: every cluster $`I`$ of level $`t\in[t_1,M]`$ has $`R(I)\le|I|/(8K)`$.
Induction on $`t`$; assume the claim for the levels in $`[t_1,t)`$. (The cluster $`I`$ of
level $`t`$ itself is not assumed good in what follows: only clusters of levels in
$`[k,t)`$ are, and $`k>t_1`$. For $`t<k`$ no set $`\mathcal N_i`$ exists and only the trivial
bound over the at most $`t`$ levels below $`t`$ is used.) First,
```math
W(I)\le3k\cdot2^{t-1}s/M.\qquad(*)
```
A gap step counted in $`W(I)`$ has $`d=0`$ at both ends (P1), so it lies in no tile. It
belongs to a gap of some level $`L<t`$, which lies in a cluster $`J\subseteq I`$ of level
$`L+1`$; $`J`$, and every cluster containing $`J`$, is not contained in a single tile.
All gaps of level $`L`$ in $`I`$ together have $`2^{t-L-1}\cdot2^Ls/M=2^{t-1}s/M`$ steps;
use this for the at most $`k`$ levels with $`L+1>t-k`$. For $`i\ge1`$ with $`t-ik\ge0`$ let
$`\mathcal N_i`$ be the set of sub-clusters of $`I`$ of level $`t-ik`$ not contained in a
single tile. $`|\mathcal N_1|\le2^k`$. If $`t-(i+1)k\ge0`$, every member of
$`\mathcal N_{i+1}`$ lies in a member of $`\mathcal N_i`$, whose level $`t-ik`$ is in
$`[k,t)\subseteq[t_1,t)`$, so it is good by the induction hypothesis and Step 3, and
the Claim of Step 3 gives $`|\mathcal N_{i+1}|\le2^{k-1}|\mathcal N_i|`$. Hence
$`|\mathcal N_i|\le2^{ik-(i-1)}`$. For a level $`L`$ with $`L+1\le t-k`$ let $`i\ge1`$ be the
largest with $`t-ik\ge L+1`$; the counted steps of level $`L`$ lie in members of
$`\mathcal N_i`$, each of which has $`2^{t-ik-L-1}`$ gaps of level $`L`$, so there are at
most $`2^{ik-(i-1)}2^{t-ik-L-1}2^Ls/M=2^{-(i-1)}2^{t-1}s/M`$ of them. Each $`i`$ serves at
most $`k`$ levels. Summing: $`W(I)\le(2^{t-1}s/M)\,k\,(1+1+\tfrac12+\tfrac14+\dots)`$,
which is $`(*)`$.
By Step 2 and $`|I|>c_t\ge2^ts`$:
```math
R(I)\le\frac{3k}{2M}|I|+\eta|I|+\frac2{2^{t}}|I|
\le|I|\Bigl(\frac1{16K}+\frac1{32K}+\frac1{32K}\Bigr)=\frac{|I|}{8K},
```
using $`M\ge24kK`$, $`\eta\le1/(32K)`$ and $`2^t\ge2^{t_1}\ge64K`$. ∎

*Step 5.* The string is the cluster of level $`M`$, so by $`(*)`$ and the first part of
the proof of Step 2 (no cut sub-atoms), $`|p(b_N)-p(a_1)|\le3kNs/(2M)+\eta Ns`$. The two
paddings have $`s`$ steps each. With (P0): $`|\pi|=p(b)-p(a)\le2s+3kNs/(2M)+\eta Ns`$. ∎

## 5. Induction on the number of nested atoms sharing an edge

Let $`\varepsilon_j=(j+1)(k/M+2/N)`$.

**Statement** $`S_j`$ ($`j\ge0`$). Let $`A`$ be an atom of generation at least $`j+1`$ and
$`\pi`$ a sub-path of $`P_A`$ such that there are no proper sub-atoms
$`A\supsetneq B_1\supsetneq\dots\supsetneq B_{j+1}`$ (of any generations) and edge of
$`\pi`$ lying on all of $`P_{B_1},\dots,P_{B_{j+1}}`$. Then $`|\pi|\le\varepsilon_j|A|`$.

**Lemma 2.** If $`\varepsilon_{j}\le1/(32K)`$ for all $`j\le J-1`$, then $`S_0,\dots,S_J`$
hold.
Proof. Induction on $`j`$. We may assume $`\pi`$ has an edge. Let $`B`$ be a sub-atom of
the string of $`A`$ and $`\pi_B=\pi\cap P_B`$ (a path or empty). By (P2), $`|p(b_B)-p(a_B)|`$
is the number of edges of $`\pi_B`$. For $`j=0`$ the hypothesis says that $`\pi_B`$ has no
edge, so Lemma L applies with $`\eta=0`$ and gives $`|\pi|\le(k/M+2/N)|A|`$. For $`j\ge1`$:
$`B`$ has generation at least $`j`$ (as $`A`$ has generation at least $`j+1`$). If $`\pi_B`$ has
no edge its progress is 0. If $`\pi_B`$ has an edge, it is a sub-path of
$`P_B`$, and if there were $`B\supsetneq B_1\supsetneq\dots\supsetneq B_j`$ and an edge of
$`\pi_B`$ on all $`P_{B_i}`$, then $`A\supsetneq B\supsetneq B_1\supsetneq\dots\supsetneq
B_j`$ and that edge would contradict the hypothesis on $`(A,\pi)`$. So $`S_{j-1}`$ gives
$`|\pi_B|\le\varepsilon_{j-1}s`$. Lemma L with $`\eta=\varepsilon_{j-1}\le1/(32K)`$ gives
$`|\pi|\le(\varepsilon_{j-1}+k/M+2/N)|A|=\varepsilon_j|A|`$. ∎

**Lemma 3.** If $`\varepsilon_{g-2}\le1/(32K)`$ (or $`g=1`$), every atom $`A`$ of
generation at least $`g`$ has $`\ell(A)\le\varepsilon_{g-1}|A|`$.
Proof. Take $`\pi=P_A`$ in $`S_{g-1}`$. If $`A\supsetneq B_1\supsetneq\dots\supsetneq B_g`$
and an edge of $`P_A`$ lay on all $`P_{B_i}`$, an end of that edge would lie on the paths
of $`g+1`$ atoms, against (T3). ∎

## 6. Proof of the Theorem

Given $`g,h`$: $`K=gh`$, $`k=\lceil\log_2(528K)\rceil`$, $`M=64gk\lceil K\rceil`$, $`n=g+1`$,
$`G=G_{n,M}`$. Then $`M\ge32k`$, $`M\ge24kK`$, $`k/M=1/(64g\lceil K\rceil)`$ and
$`2/N=2^{1-M}\le1/(64g\lceil K\rceil)`$, so $`\varepsilon_j\le(j+1)/(32g\lceil K\rceil)
\le1/(32K)`$ for $`j\le g-1`$. By Lemma 1, $`f_G(r)\le45r`$. Suppose $`\varphi,T`$ as in
section 3 exist. By Lemma 3 every atom $`B`$ of generation $`g`$ has
$`\ell(B)\le|B|/(32K)`$.

The atom of generation $`n=g+1`$ has sub-atoms $`B_1,B_2,\dots`$ of generation $`g`$ and
length $`s=s_g`$. Let $`u=\lceil\log_2(8K)\rceil`$ ($`\le k\le M`$) and let $`X`$ be the
cluster of level $`u`$ formed by $`B_1,\dots,B_{2^u}`$; it has more than $`2^us`$ vertices.
For $`x\in X`$ walk along the base from $`a_1`$ to $`x`$: by (T1), crossing a whole $`B_i`$
changes the image by at most $`\ell(B_i)\le s/(32K)`$ in tree distance, the gaps of $`X`$
have $`u2^{u-1}s/M\le2^us/(128K)`$ edges in all, and the last partial sub-atom at most
$`s`$. So $`D(a_1,x)\le D_X:=s\,(2^u/(25K)+1)`$, and by (T2) with the integer radius
$`\lceil D_X\rceil\le D_X+1`$ around $`\varphi(a_1)`$
```math
2^us<|X|\le K(D_X+1)\le\frac{2^us}{25}+2Ks\le\frac{2^us}{25}+\frac{2^us}{4},
```
because $`2^u\ge8K`$. This is false. So no such $`\varphi`$ exists. ∎

## 7. Checks and remarks

- **Where smallness of the gaps is used.** Only in Lemma L ($`M\ge24kK`$: a gap is a
  fraction $`1/M`$ of the cluster next to it) and in section 6. With gaps comparable to
  the atoms, pinching atoms is possible and nothing here applies.
- **One generation** ($`n=1`$): the argument gives nothing, as it must: folding each
  cycle $`[a,b]\cup Q_A`$ onto the base path is a tree-partition of width 3 on a path.
  In general folding all rungs onto the base path has width $`n+2`$ on a path; the
  Theorem needs $`n=g+1`$, and $`n+2>g`$.
- **Meaning.** If the sub-atoms of $`A`$ make little progress along a tree path $`\pi`$,
  then every cluster of sub-atoms hangs off $`\pi`$ in a few long excursions which
  swallow its smaller clusters together with their gaps, so only a fraction about
  $`k/M`$ of the gap length can lie on $`\pi`$ (Lemma L). So an atom whose ends are far
  apart in $`T`$ needs sub-atoms that run along the same tree path, and so on down the
  generations; each generation puts one rung vertex in the bag (T3). Hence atoms of
  generation $`g`$ and more have their ends close together in $`T`$, and then a cluster of
  $`8gh`$ of them sits in a ball of $`T`$ that is too small for it (T2).
- **Sizes.** $`|V(G)|`$ is about $`M\rho^{g+1}\cdot4`$ with $`\rho\approx\frac32
  2^{64g^2hk}`$: finite, but far beyond any computer test of the Theorem itself.
- **Tests** (evidence, not proof). What a computer can reach is the elementary layer
  only. There are three sets of programs, written separately; `scripts/README.md`
  says how to run each one.
  - *Growth, written with the proof* (`scripts/dust/`): breadth-first search on 84
    small graphs of this kind (exact up to 470,656 vertices, sampled up to 6.3
    million; $`n\le6`$, $`M\le6`$; most are variants with $`s_0`$ or the gaps scaled, 16 are
    graphs $`G_{n,M}`$ of section 1). Largest $`|B(v,r)|/r`$ seen: 5.55 for the graphs
    $`G_{n,M}`$ and 7.90 over all variants, against the bound 45 of Lemma 1. The values
    rise with $`n`$, each step about 0.62 to 0.65 times the one before; that is the
    coverage factor of (G2) for those instances ($`4/6.5`$ and $`4/6.125`$). Finite data do
    not bound the growth for all $`n`$; Lemma 1 does.
  - *Tree-partitions, written with the proof* (`scripts/dust_partition/`), and rerun
    and audited during the first review. 22 instances, of which 9 are graphs $`G_{n,M}`$
    and **13 are scaled variants** with $`s_0=cM`$, $`c=2`$ or $`4`$; 1,582 explicit
    tree-partitions, of which **about 850 are distinct in all** (852 when those that
    coincide on the same instance are counted once; about 70 on one instance). During
    the first review 585 more partitions were tested with a modified version of this
    program that was not kept; rebuilt with the program as it is here, they pass with
    fewer checks each. No violation either way; those 585 are not counted here.
    Tested as stated, no violation: (G1) to (G3), (T3), (P1) to (P3), the cluster
    lengths, Step 1 on every cluster (every level, position and $`\lambda`$; the proof
    uses Step 1 on clusters only), Step 2. **Tested only in a weaker,
    bookkeeping form:** Step 5 (the telescoping identity $`|\pi|\le2s+W+\sum_i
    |p(b_i)-p(a_i)|`$, without the bound $`(*)`$ of Step 4) and the two inequalities of
    section 6 (the triangle inequality with the actual $`\ell(B_i)`$, atoms with
    $`\ell(A)=0`$ skipped, and (T2) at the actual radius, without the bound of Lemma 3).
    The first statement of Step 3 is implied by Step 1 on the same cluster and its
    hypothesis holds only in part of the runs; (P0) holds by construction.
  - *Recount for the first review, from the definitions alone*
    (`scripts/recount_first_review/`): exact search from every vertex on 18 graphs
    $`G_{n,M}`$ and sampled on 3 larger ones; largest ratio 5.59 (sampled); (G1), (G2),
    (G3), the cluster facts, planarity, treewidth 2, and the numeric inequalities of
    sections 4 and 6 hold.
  - *Recount for the second review, again from the definitions alone*
    (`scripts/recount_second_review/`): 29 graphs $`G_{n,M}`$; largest ratio 5.5469
    exact and 5.60 sampled (so 5.59 above is not the largest seen); the constants of
    sections 4 to 6 in exact arithmetic for 42 pairs $`(g,h)`$; 331 more tree-partitions
    of five small graphs, on which (T1) to (T4), (P0) to (P3), Step 1 **on every
    interval** of consecutive base vertices and every $`\lambda`$, Step 2 on every
    cluster and the telescoping of Step 5 hold; no violation. Deliberately broken
    versions of these tests do fire, except the test of (T3), which these partitions
    never make tight, so that test is weak and (T3) rests on its two-line proof.
  - **Not tested and not testable at any feasible size:** the Claim of Step 3, Step 4,
    the conclusion of Lemma L, Lemmas 2 and 3 and the Theorem (they need $`M\ge24kK`$).
    The heart of the argument rests on the written proof and the two reviews, and, for
    Steps 2 to 4 and the string part of Step 5, on the Lean check of section 8.
- **An adversarial reading of an earlier sketch**, by a separate AI session before this
  file was written: no fatal error found; its repairs (gap steps instead of gap points,
  the count through the sets $`\mathcal N_i`$, $`2^u\ge8K`$, $`r\ge1`$, the false word
  "outerplanar") are all in this file. It was a check, not a review.
- **Consistency with what is known.** Theorem 13 of the source gives a tree-partition
  of width at most $`882\cdot45^3`$ for every $`G_{n,M}`$; the Theorem here says only that
  the tree of such a partition cannot have growth at most $`hr`$ once $`n,M`$ are large.
  The classes where others have proved the conjecture (chordal, cactus, blocks chordal
  or cycles, bounded cyclomatic number or cycle rank; see "Earlier work" below; neither
  source is refereed) do not contain the family: one block, unboundedly many
  independent long geodesic cycles.
- **Infinite graphs** (referred to in section 0). As printed in 2023 the conjecture
  allows infinite graphs, and read with disconnected infinite graphs it fails for a
  trivial reason: a disjoint union of countably many rays has growth $`2r+1`$; a tree
  with $`f_T(r)\le hr`$ has bounded degree and at most $`h`$ ends; each ray is mapped to a
  walk that converges to an end of $`T`$; and $`g+1`$ rays that converge to the same end
  all pass through one node far out along it, whose bag then holds more than $`g`$
  vertices. This remark was checked in the first review. Nobody treats it as the
  conjecture: the later papers state the conjecture for finite graphs and call the
  case $`d=1`$ open. The result here is about the finite statement.
- **Earlier work.** The cases $`d\ge2`$ of the general conjecture were disproved by
  others, by other methods: arXiv:2607.03041 (Illingworth, Norin, Steiner; $`d=4`$) and
  arXiv:2608.04659 (Munaro; all $`d\ge2`$), which calls $`d=1`$ the only open case. Two
  partial positive results by others exist for $`d=1`$, neither refereed, for classes
  that do not contain the graphs $`G_{n,M}`$: `graph-theory-AI/Graph-Theory-LLM-Proofs`,
  `attacks/2210.13720__00` (1 September 2026: chordal graphs, cactus graphs, blocks
  chordal or cycles, bounded cyclomatic number, and an equivalent form by chordal
  supergraphs), and Yicen Ma, Zenodo 10.5281/zenodo.24725574 (1 December 2026: blocks
  of bounded cycle rank). The authors' own unfinished attempt at a proof, public in
  `patmorin/grid-minors-products` (`backups/old.tex`), proves no case with control of
  the growth of the tree. Searches for a proof or disproof of $`d=1`$ were made during
  the first review (3 December 2026) and again during the second review (4 December
  2026, 06:44 to 07:11 UTC): arXiv (keyword and author queries, and the recent
  listings of math.CO and cs.DM), all works citing the source, zbMATH, Crossref,
  OpenAlex, public collections of machine-found proofs and registries of results,
  GitHub, Zenodo, MathOverflow and Mathematics Stack Exchange. Nothing was found that
  proves or disproves $`d=1`$, or that contains this family of graphs. Not reached:
  Google Scholar; the keyword search of Semantic Scholar; zbMATH's list of citing
  works; anything only in an unmerged branch on GitHub.

## 8. Machine-checked part: the core of Lemma L (added 2026-12-03, after the first review had passed sections 0 to 7; reviewed by it the same evening)

*This section describes the Lean check of 3 December, which covered the core of Lemma L
only. Its two files are now `Core.lean`, where `Claim` is called `CoreClaim` and
`result` is called `core`; the fingerprints below are those of the two files as they
were then. Since 4 December the whole disproof is checked; see the page of this
result.*

**What Lean checks.** `Statement.lean` defines `Claim` and `Proof.lean` proves
`theorem result : Claim`; `tools/check_lean.sh tree_product_linear_growth`, run in
this repository on 2026-12-04, prints

```
ACCEPTED  slug=tree_product_linear_growth  result : Claim  (Claim as defined in conjectures/tree_product_linear_growth/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: efdb6e2a8b51917b   proof sha256: 731131f58b6bd861   files:Statement Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

(The same fingerprints were obtained in the repository where the work was done, by the
author and in both reviews. The Lean proof was written by another AI session from a plan
in the author's working notes, which are not in this repository.) **`Claim` is not the disproof.** It is a statement
about two integer sequences, with no graph and no tree:

> Let $`M,e,K,k,P`$ be natural numbers with $`e\ge1`$, $`K\ge1`$, $`528K\le2^k`$, $`32k\le M`$,
> $`24kK\le M`$, $`32KP\le Me`$. Put $`s=Me`$, $`c_0=s`$, $`c_{j+1}=2c_j+2^je`$, $`L=c_M`$. Let
> $`p:\mathbb N\to\mathbb Z`$ and $`d:\mathbb N\to\mathbb N`$ be such that for all $`x<L`$:
> $`|p(x+1)-p(x)|\le1`$; if $`p(x+1)\ne p(x)`$ then $`d(x)=d(x+1)=0`$; $`|d(x+1)-d(x)|\le1`$.
> Suppose that for all $`u\le v\le L`$, all $`\lambda\ge1`$ and all $`R`$ with
> $`p(y)-p(x)\le R`$ for $`x,y\in[u,v]`$, at most $`K(R+2\lambda)`$ positions $`x\in[u,v]`$
> have $`d(x)\le\lambda`$. Suppose that every atom $`[a,a+s]`$ of the cluster of level $`M`$
> at position 0 has $`|p(a+s)-p(a)|\le P`$ (atoms and clusters laid out as in section 1:
> a cluster of level $`j+1`$ is a cluster of level $`j`$, a gap of $`2^je`$ edges, and a
> cluster of level $`j`$). Then $`|p(L)-p(0)|\le2^MP+3k2^{M-1}e`$.

**How it enters the proof.** Assume that $`h`$ is an integer; this loses nothing, since
a tree with $`f_T(r)\le hr`$ has $`f_T(r)\le\lceil h\rceil r`$, so the Theorem for
$`\lceil h\rceil`$ gives it for $`h`$ (and the later papers state the conjecture with
integer $`h`$). Then $`K=gh`$ is an integer. In the setting of Lemma L number the base
vertices of the string from its left end, so that $`a_1=0`$ and $`b_N=c_M=L`$, and put
$`e=s/M`$ and $`P=\lfloor\eta s\rfloor`$ (so $`32KP\le s`$, and every sub-atom has progress
at most $`P`$ because progress is an integer). The three local hypotheses are (P1); the
counting hypothesis is Step 1 (with any $`R\ge R(I)`$); the constants are those of
section 4. The conclusion is $`|p(b_N)-p(a_1)|\le\eta Ns+3kNs/(2M)`$, which is the first
inequality of Step 5. Adding the two paddings gives Lemma L. **So Steps 2, 3 and 4 and
the string part of Step 5 are covered by the machine check**; they stay in the text
as the proof a person can read. (The Lean proof follows a shorter route,
from the author's working notes: no tiles, and an induction in steps of $`k`$ levels. It proves
the bound with $`2k`$ in place of $`3k`$.)

**What Lean does not check.** Everything else, which is written proof only: the
graphs and Lemma 1 (section 2); (T1) to (T4); (P0) to (P3); Step 1; the paddings in
Step 5; Lemmas 2 and 3; section 6; and that the dictionary above is right. The
multi-scale step, which every reader named as the one to distrust most, is the part
that is now machine-checked.

## 9. History and checks of this file

*These paragraphs stood at the top of the file until 5 December 2026 and were moved here
that day; the only change to them is that "Sections 7 and 8 below" now reads "Sections
7 and 8". On the same day the formulas of the whole file were given GitHub's other
delimiters, because some of them did not display, and the items (P0) to (P3) of section 4
were put in separate paragraphs. No word and no formula of sections 0 to 8 was changed.*

**Since 4 December 2026 the whole disproof is machine-checked in Lean**
(`Statement.lean`, `Proof.lean` and twelve helper files; the page of this result quotes
the checker's output). This file is the written proof the Lean proof was built from, kept
as the argument a person can read. It was read line by line by two separate sessions
that did not write it, on 3 and 4 December 2026, each trying to break it; neither found a
hole, and neither asked for a change to any step of the argument. Formalising it found
no gap either; the Lean proof follows the same plan, with the differences in
presentation listed on the page. Computer tests cover the elementary steps only
(section 7).

**Until 4 December** the disproof as a whole was not machine-checked: the Lean checker
accepted one part only, the one-dimensional core of Lemma L, the multi-scale step
(Steps 2 to 4 and the string part of Step 5; section 8), and everything else was a
written proof. Sections 7 and 8 describe that state; the Lean files of that check
are kept in `Core.lean`, with two names changed.

**Changes after the first version**, none of which changes a step of the argument: the
word "outerplanar" was removed where it was false (section 1 now says that the graphs
are not outerplanar); the first review's correction to the description of the tests in
section 7 and its ten small clarifying edits; section 8, added after the first review
and reviewed by it the same evening; the second review's correction to section 7 (the
first set of programs tests Step 1 on every cluster, not on every interval) and its
suggested edits. For publication in this repository the status paragraphs, section 7
and the non-mathematical sentences of section 8 were rewritten, and in section 0 one
reference to a working note that is not in this repository was replaced by a reference
to section 7. Every other sentence of sections 0 to 6 and 8 is as the two reviews read
it.

**Why not all of it in Lean, at first.** Mathlib has no tree-partitions, strong
products with a complete graph, or growth of graphs, and the argument is a multi-scale
counting argument on an explicit family of graphs with five nested parameters. At first
only the part that is pure arithmetic on two integer sequences was put in Lean
(section 8); the rest was formalised on 4 December 2026 (about 2,900 lines of Lean in
all). The growth bound of the
graphs (Lemma 1) is tested by computer (`scripts/dust/` and the two recounts in
`scripts/`; section 7).
