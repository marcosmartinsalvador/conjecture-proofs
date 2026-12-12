# Queue-number is not bounded by stack-number: the proof

**The whole proof is checked in Lean, with no hypotheses.** The text below is the
argument written for a reader; the Lean files are the check.

**Theorem.** For every $`q`$ there is a finite simple graph that has a 3-stack layout
and no $`q`$-queue layout. So queue-number is not bounded by any function of
stack-number.

**What is checked in Lean.** The Lean claim ([`Statement.lean`](Statement.lean),
[`Proof.lean`](Proof.lean) and 90 more files; the checker's output is on the
[result's page](README.md#machine-check)) is

```
Claim := NoBound
```

`NoBound` is the Theorem. The Lean proof has the same two parts as the text:

- **Part I (Sections 1 to 3).** Theorem A: the Theorem follows from a statement
  $`\textsf{Core}`$ about orderings of the integers modulo $`2^m`$, which has no graphs
  in it and is stated in Section 1. In Lean this is `noBound_of_core` (file
  `Graph.lean`).
- **Part II (Sections 4 to 13).** Theorem B: $`\textsf{Core}`$ holds. In Lean this is
  `core_of_classical` (file `Main.lean`), which proves $`\textsf{Core}`$ from three
  statements about the Hilbert transform of step functions on the real line
  (Section 5.2): it preserves the $`L^2`$ norm (C1), it is bounded on $`L^4`$ (C2,
  M. Riesz), and Calderón's first commutator estimate holds with the derivative in
  $`L^2`$ (C3), in the form of Lemma 5.2. In Lean these are `HilbertL2`, `HilbertL4`
  and `CalderonJump` (file `Classical.lean`).

**The three classical theorems.** The text below takes C1 to C3 from the literature
(Section 13) and derives from C3 the form that it uses (Lemma 5.2). The Lean proof does
not take them from anywhere: it proves `HilbertL2`, `HilbertL4` and `CalderonJump`
directly, for step functions, in `Bridge2.lean` and `Bridge5.lean` (with the constants
68 and 240), through an explicit analytic function in the upper half-plane, as sketched
on the [result's page](README.md#idea-of-the-proof). An earlier version of the Lean
statement took the three as hypotheses.

**How the text below relates to the Lean proof.** Part I is the argument that Lean
checks, written for a reader. Part II proves the same chain of statements as the Lean
proof, (2) to (10) of Section 4.4, by the same plan. The explicit constants differ in
places, and Section 9 is written with integrals where the Lean proof works with sums
over unit cells. Names in `code type` are the names of the corresponding Lean
statements. Where the text and the Lean proof differ, the result rests on the Lean
proof. That includes C1 to C3 and Lemma 5.2, which the Lean proof proves by its own
route.

**How this text was checked.** The argument was first written up by the system that
found it. That write-up was read line by line by two AI review sessions that had not
written it; the second read it without seeing the first one's notes. Neither found a
gap. The text below is a new write-up of the same argument. It was read line by line by
the first review session, and compared with the reviewed write-up and with the Lean
statements by a separate session, which found no error and three small points that are
corrected here. The [result's page](README.md#machine-check) says what else was
done.

**Credit.** The proof was found by OpenAI's GPT-6.3 Astra, then reviewed and formalised
in Lean with Claude. It builds on Pat Morin's unfinished public draft "queue-number
versus stack-number" ([github.com/patmorin/qn-vs-sn](https://github.com/patmorin/qn-vs-sn)),
from which it takes the points of a cyclic group in their natural order, the
reflections $`x\mapsto s-x`$ as pages, and random shifts with a spectral gap. The tree
of copies and its 3-stack layout are adapted from V. Dujmović and D. R. Wood, *Stacks,
queues and tracks: layouts of graph subdivisions*, Discrete Math. Theor. Comput. Sci. 7
(2005) 155–202, Lemmas 21 and 22, and from J. Katheder, M. Kaufmann, S. Pupyrev and
T. Ueckerdt, arXiv:2409.17776, Lemma 12. The lemma on records is essentially Lemma 13 of
R. Hickingbotham and D. R. Wood, arXiv:2111.12412. The question goes back to L. S. Heath,
F. T. Leighton and A. L. Rosenberg, *Comparing queues and stacks as machines for laying
out graphs*, SIAM J. Discrete Math. 5 (1992) 398–412.

---

# Part I. From orderings to graphs: $`\textsf{Core}`$ implies the Theorem

## 1. Definitions and statement

All graphs are finite and simple. A *vertex ordering* of a graph $`G`$ is an injective map $`\omega`$ from $`V(G)`$ to the natural numbers; we compare vertices through their values. Let $`ab`$ and $`cd`$ be edges. They *cross* in $`\omega`$ if $`\omega(a)<\omega(c)<\omega(b)<\omega(d)`$, and $`cd`$ is *nested inside* $`ab`$ if $`\omega(a)<\omega(c)<\omega(d)<\omega(b)`$. Since the inequalities are strict, both patterns involve four distinct vertices, so edges sharing an end never cross or nest.

A *$`k`$-stack layout* of $`G`$ is a vertex ordering together with a colouring of the edges by $`\{0,\dots,k-1\}`$ such that no two edges of one colour cross. A *$`k`$-queue layout* is the same with "nest" in place of "cross". The colour classes are the *stacks*, respectively *queues*. In Lean these are `HasStackLayout G k` and `HasQueueLayout G k` (file `Statement.lean`); there the colouring is a function on unordered pairs whose values on edges are below $`k`$, and the forbidden pattern is required to fail for all ordered choices of the two edges, which is the same as the definitions above.

The question whether queue-number is bounded by a function of stack-number goes back to Heath, Leighton and Rosenberg (SIAM J. Discrete Math. 5 (1992)); it is Open Problem 2 of Dujmović and Wood (DMTCS 7 (2005)) and Open Problem 1 of Katheder, Kaufmann, Pupyrev and Ueckerdt (arXiv:2409.17776). The negative answer is the statement

```math
\textsf{NoBound}:\qquad \text{for every } q\in\mathbb N \text{ there is a finite simple graph with a 3-stack layout and no } q\text{-queue layout.}
```

This text proves that $`\textsf{NoBound}`$ follows from a statement $`\textsf{Core}`$ about orderings of the cyclic group $`\mathbb Z_{2^m}=\mathbb Z/2^m\mathbb Z`$, which involves no graphs and is proved in Part II. We now state it.

For $`x\in\mathbb Z_{2^m}`$ let $`\bar x\in\{0,\dots,2^m-1\}`$ be its representative. For $`0\le j\le m`$ the number $`\lfloor \bar x/2^{m-j}\rfloor`$ is the word formed by the first $`j`$ binary digits of $`\bar x`$ written with $`m`$ digits. Fix $`m`$, a number $`K`$ of colours, residues $`s_0,\dots,s_{64m-1}\in\mathbb Z_{2^m}`$ (a function $`S`$ with $`S(i)=s_i`$), a function $`Y:\mathbb Z_{2^m}\to\mathbb N`$ and colourings $`C_i:\mathbb Z_{2^m}\to\{0,\dots,K-1\}`$ for $`i<64m`$. We say that $`(m,K,S,Y,C)`$ *satisfies the constraints* (Lean: the structure `Constraints m K S Y C`) if

1. $`Y`$ is injective and $`Y(x)<2^m`$ for all $`x`$; so $`Y`$ is a bijection onto $`\{0,\dots,2^m-1\}`$, the *rank* of $`x`$ in some order of the points;
2. (*increasing*) if $`C_i(x)=C_i(x')`$ and $`Y(x)<Y(x')`$, then $`Y(s_i-x)<Y(s_i-x')`$;
3. (*colour of the image*) if $`C_i(x)=C_i(x')`$, then $`C_i(s_i-x)=C_i(s_i-x')`$;
4. (*support*) for every $`j\le m`$ the set of pairs
```math
\Bigl\{\bigl(\lfloor \bar x/2^{m-j}\rfloor,\ \lfloor Y(x)/2^{m-j}\rfloor\bigr) : x\in\mathbb Z_{2^m}\Bigr\}
```
has at most $`2K\,2^j`$ elements.

```math
\textsf{Core}:\quad \forall c\ \exists m_0\ \forall m\ge m_0\ \exists S:\{0,\dots,64m-1\}\to\mathbb Z_{2^m}\ \ \forall Y\ \forall C\text{ with } m^c \text{ colours}:\ (m,m^c,S,Y,C)\text{ does not satisfy the constraints.}
```

The definitions of layouts and of `NoBound` are in `Statement.lean`, and `Constraints` and `Core` are in `CoreDef.lean`. Theorem A of this part is the Lean theorem `QueueByStack.noBound_of_core` in `Graph.lean`, checked by Lean with Mathlib; it has no hypothesis. The argument below is the one checked there. Results from the literature are named where their ideas are used, but nothing in this half is taken on trust from them: every step, including the arithmetic, is verified by the Lean kernel.

The plan is as follows. For each $`m`$ and $`S`$ we build a graph from $`65m`$ *pages* on a common vertex list: one page for each map $`x\mapsto s_i-x`$ and one for each binary level. Each page is non-crossing (Section 2.4). Placing the pages at the leaves of a binary tree of copies yields a 3-stack layout (Section 2.3). Conversely a $`q`$-queue layout of this graph yields $`Y`$ and $`C`$ satisfying the constraints with $`K=(2q)^{2h+1}+1`$ colours, where $`h=\lceil\log_2(65m)\rceil`$ (Section 3). Since $`K`$ is bounded by a fixed power of $`m`$, $`\textsf{Core}`$ forbids this for large $`m`$ (Section 3.4).

## 2. The graphs and their three-stack layouts

### 2.1 The tree of copies

Let $`h\ge 0`$. A *node* is a binary word $`\nu`$ of length $`|\nu|\le h`$; the empty word $`\varepsilon`$ is the root, and the children of $`\nu`$ (when $`|\nu|<h`$) are $`\nu0`$ and $`\nu1`$. Words of length $`h`$ are the leaves.

Let $`B`$ be a set of *base vertices* and $`P`$ a set of *pages*; each page $`p`$ comes with a relation $`E_p`$ on $`B`$, and an *edge of page $`p`$* is a pair $`\{u,v\}`$ with $`E_p(u,v)`$ or $`E_p(v,u)`$. Let $`\lambda`$ assign to every page a leaf $`\lambda(p)`$. The *tree of copies* $`\mathcal T=\mathcal T_h(B,E,\lambda)`$ has vertex set $`\{(\nu,b)\}`$, pairs of a node and a base vertex, and two kinds of edges:

- *tree edges*: $`(\nu,b)`$ is joined to $`(\nu x,b)`$ for every node $`\nu`$ with $`|\nu|<h`$, every $`x\in\{0,1\}`$ and every $`b\in B`$;
- *page edges*: $`(\lambda(p),u)`$ is joined to $`(\lambda(p),v)`$ whenever $`E_p(u,v)`$.

The relation is symmetrised and loops are discarded, so $`\mathcal T`$ is a simple graph. Thus every node carries a full copy of $`B`$, parent and child copies are matched, and page $`p`$ is drawn on the copy at its leaf (Lean: `TVert`, `treeRel`, `treeGraph` in `Defs.lean`; the root copy $`(\varepsilon,b)`$ is `rootCopy`).

The device of spreading many pages over the leaves of a binary tree, with orders reversed along stack edges, is that of Dujmović and Wood (2005), Lemmas 21 and 22, which they use for Theorems 7 and 8 (every graph has a 3-stack subdivision; boundedness of queue-number in terms of stack-number reduces to 3-stack graphs), and of Katheder, Kaufmann, Pupyrev and Ueckerdt, Lemma 12. Those constructions subdivide individual edges. Here each node holds a copy of the whole base set instead, so that the two ends of every page edge are joined to the root by paths made of copies of those two ends; Section 3 uses exactly these paths.

### 2.2 The concrete base set and pages

Fix $`m`$ and $`S`$. The base set $`B_m`$ consists of

- the *points* $`x\in\mathbb Z_{2^m}`$;
- for each level $`1\le t\le m`$ and each word $`w\in\{0,\dots,2^t-1\}`$ a *prefix vertex* $`[t,w]`$.

There are $`65m`$ pages: a *reflection page* $`i`$ for each $`i<64m`$, whose edges join $`x`$ to $`s_i-x`$, and a *level page* $`t`$ for each $`1\le t\le m`$, whose edges join every point $`x`$ to the prefix vertex $`[t,\lfloor\bar x/2^{m-t}\rfloor]`$. (In Lean, `Base`, `Page` and `pageRel`; level $`t`$ is indexed by $`t-1\in\{0,\dots,m-1\}`$.) Fixed points $`x=s_i-x`$ produce loops, which disappear in $`\mathcal T`$.

The base vertices are listed in the order $`\beta=\beta_m`$ (Lean: `basePos`):

```math
\beta(x)=\bar x,\qquad \beta([t,w]) = 2^m + (2^t-2) + (2^t-1-w).
```

So the points come first in their natural order; then the prefix vertices level by level, the level-$`t`$ vertices filling the $`2^t`$ slots $`2^m+2^t-2,\dots,2^m+2^{t+1}-3`$ in *decreasing* order of the word.

Reflection pages of this kind, $`x\mapsto s-x`$ on a cyclic group laid out in its natural order, occur in the scripts accompanying Pat Morin's unfinished public draft on this question (GitHub repository `patmorin/qn-vs-sn`, 2021–2022), which was the starting point of the construction.

### 2.3 Three stacks

**Preorder.** Let $`\mathrm{sz}(0)=1`$ and $`\mathrm{sz}(k+1)=2\,\mathrm{sz}(k)+1`$, the number of nodes of a complete binary tree of height $`k`$. Number the nodes in preorder (a node, then the subtree of its child $`0`$, then that of its child $`1`$): $`\mathrm{pre}(\varepsilon)=0`$ and, for a word $`x\nu'`$ beginning with the letter $`x`$,

```math
\mathrm{pre}_h(x\nu') = 1 + x\cdot \mathrm{sz}(h-1) + \mathrm{pre}_{h-1}(\nu').
```

**Lemma 2.1.** Let $`\nu,\kappa`$ be nodes of the tree of height $`h`$.
(a) $`\nu`$ is a prefix of $`\kappa`$ if and only if $`\mathrm{pre}(\nu)\le \mathrm{pre}(\kappa)<\mathrm{pre}(\nu)+\mathrm{sz}(h-|\nu|)`$.
(b) If $`|\nu|<h`$ then $`\mathrm{pre}(\nu x)=\mathrm{pre}(\nu)+1+x\cdot\mathrm{sz}(h-|\nu|-1)`$ for $`x\in\{0,1\}`$.
(c) $`\mathrm{pre}`$ is injective.

*Proof.* (a) and (b) follow by induction on $`|\nu|`$ from the recursion, together with $`\mathrm{pre}(\kappa)+\mathrm{sz}(h-|\kappa|)\le\mathrm{sz}(h)`$ (also by induction): the subtree of $`\nu`$ receives the $`\mathrm{sz}(h-|\nu|)`$ consecutive numbers starting at $`\mathrm{pre}(\nu)`$. For (c), if $`\mathrm{pre}(\nu)=\mathrm{pre}(\kappa)`$ then by (a) each of $`\nu,\kappa`$ is a prefix of the other, so they are equal. $`\square`$

Lean: `pre_add_sz_le`, `prefix_iff`, `pre_concat`, `pre_inj` in `TreeStack.lean` (namespace `QueueByStack.TreeStack`).

**Colours of tree edges.** For a node $`\nu`$ let $`|\nu|_1`$ be its number of ones and

```math
\kappa(\nu) = (2+|\nu|+|\nu|_1) \bmod 3 .
```

The tree edges from $`\nu`$ to its children get the colours $`\kappa(\nu0)`$ and $`\kappa(\nu1)`$. Since $`\kappa(\nu x)\equiv\kappa(\nu)+1+x \pmod 3`$, the edge entering $`\nu`$ and the two edges leaving it have the three different colours $`\kappa(\nu)`$, $`\kappa(\nu)+1`$, $`\kappa(\nu)+2`$ modulo 3 (Lean: `cl`, `cl_concat`, `cl_concat_ne`). Every page edge at a leaf $`\lambda`$ gets the colour $`(\kappa(\lambda)+1)\bmod 3`$, which differs from the colour $`\kappa(\lambda)`$ of the tree edge entering $`\lambda`$. As a function of the two ends (Lean: `gc`): a pair inside one node $`\nu`$ gets $`(\kappa(\nu)+1)\bmod 3`$, and a pair of vertices at different depths gets $`\kappa`$ of the deeper node.

**Lemma 2.2.** Let $`\nu x`$ and $`\mu y`$ be nodes ($`x,y\in\{0,1\}`$) with $`\kappa(\nu x)=\kappa(\mu y)`$ and $`(\mu,y)\ne(\nu,x)`$. Then $`\mu`$ and $`\mu y`$ both differ from $`\nu`$ and from $`\nu x`$, and $`\mathrm{pre}(\mu)`$ lies strictly between $`\mathrm{pre}(\nu)`$ and $`\mathrm{pre}(\nu x)`$ if and only if $`\mathrm{pre}(\mu y)`$ does.

*Proof.* If $`\mu=\nu`$, the equality of colours gives $`y=x`$, which is excluded. If $`\mu=\nu x`$, then $`\kappa(\mu y)\ne\kappa(\mu)=\kappa(\nu x)`$; symmetrically $`\mu y\ne\nu`$. If $`\mu y=\nu x`$ then $`\mu=\nu`$ and $`y=x`$. For the betweenness, if $`x=0`$ then $`\mathrm{pre}(\nu0)=\mathrm{pre}(\nu)+1`$ by Lemma 2.1(b) and nothing lies strictly between. If $`x=1`$, Lemma 2.1 shows that the numbers strictly between $`\mathrm{pre}(\nu)`$ and $`\mathrm{pre}(\nu1)`$ are exactly the preorder numbers of the nodes having $`\nu0`$ as a prefix. If $`\nu0`$ is a prefix of $`\mu`$, it is a prefix of $`\mu y`$. Conversely, if $`\nu0`$ is a prefix of $`\mu y`$, then either it is a prefix of $`\mu`$, or $`\mu y=\nu0`$; the latter means $`\mu=\nu`$, $`y=0`$, and then $`\kappa(\nu0)\ne\kappa(\nu1)`$ contradicts the hypothesis. $`\square`$

Lean: `tt_nodes`.

**Lemma 2.3** (three stacks). Let $`\lambda`$ be injective with every $`\lambda(p)`$ of length $`h`$. Let $`\ell:B\to\mathbb N`$ be injective with $`\ell(b)<N`$ for all $`b`$, and suppose every page is non-crossing in $`\ell`$: for all $`p`$ and all edges $`\{a,b\}`$, $`\{c,d\}`$ of page $`p`$ it is not the case that $`\ell(a)<\ell(c)<\ell(b)<\ell(d)`$. Then $`\mathcal T_h(B,E,\lambda)`$ has a 3-stack layout.

Lean: `QueueByStack.treeGraph_hasStackLayout` in `TreeStack.lean`.

*Proof.* Give node $`\nu`$ the *block* of positions $`[\mathrm{pre}(\nu)N,\ \mathrm{pre}(\nu)N+N)`$ and put

```math
\omega(\nu,b)=\mathrm{pre}(\nu)\,N+o(\nu,b),\qquad o(\nu,b)=\begin{cases}\ell(b) & |\nu| \text{ even},\\ N-1-\ell(b) & |\nu| \text{ odd}.\end{cases}
```

Since $`0\le o<N`$, positions compare lexicographically: first by block, then by offset $`o`$. With Lemma 2.1(c) and the injectivity of $`\ell`$ this shows that $`\omega`$ is injective. Colour the edges as described above; all colours are in $`\{0,1,2\}`$.

Call the edge $`cd`$ *separated* from the edge $`ab`$ unless one of $`c,d`$ lies strictly between $`a`$ and $`b`$ while the other lies strictly to the left of both or strictly to the right of both. A crossing $`\omega(a)<\omega(c)<\omega(b)<\omega(d)`$ violates separation, so it suffices to show that any two edges $`ab`$, $`cd`$ of the same colour are separated. The relation is unchanged when $`a,b`$ or $`c,d`$ are swapped. We distinguish the kinds of the two edges.

*Two tree edges.* Write $`a=(\nu,u)`$, $`b=(\nu x,u)`$, $`c=(\mu,v)`$, $`d=(\mu y,v)`$, with equal colours $`\kappa(\nu x)=\kappa(\mu y)`$. Along a tree edge the depth changes by one, so the offsets satisfy $`o(b)=N-1-o(a)`$ and $`o(d)=N-1-o(c)`$; moreover $`\mathrm{pre}(\nu)<\mathrm{pre}(\nu x)`$. If $`(\mu,y)=(\nu,x)`$, all four vertices lie in the two blocks of $`\nu`$ and $`\nu x`$, and $`c`$ lies strictly between $`a`$ and $`b`$ exactly when $`o(c)>o(a)`$, which is exactly when $`o(d)<o(b)`$, that is, when $`d`$ lies strictly between them too. Otherwise Lemma 2.2 says that the blocks of $`c`$ and $`d`$ differ from those of $`a`$ and $`b`$, and that the block of $`c`$ lies strictly between the blocks of $`a`$ and $`b`$ exactly when the block of $`d`$ does. As positions in different blocks compare by blocks, $`c`$ and $`d`$ are both strictly between $`a`$ and $`b`$ or both outside. (Lean: `sep_TT`.)

*A tree edge and a page edge.* Let $`a=(\nu,u)`$, $`b=(\nu x,u)`$ be a tree edge and $`c,d`$ a page edge at the leaf $`\lambda`$, with $`\kappa(\nu x)=(\kappa(\lambda)+1)\bmod 3`$. Then $`\lambda\ne\nu`$ because $`|\nu|<h=|\lambda|`$, and $`\lambda\ne\nu x`$ because $`\kappa(\lambda)\ne\kappa(\lambda)+1`$ modulo 3. So $`c`$ and $`d`$ lie in one block different from the blocks of $`a`$ and $`b`$; they are both between $`a`$ and $`b`$ or both outside, and $`cd`$ is separated from $`ab`$. In the other direction, $`a`$ and $`b`$ lie in one block that contains neither $`c`$ nor $`d`$, so neither of $`c,d`$ lies strictly between $`a`$ and $`b`$. (Lean: `sep_TP`, `sep_PT`.) It is here that the page colour must differ from the colour entering the leaf.

*Two page edges.* If they lie at different leaves, they lie in different blocks and neither end of one is strictly between the ends of the other. If they lie at the same leaf, they belong to the same page because $`\lambda`$ is injective. Within the block the order is $`\ell`$ or its reverse, and reversing an order preserves the absence of crossings; the hypothesis on the page, applied to the four ways of orienting the two edges, gives separation. (Lean: `page_sep`, `sep_PP`.) $`\square`$

### 2.4 The concrete pages are non-crossing

**Lemma 2.4.** $`\beta_m`$ is injective and $`\beta_m(b)<3\cdot 2^m`$ for every base vertex $`b`$.

*Proof.* Points occupy $`[0,2^m)`$. Level $`t`$ occupies $`[2^m+2^t-2,\ 2^m+2^{t+1}-2)`$; these intervals are disjoint for different $`t`$, follow the points, and end below $`2^m+2^{m+1}\le 3\cdot2^m`$. Within a level, $`w\mapsto 2^t-1-w`$ is injective. $`\square`$

Lean: `basePos_injective`, `basePos_lt` in `Graph.lean` (namespace `QueueByStack.Assembly`).

**Lemma 2.5.** Every page of $`B_m`$ is non-crossing in $`\beta_m`$.

*Proof.* *Reflection page $`i`$*, $`s=s_i`$. If $`y=s-x`$ then $`\bar x+\bar y\in\{\bar s,\ \bar s+2^m\}`$ (Lean: `refl_val`, `refl_edge`). Suppose $`\bar a<\bar c<\bar b<\bar d`$ for edges $`ab`$, $`cd`$ of the page. If the two sums $`\bar a+\bar b`$ and $`\bar c+\bar d`$ were equal, $`\bar a<\bar c`$ and $`\bar b<\bar d`$ would contradict this. Ends of an edge with sum $`\bar s`$ are at most $`\bar s`$; ends of an edge with sum $`\bar s+2^m`$ exceed $`\bar s`$, since each is below $`2^m`$. So if $`\bar a+\bar b=\bar s`$ and $`\bar c+\bar d=\bar s+2^m`$, then $`\bar c>\bar s\ge \bar b`$; in the opposite case $`\bar a>\bar s\ge\bar c`$. Both contradict the assumed order. (The edges with each sum form nested families on two disjoint intervals.)

*Level page $`t`$.* Each edge joins a point to a prefix vertex, and all points precede all prefix vertices, so the point is the left end. Suppose $`\beta(a)<\beta(c)<\beta(b)<\beta(d)`$. Then $`a`$ is a point, for otherwise its partner $`b`$ would be a point lying to the left of $`a`$; likewise $`c`$ is a point; so $`b=[t,\lfloor\bar a/2^{m-t}\rfloor]`$ and $`d=[t,\lfloor\bar c/2^{m-t}\rfloor]`$. From $`\bar a<\bar c`$ the word of $`b`$ is at most the word of $`d`$, and since words are placed in decreasing order, $`\beta(b)\ge\beta(d)`$, a contradiction. $`\square`$

Lean: `pages_noncrossing` (with `level_edge`).

## 3. What a layout with few queues forces

### 3.1 Records

Work in the general tree of copies of Section 2.1, with every $`\lambda(p)`$ of length $`h`$, and fix a $`q`$-queue layout $`(\omega,\mathrm{col})`$ of $`\mathcal T`$ with $`q>0`$. For a page $`p`$ and base vertices $`u,v`$, the *path* $`\pi=\pi_{p,u,v}`$ has the $`2h+2`$ vertices

```math
\pi(k)=\begin{cases}(\lambda(p)_{\le k},\,u) & 0\le k\le h,\\ (\lambda(p)_{\le 2h+1-k},\,v) & h<k\le 2h+1,\end{cases}
```

where $`\lambda(p)_{\le k}`$ is the prefix of length $`k`$. It runs from the root copy of $`u`$ down to the leaf of $`p`$, steps to the copy of $`v`$ there, and climbs back to the root copy of $`v`$. If $`\{u,v\}`$ is an edge of page $`p`$ and $`u\ne v`$, consecutive vertices of $`\pi`$ are adjacent in $`\mathcal T`$: the $`h`$-th step is a page edge and the others are tree edges (Lean: `Record.path`, `Record.path_adj`).

The *record* of $`(p,u,v)`$ is the sequence, for $`k=0,\dots,2h`$, of the pairs

```math
\bigl(\mathrm{col}(\pi(k)\pi(k+1)),\ [\,\omega(\pi(k))<\omega(\pi(k+1))\,]\bigr)\in\{0,\dots,q-1\}\times\{\text{forward},\text{backward}\},
```

the queue of the $`k`$-th step and its direction in the layout. There are exactly $`(2q)^{2h+1}`$ possible records. (Lean: `Record.recd`; there the colour is reduced modulo $`q`$ so that the record is defined for any $`u,v`$; on edges this changes nothing.)

**Lemma 3.1** (records). Let $`p`$ be a page.
(a) Let $`\{u,v\}`$ and $`\{u',v'\}`$ be edges of $`p`$ with $`u\ne v`$, $`u'\ne v'`$ and $`\{u,v\}\cap\{u',v'\}=\emptyset`$. If $`(p,u,v)`$ and $`(p,u',v')`$ have the same record, then $`\omega(\varepsilon,u)<\omega(\varepsilon,u')`$ if and only if $`\omega(\varepsilon,v)<\omega(\varepsilon,v')`$.
(b) If $`\{u,v\}`$ is an edge of $`p`$ with $`u\ne v`$, then $`(p,u,v)`$ and $`(p,v,u)`$ have different records.
(c) If $`u\ne v`$, $`u'\ne v'`$ and $`(p,u,v)`$, $`(p,u',v')`$ have the same record, then so do $`(p,v,u)`$ and $`(p,v',u')`$.

Lean: `QueueByStack.record_lemma` in `Record.lean`.

*Proof.* (a) Every vertex of $`\pi=\pi_{p,u,v}`$ is a copy of $`u`$ or $`v`$ and every vertex of $`\pi'=\pi_{p,u',v'}`$ a copy of $`u'`$ or $`v'`$, so the two paths share no vertex. We show by induction on $`k`$ that $`\omega(\pi(k))<\omega(\pi'(k))`$ holds or fails independently of $`k`$, and apply this at $`k=0`$ and $`k=2h+1`$. Fix a step $`k`$ and write $`\alpha,\beta,\gamma,\delta`$ for the positions of $`\pi(k),\pi(k+1),\pi'(k),\pi'(k+1)`$. They are distinct, the edges $`\pi(k)\pi(k+1)`$ and $`\pi'(k)\pi'(k+1)`$ lie in the same queue, and they point the same way. Suppose $`\alpha<\gamma`$ and both steps are forward. If $`\delta<\beta`$ we would have $`\alpha<\gamma<\delta<\beta`$, one edge nested inside the other in the same queue; hence $`\beta<\delta`$. If both steps are backward and $`\alpha<\gamma`$ but $`\delta<\beta`$, then $`\delta<\beta<\alpha<\gamma`$, again a nesting. The converse implication is symmetric. (Lean: `Record.order_step`, `Record.chain`.)

(b) The path $`\pi_{p,v,u}`$ is $`\pi_{p,u,v}`$ traversed backwards: $`\pi_{p,v,u}(k)=\pi_{p,u,v}(2h+1-k)`$ (Lean: `Record.path_rev`). Its $`h`$-th step is therefore the page edge $`(\lambda(p),u)(\lambda(p),v)`$ traversed the other way, so the two records differ in the direction entry of step $`h`$.

(c) By the same reversal, the $`k`$-th entry of the record of $`(p,v,u)`$ has the queue of entry $`2h-k`$ of the record of $`(p,u,v)`$ and the opposite direction; the direction is exactly reversed because consecutive vertices of the path are distinct when $`u\ne v`$. So the record of $`(p,v,u)`$ is a fixed function of the record of $`(p,u,v)`$. (Lean: `Record.recd_swap`.) $`\square`$

Part (a) is essentially Lemma 13 of Hickingbotham and Wood (arXiv:2111.12412), where the queue and direction of each edge along paths of a shallow minor are recorded in the same way; Morin's draft contains a version of this argument for families of paths.

### 3.2 Ranks

For a finite set $`A`$ and an injective $`f:A\to\mathbb N`$ let $`\mathrm{rk}_f(a)=|\{b\in A: f(b)<f(a)\}|`$. Then $`\mathrm{rk}_f(a)<\mathrm{rk}_f(b)`$ if and only if $`f(a)<f(b)`$, $`\mathrm{rk}_f`$ is injective, $`\mathrm{rk}_f(a)<|A|`$, and $`f(a)\le f(b)`$ implies $`\mathrm{rk}_f(a)\le\mathrm{rk}_f(b)`$. (Lean: `Forced.rank`, `rank_lt_iff`, `rank_injective`, `rank_lt_card`, `rank_le_of_le` in `Forced.lean`.) We also use the counting fact that if $`G(x)=G(x')`$ implies $`F(x)=F(x')`$ on a finite set, then the image of $`F`$ is no larger than the image of $`G`$ (`image_card_le`).

### 3.3 The constraints

Write $`\mathcal G_{m,S,h,\lambda}`$ for the tree of copies with base set $`B_m`$ and the $`65m`$ pages of Section 2.2.

**Lemma 3.2.** Let $`q>0`$, let $`\lambda`$ assign to each of the $`65m`$ pages a word of length $`h`$, and suppose $`\mathcal G_{m,S,h,\lambda}`$ has a $`q`$-queue layout. Then there are $`Y`$ and $`C`$ such that $`(m,K,S,Y,C)`$ satisfies the constraints, where

```math
K=(2q)^{2h+1}+1 .
```

Lean: `QueueByStack.constraints_of_queueLayout` in `Forced.lean`. (Injectivity of $`\lambda`$ is not needed here.)

*Proof.* Let $`M=(2q)^{2h+1}`$ and fix a bijection $`e`$ from the set of records onto $`\{0,\dots,M-1\}`$. Write $`\mathrm{rec}(p,u,v)`$ for records with respect to the given layout $`(\omega,\mathrm{col})`$ and $`\Omega(x)=\omega(\varepsilon,x)`$ for the position of the root copy of the point $`x`$; $`\Omega`$ is injective. Define

```math
Y=\mathrm{rk}_\Omega,\qquad C_i(x)=\begin{cases} M & \text{if } s_i-x=x,\\ e\bigl(\mathrm{rec}(i,x,s_i-x)\bigr) & \text{otherwise.}\end{cases}
```

The colour $`M`$ is *special*; it is reserved for fixed points of $`x\mapsto s_i-x`$, and all colours are below $`K=M+1`$. By Section 3.2, $`Y`$ is injective, $`Y(x)<2^m`$, and $`Y(x)<Y(x')`$ if and only if $`\Omega(x)<\Omega(x')`$.

*Increasing.* Let $`C_i(x)=C_i(x')`$ and $`Y(x)<Y(x')`$, and put $`s=s_i`$. If $`x`$ is a fixed point, the special colour forces $`x'`$ to be one too, and the claim is the hypothesis. Otherwise neither is fixed and $`\mathrm{rec}(i,x,s-x)=\mathrm{rec}(i,x',s-x')`$. Clearly $`x\ne x'`$. Also $`x\ne s-x'`$: otherwise $`x'=s-x`$, and the common record would be both the record of $`(i,x,s-x)`$ and that of $`(i,s-x,x)`$, contradicting Lemma 3.1(b). Hence $`x,\ s-x,\ x',\ s-x'`$ are four distinct points, and Lemma 3.1(a) gives $`\Omega(s-x)<\Omega(s-x')`$ from $`\Omega(x)<\Omega(x')`$, that is, $`Y(s-x)<Y(s-x')`$.

*Colour of the image.* Let $`C_i(x)=C_i(x')`$. In the special case both points are fixed and the claim is the hypothesis. Otherwise the records of $`(i,x,s-x)`$ and $`(i,x',s-x')`$ agree; the points $`s-x`$ and $`s-x'`$ are not fixed either, and by Lemma 3.1(c) the records of $`(i,s-x,x)`$ and $`(i,s-x',x')`$ agree, which says $`C_i(s-x)=C_i(s-x')`$.

*Support.* For $`j=0`$ every pair equals $`(0,0)`$, and $`1\le 2K`$. Let $`1\le j\le m`$ and $`D=2^{m-j}`$. On the level page $`j`$ each point $`x`$ is joined to $`\phi(x)=[j,\lfloor\bar x/D\rfloor]`$. Let $`\rho(w)=\omega(\varepsilon,[j,w])`$, an injective function of the $`2^j`$ words of level $`j`$, and $`r(x)=\mathrm{rec}(\text{level } j,\ x,\ \phi(x))`$.

First, if $`r(x)=r(x')`$ and $`Y(x)<Y(x')`$ then $`\rho(\phi(x))\le\rho(\phi(x'))`$. Indeed, if $`\phi(x)=\phi(x')`$ there is nothing to show; otherwise $`x`$, $`x'`$, $`\phi(x)`$, $`\phi(x')`$ are distinct (points differ from prefix vertices), and Lemma 3.1(a) turns $`\Omega(x)<\Omega(x')`$ into $`\rho(\phi(x))<\rho(\phi(x'))`$.

Now put $`F(x)=(\lfloor\bar x/D\rfloor,\ \lfloor Y(x)/D\rfloor)`$, the pair in the support constraint, and

```math
G(x)=\bigl(r(x),\ \mathrm{rk}_\rho(\lfloor\bar x/D\rfloor)+\lfloor Y(x)/D\rfloor\bigr).
```

We claim that $`G(x)=G(x')`$ implies $`F(x)=F(x')`$. Suppose $`G(x)=G(x')`$ and, say, $`\lfloor Y(x)/D\rfloor<\lfloor Y(x')/D\rfloor`$. Then $`Y(x)<Y(x')`$, so by the previous paragraph and Section 3.2 $`\mathrm{rk}_\rho`$ of the word of $`x`$ is at most that of $`x'`$, and the second coordinate of $`G(x)`$ is strictly smaller than that of $`G(x')`$, a contradiction. So $`\lfloor Y(x)/D\rfloor=\lfloor Y(x')/D\rfloor`$, the two ranks are equal, and since $`\mathrm{rk}_\rho`$ is injective the words agree; thus $`F(x)=F(x')`$. In words: within one record, the prefix word and the coarse rank both move monotonically along the order, so their sum determines both.

The rank is below $`2^j`$ and $`\lfloor Y(x)/D\rfloor<2^m/D=2^j`$, so $`G`$ takes at most $`M\cdot(2^j+2^j)`$ values. Therefore the support has at most $`2M\,2^j\le 2K\,2^j`$ elements. $`\square`$

### 3.4 Assembly

**Lemma 3.3** (monotonicity). (a) A $`q`$-queue layout is also a $`(q+1)`$-queue layout. (b) If $`K\le K'`$ and $`(m,K,S,Y,C)`$ satisfies the constraints, then so does $`(m,K',S,Y,C')`$, where $`C'_i`$ is $`C_i`$ with values regarded in $`\{0,\dots,K'-1\}`$.

*Proof.* (a) is immediate. In (b) the inclusion of colour sets is injective, so equalities between colours are unchanged, and the support bound $`2K2^j`$ only grows. $`\square`$

Lean: `queue_mono`, `constraints_mono` in `Graph.lean`.

**Lemma 3.4** (leaves). Let $`h=\lceil\log_2(65m)\rceil`$, the least $`h`$ with $`65m\le 2^h`$ (Lean: `Nat.clog 2 (65 * m)`). There is an injective map $`\lambda`$ from the $`65m`$ pages to the binary words of length exactly $`h`$.

*Proof.* There are $`65m\le 2^h`$ pages. $`\square`$

Lean: `exists_leaf`.

**Lemma 3.5** (the number of colours is polynomial). For every $`q'`$ there are $`c`$ and $`m_1`$ such that for all $`m\ge m_1`$, with $`h=\lceil\log_2(65m)\rceil`$,

```math
(2q')^{2h+1}+1\le m^c .
```

*Proof.* Choose $`e`$ with $`2q'\le 2^e`$ (for example $`e=2q'`$), and let $`c=2e+2`$ and $`m_1=2^e\,130^{2e}+2`$. Let $`m\ge m_1`$. If $`h>0`$ then $`2^{h-1}<65m`$ by minimality of $`h`$, so $`2^h\le130m`$; this also holds if $`h=0`$. Hence

```math
(2q')^{2h+1}\le 2^{e(2h+1)} = 2^e\,(2^h)^{2e}\le 2^e\,130^{2e}\,m^{2e}\le m\cdot m^{2e}=m^{2e+1},
```

and $`m^{2e+1}+1\le 2m^{2e+1}\le m^{2e+2}`$ because $`m\ge 2`$. $`\square`$

Lean: `colours_poly`.

**Theorem A (checked in Lean).** $`\textsf{Core}`$ implies $`\textsf{NoBound}`$.

Lean: the theorem `QueueByStack.noBound_of_core` in `Graph.lean`.

*Proof.* Assume $`\textsf{Core}`$ and let $`q\in\mathbb N`$. Apply Lemma 3.5 with $`q'=q+1`$ to obtain $`c`$ and $`m_1`$, and apply $`\textsf{Core}`$ with this $`c`$ to obtain $`m_0`$. Let $`m=\max(m_0,m_1)`$, let $`S`$ be the residues given by $`\textsf{Core}`$ for this $`m`$, let $`h=\lceil\log_2(65m)\rceil`$, and let $`\lambda`$ be as in Lemma 3.4. The graph is

```math
G=\mathcal G_{m,S,h,\lambda},
```

the tree of copies of the $`65m`$ pages of Section 2.2 over the complete binary tree of height $`h`$. It is finite: it has $`(2^{h+1}-1)\,|B_m|`$ vertices.

*Three stacks.* By Lemmas 2.4 and 2.5, the order $`\ell=\beta_m`$ is injective, takes values below $`N=3\cdot2^m`$, and makes every page non-crossing; $`\lambda`$ is injective and all its words have length $`h`$. Lemma 2.3 gives a 3-stack layout of $`G`$.

*No $`q`$ queues.* Suppose $`G`$ had a $`q`$-queue layout. By Lemma 3.3(a) it has a $`(q+1)`$-queue layout, and $`q+1>0`$. Lemma 3.2 yields $`Y`$ and $`C`$ such that $`(m,K,S,Y,C)`$ satisfies the constraints with $`K=(2(q+1))^{2h+1}+1`$. As $`m\ge m_1`$, Lemma 3.5 gives $`K\le m^c`$, and Lemma 3.3(b) turns $`C`$ into colourings with $`m^c`$ colours for which $`(m,m^c,S,Y,C')`$ satisfies the constraints. As $`m\ge m_0`$, this contradicts the choice of $`S`$ in $`\textsf{Core}`$. Hence $`G`$ has a 3-stack layout and no $`q`$-queue layout. $`\square`$

---

# Part II. The statement about orderings: $`\textsf{Core}`$ holds, given three classical theorems

## 4. Set-up and the plan

Sections 4 to 12 prove $`\textsf{Core}`$. The proof is analytic: a transform built from the Hilbert transform on the line detects the orientation of the reflections $`x\mapsto s_i-x`$, and the constraints force it to detect almost nothing. Theorem B below is the proposition `QueueByStack.Core` of `CoreDef.lean`, and the intermediate statements listed in 4.4 are the propositions `R3a`, `R3b`, `R3c`, `R5`, `R6a`, `R6b`, `R6c`, `R6d`, `Lemma7`, `R9` and `R10` of the Lean proof (file `Blueprint.lean`).

### 4.1 Points, orderings and labellings

Fix $`m\ge1`$ and put $`n=2^m`$ and $`d=64m`$. The points are the elements of $`\mathbb Z_{2^m}`$; we identify $`x`$ with its representative $`\bar x\in\{0,\dots,n-1\}`$ whenever we compare or divide. Every average over points is taken with the uniform probability measure:

```math
\mathbb E_x\,g(x)=\frac1n\sum_{x}g(x),\qquad \langle g,h\rangle=\mathbb E_x\,\overline{g(x)}\,h(x),\qquad \|g\|=\langle g,g\rangle^{1/2},\qquad \|g\|_4=\bigl(\mathbb E_x|g(x)|^4\bigr)^{1/4}.
```

An *instance* is a tuple $`(m,K,S,Y,C)`$ that satisfies the constraints 1 to 4 of Section 1, with residues $`s_0,\dots,s_{d-1}`$ and colourings $`C_0,\dots,C_{d-1}`$ with values in $`\{0,\dots,K-1\}`$. We write $`R_i x=s_i-x`$; it is an involution of $`\mathbb Z_{2^m}`$. For $`0\le j\le m`$ put

```math
X_j(x)=\lfloor \bar x/2^{m-j}\rfloor,\qquad Y_j(x)=\lfloor Y(x)/2^{m-j}\rfloor .
```

By constraint 1, $`Y`$ is a bijection onto $`\{0,\dots,n-1\}`$. Hence $`X_j`$ and $`Y_j`$ both take each value in $`\{0,\dots,2^j-1\}`$ at exactly $`2^{m-j}`$ points. Constraint 4 says that the pair $`(X_j,Y_j)`$ takes at most $`2K2^j`$ values. We put $`k_0=\log_2(2K)`$.

A *labelling* is any function $`W`$ on the points with values in a finite set. Its *classes* are the nonempty fibres; $`[x]_W`$ is the class of $`x`$. We write $`(W,W')`$ for the labelling $`x\mapsto(W(x),W'(x))`$, and say that $`W'`$ *refines* $`W`$ if $`W`$ is a function of $`W'`$. Two labellings with the same classes are interchangeable everywhere below; we write $`W\cong W'`$.

A class of $`W`$, ordered by increasing $`Y`$, is a *list* of $`W`$. The *position* of $`x`$ in its list is

```math
i_W(x)=\#\{y\in[x]_W:\ Y(y)<Y(x)\}\in\{0,\dots,|[x]_W|-1\}.
```

A subset of a list is an *interval* of that list if its positions are consecutive. Since $`Y_j`$ is a nondecreasing function of $`Y`$, we have the following.

*Interval property.* For every labelling $`Q`$ and every $`j\le m`$, each class of $`(Q,Y_j)`$ is an interval of its $`Q`$-list.

The conditional expectation $`E_Wg`$ is the function whose value at $`x`$ is the mean of $`g`$ over $`[x]_W`$. It is the orthogonal projection onto the functions of $`W`$, so $`\|g-E_Wg\|\le\|g-h\|`$ for every function $`h`$ of $`W`$. It satisfies $`\sup|E_Wg|\le\sup|g|`$ and, by Jensen's inequality on each class, $`\|E_Wg\|_4\le\|g\|_4`$. If $`W'`$ refines $`W`$, then $`E_WE_{W'}=E_W`$, $`\|E_Wg\|\le\|E_{W'}g\|`$ and $`\|g-E_{W'}g\|\le\|g-E_Wg\|`$.

### 4.2 Parameters and averages

Put

```math
L=\lfloor m^{1/6}\rfloor,\qquad T=L^4+L .
```

From now on $`m\ge64`$, so $`L\ge2`$. Then $`2L\le 2L^2\le L^4`$, $`3L^2\le L^4`$, $`T\le 2L^4\le L^6\le m`$, and $`T\le 2m^{2/3}\le m/2`$ (because $`m^{1/3}\ge4`$), so $`m-T+1\ge m/2`$. Also $`L\ge m^{1/6}-1`$, so $`L\to\infty`$.

The *scale* $`a`$ ranges over $`\{0,\dots,m-T\}`$ and, for given $`a`$, the *frequency* $`r`$ ranges over $`\{a+L^2,\dots,a+2L^2-1\}`$. $`\mathbb E_{a,r}`$ is the uniform average over the $`(m-T+1)L^2`$ pairs $`(a,r)`$, $`\mathbb E_a`$ the uniform average over $`a`$, $`\mathbb E_i`$ the uniform average over the $`d`$ indices $`i`$ (so a residue that occurs twice in $`S`$ counts twice), and $`\mathbb E_{a,r,i}`$ the product average. Note that $`a<r`$ and $`r+1\le m-T+2L^2\le m`$.

For given $`a,r,i`$ put

```math
f(x)=\exp\bigl(2\pi i\,2^r\bar x/n\bigr),
```

a function of modulus 1 (well defined on $`\mathbb Z_{2^m}`$), and the labellings

```math
A=X_a,\quad P=(X_a,Y_{a+L}),\quad U=(X_a,Y_{a+2L}),\quad V=(X_a,Y_{a+L^4}),\quad F=(X_a,Y_{a+T}),\quad D_i=(C_i,N_i),\ \ N_i=X_a\circ R_i .
```

Each of $`P,U,V,F`$ refines the previous one, because $`L<2L\le L^4<T`$ and $`a+T\le m`$. By the interval property, the classes of $`P,U,V,F`$ are intervals of the $`A`$-lists, the classes of $`F`$ are intervals of the $`P`$-lists ($`F\cong(P,Y_{a+T})`$), and the classes of $`(P,D_i)`$ and $`(U,D_i)`$ are intervals of the $`(A,D_i)`$-lists. Sizes: a class of $`A`$ has exactly $`2^{m-a}`$ points and there are $`2^a`$ of them; a class of $`U`$ has at most $`n2^{-(a+2L)}`$ points and a class of $`F`$ at most $`n2^{-(a+T)}`$ points, since they lie in a single class of $`Y_{a+2L}`$, respectively $`Y_{a+T}`$.

### 4.3 The meaning of $`o(1)`$

A quantity computed from an instance (possibly averaged over $`a,r,i`$) is $`o(1)`$ if for every fixed $`c`$ there is a function $`\varepsilon_c(m)\to0`$ ($`m\to\infty`$) that bounds it for *every* instance $`(m,m^c,S,Y,C)`$, whatever $`S`$, $`Y`$ and $`C`$ are. In every case below $`\varepsilon_c(m)`$ is written out; it depends only on $`m`$ and $`c`$ (through $`L`$, $`T`$ and $`K=m^c`$) and on the absolute constants $`A_4`$, $`C_M`$ of Section 5.

### 4.4 The statements and how they combine

For labellings $`P',D',F'`$ define the *dependence*

```math
\operatorname{dep}(D';F'\mid P')=\mathbb E_x\ \bigl\|\mu_{F'\mid (P',D')}(x)-\mu_{F'\mid P'}(x)\bigr\|_1,
\qquad
\mu_{F'\mid W}(x)(\varphi)=\frac{\#\{y\in[x]_W:\ F'(y)=\varphi\}}{|[x]_W|},
```

the mean $`\ell^1`$ distance between the law of $`F'`$ on the class of $`x`$ under $`(P',D')`$ and on its class under $`P'`$. For a labelling $`W`$, the operator $`J_W`$ is defined in Section 5.5; it is the Hilbert transform applied to each list of $`W`$ separately. The residues are required to satisfy the *spectral condition*

```math
\Bigl|\ \mathbb E_i \exp\bigl(2\pi i\,k\bar s_i/n\bigr)\Bigr|\le\tfrac12\qquad\text{for all } k\in\{1,\dots,n-1\}. \qquad\qquad (1)
```

The statements proved below are:

| label | statement | where |
|---|---|---|
| (1) | for each $`m\ge1`$ some residues satisfy (1) | Section 6 |
| (R) | if (1) holds: $`\|J_Af\|^2\le 4\,\mathbb E_i\|J_{(A,D_i)}f-J_Af\|^2`$ for all $`a,r`$ | Section 7 |
| (3a) | $`\mathbb E_{a,r}\|E_Uf\|^2=o(1)`$ | Section 8 |
| (3b) | $`\mathbb E_{a,r}\|f-E_Vf\|^2=o(1)`$ | Section 8 |
| (3c) | $`\mathbb E_{a,i}\operatorname{dep}(D_i;F\mid P)=o(1)`$ | Section 8 |
| (5) | $`\mathbb E_{a,r,i}\|E_{(U,D_i)}f\|^2=o(1)`$ | Section 8 |
| (6a) | $`\mathbb E_{a,r}\|J_Af-J_Pf\|^2=o(1)`$ | Section 9 |
| (6b) | $`\mathbb E_{a,r,i}\|J_{(A,D_i)}f-J_{(P,D_i)}f\|^2=o(1)`$ | Section 9 |
| (6c) | $`\mathbb E_{a,r}\bigl(1-\|J_Af\|^2\bigr)=o(1)`$ | Section 9 |
| (6d) | $`\mathbb E_{a,r}\|J_Af-E_FJ_Af\|^2=o(1)`$ | Section 9 |
| (7) | a stability estimate for the Hilbert transform when cell lengths change | Section 10 |
| (9) | $`\lvert\langle v,(J_{(P',D')}-J_{P'})u\rangle\rvert\le C_7\operatorname{dep}(D';F'\mid P')^{1/2}`$ for functions $`u,v`$ of $`F'`$ bounded by 1 | Section 11 |
| (10) | $`\mathbb E_{a,r,i}\|J_{(A,D_i)}f-J_Af\|^2=o(1)`$ | Section 11 |

Section 8 also proves the entropy bounds (2) and (4) on which (3a) to (3c) rest.

**Theorem B.** $`\textsf{Core}`$ holds: for every $`c`$ there is $`m_0`$ such that for every $`m\ge m_0`$ there are residues $`s_0,\dots,s_{64m-1}`$ for which no $`Y`$ and no colourings with $`m^c`$ colours satisfy the constraints.

The logic is short. Choose the residues by (1); they depend on $`m`$ only. Suppose an instance with $`K=m^c`$ exists. Averaging (R) over $`a,r`$ gives $`\mathbb E_{a,r}\|J_Af\|^2\le4\,\mathbb E_{a,r,i}\|J_{(A,D_i)}f-J_Af\|^2`$. The left side is at least $`1-o(1)`$ by (6c) and the right side is $`o(1)`$ by (10), which is impossible for large $`m`$. The dependencies are: (3a), (3b), (3c) give (5); (3a) and (5) give (6a), (6b); (3a) and (3b) give (6c), (6d); (7) gives (9); and (3b), (3c), (6a) to (6d), (9) give (10). Section 12 writes this out.

## 5. The Hilbert transform on step functions and the operator J

Every function to which the Hilbert transform is applied in this proof is a step function with finitely many cells. For these the transform has a closed form, and the three classical theorems are only needed in that setting. This section corresponds to the Lean propositions `HilbertL2`, `HilbertL4`, `CalderonJump` (file `Classical.lean`, proved in the Lean files by another route, as the header says), `pairing` and `JUnitAverage`, and to `Toolkit` (theorem `toolkit_of_hilbert`).

### 5.1 Step functions and the closed formula

A *step function* is given by *edges* $`e_0<e_1<\dots<e_N`$ and *values* $`u_0,\dots,u_{N-1}\in\mathbb C`$:

```math
g=\sum_{j=0}^{N-1}u_j\,\mathbf 1_{[e_j,e_{j+1})}.
```

The cell $`[e_j,e_{j+1})`$ has length $`\ell_j=e_{j+1}-e_j>0`$. (Cells of length zero would contribute nothing to $`g`$; whenever a family of cells with some lengths zero occurs, the zero cells are simply omitted.) The *jumps* of $`g`$ are $`\beta_k=u_k-u_{k-1}`$ for $`0\le k\le N`$, with $`u_{-1}=u_N=0`$. They satisfy $`\sum_k\beta_k=0`$, and $`\int|g|^q=\sum_j\ell_j|u_j|^q`$. Two step functions can always be written on common edges.

The Hilbert transform is $`Hg(x)=\frac1\pi\lim_{\varepsilon\to0}\int_{|x-z|>\varepsilon}\frac{g(z)}{x-z}\,dz`$. For $`x`$ not an edge and $`c<c'`$, $`\operatorname{pv}\int_c^{c'}\frac{dz}{x-z}=\ln|x-c|-\ln|x-c'|`$ (if $`c<x<c'`$, the two terms $`\ln\varepsilon`$ from the excised interval cancel). Summing over cells and regrouping by edges,

```math
Hg(x)=\frac1\pi\sum_{k=0}^{N}\beta_k\ln|x-e_k|\qquad(x\text{ not an edge}).\qquad\qquad (5.1)
```

So $`Hg`$ is continuous off the edges, has logarithmic singularities at the edges, and, because $`\sum_k\beta_k=0`$, equals $`\frac1\pi\sum_k\beta_k\ln|1-e_k/x|=O(1/|x|)`$ at infinity. Hence $`Hg\in L^q(\mathbb R)`$ for every $`1<q<\infty`$. Formula (5.1) also shows that $`H`$ commutes with translations and with dilations: if $`g_{\lambda,c}(x)=g(\lambda x+c)`$ with $`\lambda>0`$, then $`Hg_{\lambda,c}(x)=Hg(\lambda x+c)`$ (the terms $`\ln\lambda`$ cancel since $`\sum\beta_k=0`$).

We use $`\Phi(t)=t\ln|t|`$ with $`\Phi(0)=0`$, which is continuous and odd, and $`\Psi(t)=\Phi(t)-t`$, which is a primitive of $`\ln|t|`$ on all of $`\mathbb R`$ (it is continuous at $`0`$ and $`\ln|t|`$ is integrable there).

### 5.2 Three classical theorems

The following are taken from the literature (Section 13). $`A_4`$ and $`C_M`$ denote absolute constants.

**C1 ($`L^2`$ isometry).** For every step function $`g`$, $`\int_{\mathbb R}|Hg|^2=\int_{\mathbb R}|g|^2`$.

**C2 (M. Riesz).** There is $`A_4`$ such that $`\int_{\mathbb R}|Hg|^4\le A_4^4\int_{\mathbb R}|g|^4`$ for every step function $`g`$.

**C3 (Calderón's first commutator, bilinear form).** There is $`C_M`$ with the following property. Let $`\mathcal V:\mathbb R\to\mathbb R`$ be Lipschitz with $`\mathcal V'\in L^2(\mathbb R)`$, and let $`g,h\in L^4(\mathbb R)`$. The truncated integrals $`\int_{|x-y|>\varepsilon}\frac{\mathcal V(x)-\mathcal V(y)}{(x-y)^2}g(y)\,dy`$ converge in $`L^{4/3}(\mathbb R)`$ as $`\varepsilon\to0`$; denoting the limit by $`\operatorname{pv}\!\int\frac{\mathcal V(x)-\mathcal V(y)}{(x-y)^2}g(y)\,dy`$,

```math
\Bigl|\int_{\mathbb R}\overline{h(x)}\ \operatorname{pv}\!\!\int_{\mathbb R}\frac{\mathcal V(x)-\mathcal V(y)}{(x-y)^2}\,g(y)\,dy\,dx\Bigr|\ \le\ C_M\,\|h\|_4\,\|g\|_4\,\|\mathcal V'\|_2 .
```

For $`\mathcal V'\in L^\infty`$ this goes back to A. P. Calderón (Proc. Nat. Acad. Sci. USA 53 (1965)). The form with $`\mathcal V'\in L^2`$ is the case $`q=2`$, $`p=4`$, $`1/r=1/p+1/q=3/4`$ of C. P. Calderón (Studia Math. 53 (1975), Theorem A), which bounds the maximal truncation and gives convergence of the truncations in $`L^r`$; it is also the case $`d=1`$, exponents $`4`$ (for $`g`$) and $`2`$ (for $`\mathcal V'`$), target $`L^{4/3}`$, of C. Muscalu, arXiv:1201.3850 = Rev. Mat. Iberoam. 30 (2014), Theorem 1.1. The display follows from the $`L^{4/3}`$ bound by Hölder's inequality. The version with $`\|\mathcal V'\|_\infty`$ would not suffice here: the derivative that occurs in Section 10 is controlled in $`L^2`$ only.

### 5.3 The pairing in closed form

**Lemma 5.1.** Let $`g,h`$ be step functions on the same edges $`e_0<\dots<e_N`$, with values $`u_j,v_j`$ and jumps $`\beta_k,\alpha_k`$. Then

```math
\int_{\mathbb R}\overline{h}\,Hg\ =\ -\frac1\pi\sum_{k=0}^N\sum_{l=0}^N\overline{\alpha_k}\,\beta_l\,\Phi(e_k-e_l).\qquad\qquad(5.2)
```

Consequently $`\int\overline h\,Hg=-\int\overline{Hh}\,g`$ for any two step functions, and if all edges are multiplied by $`\lambda>0`$ the left side of (5.2) is multiplied by $`\lambda`$.

*Proof.* By (5.1) and $`\int_{c}^{c'}\ln|x-e|\,dx=\Psi(c'-e)-\Psi(c-e)`$,

```math
\int\overline h\,Hg=\frac1\pi\sum_l\beta_l\sum_j\overline{v_j}\bigl(\Psi(e_{j+1}-e_l)-\Psi(e_j-e_l)\bigr)=-\frac1\pi\sum_{k,l}\overline{\alpha_k}\beta_l\,\Psi(e_k-e_l),
```

where the second step is summation by parts: in $`\sum_j\overline{v_j}(G(e_{j+1})-G(e_j))`$ the coefficient of $`G(e_k)`$ is $`\overline{v_{k-1}}-\overline{v_k}=-\overline{\alpha_k}`$. Finally $`\sum_{k,l}\overline{\alpha_k}\beta_l(e_k-e_l)=(\sum_k\overline{\alpha_k}e_k)(\sum_l\beta_l)-(\sum_k\overline{\alpha_k})(\sum_l\beta_le_l)=0`$, so $`\Psi`$ may be replaced by $`\Phi`$. For the skew symmetry, write both functions on common edges; exchanging the roles of $`g`$ and $`h`$ in (5.2), conjugating, and using that $`\Phi`$ is real and odd changes the sign. For the dilation, $`\Phi(\lambda t)=\lambda\Phi(t)+\lambda t\ln\lambda`$ and the second term disappears by the identity just used. $`\square`$

For a probability vector $`p=(p_0,\dots,p_{N-1})`$ and $`u,v\in\mathbb C^N`$, let $`u_p,v_p`$ be the step functions with values $`u_j,v_j`$ on consecutive cells of lengths $`p_j`$ starting at $`0`$ (cells with $`p_j=0`$ omitted), and define

```math
\mathfrak B(p;u,v)=\int_{\mathbb R}\overline{v_p}\ Hu_p .
```

When all $`p_j>0`$, (5.2) expresses $`\mathfrak B(p;u,v)`$ through the edges $`e_k(p)=p_0+\dots+p_{k-1}`$. The same formula, evaluated on all the edges $`e_k(p)`$, still gives $`\mathfrak B(p;u,v)`$ when some $`p_j=0`$: coincident edges contribute $`\Phi(0)=0`$ among themselves, and their jumps add up to the jump of the step function with the empty cells omitted. This closed form is the Lean definition `pairing`; it is used in Section 10.

### 5.4 Calderón's estimate in jump form

**Lemma 5.2.** Let $`C_J=C_M+2\pi A_4`$. Let $`g,h`$ be step functions on edges $`e_0<\dots<e_N`$ with values $`u_j,v_j`$ and jumps $`\beta_k,\alpha_k`$, and let $`\theta_0,\dots,\theta_N\in\mathbb R`$. Then

```math
\Bigl|\sum_{k,l}\overline{\alpha_k}\,\beta_l\,(\theta_k-\theta_l)\ln|e_k-e_l|\Bigr|\ \le\ C_J\,\|h\|_4\,\|g\|_4\,\Bigl(\sum_{j=0}^{N-1}\frac{(\theta_{j+1}-\theta_j)^2}{\ell_j}\Bigr)^{1/2}.
```

(Terms with $`k=l`$ are zero.) If the edges move with velocities $`\theta_k`$, the sum inside the modulus is $`-\pi`$ times the derivative of (5.2); this is how the lemma is used in Section 10. With $`\theta_k=B_k`$ this is the Lean statement `CalderonJump`, except that the Lean statement also allows cells of length zero; the second remark after the proof treats those.

*Proof.* Let $`\mathcal V`$ be the continuous function with $`\mathcal V(e_k)=\theta_k`$, linear on each cell and constant on $`(-\infty,e_0]`$ and on $`[e_N,\infty)`$. Its derivative $`b`$ equals $`\sigma_j=(\theta_{j+1}-\theta_j)/\ell_j`$ on cell $`j`$ and $`0`$ outside $`[e_0,e_N]`$, so $`\|b\|_2^2=\sum_j(\theta_{j+1}-\theta_j)^2/\ell_j`$, and $`bg`$ is again a step function. Write $`\mathcal Q(x,y)=(\mathcal V(x)-\mathcal V(y))/(x-y)`$, $`\mathcal F(x,y)=\mathcal Q(x,y)/(x-y)`$, $`\mathcal Q_k(x)=\mathcal Q(x,e_k)`$; each $`\mathcal Q_k`$ is bounded by $`\max_j|\sigma_j|`$. Let

```math
\Lambda=\sum_{k,l}\overline{\alpha_k}\beta_l(\theta_k-\theta_l)\ln|e_k-e_l|,\quad T_1=\int\overline h\,b\,Hg,\quad T_2=\int\overline h\,H(bg),\quad \mathrm{Cald}=\int\overline{h(x)}\ \operatorname{pv}\!\!\int\mathcal F(x,y)g(y)\,dy\,dx .
```

*Step 1 (inner integral).* Fix $`x`$, not an edge. For $`y\ne x`$ not an edge, $`\partial_y\mathcal Q(x,y)=\mathcal F(x,y)-b(y)/(x-y)`$. Integrate this identity times $`g`$ over $`\{|y-x|>\varepsilon\}`$, cell by cell. Off the excised interval, $`\mathcal Q(x,\cdot)`$ is smooth on each cell, so the fundamental theorem of calculus applies. If $`x`$ lies in cell $`j`$, the excision contributes $`u_j(\mathcal Q(x,x-\varepsilon)-\mathcal Q(x,x+\varepsilon))`$, which is $`0`$ for small $`\varepsilon`$ because $`\mathcal V`$ is linear near $`x`$. Summation by parts as in Lemma 5.1 gives

```math
\operatorname{pv}\!\!\int\mathcal F(x,y)g(y)\,dy=\pi H(bg)(x)-\sum_k\beta_k\,\mathcal Q_k(x).\qquad\qquad(5.3)
```

In particular the truncations converge at every non-edge point. Since a sequence converging in $`L^{4/3}`$ has a subsequence converging almost everywhere, this pointwise limit agrees almost everywhere with the limit in C3.

*Step 2 (outer integral).* On cell $`j`$ the function $`G_k(x)=(\mathcal V(x)-\theta_k)\ln|x-e_k|`$ is absolutely continuous, with $`G_k(e_k)=0`$ since $`\mathcal V`$ is Lipschitz, and $`G_k'=b\ln|x-e_k|+\mathcal Q_k`$. Integrating over each cell, multiplying by $`\overline{v_j}`$ and summing by parts gives

```math
\int\overline h\,\mathcal Q_k=-\sum_l\overline{\alpha_l}\,(\theta_l-\theta_k)\ln|e_l-e_k|-\int\overline{h(x)}\,b(x)\ln|x-e_k|\,dx .
```

*Step 3.* Multiply by $`-\beta_k`$, sum over $`k`$, and use (5.1) in the form $`\sum_k\beta_k\ln|x-e_k|=\pi Hg(x)`$. Together with (5.3),

```math
\mathrm{Cald}=\pi T_2+\Lambda+\pi T_1,\qquad\text{that is}\qquad \Lambda=\mathrm{Cald}-\pi(T_1+T_2).
```

*Step 4 (bounds).* C3 gives $`|\mathrm{Cald}|\le C_M\|h\|_4\|g\|_4\|b\|_2`$. By Hölder ($`\frac14+\frac12+\frac14=1`$) and C2, $`|T_1|\le\|h\|_4\|b\|_2\|Hg\|_4\le A_4\|h\|_4\|g\|_4\|b\|_2`$. By Lemma 5.1, $`T_2=-\int\overline{Hh}\,bg`$, so $`|T_2|\le A_4\|h\|_4\|g\|_4\|b\|_2`$. $`\square`$

*Remark (the route through Muscalu's theorem).* Muscalu's Theorem 1.1 is stated for Schwartz functions. To reach step functions from it, mollify $`g,h`$ and $`b`$ with a smooth compactly supported approximate identity and let $`\mathcal V_\nu`$ be the primitive of $`b_\nu`$ with $`\mathcal V_\nu=\theta_0`$ far to the left. Then $`g_\nu\to g`$ and $`h_\nu\to h`$ in every $`L^q`$, $`q<\infty`$, with uniform bounds and a common compact support; $`b_\nu\to b`$ in $`L^2`$ with $`\|b_\nu\|_\infty\le\|b\|_\infty`$; and $`\mathcal V_\nu\to\mathcal V`$ uniformly. For smooth data, Step 1 reads $`\operatorname{pv}\!\int\mathcal F_\nu g_\nu=\pi H(b_\nu g_\nu)-\int\mathcal Q_\nu(x,y)g_\nu'(y)\,dy`$, with $`|\mathcal Q_\nu|\le\|b\|_\infty`$ and $`g_\nu'=\sum_k\beta_k\phi_\nu(\cdot-e_k)`$. The first term converges in $`L^2`$ by C1. The second converges to $`\sum_k\beta_k\mathcal Q_k(x)`$ at every non-edge point, boundedly. So $`\mathrm{Cald}_\nu\to\mathrm{Cald}`$ by dominated convergence, and the bound passes to the limit. C. P. Calderón's theorem needs no such step.

*Remark (cells of length zero).* The Lean statement `CalderonJump` is stated for edges that are only nondecreasing, $`e_0\le\dots\le e_N`$, under the condition that $`\theta_{j+1}=\theta_j`$ on every cell of length $`\ell_j=0`$, and with Lean's conventions $`\ln0=0`$ and $`x/0=0`$. This case follows from Lemma 5.2. Group the edges into maximal runs of coincident edges. Every cell between two edges of one run has length zero, so $`\theta`$ is constant on each run. Let $`E_1<\dots<E_M`$ be the distinct positions of the edges. The cells of positive length are exactly the cells between consecutive positions, so $`g`$ and $`h`$ are step functions on the edges $`E_1,\dots,E_M`$, with the same values on those cells. Their jump at $`E_c`$ is the sum of the jumps $`\beta_k`$, respectively $`\alpha_k`$, over the run at $`E_c`$, because that sum telescopes. In the double sum, two edges $`k,l`$ of the same run contribute $`0`$, since $`\theta_k=\theta_l`$ (and $`\ln0=0`$ by convention); the pairs with $`k`$ in the run at $`E_c`$ and $`l`$ in the run at $`E_d`$, $`c\ne d`$, add up to the term $`(c,d)`$ of the double sum for the merged edges. On the right side, cells of length zero contribute nothing to $`\|g\|_4`$ and $`\|h\|_4`$, and nothing to the sum under the root, where their numerator is $`0`$. So both sides are those of the step functions on the merged edges, to which Lemma 5.2 applies. (If $`M=1`$ both sides vanish.)

### 5.5 The operator $`J_W`$

Let

```math
\kappa(k)=\frac1\pi\bigl(\Phi(k+1)-2\Phi(k)+\Phi(k-1)\bigr)\qquad(k\in\mathbb Z).
```

$`\kappa`$ is real and odd, and $`\kappa(0)=0`$. For a labelling $`W`$ and a function $`g`$ on the points define

```math
J_Wg(x)=\sum_{y\in[x]_W}\kappa\bigl(i_W(x)-i_W(y)\bigr)\,g(y).
```

*Lines.* To each list $`\lambda`$ of $`W`$ attach a copy $`\mathbb R_\lambda`$ of the real line, and place the point of position $`i`$ on the unit cell $`[i,i+1)`$. For $`g`$ on the points let $`\tilde g_\lambda=\sum_{x\in\lambda}g(x)\mathbf 1_{[i_W(x),i_W(x)+1)}`$, a step function on $`[0,|\lambda|)`$. Write $`\iota_W g=(\tilde g_\lambda)_\lambda`$. On families $`\phi=(\phi_\lambda)_\lambda`$ of functions on the lines we use the normalised norms

```math
\|\phi\|^2=\frac1n\sum_\lambda\int_{\mathbb R}|\phi_\lambda|^2,\qquad \|\phi\|_4^4=\frac1n\sum_\lambda\int_{\mathbb R}|\phi_\lambda|^4,
```

the corresponding inner product, and $`H\phi=(H\phi_\lambda)_\lambda`$. The *unit average* $`\iota_W^*\phi`$ is the function on points with value $`\int_{i}^{i+1}\phi_\lambda`$ at the point of position $`i`$ in $`\lambda`$. Then $`\|\iota_Wg\|=\|g\|`$, $`\|\iota_Wg\|_4=\|g\|_4`$, $`\langle\iota_W^*\phi,g\rangle=\langle\phi,\iota_Wg\rangle`$, $`\iota_W^*\iota_W=\mathrm{id}`$, and $`\Pi_1=\iota_W\iota_W^*`$ is the orthogonal projection onto the families that are constant on each unit cell $`[i,i+1)`$, $`0\le i<|\lambda|`$, and vanish elsewhere. By Cauchy–Schwarz and Jensen on unit intervals, $`\|\iota_W^*\phi\|\le\|\phi\|`$ and $`\|\iota_W^*\phi\|_4\le\|\phi\|_4`$.

**Lemma 5.3.** $`\kappa(i-j)=\int_i^{i+1}H\mathbf 1_{[j,j+1)}`$ for all integers $`i,j`$. Consequently $`J_W=\iota_W^*H\iota_W`$: $`J_Wg`$ at the point of position $`i`$ in $`\lambda`$ is the average over $`[i,i+1)`$ of the Hilbert transform of $`\tilde g_\lambda`$.

*Proof.* By translation it suffices to take $`j=0`$. By (5.1), $`H\mathbf 1_{[0,1)}(t)=\frac1\pi(\ln|t|-\ln|t-1|)`$. Integrating over $`[k,k+1)`$ gives $`\frac1\pi(\Psi(k+1)-2\Psi(k)+\Psi(k-1))`$, and the linear parts of $`\Psi`$ cancel. The second statement follows by linearity. $`\square`$

**Proposition 5.4.** For every labelling $`W`$ and all functions $`g,h`$ on the points:

1. $`\|J_Wg\|\le\|g\|`$;
2. $`\|J_Wg\|_4\le A_4\|g\|_4`$;
3. $`\langle g,J_Wh\rangle=-\langle J_Wg,h\rangle`$ and $`J_W\overline g=\overline{J_Wg}`$; in particular $`\operatorname{Re}\langle g,J_Wg\rangle=0`$;
4. if $`\rho`$ is a bijection of the points that maps every list of $`W`$ onto a list of $`W`$ preserving the order of $`Y`$, then $`J_W(g\circ\rho)=(J_Wg)\circ\rho`$;
5. $`\langle h,J_Wg\rangle=\frac1n\sum_\lambda\int_{\mathbb R}\overline{\tilde h_\lambda}\,H\tilde g_\lambda`$.

*Proof.* (1) $`\|J_Wg\|=\|\iota^*H\iota g\|\le\|H\iota g\|=\|\iota g\|=\|g\|`$ by C1 on each line. (2) is the same with C2. (3) follows from the definition, since $`\kappa`$ is real and $`\kappa(-k)=-\kappa(k)`$. For (4): $`\rho`$ preserves positions, so $`i_W(\rho y)=i_W(y)`$ and $`[\rho x]_W=\rho[x]_W`$, and substituting $`y'=\rho y`$ in the defining sum gives the claim. (5) is $`\langle h,\iota^*H\iota g\rangle=\langle\iota h,H\iota g\rangle`$. $`\square`$

Item 5 shows that $`\langle h,J_Wg\rangle`$ involves no unit averaging.

## 6. Choosing the residues

This section corresponds to the Lean theorem `exists_spectral`.

**Proposition 6.1.** For every $`m\ge1`$ there are residues $`s_0,\dots,s_{d-1}`$, $`d=64m`$, satisfying (1).

*Proof.* Let $`c:\mathbb Z_{2^m}\to[-1,1]`$ with $`\sum_sc(s)=0`$, and let $`\lambda\ge0`$. By convexity of $`\exp`$, $`e^{\lambda x}\le\cosh\lambda+x\sinh\lambda`$ for $`|x|\le1`$. Hence $`\sum_se^{\lambda c(s)}\le n\cosh\lambda\le ne^{\lambda^2/2}`$. Counting the sequences $`(s_0,\dots,s_{d-1})\in\mathbb Z_{2^m}^d`$ with $`\sum_ic(s_i)\ge\tau`$,

```math
\#\Bigl\{\sum_ic(s_i)\ge\tau\Bigr\}\le e^{-\lambda\tau}\sum_{(s_i)}\prod_ie^{\lambda c(s_i)}=e^{-\lambda\tau}\Bigl(\sum_se^{\lambda c(s)}\Bigr)^d\le n^d\,e^{d\lambda^2/2-\lambda\tau}.
```

With $`\lambda=1/3`$ and $`\tau=d/3`$ the bound is $`n^de^{-d/18}`$. For each $`k\in\{1,\dots,n-1\}`$ apply this to the four functions $`\pm\cos(2\pi k\bar s/n)`$ and $`\pm\sin(2\pi k\bar s/n)`$; each has sum zero because $`k\not\equiv0`$. The number of sequences for which some such sum reaches $`d/3`$ is at most $`4(n-1)n^de^{-d/18}<n^d`$, since $`4\cdot2^me^{-64m/18}\le4(2e^{-3})^m<1`$ for $`m\ge1`$. Take a sequence outside this set. For it, the real and imaginary parts of $`\mathbb E_i\exp(2\pi ik\bar s_i/n)`$ have modulus less than $`1/3`$, so the modulus is less than $`\sqrt2/3<1/2`$. $`\square`$

The residues depend on $`m`$ only.

## 7. The reflection inequality

This section corresponds to the Lean theorem `endgame` (with `spectral_ineq`). Here $`K`$ is arbitrary.

**Lemma 7.1.** In an instance, for every $`a`$ and $`i`$ the map $`R_i`$ sends each list of $`(A,D_i)`$ onto a list of $`(A,D_i)`$, preserving the order of $`Y`$.

*Proof.* Let $`x,x'`$ have the same label $`(X_a,C_i,X_a\circ R_i)`$. By constraint 3, $`C_i(R_ix)=C_i(R_ix')`$. Further $`X_a(R_ix)=X_a(R_ix')`$ by assumption, and $`X_a(R_iR_ix)=X_a(x)=X_a(x')=X_a(R_iR_ix')`$. So $`R_ix`$ and $`R_ix'`$ have the same label. Since $`R_i`$ is an involution, the converse also holds, so $`R_i`$ maps each list bijectively onto a list. It preserves the order of $`Y`$ by constraint 2, because points of one list have the same colour. $`\square`$

**Lemma 7.2.** Assume (1). Let $`Z`$ be a function on the points with $`\operatorname{Re}\mathbb E_xZ(x)=0`$. Then

```math
\mathbb E_i\ \bigl\|Z\circ R_i-\overline Z\bigr\|^2\ \ge\ \|Z\|^2 .
```

*Proof.* Pointwise, $`|a-\overline c|^2=|a|^2+|c|^2-2\operatorname{Re}(ac)`$, and $`R_i`$ preserves the measure, so $`\|Z\circ R_i-\overline Z\|^2=2\|Z\|^2-2\operatorname{Re}\mathbb E_xZ(s_i-x)Z(x)`$. Let $`\epsilon_k(x)=\exp(2\pi ik\bar x/n)`$ and $`\hat Z(k)=\langle\epsilon_k,Z\rangle`$, so that $`Z=\sum_k\hat Z(k)\epsilon_k`$ and $`\sum_k|\hat Z(k)|^2=\|Z\|^2`$. By orthogonality of characters, $`\mathbb E_xZ(s-x)Z(x)=\sum_k\hat Z(k)^2\epsilon_k(s)`$. Average over $`i`$ and put $`\mu_k=\mathbb E_i\epsilon_k(s_i)`$; then $`\mu_0=1`$ and $`|\mu_k|\le\frac12`$ for $`k\ne0`$. Since $`\hat Z(0)=\mathbb E_xZ`$ is purely imaginary, $`\operatorname{Re}\hat Z(0)^2\le0`$. Therefore

```math
\operatorname{Re}\,\mathbb E_i\,\mathbb E_xZ(s_i-x)Z(x)=\operatorname{Re}\hat Z(0)^2+\sum_{k\ne0}\operatorname{Re}\bigl(\hat Z(k)^2\mu_k\bigr)\le\frac12\sum_{k}|\hat Z(k)|^2=\frac12\|Z\|^2,
```

and the claim follows. $`\square`$

**Proposition 7.3 (R).** In an instance whose residues satisfy (1), for every scale $`a`$ and frequency $`r`$,

```math
\|J_Af\|^2\ \le\ 4\,\mathbb E_i\,\|J_{(A,D_i)}f-J_Af\|^2 .
```

*Proof.* Put $`Z=\overline f\,J_Af`$ and $`Z_i=\overline f\,J_{(A,D_i)}f`$ (pointwise products). Since $`|f|=1`$, $`\|Z\|=\|J_Af\|`$ and $`\|Z-Z_i\|=\|J_Af-J_{(A,D_i)}f\|`$. Also $`\mathbb E_xZ=\langle f,J_Af\rangle`$ has real part $`0`$ by Proposition 5.4(3).

Next, $`f(R_ix)=f(s_i)\overline{f(x)}`$, since $`2^r(\bar s_i-\bar x)`$ and $`2^r\overline{s_i-x}`$ differ by a multiple of $`n`$. By Lemma 7.1 and Proposition 5.4(4),(3), $`J_{(A,D_i)}f\circ R_i=J_{(A,D_i)}(f\circ R_i)=f(s_i)\,\overline{J_{(A,D_i)}f}`$. Hence

```math
Z_i(R_ix)=\overline{f(s_i)}\,f(x)\cdot f(s_i)\,\overline{J_{(A,D_i)}f(x)}=\overline{Z_i(x)} .
```

Then $`Z\circ R_i-\overline Z=(Z-Z_i)\circ R_i+\overline{(Z_i-Z)}`$, so $`\|Z\circ R_i-\overline Z\|\le2\|Z-Z_i\|`$. Lemma 7.2 gives $`\|Z\|^2\le\mathbb E_i\|Z\circ R_i-\overline Z\|^2\le4\,\mathbb E_i\|Z-Z_i\|^2`$. $`\square`$

Lemma 7.1 is needed for the lists of $`(A,D_i)`$. A reflection need not map the lists of $`(P,D_i)`$ onto lists, so the comparison in Section 11 has to end at $`J_{(A,D_i)}`$.

## 8. Entropy estimates

This section proves (2), (3a), (4), (3b), (3c) and (5); of these, (3a), (3b), (3c) and (5) are the Lean propositions `R3a`, `R3b`, `R3c` and `R5`.

### 8.1 Definitions and tools

All entropies are in bits and refer to a uniformly random point $`x`$. For labellings $`W,Z`$ let $`\mu_{W\mid Z}(x)`$ be the law of $`W`$ on $`[x]_Z`$, as in 4.4, and

```math
H(W\mid Z)=\mathbb E_x\bigl[-\log_2\mu_{W\mid Z}(x)(W(x))\bigr],\qquad H(W)=H(W\mid\text{const}),\qquad I(W;W'\mid Z)=H(W\mid Z)-H(W\mid W',Z).
```

These are the usual conditional entropy and conditional mutual information. We use the following standard facts (Cover and Thomas, Chapter 2):

- **E1** (chain rule) $`H((W,W')\mid Z)=H(W\mid Z)+H(W'\mid W,Z)`$. Hence $`I(W;W'\mid Z)=I(W';W\mid Z)`$.
- **E2** $`0\le H(W\mid Z)\le\mathbb E_x\log_2\nu_Z(x)`$, where $`\nu_Z(x)`$ is the number of values of $`W`$ on $`[x]_Z`$. In particular $`H(W\mid Z)\le\log_2N`$ if $`W`$ takes at most $`N`$ values on each class of $`Z`$, and $`H(W\mid Z)=0`$ if $`W`$ is a function of $`Z`$.
- **E3** If $`Z'`$ refines $`Z`$, then $`H(W\mid Z')\le H(W\mid Z)`$. (This also follows from Lemma 8.1.)

**Lemma 8.1 (Pinsker, averaged).** If $`Z`$ refines $`Z'`$, then for every labelling $`W`$

```math
\mathbb E_x\,\bigl\|\mu_{W\mid Z}(x)-\mu_{W\mid Z'}(x)\bigr\|_1^2\ \le\ 4\ln2\,\bigl(H(W\mid Z')-H(W\mid Z)\bigr).
```

*Proof.* First, for probability vectors $`p,q`$ on a finite set with $`p_w=0`$ whenever $`q_w=0`$,

```math
\Bigl(\sum_w|p_w-q_w|\Bigr)^2\le4\sum_wp_w\ln\frac{p_w}{q_w}.
```

Indeed, $`\ln y\le y-1`$ gives $`\sum p_w\ln(p_w/q_w)=-2\sum p_w\ln\sqrt{q_w/p_w}\ge2-2\sum\sqrt{p_wq_w}=\sum(\sqrt{p_w}-\sqrt{q_w})^2`$. On the other hand, by Cauchy–Schwarz,

```math
\sum|p_w-q_w|=\sum|\sqrt{p_w}-\sqrt{q_w}|(\sqrt{p_w}+\sqrt{q_w})\le\Bigl(\sum(\sqrt{p_w}-\sqrt{q_w})^2\Bigr)^{1/2}\Bigl(\sum(\sqrt{p_w}+\sqrt{q_w})^2\Bigr)^{1/2},
```

and the last factor is at most $`(2\sum(p_w+q_w))^{1/2}=2`$.

Now $`H(W\mid Z')-H(W\mid Z)=\mathbb E_x\log_2\bigl(\mu_{W\mid Z}(x)(W(x))/\mu_{W\mid Z'}(x)(W(x))\bigr)`$. For $`x`$ in a fixed class $`\zeta`$ of $`Z`$, both laws are the same for all $`x\in\zeta`$, and $`W(x)`$ has law $`\mu_{W\mid Z}(x)`$. So the average over $`\zeta`$ is the divergence $`\sum_wp_w\log_2(p_w/q_w)`$ with $`p=\mu_{W\mid Z}(x)`$, $`q=\mu_{W\mid Z'}(x)`$, and $`q_w\ge(|\zeta|/|[x]_{Z'}|)\,p_w`$. Apply the inequality on each class and average. $`\square`$

Applied with $`W=F'`$, $`Z=(P',D')`$, $`Z'=P'`$, and combined with $`(\mathbb E\,t)^2\le\mathbb E\,t^2`$, Lemma 8.1 gives

```math
\operatorname{dep}(D';F'\mid P')^2\le4\ln2\ I(D';F'\mid P').\qquad\qquad(8.1)
```

**Lemma 8.2 (guessing by the mode).** Let $`M,V'`$ be labellings and let $`\gamma(x)`$ be a most frequent value of $`M`$ on $`[x]_{V'}`$, chosen as a function of $`V'(x)`$. Then $`\Pr_x[M(x)\ne\gamma(x)]\le\ln2\cdot H(M\mid V')`$.

*Proof.* With $`\pi(x)`$ the largest mass of $`\mu_{M\mid V'}(x)`$, the error probability is $`\mathbb E_x(1-\pi(x))\le\mathbb E_x(-\ln\pi(x))\le\mathbb E_x\bigl(-\ln\mu_{M\mid V'}(x)(M(x))\bigr)=\ln2\cdot H(M\mid V')`$. $`\square`$

**Lemma 8.3 (the reflected prefix).** Let $`a+u\le m`$ and $`s\in\mathbb Z_{2^m}`$, and let $`N(x)=X_a(s-x)`$. On every class of $`X_{a+u}`$, $`N`$ takes at most two values, and it takes two values on at most $`2^a`$ of the $`2^{a+u}`$ classes. Consequently $`H(N\mid X_{a+u})\le2^{-u}`$, and $`N`$ takes at most two values on every class of $`X_a`$.

*Proof.* Put $`\Omega=2^{m-a}`$ and $`\omega=2^{m-a-u}`$. A class of $`X_{a+u}`$ is a run $`x_0,x_0+1,\dots,x_0+\omega-1`$ of consecutive representatives. As $`x`$ increases by one, $`s-x`$ decreases by one modulo $`n`$, and $`N`$ changes only when $`s-x`$ passes from a multiple of $`\Omega`$ to the residue below it (the passage from $`0`$ to $`n-1`$ is of this kind). That is, $`N(x+1)\ne N(x)`$ only if $`\bar x\equiv\bar s\pmod\Omega`$. A run of $`\omega\le\Omega`$ points contains at most one such $`x`$ among its first $`\omega-1`$ points. So $`N`$ takes at most two values on the run, and two only if the run contains a point $`\equiv\bar s\pmod\Omega`$ other than its last. There are $`2^a`$ points $`\equiv\bar s\pmod\Omega`$, so at most $`2^a`$ runs take two values. By E2, $`H(N\mid X_{a+u})\le\Pr[\text{the class of }x\text{ takes two values}]\le2^a\omega/n=2^{-u}`$. The last statement is the case $`u=0`$. $`\square`$

### 8.2 The bound (2)

**(2)** For $`0\le j\le m`$, $`H(X_j\mid Y_j)\le k_0`$ and $`H(Y_j\mid X_j)\le k_0`$.

By E2 and constraint 4, $`H((X_j,Y_j))\le\log_2(2K2^j)=k_0+j`$. Since $`Y_j`$ is uniform on $`2^j`$ values, $`H(Y_j)=j`$, and E1 gives $`H(X_j\mid Y_j)=H((X_j,Y_j))-H(Y_j)\le k_0`$. The other bound is the same with $`H(X_j)=j`$.

### 8.3 Cancellation at $`U`$: the bound (3a)

**(3a)** For every $`a`$, $`\mathbb E_r\|E_Uf\|^2\le\varepsilon_{3a}:=4\ln2\,(2L+k_0)/L^2`$.

Write $`b_1,\dots,b_m`$ for the binary digits of $`\bar x`$, most significant first, and $`\mathrm{low}_k(x)=\bar x\bmod2^{m-k}`$ (the digits after the $`k`$-th). Under the uniform measure the digits are independent fair bits. Put $`Z_k=(X_a,\mathrm{low}_k)`$ for $`a\le k\le m`$. Then $`Z_a\cong\mathrm{id}`$, $`Z_m\cong X_a`$, $`Z_k`$ refines $`Z_{k+1}`$, and $`Z_{k}\cong(Z_{k+1},b_{k+1})`$.

Fix $`a`$, $`r`$, and put $`t=a+2L`$, $`\beta=b_{r+1}`$. Since $`2^r\bar x/n`$ equals an integer plus $`\beta/2`$ plus $`\mathrm{low}_{r+1}(x)/2^{m-r}`$, we have $`f=(-1)^\beta\psi`$ with $`\psi`$ a function of $`\mathrm{low}_{r+1}`$. Let $`G=(Y_t,Z_{r+1})`$. It refines $`U=(X_a,Y_t)`$, so $`\|E_Uf\|\le\|E_Gf\|`$. On a class of $`G`$, $`\psi`$ is constant and $`E_Gf=\psi\,(p_0-p_1)`$, where $`(p_0,p_1)`$ is the law of $`\beta`$ on the class. Because $`r+1>a`$, $`\beta`$ is independent of $`Z_{r+1}`$, so its law on each class of $`Z_{r+1}`$ is $`(\frac12,\frac12)`$. Hence $`|p_0-p_1|=\|\mu_{\beta\mid G}-\mu_{\beta\mid Z_{r+1}}\|_1`$, and Lemma 8.1 gives

```math
\|E_Uf\|^2\le4\ln2\,\bigl(H(\beta\mid Z_{r+1})-H(\beta\mid Y_t,Z_{r+1})\bigr)=4\ln2\,\bigl(H(Y_t\mid Z_{r+1})-H(Y_t\mid Z_r)\bigr),
```

using E1 (symmetry of $`I`$) and $`(\beta,Z_{r+1})\cong Z_r`$. With $`h(k)=H(Y_t\mid Z_k)`$, which is nondecreasing in $`k`$ by E3, the sum over the $`L^2`$ consecutive values of $`r`$ telescopes:

```math
\sum_{r}\|E_Uf\|^2\le4\ln2\,\bigl(h(a+2L^2)-h(a+L^2)\bigr)\le4\ln2\,(h(m)-h(a))=4\ln2\ H(Y_t\mid X_a),
```

since $`h(a)=0`$ by E2. Finally, by E1, E3 and E2, $`H(Y_t\mid X_a)\le H((Y_a,Y_t)\mid X_a)=H(Y_a\mid X_a)+H(Y_t\mid Y_a,X_a)\le k_0+(t-a)`$ by (2), because $`Y_t`$ takes at most $`2^{t-a}`$ values on a class of $`Y_a`$. Divide by $`L^2`$.

### 8.4 The array bound (4)

**(4)** For $`1\le u\le v\le T`$,

```math
\mathbb E_a\,H(X_{a+u}\mid X_a,Y_{a+v})\ \le\ \frac{m}{m-T+1}\cdot\frac{u\,k_0}{v-u+1}.
```

For $`1\le j\le t\le m`$ let $`e_{j,t}=H(b_j\mid X_{j-1},Y_t)`$. Since $`X_j\cong(X_{j-1},b_j)`$ and $`X_a`$ is a function of $`X_{j-1}`$ for $`j>a`$, E1 gives

```math
H(X_{a+u}\mid X_a,Y_{a+v})=\sum_{j=a+1}^{a+u}e_{j,a+v}.
```

Each row $`t\mapsto e_{j,t}`$ is nonincreasing (E3, because $`Y_{t+1}`$ refines $`Y_t`$), and each column sum is $`\sum_{j=1}^te_{j,t}=H(X_t\mid Y_t)\le k_0`$ by E1 and (2). Fix $`j`$. The scales $`a\le m-T`$ with $`a<j\le a+u`$ are at most $`u`$ in number, and for each of them $`a+v\ge j+v-u`$. So $`e_{j,a+v}\le e_{j,t}`$ for every $`t\in\{j,\dots,j+v-u\}`$, and these $`t`$ are at most $`m-T+v\le m`$. Bounding each $`e_{j,a+v}`$ by the average of $`e_{j,t}`$ over these $`v-u+1`$ values,

```math
\sum_{a=0}^{m-T}H(X_{a+u}\mid X_a,Y_{a+v})\le\frac{u}{v-u+1}\sum_j\sum_{t=j}^{j+v-u}e_{j,t}\le\frac{u}{v-u+1}\sum_{t=1}^m\sum_{j=1}^te_{j,t}\le\frac{u\,m\,k_0}{v-u+1}.
```

Divide by $`m-T+1`$.

### 8.5 Recovery at $`V`$: the bound (3b)

**(3b)** For every $`a`$ and $`r`$,

```math
\|f-E_Vf\|^2\le2(2\pi)^2\,4^{-L^2-1}+8\ln2\ H(X_{a+3L^2}\mid V),
\qquad
\mathbb E_{a,r}\|f-E_Vf\|^2\le\varepsilon_{3b}:=2(2\pi)^24^{-L^2-1}+8\ln2\,\frac{m}{m-T+1}\cdot\frac{3L^2k_0}{L^4-3L^2+1}.
```

Let $`u=3L^2`$; then $`a+u\le m`$. Let $`\gamma`$ be the mode guess of $`X_{a+u}`$ from $`V`$ (Lemma 8.2), and let $`\phi(x)=\exp(2\pi i\,2^r\gamma(x)/2^{a+u})`$, a function of $`V`$. The phase of $`f`$ differs from $`2\pi\,2^rX_{a+u}(x)/2^{a+u}`$ by $`2\pi\,2^r\mathrm{low}_{a+u}(x)/n<2\pi\,2^{r-a-u}\le2\pi\,2^{-L^2-1}=:\epsilon`$, because $`r\le a+2L^2-1`$. Since $`|e^{i\vartheta}-e^{i\vartheta'}|\le|\vartheta-\vartheta'|`$, we get $`|f-\phi|\le\epsilon+2\cdot\mathbf 1[X_{a+u}\ne\gamma]`$, hence $`|f-\phi|^2\le2\epsilon^2+8\cdot\mathbf 1[X_{a+u}\ne\gamma]`$. Since $`E_V`$ is the best approximation by functions of $`V`$, Lemma 8.2 gives the first bound. For the second, $`V=(X_a,Y_{a+L^4})`$, so (4) with $`u=3L^2`$, $`v=L^4`$ bounds $`\mathbb E_aH(X_{a+3L^2}\mid V)`$. The bound does not depend on $`r`$.

### 8.6 Little information in the colours: the bound (3c)

Let $`\Xi_j=(X_j,Y_j)`$ and $`u_*=\lfloor\log_2L\rfloor`$, so that $`1\le u_*<L`$ and $`2^{-u_*}<2/L`$.

**(3c)** For every $`i`$, $`\mathbb E_a\,I(D_i;F\mid P)\le\varepsilon_I`$, where

```math
\varepsilon_I:=\frac{1}{m-T+1}\Bigl(T\log_2K+\frac{m\,u_*k_0}{L-u_*+1}\Bigr)+2^{-u_*},
```

and therefore $`\mathbb E_{a,i}\operatorname{dep}(D_i;F\mid P)\le\varepsilon_{3c}:=(4\ln2\ \varepsilon_I)^{1/2}`$.

Fix $`i`$ and write $`C=C_i`$, $`N=N_i`$, $`D=D_i=(C,N)`$. Since $`P`$ is a function of $`F`$, $`(P,F)\cong F`$ and, by E1, $`I(D;F\mid P)=H(D\mid P)-H(D\mid F)`$. By E1, E2 and E3, $`H(D\mid P)=H(C\mid P)+H(N\mid C,P)\le H(C\mid P)+H(N\mid P)`$ and $`H(D\mid F)\ge H(C\mid F)`$. Further, $`P`$ refines $`\Xi_a`$ and $`\Xi_{a+T}`$ refines $`F`$, so by E3

```math
I(D;F\mid P)\le\bigl[H(C\mid\Xi_a)-H(C\mid\Xi_{a+T})\bigr]+H(N\mid P).
```

*The colour term.* $`g(j)=H(C\mid\Xi_j)`$ is nonincreasing in $`j`$ (E3), nonnegative, and $`g(0)\le\log_2K`$ (E2). Then $`\sum_{a=0}^{m-T}(g(a)-g(a+T))\le T\log_2K`$. Indeed, if $`T\le m-T+1`$ the sum equals $`\sum_{a<T}g(a)-\sum_{a=m-T+1}^{m}g(a)\le Tg(0)`$; otherwise it has fewer than $`T`$ terms, each at most $`g(0)`$. The same colouring $`C_i`$ serves every scale $`a`$, and this is what makes the sum telescope.

*The prefix term.* By E1 to E3, $`H(N\mid P)\le H((X_{a+u_*},N)\mid P)\le H(X_{a+u_*}\mid P)+H(N\mid X_{a+u_*})`$. The second term is at most $`2^{-u_*}`$ by Lemma 8.3. Since $`P=(X_a,Y_{a+L})`$, the average over $`a`$ of the first term is at most $`\frac{m}{m-T+1}\cdot\frac{u_*k_0}{L-u_*+1}`$ by (4) with $`u=u_*`$, $`v=L`$.

Adding the two terms and averaging over $`a`$ gives the bound on $`\mathbb E_aI`$. By (8.1) and Jensen, $`\mathbb E_{a,i}\operatorname{dep}\le(\mathbb E_{a,i}\operatorname{dep}^2)^{1/2}\le(4\ln2\,\varepsilon_I)^{1/2}`$.

### 8.7 The bound (5)

**(5)** $`\mathbb E_{a,r,i}\|E_{(U,D_i)}f\|^2\le\varepsilon_5:=4\bigl(2\varepsilon_{3b}+4\ln2\ \varepsilon_I+\varepsilon_{3a}\bigr)`$.

Fix $`a,r,i`$, write $`D=D_i`$, and let $`g=E_Vf`$. Then $`g`$ is a function of $`F`$ with $`|g|\le1`$, and $`E_Ug=E_Uf`$. Write

```math
E_{(U,D)}f=E_{(U,D)}(f-g)+\bigl(E_{(U,D)}g-E_Ug\bigr)+E_Uf-E_U(f-g).
```

Since $`g`$ is a function of $`F`$ bounded by 1, $`|E_{(U,D)}g(x)-E_Ug(x)|\le\|\mu_{F\mid(U,D)}(x)-\mu_{F\mid U}(x)\|_1`$. By Lemma 8.1, $`\|E_{(U,D)}g-E_Ug\|^2\le4\ln2\,I(D;F\mid U)`$. Moreover $`I(D;F\mid U)=H(D\mid U)-H(D\mid F)\le H(D\mid P)-H(D\mid F)=I(D;F\mid P)`$, by E1 and E3 (here $`U`$ is a function of $`F`$ and refines $`P`$). With $`|z_1+\dots+z_4|^2\le4\sum|z_k|^2`$ and the contraction property of conditional expectations,

```math
\|E_{(U,D)}f\|^2\le4\bigl(2\|f-E_Vf\|^2+4\ln2\,I(D;F\mid P)+\|E_Uf\|^2\bigr).
```

Average and use (3a), (3b), (3c).

### 8.8 The limits

With $`K=m^c`$ we have $`k_0=1+c\log_2m`$. Recall $`L\ge m^{1/6}-1`$, $`T\le2m^{2/3}`$ and $`m-T+1\ge m/2`$. Then:

- $`\varepsilon_{3a}=4\ln2\,(2L+k_0)/L^2\to0`$.
- In $`\varepsilon_{3b}`$ the first term tends to $`0`$. Since $`L^4-3L^2+1\ge L^4/4`$ for $`L\ge2`$, the second term is at most $`192\ln2\cdot k_0/L^2\to0`$.
- $`\varepsilon_I\le\frac2m\bigl(2m^{2/3}c\log_2m+2m\,u_*k_0/L\bigr)+\frac2L\to0`$, using $`L-u_*+1\ge L/2`$ and $`u_*\le\log_2L`$. Hence $`\varepsilon_{3c}\to0`$ and $`\varepsilon_5\to0`$.

All these bounds hold for every instance with $`K=m^c`$ and $`m\ge64`$, so (3a), (3b), (3c) and (5) hold in the sense of 4.3.

## 9. Localising, keeping the norm, resolving at F

This section proves (6a) to (6d), the Lean propositions `R6a` to `R6d`. Fix $`a,r,i`$ and put

```math
b=n2^{-(a+2L)},\qquad w=n2^{-(a+3L/2)},\qquad \eta=n2^{-(a+T)},\qquad M_V=2K\,2^{a+L^4}.
```

Here $`w`$ is a real number, $`b/w=2^{-L/2}\le\frac12`$, and $`w\ge2^{T-3L/2}\ge2`$. By 4.2, a class of $`U`$ or of $`(U,D_i)`$ has at most $`b`$ points and a class of $`F`$ at most $`\eta`$ points.

### 9.1 Localising to $`P`$: (6a) and (6b)

**Lemma 9.1.** Let $`W`$ be a labelling, $`W'`$ a refinement whose classes ("pieces") are intervals of the $`W`$-lists, and $`G`$ a refinement of $`W'`$ whose classes are intervals of the $`W`$-lists with at most $`b`$ points each. Let $`\Pi`$ be the number of pieces. Let $`g`$ satisfy $`|g|\le2`$ and $`\sum_{y\in\gamma}g(y)=0`$ for every class $`\gamma`$ of $`G`$. If $`w\ge2b`$ and $`w\ge2`$, then

```math
\|(J_W-J_{W'})g\|^2\le\Bigl(\frac{8b}{\pi w}\Bigr)^2+16A_4^2\Bigl(\frac{3w\Pi}{n}\Bigr)^{1/2}.
```

*Proof.* Let $`x`$ lie in the piece $`Q`$ of the $`W`$-list $`\lambda`$. On the line $`\mathbb R_\lambda`$, $`Q`$ occupies $`\hat Q=[\alpha,\alpha+|Q|)`$ for an integer $`\alpha`$, and $`i_W=\alpha+i_{W'}`$ on $`Q`$. Hence $`J_{W'}g(x)=\sum_{y\in Q}\kappa(i_W(x)-i_W(y))g(y)`$, and by Lemma 5.3

```math
(J_W-J_{W'})g(x)=\sum_{y\in\lambda\setminus Q}\kappa\bigl(i_W(x)-i_W(y)\bigr)g(y)=\int_{i_W(x)}^{i_W(x)+1}H\bigl(\tilde g_\lambda\mathbf 1_{\mathbb R\setminus\hat Q}\bigr)(t)\,dt .
```

*Interior points.* Call $`x`$ interior if its cell $`[i_W(x),i_W(x)+1)`$ lies in $`[\alpha+w,\alpha+|Q|-w]`$. For $`t`$ in that cell, every $`y\in[0,|\lambda|)\setminus\hat Q`$ satisfies $`|t-y|\ge w`$. The set $`[0,|\lambda|)\setminus\hat Q`$ is a union of the intervals $`I=[c,c+\ell)`$ occupied by the classes of $`G`$ outside $`Q`$, with $`\ell\le b`$ and $`\int_I\tilde g_\lambda=0`$. On such an $`I`$,

```math
\Bigl|\int_I\frac{\tilde g_\lambda(y)}{t-y}dy\Bigr|=\Bigl|\int_I\tilde g_\lambda(y)\Bigl(\frac1{t-y}-\frac1{t-c}\Bigr)dy\Bigr|\le\int_I\frac{2b}{|t-y|\,|t-c|}dy\le\int_I\frac{4b}{|t-y|^2}dy,
```

because $`|t-c|\ge|t-y|-b\ge|t-y|/2`$. Summing over $`I`$, $`|H(\tilde g_\lambda\mathbf 1_{\mathbb R\setminus\hat Q})(t)|\le\frac{4b}\pi\int_{|t-y|\ge w}\frac{dy}{|t-y|^2}=\frac{8b}{\pi w}`$, and the same bound holds for the unit average. Interior points therefore contribute at most $`(8b/(\pi w))^2`$ to the normalised sum $`\|(J_W-J_{W'})g\|^2`$.

*Boundary points.* A piece has at most $`2\lceil w\rceil\le3w`$ non-interior points, so the set $`B`$ of non-interior points has $`|B|/n\le3w\Pi/n`$. By Cauchy–Schwarz and Proposition 5.4(2),

```math
\frac1n\sum_{x\in B}|(J_W-J_{W'})g(x)|^2\le\Bigl(\frac{|B|}n\Bigr)^{1/2}\|(J_W-J_{W'})g\|_4^2\le\Bigl(\frac{3w\Pi}n\Bigr)^{1/2}(2A_4\|g\|_4)^2,
```

and $`\|g\|_4\le2`$. $`\square`$

No lower bound on the length of lists or pieces enters: a short piece consists of boundary points only.

*Counting the pieces.* The classes of $`P`$ number at most the values of $`(X_{a+L},Y_{a+L})`$, that is at most $`2K2^{a+L}`$ by constraint 4. By Lemma 8.3 (with $`u=0`$), $`N_i`$ takes at most two values on each class of $`X_a`$, and $`C_i`$ takes at most $`K`$ values, so the classes of $`(P,D_i)`$ number at most $`4K^22^{a+L}`$. In both cases $`3w\Pi/n\le12K^22^{a+L}2^{-(a+3L/2)}=12K^22^{-L/2}`$.

**(6a), (6b)** With $`\varepsilon_{\rm loc}=\frac{128}{\pi^2}2^{-L}+32\sqrt{12}\,A_4^2K\,2^{-L/4}`$,

```math
\mathbb E_{a,r}\|J_Af-J_Pf\|^2\le\varepsilon_{6a}:=\varepsilon_{\rm loc}+8\varepsilon_{3a},\qquad \mathbb E_{a,r,i}\|J_{(A,D_i)}f-J_{(P,D_i)}f\|^2\le\varepsilon_{6b}:=\varepsilon_{\rm loc}+8\varepsilon_5 .
```

*Proof.* For (6a) take $`(W,W',G)=(A,P,U)`$ and $`g=f-E_Uf`$; for (6b) take $`((A,D_i),(P,D_i),(U,D_i))`$ and $`g=f-E_{(U,D_i)}f`$. In both cases $`|g|\le2`$, $`g`$ sums to zero on every class of $`G`$, the classes of $`G`$ refine the pieces and are intervals with at most $`b`$ points (4.2), and $`w\ge2b`$. Let $`\Delta=J_W-J_{W'}`$. Proposition 5.4(1) gives $`\|\Delta\|\le2`$, so $`\|\Delta f\|^2\le2\|\Delta g\|^2+8\|E_Gf\|^2`$. Insert Lemma 9.1 with $`b/w=2^{-L/2}`$ and the piece count, and average using (3a), respectively (5). $`\square`$

### 9.2 Keeping the norm and resolving at $`F`$: (6c) and (6d)

Work on the lines of the $`A`$-lists; write $`\iota=\iota_A`$. Each line carries $`2^{m-a}`$ unit cells on $`[0,2^{m-a})`$, and there are $`2^a`$ lines. Let $`h=H\iota f`$. Let $`\Pi_F`$ be the orthogonal projection onto the families that are constant on each interval occupied by a class of $`F`$ and vanish outside $`[0,2^{m-a})`$. Put

```math
e=\|h-\Pi_Fh\|.
```

**Lemma 9.2.** $`1-\|J_Af\|^2\le2e`$ and $`\|J_Af-E_FJ_Af\|\le e`$.

*Proof.* Each class of $`F`$ occupies a union of consecutive unit cells, so $`\Pi_F\Pi_1=\Pi_1\Pi_F=\Pi_F`$. Averaging over a class of $`F`$ on the points corresponds to averaging over its interval on the line: $`\iota E_F\iota^*=\Pi_F`$. By Lemma 5.3, $`\iota J_Af=\Pi_1h`$ and $`\iota E_FJ_Af=\iota E_F\iota^*\iota\iota^*h=\Pi_F\Pi_1h=\Pi_Fh`$. By C1, $`\|h\|=\|f\|=1`$. Hence $`\|J_Af\|=\|\Pi_1h\|\ge\|\Pi_F\Pi_1h\|=\|\Pi_Fh\|\ge1-e`$, so $`\|J_Af\|^2\ge1-2e`$ (trivially if $`e>1`$). Also $`\|J_Af-E_FJ_Af\|=\|\Pi_1h-\Pi_Fh\|=\|\Pi_1(h-\Pi_Fh)\|\le e`$. $`\square`$

To bound $`e`$, let $`g=E_Vf`$ and $`h_g=H\iota g`$. Since $`I-\Pi_F`$ is a contraction and $`H`$ an isometry, $`e\le\|f-E_Vf\|+\|(I-\Pi_F)h_g\|`$. Moreover

```math
\|(I-\Pi_F)h_g\|^2=\|\mathbf 1_{\rm out}h_g\|^2+\frac1n\sum_{I}\int_I\bigl|h_g-\operatorname{avg}_Ih_g\bigr|^2,
```

where "out" is the complement of $`[0,2^{m-a})`$ on each line and $`I`$ runs over the intervals of the classes of $`F`$.

**Lemma 9.3 (mass outside the lists).** $`\|\mathbf 1_{\rm out}h_g\|\le\|E_Uf\|+\tau`$, where $`\tau^2=4\sqrt2\,A_4^2\,2^{-3L/4}+\frac{32}{\pi^2}2^{-5L/2}`$.

*Proof.* Since $`U`$ is coarser than $`V`$, $`E_Ug=E_Uf`$, and $`h_g=H\iota(g-E_Ug)+H\iota E_Uf`$; the second term has norm $`\|E_Uf\|`$ by C1. The function $`g'=g-E_Ug`$ has $`|g'|\le2`$ and sums to zero on every class of $`U`$; these classes occupy intervals of length at most $`b`$ on the lines. *Near part:* the points of "out" within distance $`w`$ of $`[0,2^{m-a})`$ have normalised measure $`2^a\cdot2w/n=2^{1-3L/2}`$. By Cauchy–Schwarz and C2 they carry at most $`(2^{1-3L/2})^{1/2}\|H\iota g'\|_4^2\le2^{1/2-3L/4}(2A_4)^2`$. *Far part:* at a point $`t`$ at distance $`z\ge w\ge2b`$ from $`[0,2^{m-a})`$, the computation in the proof of Lemma 9.1 gives $`|H\tilde g'_\lambda(t)|\le\frac4\pi\int_{|t-y|\ge z}\frac{b\,dy}{|t-y|^2}`$ over one side only, that is $`\le\frac{4b}{\pi z}`$. Integrating the square over $`z\ge w`$ on both sides gives $`\frac{32b^2}{\pi^2w}`$ per line, so the normalised total is $`\frac{32}{\pi^2}\cdot\frac{2^ab^2}{nw}=\frac{32}{\pi^2}2^{-5L/2}`$. $`\square`$

**Lemma 9.4 (translation).** Let $`\varphi`$ be a step function with $`|\varphi|\le1`$ and at most $`\mathcal J`$ jumps. Then $`\int_{\mathbb R}|H\varphi(t+z)-H\varphi(t)|^2dt=\int_{\mathbb R}|\varphi(t+z)-\varphi(t)|^2dt\le4\mathcal J|z|`$ for every real $`z`$.

*Proof.* $`H`$ commutes with translation (5.1), and $`\varphi(\cdot+z)-\varphi`$ is a step function, so the equality is C1. For $`z>0`$, $`\varphi(t+z)-\varphi(t)`$ is the sum of the jumps at edges in $`(t,t+z]`$, and it has modulus at most $`2`$. Hence $`|\varphi(t+z)-\varphi(t)|^2\le2\sum_k|\beta_k|\mathbf 1[e_k\in(t,t+z]]\le4\sum_k\mathbf 1[e_k\in(t,t+z]]`$, and integrating in $`t`$ gives $`4\mathcal J z`$. The case $`z<0`$ is symmetric. $`\square`$

This holds for every $`z`$, including $`z`$ much larger than the cells.

**Lemma 9.5 (variance on $`F`$ intervals).** $`\frac1n\sum_I\int_I|h_g-\operatorname{avg}_Ih_g|^2\le16K\,2^{-L}`$.

*Proof.* On each line, $`\tilde g_\lambda`$ is constant on the intervals of the classes of $`V`$, which are intervals of the $`A`$-lists. The number of classes of $`V`$ is at most the number of values of $`(X_{a+L^4},Y_{a+L^4})`$, so at most $`M_V`$. Hence the total number of jumps on all lines, the two ends of each line included, is at most $`M_V+2^a\le2M_V`$, and $`|g|\le1`$. For an interval $`I`$ and any $`\phi`$, $`\int_I|\phi-\operatorname{avg}_I\phi|^2=\frac1{2|I|}\int_I\int_I|\phi(t)-\phi(t')|^2dt\,dt'`$, and $`|I|\ge|t-t'|`$ on $`I\times I`$. Since $`|I|\le\eta`$, summing over $`I`$ and substituting $`t'=t+z`$ gives

```math
\frac1n\sum_I\int_I|h_g-\operatorname{avg}_Ih_g|^2\le\frac1{2n}\int_{|z|\le\eta}\frac1{|z|}\sum_\lambda\int_{\mathbb R}|h_g(t+z)-h_g(t)|^2\,dt\,dz\le\frac12\int_{|z|\le\eta}\frac{8M_V}{n}\,dz=\frac{8M_V\eta}{n},
```

by Lemma 9.4 summed over the lines. Finally $`M_V\eta/n=2K2^{L^4-T}=2K2^{-L}`$. $`\square`$

**(6c), (6d)** With $`\varepsilon_{6d}:=4\bigl(\varepsilon_{3b}+\varepsilon_{3a}+\tau^2+16K2^{-L}\bigr)`$ and $`\varepsilon_{6c}:=2\varepsilon_{6d}^{1/2}`$,

```math
\mathbb E_{a,r}\|J_Af-E_FJ_Af\|^2\le\varepsilon_{6d},\qquad \mathbb E_{a,r}\bigl(1-\|J_Af\|^2\bigr)\le\varepsilon_{6c}.
```

*Proof.* By the above, $`e\le\|f-E_Vf\|+\|E_Uf\|+\tau+(16K2^{-L})^{1/2}`$, so $`e^2\le4(\|f-E_Vf\|^2+\|E_Uf\|^2+\tau^2+16K2^{-L})`$ and $`\mathbb E_{a,r}e^2\le\varepsilon_{6d}`$ by (3a) and (3b). Lemma 9.2 and $`\mathbb E e\le(\mathbb Ee^2)^{1/2}`$ give the two claims. $`\square`$

*Limits.* With $`K=m^c`$ and $`L\ge m^{1/6}-1`$, the quantities $`K2^{-L/4}`$, $`K2^{-L}`$ and $`\tau`$ tend to $`0`$, and so do $`\varepsilon_{3a}`$, $`\varepsilon_{3b}`$, $`\varepsilon_5`$ (Section 8.8). Hence $`\varepsilon_{6a},\dots,\varepsilon_{6d}\to0`$, which proves (6a) to (6d). All constants are explicit: they involve only $`A_4`$, $`K`$ and $`L`$, and do not depend on $`a`$, $`r`$, $`i`$ or the instance.

## 10. Stability under a change of cell lengths

This section corresponds to the Lean proposition `Lemma7` (theorem `lemma7_of_calderon`). Recall $`\mathfrak B(p;u,v)=\int\overline{v_p}\,Hu_p`$ from 5.3.

**Lemma (7).** Let $`C_7=2\sqrt2\,C_J/\pi`$. For probability vectors $`p,p'`$ on $`\{0,\dots,N-1\}`$ and $`u,v\in\mathbb C^N`$ with $`|u_j|,|v_j|\le1`$,

```math
\bigl|\mathfrak B(p;u,v)-\mathfrak B(p';u,v)\bigr|\le C_7\,\|p-p'\|_1^{1/2}.\qquad\qquad (7)
```

The constant does not depend on $`N`$.

*Proof.* Deleting the indices with $`p_j=p'_j=0`$ changes neither side, so assume $`p_j+p'_j>0`$ for all $`j`$. For $`0\le t\le1`$ let $`p(t)=(1-t)p+tp'`$, with edges $`e_k(t)=e_k(p)+t\vartheta_k`$, where $`\vartheta_k=e_k(p')-e_k(p)`$. For $`0<t<1`$ all lengths $`p_j(t)`$ are positive, and (5.2) gives

```math
G(t):=\mathfrak B(p(t);u,v)=-\frac1\pi\sum_{k,l}\overline{\alpha_k}\beta_l\,\Phi\bigl(e_k(t)-e_l(t)\bigr),
```

with the jumps $`\alpha,\beta`$ of $`v,u`$, which do not depend on $`t`$. For $`k\ne l`$ the difference $`e_k(t)-e_l(t)`$ is a nonzero affine function of $`t`$ on $`(0,1)`$. Since $`\frac d{dt}\Phi(\delta(t))=\delta'(t)(\ln|\delta(t)|+1)`$, $`G`$ is continuously differentiable on $`(0,1)`$ with

```math
G'(t)=-\frac1\pi\sum_{k,l}\overline{\alpha_k}\beta_l(\vartheta_k-\vartheta_l)\ln|e_k(t)-e_l(t)|,
```

the terms with $`+1`$ cancelling because $`\sum_k\alpha_k=\sum_l\beta_l=0`$. Apply Lemma 5.2 at time $`t`$ with $`\theta_k=\vartheta_k`$. Here $`\vartheta_{j+1}-\vartheta_j=p'_j-p_j`$, and $`\|u_{p(t)}\|_4^4=\sum_jp_j(t)|u_j|^4\le1`$, and likewise for $`v`$. So

```math
|G'(t)|\le\frac{C_J}\pi\Bigl(\sum_j\frac{(p'_j-p_j)^2}{p_j(t)}\Bigr)^{1/2}\le\frac{C_J}\pi\Bigl(\frac{\|p-p'\|_1}{\min(t,1-t)}\Bigr)^{1/2},
```

because $`|p'_j-p_j|\le p_j+p'_j`$ and $`p_j(t)\ge\min(t,1-t)(p_j+p'_j)`$. $`G`$ is continuous on $`[0,1]`$: as $`t`$ moves, the finitely many edges move continuously, so $`u_{p(t)}\to u_{p(t_0)}`$ in $`L^2`$, and likewise for $`v`$. By C1 the pairing is continuous in $`L^2\times L^2`$. (Cells of length zero at $`t=0`$ or $`t=1`$ cause no problem.) Integrating $`G'`$ over $`[\varepsilon,1-\varepsilon]`$ and letting $`\varepsilon\to0`$, with $`\int_0^1\min(t,1-t)^{-1/2}dt=2\sqrt2`$, gives (7). $`\square`$

## 11. Passing to the sublists

This section proves (9) and (10), the Lean propositions `R9` (theorem `r9_of_lemma7`) and `R10` (theorem `r10_of_rungs`).

### 11.1 The estimate (9)

**Proposition (9).** Let $`P',D',F'`$ be labellings such that $`F'`$ refines $`P'`$ and every class of $`F'`$ is an interval of its $`P'`$-list. Let $`u,v`$ be functions of $`F'`$ with $`|u|,|v|\le1`$. Then

```math
\bigl|\langle v,(J_{(P',D')}-J_{P'})u\rangle\bigr|\le C_7\,\operatorname{dep}(D';F'\mid P')^{1/2}.
```

*Proof.* Let $`\lambda`$ be a list of $`P'`$, with $`|\lambda|`$ points, and let $`\varphi_1,\dots,\varphi_N`$ be the classes of $`F'`$ in $`\lambda`$, in the order of $`Y`$. On the line of $`\lambda`$ the step functions $`\tilde u_\lambda,\tilde v_\lambda`$ take the values $`u(\varphi_k),v(\varphi_k)`$ on consecutive cells of lengths $`|\varphi_k|`$. Let $`p_\lambda=(|\varphi_k|/|\lambda|)_k`$; this is $`\mu_{F'\mid P'}(x)`$ for $`x\in\lambda`$, listed in the order of the cells. By dilation by $`|\lambda|`$ (Lemma 5.1, or directly from the dilation invariance of $`H`$), $`\int\overline{\tilde v_\lambda}H\tilde u_\lambda=|\lambda|\,\mathfrak B(p_\lambda;u,v)`$, where $`u,v`$ also denote the vectors $`(u(\varphi_k))_k`$ and $`(v(\varphi_k))_k`$.

Let $`\lambda_\delta=\lambda\cap\{D'=\delta\}`$ be a nonempty sublist; the lists of $`(P',D')`$ are exactly these. Its intersections with $`\varphi_1,\dots,\varphi_N`$ are intervals of $`\lambda_\delta`$, in the same order (if $`y<y'<y''`$ in $`\lambda_\delta`$ and $`y,y''\in\varphi_k`$, then $`y'\in\varphi_k`$ because $`\varphi_k`$ is an interval of $`\lambda`$). Some of these intersections may be empty. So the step functions of $`u,v`$ on the line of $`\lambda_\delta`$ take the *same* values on consecutive cells of lengths $`|\varphi_k\cap\lambda_\delta|`$, and $`\int\overline{\tilde v_{\lambda_\delta}}H\tilde u_{\lambda_\delta}=|\lambda_\delta|\,\mathfrak B(p'_{\lambda,\delta};u,v)`$ with $`p'_{\lambda,\delta}=(|\varphi_k\cap\lambda_\delta|/|\lambda_\delta|)_k=\mu_{F'\mid(P',D')}(x)`$ for $`x\in\lambda_\delta`$. By Proposition 5.4(5) and $`\sum_\delta|\lambda_\delta|=|\lambda|`$,

```math
\langle v,(J_{(P',D')}-J_{P'})u\rangle=\sum_{\lambda,\delta}\frac{|\lambda_\delta|}{n}\Bigl(\mathfrak B(p'_{\lambda,\delta};u,v)-\mathfrak B(p_\lambda;u,v)\Bigr).
```

By (7) each bracket is at most $`C_7\|p'_{\lambda,\delta}-p_\lambda\|_1^{1/2}`$ in modulus. The weights $`|\lambda_\delta|/n`$ sum to $`1`$, so by Jensen the right side is at most $`C_7\bigl(\sum_{\lambda,\delta}\frac{|\lambda_\delta|}n\|p'_{\lambda,\delta}-p_\lambda\|_1\bigr)^{1/2}=C_7\operatorname{dep}(D';F'\mid P')^{1/2}`$. $`\square`$

A rare sublist enters with its own weight $`|\lambda_\delta|/n`$ only. This is why (9) needs no lower bound on the sizes of the sublists.

### 11.2 The estimate (10)

**(10)** $`\mathbb E_{a,r,i}\|J_{(A,D_i)}f-J_Af\|^2\le\varepsilon_{10}`$, where

```math
\varepsilon_{10}:=\varepsilon_{6c}+2\varepsilon_{6b}^{1/2}+2\varepsilon_{6a}^{1/2}+4\varepsilon_{3b}^{1/2}+4\varepsilon_{6d}^{1/2}+(4A_4^2+2C_7)\,\varepsilon_{3c}^{1/4}.
```

*Proof.* Fix $`a,r,i`$; write $`D=D_i`$, $`z=J_Af`$, $`f'=E_Ff`$, $`z'=E_Fz`$, and let $`\Gamma>0`$. By Proposition 5.4(1), $`\|z\|\le1`$ and $`\|J_{(A,D)}f\|\le1`$. Hence

```math
\|J_{(A,D)}f-z\|^2\le1+\|z\|^2-2\operatorname{Re}\langle z,J_{(A,D)}f\rangle .
```

Write $`\langle z,J_{(A,D)}f\rangle=\|z\|^2+\langle z,(J_{(A,D)}-J_{(P,D)})f\rangle+\langle z,(J_{(P,D)}-J_P)f\rangle+\langle z,(J_P-J_A)f\rangle`$. The first and last brackets are at most $`\|(J_{(A,D)}-J_{(P,D)})f\|`$ and $`\|(J_P-J_A)f\|`$ in modulus. Split the middle one:

```math
\langle z,(J_{(P,D)}-J_P)f\rangle=\langle z,(J_{(P,D)}-J_P)(f-f')\rangle+\langle z-z',(J_{(P,D)}-J_P)f'\rangle+\langle z',(J_{(P,D)}-J_P)f'\rangle .
```

Since $`\|J_{(P,D)}-J_P\|\le2`$, the first two terms are at most $`2\|f-f'\|`$ and $`2\|z-z'\|`$. Here $`F`$ refines $`V`$, so $`\|f-f'\|\le\|f-E_Vf\|`$. For the third term let $`z'_\le=z'\mathbf 1[|z'|\le\Gamma]`$ and $`z'_>=z'-z'_\le`$; both are functions of $`F`$. By Proposition 5.4(2) and Jensen, $`\|z'\|_4\le\|z\|_4\le A_4`$, so $`\|z'_>\|^2\le\mathbb E|z'|^4/\Gamma^2\le A_4^4/\Gamma^2`$. The pair $`u=f'`$, $`v=z'_\le/\Gamma`$ satisfies the hypotheses of (9) with $`P'=P`$, $`D'=D`$, $`F'=F`$: both are functions of $`F`$ bounded by 1, $`F`$ refines $`P`$, and its classes are intervals of the $`P`$-lists (4.2). Therefore

```math
|\langle z',(J_{(P,D)}-J_P)f'\rangle|\le\frac{2A_4^2}{\Gamma}+\Gamma\,C_7\operatorname{dep}(D;F\mid P)^{1/2}.
```

Collecting terms, for every $`a,r,i`$,

```math
\|J_{(A,D)}f-J_Af\|^2\le\bigl(1-\|J_Af\|^2\bigr)+2\|(J_{(A,D)}-J_{(P,D)})f\|+2\|(J_P-J_A)f\|+4\|f-E_Vf\|+4\|J_Af-E_FJ_Af\|+\frac{4A_4^2}\Gamma+2\Gamma C_7\operatorname{dep}(D;F\mid P)^{1/2}.
```

Average over $`a,r,i`$, using $`\mathbb E X\le(\mathbb E X^2)^{1/2}`$ and $`\mathbb E\operatorname{dep}^{1/2}\le(\mathbb E\operatorname{dep})^{1/2}`$, together with (6a) to (6d), (3b) and (3c). Choose $`\Gamma=\varepsilon_{3c}^{-1/4}`$ (note $`\varepsilon_{3c}>0`$ because $`\varepsilon_I\ge2^{-u_*}`$). $`\square`$

Since every term of $`\varepsilon_{10}`$ tends to $`0`$ (Sections 8.8 and 9), (10) holds.

## 12. Conclusion

This section corresponds to the Lean theorems `core_of_rungs`, `core_of_sections` and `core_of_classical` (file `Main.lean`); the last one proves Theorem B from the three classical theorems, and `result` in `Proof.lean` combines it with their Lean proofs (`hilbertL2`, `hilbertL4`, `calderonJump`) and with Theorem A.

*Proof of Theorem B.* Fix $`c`$ and let $`K=m^c`$. By Sections 8.8, 9 and 11, $`\varepsilon_{6c}(m)\to0`$ and $`\varepsilon_{10}(m)\to0`$. Choose $`m_0\ge64`$ such that $`\varepsilon_{6c}(m)\le\frac1{10}`$ and $`\varepsilon_{10}(m)\le\frac1{10}`$ for all $`m\ge m_0`$. Let $`m\ge m_0`$ and take residues $`s_0,\dots,s_{64m-1}`$ satisfying (1) (Proposition 6.1). Suppose that $`Y`$ and colourings $`C_0,\dots,C_{64m-1}`$ with $`m^c`$ colours satisfy the constraints. Proposition 7.3 holds for every $`a`$ and $`r`$; averaging it over $`(a,r)`$ and applying (6c) and (10),

```math
\frac9{10}\le1-\varepsilon_{6c}\le\mathbb E_{a,r}\|J_Af\|^2\le4\,\mathbb E_{a,r,i}\|J_{(A,D_i)}f-J_Af\|^2\le4\varepsilon_{10}\le\frac4{10},
```

a contradiction. Hence no such $`Y,C`$ exist, which is $`\textsf{Core}`$. $`\square`$

**Theorem.** For every $`q`$ there is a finite simple graph with a 3-stack layout and no $`q`$-queue layout.

*Proof.* By Theorem B, $`\textsf{Core}`$ holds; by Theorem A, $`\textsf{Core}`$ implies $`\textsf{NoBound}`$, which is the statement. $`\square`$

The analytic half uses the three classical theorems C1, C2 and C3 as stated in Section 5.2 and nothing else from harmonic analysis.

## 13. What is taken from the literature

This section concerns the text. The Lean proof takes nothing from the literature: it proves C1, C2 and the form of C3 of Lemma 5.2 for step functions, and the facts on entropy, in its own files.

Every other step of Sections 4 to 12 is proved in the text: the Chernoff-type counting of Section 6, the averaged Pinsker inequality (Lemma 8.1, with constant 4 in place of the optimal 2, which is enough here), the closed formulas of Section 5, and the reduction of C3 to its jump form (Lemma 5.2).

| statement | where used | source | refereed |
|---|---|---|---|
| **C1**: $`\int\lvert Hg\rvert^2=\int\lvert g\rvert^2`$ (Plancherel; multiplier $`-i\operatorname{sgn}\xi`$), and the pointwise principal value of a step function agrees with the $`L^2`$ transform | Prop. 5.4, Lemmas 9.2, 9.4, (7), remark after Lemma 5.2 | E. C. Titchmarsh, *Introduction to the Theory of Fourier Integrals*, Oxford 1937, Ch. V; E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton 1970, Ch. II; L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, §5.1 | standard monographs |
| **C2**: $`\lVert Hg\rVert_4\le A_4\lVert g\rVert_4`$ | Prop. 5.4, Lemma 5.2, Sections 9, 11 | M. Riesz, Sur les fonctions conjuguées, *Math. Z.* 27 (1928), 218–244. Sharp constant $`\cot(\pi/8)`$ for real functions: S. K. Pichorides, *Studia Math.* 44 (1972), 165–179 (the value is not needed) | yes |
| **C3**: Calderón's first commutator, $`\lvert\int\overline h\,\operatorname{pv}\!\int\frac{\mathcal V(x)-\mathcal V(y)}{(x-y)^2}g(y)\,dy\,dx\rvert\le C_M\lVert h\rVert_4\lVert g\rVert_4\lVert\mathcal V'\rVert_2`$, with convergence of the truncations | Lemma 5.2, hence (7), (9), (10) | A. P. Calderón, Commutators of singular integral operators, *Proc. Nat. Acad. Sci. USA* 53 (1965), 1092–1099 (case $`\mathcal V'\in L^\infty`$); C. P. Calderón, On commutators of singular integrals, *Studia Math.* 53 (1975), 139–174, Theorem A ($`\mathcal V'\in L^q`$, $`g\in L^p`$, maximal truncation and convergence in $`L^r`$, $`1/r=1/p+1/q`$; here $`q=2`$, $`p=4`$, $`r=4/3`$); C. Muscalu, Calderón commutators and the Cauchy integral on Lipschitz curves revisited II. Cauchy integral and generalizations, *Rev. Mat. Iberoam.* 30 (2014), 1089–1122, arXiv:1201.3850, Theorem 1.1 with $`d=1`$ (Schwartz inputs; extension to step inputs as in the remark after Lemma 5.2) | yes (all three) |
| Elementary facts on entropy and conditional mutual information (E1 to E3) | Section 8 | T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley 2006, Chapter 2 | textbook |

No form of Hoeffding's inequality is used: Section 6 proves the exponential moment bound it needs. Pinsker's inequality is proved in Lemma 8.1 in the form used. The sharp constant $`2`$ (after Pinsker, 1960) is due to Csiszár (1967), Kullback (1967) and Kemperman (1969); it is not needed.
