# On-line chain partitioning needs only polynomially many chains: a written proof

This is the argument behind the Lean proof in this folder, written for a reader. The
machine-checked statement is `Claim` in [`Statement.lean`](Statement.lean); it is the theorem
below with C = 17340 and d = 24.

**Theorem.** For every $`w`$ there is an on-line algorithm that partitions every finite partial
order of width at most $`w`$, shown one point at a time in any order, into at most
$`17340\,w^{24}`$ chains.

An *on-line algorithm* sees, when a point arrives, how it compares with the points shown before, and
puts it at once and for good into a chain. $`\mathrm{val}(w)`$ is the least number of chains that is enough
for width $`w`$. No attempt was made to find a good exponent.

**What is used from the literature.** Hall's marriage theorem and Sion's minimax theorem. The passage from
orders to a game on bipartite graphs (section 5) follows B. Bosek and T. Krawczyk; see Bosek's thesis,
arXiv:1804.01567, chapter 2. It is proved here in full, in the form needed. What is new is that the game can be
won with polynomially many colours (sections 2 to 4).

## 1. Cores and the local game

Fix $`n\ge 1`$. The letters $`L,M,T`$ stand for sets with $`n`$ elements. A relation $`G\subseteq L\times M`$ is a
**core** if it contains a perfect matching and every pair in $`G`$ lies on a perfect matching contained in $`G`$. Write $`|G|`$ for the
number of its pairs. For relations $`G_1\subseteq L\times M`$ and $`G_2\subseteq M\times T`$, $`G_1\circ G_2`$ is the set of $`(l,t)`$ with
$`(l,m)\in G_1`$, $`(m,t)\in G_2`$ for some $`m`$.

**The local game.** A state is a core $`H\subseteq L\times T`$ with a whole number $`c(l,t)\ge 0`$ for each pair, zero off $`H`$. Think of
$`c(l,t)`$ colours that belong to the pair $`(l,t)`$ alone. A move of the adversary consists of two cores $`G_1\subseteq L\times M`$ and $`G_2\subseteq M\times T`$ with
$`G_1\circ G_2\subseteq H`$. We answer with whole numbers $`x(l,m,t)\ge 0`$, zero unless $`(l,m)\in G_1`$ and $`(m,t)\in G_2`$, such that
$`\sum_m x(l,m,t)\le c(l,t)`$: each colour of $`(l,t)`$ is sent to at most one $`m`$. This gives two new states,

```math
\Bigl(G_1,\ c_1(l,m)=\sum_t x(l,m,t)\Bigr),\qquad \Bigl(G_2,\ c_2(m,t)=\sum_l x(l,m,t)\Bigr),
```

and the game goes on from each of them, for ever. We win if $`c\ge 1`$ on every pair of every core that ever occurs. The
question is how many colours must be put on the complete relation at the start.

**Doubly stochastic matrices.** $`\mathrm{DS}(G)`$ is the set of matrices with entries $`\ge 0`$, all row and column sums 1, and zeros off $`G`$. The
matrix of a perfect matching of $`G`$ is in it, and if $`P\in\mathrm{DS}(G_1)`$, $`Q\in\mathrm{DS}(G_2)`$ and $`G_1\circ G_2\subseteq H`$ then
$`PQ\in\mathrm{DS}(H)`$. Averaging matchings gives a matrix in $`\mathrm{DS}(G)`$ that is positive on all of the core $`G`$.

**The value of a state.** For $`c>0`$ on $`G`$ (real numbers) and $`M>0`$ say that $`(G,c)`$ **has value at least $`M`$** if

```math
\sum_{e\in G}\frac{D(e)}{c(e)}\ \le\ \frac1M\qquad\text{for every }D\in\mathrm{DS}(G).
```

(By Birkhoff's theorem it is the same to ask that $`\sum_{e\in\sigma}1/c(e)\le 1/M`$ for every perfect matching $`\sigma`$ of $`G`$. This is not needed.)

* **(1)** If $`(G,c)`$ has value at least $`M`$, then $`c(e)\ge M`$ for every $`e\in G`$. *Take a perfect matching through $`e`$.*
* **(2)** If $`(G,c)`$ has value at least $`M`$ and $`c'\ge c-\delta`$ on $`G`$ with $`0\le\delta<M`$, then $`(G,c')`$ has value at least $`M-\delta`$.
  *By (1), $`c-\delta\ge c\,(M-\delta)/M`$.*

## 2. Divisible colours lose nothing

**Lemma 1.** Let $`(H,c)`$ have value at least $`M`$ and let $`G_1\circ G_2\subseteq H`$. For every $`\varepsilon`$ with $`0<\varepsilon<M`$ there are real numbers
$`x(l,m,t)`$, positive when $`(l,m)\in G_1`$ and $`(m,t)\in G_2`$ and zero otherwise, with $`\sum_m x(l,m,t)\le c(l,t)`$, such that $`(G_1,c_1)`$ and $`(G_2,c_2)`$
both have value at least $`M-\varepsilon`$.

*Proof.* Let $`X`$ be the convex set of all such $`x`$, with no condition on the values. Let $`Y`$ be the set of pairs $`(X_1,X_2)=(sP,(1-s)Q)`$ with
$`0\le s\le 1`$, $`P\in\mathrm{DS}(G_1)`$, $`Q\in\mathrm{DS}(G_2)`$; it is convex and compact. Put

```math
f(x,(X_1,X_2))=\sum_{l,m}\frac{X_1(l,m)}{c_1(l,m)}+\sum_{m,t}\frac{X_2(m,t)}{c_2(m,t)} .
```

It is convex in $`x`$ and linear in $`(X_1,X_2)`$. We want one $`x`$ with $`f(x,y)\le 1/(M-\varepsilon)`$ for all $`y\in Y`$. By Sion's theorem it is
enough to find, for each $`y`$ and each $`\zeta>0`$, some $`x`$ with $`f(x,y)\le(1+2\zeta)/M`$.

Take $`U_i\in\mathrm{DS}(G_i)`$ positive on $`G_i`$, and let $`P=(X_1+\zeta U_1)/(s+\zeta)`$, $`Q=(X_2+\zeta U_2)/(1-s+\zeta)`$ and $`D=PQ\in\mathrm{DS}(H)`$. Now put

```math
x(l,m,t)=c(l,t)\,\frac{P(l,m)\,Q(m,t)}{D(l,t)},\qquad\text{so that }\sum_m x(l,m,t)=c(l,t).
```

Since $`\sum_t Q(m,t)=1`$, the Cauchy–Schwarz inequality gives $`1/c_1(l,m)\le\sum_t Q(m,t)^2/x(l,m,t)`$. Therefore

```math
\sum_{l,m}\frac{P(l,m)}{c_1(l,m)}\le\sum_{l,m,t}\frac{P(l,m)\,Q(m,t)^2}{x(l,m,t)}
=\sum_{l,t}\frac{D(l,t)}{c(l,t)}\sum_m Q(m,t)=\sum_{l,t}\frac{D(l,t)}{c(l,t)}\le\frac1M ,
```

and in the same way $`\sum Q/c_2\le 1/M`$. As $`X_1\le(s+\zeta)P`$ and $`X_2\le(1-s+\zeta)Q`$, we get $`f(x,y)\le(1+2\zeta)/M`$. ∎

So if colours could be divided, $`c=n`$ on the complete relation, $`n^3`$ colours in all, would be enough for ever. The rest of the proof
makes the colours whole. Rounding costs a little at each step and the game has no end, so there must be a reason why only
a bounded number of steps cost anything.

## 3. Moves in which a side keeps its size

If $`\pi`$ is a perfect matching of $`G_2`$, then $`(l,m)\mapsto(l,\pi(m))`$ maps $`G_1`$ one to one into $`H`$. So $`|G_1|\le|H|`$, and likewise
$`|G_2|\le|H|`$. If $`|G_1|=|H|`$, the map is onto, for every $`\pi`$; and every pair of $`G_2`$ lies on some $`\pi`$. Hence:

* **(3)** If $`|G_1|=|H|`$, then $`(l,m)\in G_1\iff(l,t)\in H`$, for all $`l`$ and all $`(m,t)\in G_2`$.

**Lemma 2.** Let $`|G_1|=|H|`$, let $`(H,c)`$ have value at least $`M`$, and let $`c=0`$ off $`H`$. For $`D\in\mathrm{DS}(G_2)`$ put $`x(l,m,t)=c(l,t)D(m,t)`$.

* (a) $`c_1=cD^{\mathsf T}`$ and $`(G_1,c_1)`$ has value at least $`M`$.
* (b) $`\sum c_1^2=\sum c^2-\sum_{l,m}V(l,m)`$, where $`V(l,m)\ge0`$ is the variance of $`c(l,\cdot)`$ under the weights $`D(m,\cdot)`$.
* (c) $`c_2(m,t)=D(m,t)\,C_t`$ with $`C_t=\sum_l c(l,t)`$, and for every $`\varepsilon`$ with $`0<\varepsilon<M`$ there is a $`D`$, positive on $`G_2`$, for which $`(G_2,c_2)`$
  has value at least $`M-\varepsilon`$.

*Proof.* (a) By convexity $`1/c_1(l,m)\le\sum_t D(m,t)/c(l,t)`$, so for $`D'\in\mathrm{DS}(G_1)`$, $`\sum D'/c_1\le\sum(D'D)/c\le1/M`$. (b) is the formula for the
variance, summed with $`\sum_m D(m,t)=1`$.

(c) The function $`\sum_{m,t}D'(m,t)/(D(m,t)C_t)`$ is convex in $`D`$ and linear in $`D'\in\mathrm{DS}(G_2)`$. For given $`D'`$ the choice $`D=(D'+\zeta U)/(1+\zeta)`$, with $`U`$ positive on $`G_2`$,
makes it at most $`(1+\zeta)\sum_t d_t/C_t`$, where $`d_t`$ is the number of $`m`$ with $`(m,t)\in G_2`$. By Sion's theorem it is enough to show
$`\sum_t d_t/C_t\le1/M`$.

Call $`t`$ and $`t'`$ twins if they have the same neighbours in $`H`$, and let $`[t]`$ be the class of $`t`$. Let $`\pi`$ be a perfect matching of $`G_2`$. If $`(m,t)\in G_2`$, then by (3) both $`t`$ and
$`\pi(m)`$ have in $`H`$ the same neighbours as $`m`$ has in $`G_1`$; so $`\pi(m)\in[t]`$, and therefore $`d_t\le|[t]|`$. Let $`\sigma`$ be a perfect matching of $`H`$ and put
$`E(l,t)=1/|[t]|`$ if $`\sigma(l)\in[t]`$, and $`0`$ otherwise. Then $`E\in\mathrm{DS}(H)`$, and by Cauchy–Schwarz

```math
\frac1M\ \ge\ \sum_{l,t}\frac{E(l,t)}{c(l,t)}=\sum_t\frac1{|[t]|}\sum_{l:\,\sigma(l)\in[t]}\frac1{c(l,t)}\ \ge\ \sum_t\frac1{|[t]|}\cdot\frac{|[t]|^2}{C_t}\ \ge\ \sum_t\frac{d_t}{C_t}.\qquad∎
```

Turning all relations round exchanges the two sides, so the same holds with $`G_1`$ and $`G_2`$ exchanged.

## 4. Whole colours

**Constants.** $`B=2890\,n^{16}`$, $`N=8670\,n^{20}`$, $`k=2nN=17340\,n^{21}`$, $`K=n^2k=17340\,n^{23}`$, $`\lambda=40\,n^4/B^2`$ and $`s=7220\,n^{18}+5n+1`$. They satisfy
$`\lambda K^2=1440\,n^{18}`$ and

```math
s=\lambda K^2+4n+2n^2B+n+1,\qquad \lambda\cdot\frac{N}{2K}\cdot\frac{B^2}{2}=5n,\qquad N\ \ge\ s\,n^2+\lambda K^2+4n .
```

**The potential.** Let $`(G,c)`$ be a state with whole numbers $`c`$, zero off $`G`$. Put $`\Psi(c)=\sum c^2`$. Say that **Row** holds if, for each $`l`$, the number $`c(l,t)`$ is the same for all $`t`$ with
$`(l,t)\in G`$ and is a multiple of the degree of $`l`$ in $`G`$; **Col** is the same with the two sides exchanged. Let $`\mathrm{stage}(G,c)\in\{0,1,2\}`$ be the number of these two properties that
fail, and

```math
R(G,c)=N+s\,|G|+\lambda\,\Psi(c)+2n\cdot\mathrm{stage}(G,c).
```

The state is **good** if $`\sum c\le K`$ and its value is at least $`R(G,c)`$. We also call $`(G,c)`$ good if $`(G,c')`$ is good for some $`c'\le c`$: spare colours may be ignored. In a good state
$`c\ge N\ge1`$ on $`G`$ by (1), and $`\Psi(c)\le K^2`$.

*Start.* The complete relation with $`c=k`$ has $`K`$ colours and value $`k/n=2N\ge N+s\,n^2+\lambda K^2+4n`$, so it is good.

**Proposition.** Every move from a good state has an answer after which both new states are good.

*Proof.* Write $`R=R(H,c)`$. We use twice that a side that shrinks can pay a lot:

* **(4)** If $`|G|<|H|`$ and $`\sum c'\le K`$, then $`R(G,c')\le R-(2n^2B+n+1)`$, because $`s\ge\lambda K^2+4n+2n^2B+n+1`$.

**Case 1: $`|G_1|<|H|`$ and $`|G_2|<|H|`$.** Take $`x`$ from Lemma 1 with $`\varepsilon=1`$ and round it down. Each $`c_i`$ is a sum of $`n`$ terms, so it loses at most $`n`$, and by (2) the new values are at
least $`R-1-n`$. By (4) both states are good.

**Case 2: $`|G_1|=|H|`$ and $`|G_2|<|H|`$.** Take $`D`$ from Lemma 2(c) with $`\varepsilon=1`$. For $`(m,t)\in G_2`$, (1) gives $`D(m,t)\,C_t\ge R-1\ge N/2`$, and $`C_t\le K`$, so $`D(m,t)\ge N/(2K)`$.

*Case 2a: for some $`l`$ and some $`(m,t),(m,t')\in G_2`$, $`|c(l,t)-c(l,t')|>B`$.* Round $`x=c(l,t)D(m,t)`$ down. The variance $`V(l,m)`$ is at least $`\frac{N}{2K}\cdot\frac{B^2}2`$, so by Lemma 2(b) $`\lambda\Psi`$ falls by at least $`5n`$, while
the stage term grows by at most $`4n`$; hence $`R(G_1,c_1)\le R-n`$. By Lemma 2(a) and (2) the value on this side is at least $`R-n`$. On the other side the value is at least $`R-1-n`$, and (4) applies.

*Case 2b: otherwise.* Join $`t`$ and $`t'`$ when $`(m,t),(m,t')\in G_2`$ for some $`m`$. Within a connected component of this graph on $`T`$, each $`c(l,\cdot)`$ varies by at most $`nB`$. Choose one $`t^*`$ in each component and put
$`\kappa(l,t)=\max(0,c(l,t^*)-nB)`$. It is constant on components, and $`c-2nB\le\kappa\le c`$. Fix a perfect matching $`\pi`$ of $`G_2`$. For each $`l`$ the matrix

```math
z(m,t)=\kappa(l,t)\,D(m,t)+\bigl(c(l,t)-\kappa(l,t)\bigr)\,[\,t=\pi(m)\,]
```

is nonnegative and zero off $`G_2`$, its column sums are $`c(l,t)`$, and its row sums are $`c(l,\pi(m))`$, all whole numbers. By Hall's theorem (see below) there are whole numbers $`x(l,m,t)\ge\lfloor z(m,t)\rfloor`$, zero
off $`G_2`$, with row sums exactly $`c(l,\pi(m))`$ and column sums at most $`c(l,t)`$. This is our answer. On the first side $`c_1(l,m)=c(l,\pi(m))`$: by (3) the state $`(G_1,c_1)`$ is $`(H,c)`$ with $`T`$ renamed, so nothing is
lost at all. On the second side

```math
c_2(m,t)\ \ge\ \sum_l\bigl(c(l,t)D(m,t)-2nB\,D(m,t)-1\bigr)\ \ge\ D(m,t)\,C_t-2n^2B-n ,
```

so the value is at least $`R-1-2n^2B-n`$, and (4) applies.

**Case 3: $`|G_1|<|H|`$ and $`|G_2|=|H|`$.** This is Case 2 with all relations turned round.

**Case 4: $`|G_1|=|G_2|=|H|`$.** By (3) and its mirror image, for $`(l,t)\in H`$ and any $`m`$: $`(l,m)\in G_1\iff(m,t)\in G_2`$. So $`H`$, $`G_1`$ and $`G_2`$ are unions of complete blocks. For $`(l,t)\in H`$ let $`q`$ be the number of
such $`m`$; it is the degree of $`l`$ in $`G_1`$ and in $`H`$, and that of $`t`$ in $`G_2`$ and in $`H`$. The answer is $`x(l,m,t)=\lfloor c(l,t)/q\rfloor`$. We look at the first side; the second is its mirror image, with Col for Row.

If Row holds for $`(H,c)`$, then $`c_1(l,m)=q\cdot c(l,t)/q=c(l,\pi(m))`$: again an exact copy. If Row fails, let $`D(m,t)`$ be $`1`$ over the degree of $`m`$ in $`G_2`$, for $`(m,t)\in G_2`$. This is in $`\mathrm{DS}(G_2)`$, and
$`(cD^{\mathsf T})(l,m)=\sum_t c(l,t)/q`$ has value at least $`R`$ by Lemma 2(a). The number $`c_1(l,m)`$ depends only on $`l`$ and is at least this sum minus $`q`$. Ignore some colours, to bring it down to a multiple
of $`q`$; this costs less than $`q`$ more. The state now has Row, and its value is at least $`R-2n`$. Its $`\Psi`$ is at most $`\Psi(c)`$ by Lemma 2(b). If Col held for $`(H,c)`$, then $`\sum_tc(l,t)/q`$ is the same for all $`l`$ of a block, so Col
holds now. So the stage has fallen by at least 1 and $`R(G_1,c_1)\le R-2n`$: the state is good. ∎

*The use of Hall's theorem.* Let $`z\ge0`$ have whole row sums $`r_m`$ and column sums at most the whole numbers $`s_t`$. Let $`r'_m`$, $`s'_t`$ be what is left of them for $`z'=z-\lfloor z\rfloor`$. Take $`r'_m`$ copies of each $`m`$ and $`s'_t`$ copies of each $`t`$, and join
copies of $`m`$ and $`t`$ when $`z'(m,t)>0`$. If $`S`$ is a set of rows with neighbours $`N(S)`$, then $`\sum_{m\in S}r'_m=\sum_{m\in S,\,t\in N(S)}z'(m,t)\le\sum_{t\in N(S)}s'_t`$. So all copies of rows can be matched, and the matching, added to $`\lfloor z\rfloor`$, gives the
numbers wanted.

**Conclusion.** With $`K_n=17340\,n^{23}`$ colours, $`17340\,n^{21}`$ on each of the $`n^2`$ pairs, the local game of size $`n`$ is won for ever.

## 5. From the local game to orders

We now describe the algorithm for width $`w`$. A colour is a pair $`(i,\gamma)`$, where $`1\le i\le w`$ is the **level** and $`\gamma`$ is one of $`K_i`$ colours of the level.

**Levels.** Let $`P_j`$ be the set of points shown so far whose level is at most $`j`$; by induction its width is at most $`j`$. A new point $`x`$ gets as its level the least $`i\ge1`$ such that $`P_j\cup\{x\}`$ has width at most $`j`$ for every
$`j\ge i`$. Then $`i\le w`$, and all $`P_j`$ still have width at most $`j`$. By the choice of $`i`$ there is an antichain $`A_0\subseteq P_{i-1}\cup\{x\}`$ of size $`i`$ that contains $`x`$ (for $`i=1`$ take $`\{x\}`$).

**The list of a level.** Add to $`P_i`$ $`i`$ pairwise incomparable points below everything and $`i`$ pairwise incomparable points above everything. The width is still at most $`i`$. Level $`i`$ keeps a finite list of antichains of size $`i`$ in
this order, from the added bottom points to the added top points. For each antichain $`u`$ of the list some of the colours $`\gamma`$ *sit* at an element of $`u`$, each at one element at most. The rules are:

* **(5)** For neighbours $`u,v`$ of the list there is a bijection $`\sigma:u\to v`$ with $`a\le\sigma(a)`$. Let $`H`$ be the core of the relation $`\le`$ on $`u\times v`$ (the pairs that lie on such bijections) and $`c(a,b)`$ the number of colours that sit at
  $`a`$ in $`u`$ and at $`b`$ in $`v`$. Then $`(H,c)`$ is good.
* **(6)** If $`u`$ comes before $`v`$ in the list and a colour sits at $`a`$ in $`u`$ and at $`b`$ in $`v`$, then $`a\le b`$.
* **(7)** Every point of level $`i`$ is in some antichain of the list, and its own colour sits at it there.

By (6) and (7), two points with the same colour are comparable. At the beginning the list has two members, the bottom and the top points, and the $`K_i`$ colours are spread evenly over the pairs.

**A new point $`x`$ at level $`i`$.** Some element of the last antichain is above $`x`$, and none of the first one. So there are neighbours $`u,v`$ in the list such that $`x`$ lies below no element of $`u`$ and below some element of $`v`$. Let $`A`$ be
the set of maximal elements of $`A_0\cup u`$, and $`M`$ the set of minimal elements of $`A\cup v`$.

*In an order of width $`i`$, the maximal elements of the union of two antichains of size $`i`$ are again $`i`$ in number, and so are the minimal ones.* Indeed, every element of the union is maximal or minimal, and those in both antichains are both; so
the two numbers add up to at least $`2i`$, and neither is more than $`i`$.

So $`M`$ is an antichain of size $`i`$. It contains $`x`$: nothing in $`A_0\cup u`$ is above $`x`$, and nothing in $`A\cup v`$ is below $`x`$, since an element of $`v`$ below $`x`$ would be below another element of $`v`$. An antichain of size $`i`$
has an element comparable with any given one. So every element of $`A`$, being maximal in $`A_0\cup u`$, is above or equal to an element of $`u`$, and so is every element of $`v`$ by (5); and every element of $`M`$, being minimal in
$`A\cup v`$, is below or equal to an element of $`v`$. There are bijections $`u\to M`$ and $`M\to v`$ that go up: if $`S\subseteq u`$ had fewer than $`|S|`$ elements of $`M`$ above it, then $`S`$ and the
rest of $`M`$ would form an antichain with more than $`i`$ elements, and Hall's theorem applies; the same for $`M`$ and $`v`$.

Let $`G_1`$ and $`G_2`$ be the cores of $`\le`$ on $`u\times M`$ and $`M\times v`$. Composing bijections, $`G_1\circ G_2\subseteq H`$. So this is a move in the local game of size $`i`$. The answer $`x(l,m,t)`$ of the Proposition says how many of the colours that sit at $`l`$
in $`u`$ and at $`t`$ in $`v`$ are now made to sit at $`m`$ in $`M`$. Put $`M`$ between $`u`$ and $`v`$ in the list. Rule (5) holds by the Proposition, and (6) because a colour that sits at $`m`$ sits in $`u`$ at some $`l\le m`$ and in $`v`$ at some $`t\ge m`$. Since the new states are good, some colour sits at
$`x`$ in $`M`$. Give $`x`$ this colour; then (7) holds too. ∎

**The count.** The algorithm uses at most $`\sum_{i=1}^wK_i=\sum_{i=1}^w17340\,i^{23}\le17340\,w^{24}`$ colours. This proves the theorem.

## 6. Remarks

* The colours of section 2 give a cleaner picture: if a colour could be divided, $`w^3`$ of them would win the local game for ever. The large exponent comes only from making the colours whole, and it can surely be lowered.
* A computer can carry the algorithm out. Whether a state is good is a finite check, and the level, the antichain $`M`$ and the numbers $`x(l,m,t)`$ are found by looking through finitely many possibilities. The Lean statement does
  not say this: there, as in the paper of Bosek and Krawczyk, an algorithm is any rule whose answer depends only on what has been shown.
* The best lower bound known for $`\mathrm{val}(w)`$ is $`(2-o(1))\binom{w+1}2`$ (Bosek, Felsner, Kloch, Krawczyk, Matecki and Micek, 2012). The true growth between this and the bound here stays open.
