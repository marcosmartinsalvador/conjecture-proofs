# The genus of $`K_{l,m,n}`$ when both smaller parts are odd: a written proof

This file proves the theorem below, a case of White's conjecture on the orientable genus
of complete tripartite graphs. There is **no machine check**: Mathlib has no notion of
graph genus or of embeddings of graphs in surfaces, so this is a proof on paper. Every
construction in it is implemented by the programs in `scripts/`, which build the rotation
systems, trace their faces and test the intermediate claims; the six small maps of
section 6 are in `scripts/small_cases.json`. (One object is only quoted here, not
constructed: the quadrangular embedding of $`K_{3,s}`$ used in Lemma 7.2 exists by
Ringel's theorem. The programs build one of their own and check that all its faces have
length 4.)

**Where the argument comes from.** The proof was found by OpenAI's GPT-6.3 Astra on 11 December 2026, then reviewed with Claude. This text was written afterwards, from scratch, in the session that reviewed the proof.

Throughout, $`K_{l,m,n}`$ is the complete tripartite graph with parts of sizes
$`l\ge m\ge n`$, "genus" $`\gamma`$ means orientable genus, and

```math
W(l,m,n)=\Big\lceil \tfrac{(l-2)(m+n-2)}{4}\Big\rceil .
```

**Theorem.** Let $`l\ge m\ge n\ge 3`$ be integers with $`m`$ and $`n`$ both odd. Then
$`\gamma(K_{l,m,n})=W(l,m,n)`$.

White conjectured in 1969 that $`\gamma(K_{l,m,n})=W(l,m,n)`$ for all $`l\ge m\ge n\ge1`$;
the theorem is the case "both smaller parts odd, $`n\ge3`$". The lower bound is classical
(section 0, (F2)), so the whole proof consists in constructing, for every such
$`(l,m,n)`$, an embedding of $`K_{l,m,n}`$ in the orientable surface of genus $`W(l,m,n)`$.

**Plan.** Section 1 turns the problem into a combinatorial one: lists of symbols
("rows") and a matching of their consecutive pairs. Sections 2 to 4 build such lists
with $`m`$ rows, section 5 adds one row, section 6 gives six small cases by explicit
data, section 7 raises the number of rows by two at a time, and section 8 assembles
the proof.

## 0. Conventions and facts taken from the literature

All graphs are finite and simple. A *dart* is an ordered pair $`(u\to v)`$ with $`uv`$ an
edge. A *rotation system* of a graph $`G`$ assigns to each vertex $`v`$ a cyclic
permutation $`\sigma_v`$ of the set of neighbours of $`v`$. Its *face permutation* is the
permutation $`\varphi`$ of the darts given by

```math
\varphi(u\to v)=\big(v\to \sigma_v(u)\big),
```

that is, "arriving at $`v`$ from $`u`$, leave to the successor of $`u`$ at $`v`$". Its
cycles are the *faces*. The formula for $`\varphi`$ makes sense, and $`\varphi`$ is a
permutation of the darts, for any choice of permutations $`\sigma_v`$, cyclic or not; we
use this in section 1.

**(F1) Rotation systems** (Heffter, Edmonds; textbook: J. L. Gross and T. W. Tucker,
*Topological Graph Theory*, Wiley 1987, chapter 3; B. Mohar and C. Thomassen, *Graphs on
Surfaces*, Johns Hopkins 2001, chapter 3). A rotation system of a connected graph with
$`V`$ vertices, $`E`$ edges and $`F`$ faces determines a cellular embedding of the graph in
the closed orientable surface of genus $`g`$, where $`V-E+F=2-2g`$. In particular
$`\gamma(G)\le g`$.

**(F2) Ringel's theorem** (G. Ringel, Das Geschlecht des vollständigen paaren Graphen,
Abh. Math. Sem. Univ. Hamburg 28 (1965) 139–150; refereed, and in both textbooks above).
For $`p,q\ge2`$, $`\gamma(K_{p,q})=\lceil (p-2)(q-2)/4\rceil`$.

We use (F2) in two ways.

* *Lower bound.* Deleting the $`mn`$ edges between the two smaller parts of $`K_{l,m,n}`$
  leaves $`K_{l,m+n}`$, and a subgraph of a graph embedded in a surface is embedded in
  the same surface, so
  $`\gamma(K_{l,m,n})\ge\gamma(K_{l,m+n})=W(l,m,n)`$.
* *Building blocks.* For even $`s`$, $`\gamma(K_{4,s})=\lceil 2(s-2)/4\rceil=(s-2)/2`$; for
  $`s\equiv2\pmod 4`$, $`\gamma(K_{3,s})=(s-2)/4`$. Only these values are used. (In both
  cases the value equals $`(p-2)(q-2)/4`$ without rounding, and then Euler's formula forces
  every face of a minimum-genus rotation system to be a quadrangle (a minimum-genus embedding
  is cellular by Youngs' theorem, so it comes from a rotation system): such a system has
  $`F=2-2g-(p+q)+pq=pq/2`$ faces, each of even length at least 4 because the graph is
  bipartite and has no vertex of degree 1, and the lengths add up to $`2E=2pq=4F`$. An
  explicit quadrangular rotation system of $`K_{4,s}`$ is given after Lemma B.)

**(F3) The diamond sum** (A. Bouchet, J. Combin. Theory Ser. B 24 (1978) 24–33;
B. Mohar, T. D. Parsons and T. Pisanski, Ars Combin. 20 (1985) 173–183;
K. Kawarabayashi, C. Stephens and X. Zha, SIAM J. Discrete Math. 18 (2004) 479–487; all
refereed). Let $`G`$ and $`G'`$ be embedded in closed orientable surfaces $`\Sigma`$,
$`\Sigma'`$ of genera $`g`$, $`g'`$. Let $`v\in G`$ and $`v'\in G'`$ have the same degree
$`d`$, let $`p_1,\dots,p_d`$ be the neighbours of $`v`$ in the cyclic order in which their
edges leave $`v`$, and $`p'_1,\dots,p'_d`$ those of $`v'`$. Assume the neighbours of $`v'`$
are pairwise non-adjacent in $`G'`$. Let $`H`$ be the graph obtained from the disjoint
union of $`G-v`$ and $`G'-v'`$ by identifying $`p_i`$ with $`p'_{d+1-i}`$ for every $`i`$
(the opposite cyclic order). Then $`H`$ is a simple graph and $`\gamma(H)\le g+g'`$.

*Proof.* $`H`$ is simple because the only edges of $`G'-v'`$ that could become parallel to
edges of $`G-v`$ would join two neighbours of $`v'`$, and there are none. Take a closed disc
$`D\subset\Sigma`$ made of a small disc around $`v`$ together with a thin strip along each
edge $`vp_i`$ that narrows to the point $`p_i`$ and meets the rest of $`G`$ only there.
Then $`D\cap G`$ is $`v`$ with its $`d`$ edges, and $`G\cap\partial D=\{p_1,\dots,p_d\}`$, met
in this cyclic order when $`\partial D`$ is run in the positive sense of $`\Sigma`$. Do the
same around $`v'`$ in $`\Sigma'`$, giving $`D'`$. Now $`G-v`$ lies in the bordered surface
$`\Sigma\setminus\operatorname{int}D`$ and meets its boundary circle in the points $`p_i`$,
and likewise for $`G'-v'`$. Glue the two bordered surfaces along their boundary circles by
a homeomorphism that reverses the boundary orientations (so that the result is oriented)
and sends $`p_i`$ to $`p'_{d+1-i}`$; such a homeomorphism exists because reversing the
orientation reverses the cyclic order of the marked points. The result is the connected
sum $`\Sigma\#\Sigma'`$, of genus $`g+g'`$, and it contains $`H`$. $`\square`$

Every other step below is proved in full.

## 1. Rows, pairings and the pairing principle

Fix $`l`$ and two disjoint sets $`B`$, $`C`$ with $`|B|=m`$, $`|C|=n`$; put $`S=B\cup C`$ and
$`s=m+n`$. Elements of $`S`$ are *symbols*. A *system* consists of

* a set of $`l`$ *rows*; each row $`r`$ is a cyclic list of all $`s`$ symbols, each once;
* a *pairing* $`\varepsilon`$, defined below.

A *step* is an occurrence of two consecutive symbols $`u,v`$ in a row $`r`$ (the last
symbol followed by the first included); we write it $`(r,u\to v)`$. There are $`ls`$ steps.
At each symbol $`w`$, each row $`r`$ has one *visit* $`(r,w)`$, with one step into $`w`$,
written $`\mathrm{in}(r,w)`$, and one step out of $`w`$, written $`\mathrm{out}(r,w)`$. A
*pairing* is an involution $`\varepsilon`$ of the set of steps without fixed points that
sends every step $`(r,u\to v)`$ to a reverse step $`(t,v\to u)`$. (Automatically
$`t\ne r`$, since a row containing both $`u\to v`$ and $`v\to u`$ would have only two symbols.)
The system is *admissible* if for every $`b\in B`$ and $`c\in C`$ some step from $`b`$ to
$`c`$ is paired with a step from $`c`$ to $`b`$.

**Links.** At a symbol $`w`$ define $`\pi_w(r)=t`$ when $`\varepsilon(\mathrm{in}(r,w))=\mathrm{out}(t,w)`$.
This is a permutation of the rows: $`r\mapsto\mathrm{in}(r,w)`$ is a bijection from rows to
steps into $`w`$, $`\varepsilon`$ maps steps into $`w`$ bijectively to steps out of $`w`$,
and those correspond bijectively to rows. We call $`\pi_w`$ the *link* at $`w`$ and work
mostly with its inverse $`\psi_w=\pi_w^{-1}`$, which has the same cycles: *from the visit of
row $`t`$, take the step out of $`w`$, take its partner, and move to the row in which that
partner enters $`w`$.*

**The rotation system of a system.** Make a graph with vertex set "rows $`\cup`$ symbols",
each row adjacent to every symbol, and add, for every $`b\in B`$ and $`c\in C`$, the edge
$`bc`$ (a *diagonal*). This graph is $`K_{l,m,n}`$, with the rows as the part of size $`l`$.
Give each row the cyclic order of its list, and each symbol $`w`$ the permutation
$`\sigma_w`$ obtained from $`\pi_w`$ by inserting the diagonals as follows. For each
$`bc`$ fix one pair $`\{(r,u\to v),(t,v\to u)\}`$ with $`\{u,v\}=\{b,c\}`$ (admissibility); call
it the *square* of $`bc`$. In $`\pi_v`$ we have $`r\mapsto t`$ and in $`\pi_u`$ we have
$`t\mapsto r`$; replace these arrows by $`r\mapsto u\mapsto t`$ at $`v`$ and
$`t\mapsto v\mapsto r`$ at $`u`$. An arrow $`r\mapsto t`$ of $`\pi_v`$ determines the pair
$`\{\mathrm{in}(r,v),\mathrm{out}(t,v)\}`$, and a pair joins only one pair of symbols, so
different diagonals subdivide different arrows. Hence $`\sigma_w`$ is a permutation of the
neighbours of $`w`$ in $`K_{l,m,n}`$ with exactly as many cycles as $`\pi_w`$.

**Lemma 1.** With these permutations (cyclic or not), the face permutation $`\varphi`$ has
exactly $`ls/2+mn`$ cycles: for each pair $`\{(r,u\to v),(t,v\to u)\}`$ that is not the
square of a diagonal, the quadrangle
$`(u\to r)(r\to v)(v\to t)(t\to u)`$; and for each diagonal $`uv`$ with square as above,
the two triangles $`(u\to r)(r\to v)(v\to u)`$ and $`(v\to t)(t\to u)(u\to v)`$. Each of
these cycles contains at most one dart ending at any given symbol.

*Proof.* Take a pair $`\{(r,u\to v),(t,v\to u)\}`$ without diagonal. At $`r`$ the successor of
$`u`$ is $`v`$; at $`v`$, $`\sigma_v(r)=\pi_v(r)=t`$ because $`\varepsilon(\mathrm{in}(r,v))=\mathrm{out}(t,v)`$; at $`t`$ the
successor of $`v`$ is $`u`$; at $`u`$, $`\sigma_u(t)=r`$ because
$`\mathrm{in}(t,u)=(t,v\to u)`$ is paired with $`(r,u\to v)=\mathrm{out}(r,u)`$. So
$`\varphi`$ cycles through the four darts listed. With the diagonal, $`\sigma_v(r)=u`$,
$`\sigma_u(v)=r`$, $`\sigma_u(t)=v`$, $`\sigma_v(u)=t`$ give the two triangles in the same
way. Every dart lies in exactly one of these cycles: a dart $`(w\to r)`$ or $`(r\to w)`$
with $`w`$ a symbol lies in the cycle of the pair containing $`\mathrm{out}(r,w)`$,
respectively $`\mathrm{in}(r,w)`$, and a dart along a diagonal lies in a triangle of its
square. There are $`ls/2`$ pairs and each diagonal adds one cycle. The darts ending at
symbols in these cycles end at $`v`$ and $`u`$, which are different. $`\square`$

**Lemma A.** If a system is admissible and every link is a single cycle, then
$`\gamma(K_{l,m,n})\le (l-2)(s-2)/4`$.

*Proof.* Every $`\sigma_w`$ is cyclic, so we have a rotation system of the connected graph
$`K_{l,m,n}`$ with $`V=l+s`$, $`E=ls+mn`$ and, by Lemma 1, $`F=ls/2+mn`$. Then
$`2-2g=l+s-ls/2`$, that is $`4g=(l-2)(s-2)`$, and (F1) applies. $`\square`$

**Lemma B.** Suppose a system is admissible, exactly one link (at the symbol $`w_0`$) has two
cycles and all others are single cycles, and $`(l-2)(s-2)\equiv2\pmod4`$. Then
$`\gamma(K_{l,m,n})\le\lceil (l-2)(s-2)/4\rceil`$.

*Proof.* $`\sigma_{w_0}`$ has two cycles. Pick $`y_1`$, $`y_2`$ in different cycles and
let $`\sigma'_{w_0}`$ agree with $`\sigma_{w_0}`$ except $`\sigma'_{w_0}(y_1)=\sigma_{w_0}(y_2)`$ and
$`\sigma'_{w_0}(y_2)=\sigma_{w_0}(y_1)`$; this is a single cycle. The new face permutation is
$`\varphi'=\varphi\circ(d_1\,d_2)`$ with $`d_i=(y_i\to w_0)`$. By Lemma 1, $`d_1`$ and
$`d_2`$, two different darts ending at $`w_0`$, lie in different cycles of $`\varphi`$; composing
a permutation with the transposition of two points in different cycles merges those two
cycles and leaves the others. So we have a rotation system of $`K_{l,m,n}`$ with
$`F=ls/2+mn-1`$, hence $`4g=(l-2)(s-2)+2`$, which is the ceiling under the congruence
assumed. $`\square`$

**Remark (an explicit quadrangular $`K_{4,s}`$).** Let $`s\ge4`$ be even, let the symbols be
$`\mathbb Z/s`$ and $`C=\varnothing`$, and take four rows: $`U_1`$ and $`U_2`$ both equal to
$`(0,1,\dots,s-1)`$ and $`D_1`$, $`D_2`$ both equal to $`(s-1,\dots,1,0)`$. On the edge
$`\{j,j+1\}`$ pair the step of $`U_1`$ with the step of $`D_1`$ and that of $`U_2`$ with that
of $`D_2`$ when $`j`$ is even, and $`U_1`$ with $`D_2`$, $`U_2`$ with $`D_1`$ when $`j`$ is odd
($`s`$ even makes this consistent around the cycle). Following the definition, the link at
an even symbol is the 4-cycle $`D_1\mapsto U_1\mapsto D_2\mapsto U_2\mapsto D_1`$ and at an
odd symbol $`D_1\mapsto U_2\mapsto D_2\mapsto U_1\mapsto D_1`$. By Lemma 1 (no diagonals)
all $`2s`$ faces are quadrangles, and $`V-E+F=(s+4)-4s+2s`$ gives genus $`(s-2)/2`$. The
proof only needs the value $`\gamma(K_{4,s})=(s-2)/2`$ from (F2); this remark makes it
self-contained for $`K_{4,s}`$.

## 2. A system of $`m`$ rows by translation ($`k\ne1`$)

In sections 2 to 5, $`m\ge n\ge3`$ are odd, $`s=m+n`$, $`k=(m-n)/2`$, and $`B=\mathbb Z/m`$
(*residues*). For an integer $`1\le h\le m-2`$ let $`P_h`$ be the list

```math
P_h=(0,1,\dots,h,\;m-1,m-2,\dots,h+1)
```

of all residues, with entries $`P[0],\dots,P[m-1]`$ (*positions* are numbered from zero and
read modulo $`m`$). The *step at position* $`p`$ goes from $`P[p]`$ to $`P[p+1]`$.

In this section $`h=(m-1)/2`$, $`P=P_h`$, and $`k\ne1`$. Since $`n\ge3`$, $`0\le k\le h-1`$.
Here $`P[p]=p`$ for $`p\le h`$ and $`P[p]=m+h-p`$ for $`p\ge h+1`$, so the step sizes
$`d_p=P[p+1]-P[p]`$ are: $`+1`$ at positions $`0,\dots,h-1`$; $`h`$ at position $`h`$; $`-1`$ at
positions $`h+1,\dots,2h-1`$; and $`-(h+1)\equiv h`$ at position $`2h=m-1`$. All are units
modulo $`m`$, since $`\gcd(h,2h+1)=1`$.

**Bare and marked positions.** The positions $`1,\dots,k`$ and $`h+1,\dots,h+k`$ are *bare*;
the other $`m-2k=n`$ positions are *marked*. Note that $`0`$, $`h`$ and $`2h`$ are marked
(because $`k\le h-1`$). Let $`C=\{c_p: p\text{ marked}\}`$.

**Rows.** There is one row for each $`r\in\mathbb Z/m`$:
$`P[0]+r,\ P[1]+r,\ \dots,\ P[m-1]+r`$, with the mark $`c_p`$ inserted right after $`P[p]+r`$
for every marked $`p`$. Each row contains every residue and every mark once. The residue
$`b`$ appears in row $`b-P[p]`$ at position $`p`$; we call this the *visit of $`b`$ at
position $`p`$*. Row $`r`$ has, at a bare position $`p`$, the step $`P[p]+r\to P[p+1]+r`$, and at
a marked position the two steps $`P[p]+r\to c_p\to P[p+1]+r`$.

**Pairing.**

1. *Marks.* For marked $`p`$ and $`b\in B`$, pair $`(b\to c_p)`$ in row $`b-P[p]`$ with
   $`(c_p\to b)`$ in row $`b-P[p+1]`$. (Each of these steps occurs exactly once.)
2. *Bare steps.* For $`1\le j\le k`$ and $`b\in B`$, the step $`b\to b+1`$ at position $`j`$
   lies in row $`b-j`$, and the step $`b+1\to b`$ at position $`h+j`$ lies in row $`b+1+j`$
   (as $`P[h+j]=-j`$). Pair these two.

Every step between two residues sits at a bare position, so every step is paired, with a
reverse step. Rule 1 pairs $`b\to c`$ with $`c\to b`$ for every $`b\in B`$, $`c\in C`$, so
the system is admissible.

**Lemma 2.1 (links at marks).** The link at $`c_p`$ is $`r\mapsto r-d_p`$, a single cycle.

*Proof.* $`\mathrm{in}(r,c_p)=(b\to c_p)`$ with $`b=P[p]+r`$; its partner lies in row
$`b-P[p+1]=r-d_p`$. As $`d_p`$ is a unit, the map is one $`m`$-cycle. $`\square`$

**Lemma 2.2 (links at residues).** Fix $`b\in B`$ and label each visit of $`b`$ by its
position. Then $`\psi_b`$ becomes the following permutation $`\psi`$ of $`\mathbb Z/m`$,
the same for every $`b`$:

```math
\psi(p)=p+1\ \ (p\text{ marked}),\qquad \psi(j)=h+j+1,\qquad \psi(h+j)=j+1\qquad(1\le j\le k).
```

*Proof.* $`\psi_b`$ takes the step out of $`b`$, its partner, and the visit that partner
enters. At a marked position $`p`$ the step out is $`b\to c_p`$; its partner $`c_p\to b`$ is the
second half of position $`p`$ in another row, and enters $`b`$ at position $`p+1`$. At the
bare position $`j`$ the step out is $`b\to b+1`$, paired with a step $`b+1\to b`$ at position
$`h+j`$, which enters $`b`$ at position $`h+j+1`$. At the bare position $`h+j`$ the step out
is $`b\to b-1`$, paired with $`b-1\to b`$ at position $`j`$, entering $`b`$ at position
$`j+1`$. $`\square`$

**Lemma 2.3.** If $`k`$ is even, $`\psi`$ is one cycle. If $`k`$ is odd and at least 3, $`\psi`$
has two cycles; positions $`1`$ and $`2`$ lie in different cycles, and so do positions
$`h+1`$ and $`h+2`$.

*Proof.* If $`k=0`$, $`\psi(p)=p+1`$ for all $`p`$. Let $`k>0`$ and list the bare positions as
$`\beta_0,\dots,\beta_{2k-1}=1,2,\dots,k,\,h+1,\dots,h+k`$. Every marked position is moved
forward by one, so every orbit of $`\psi`$ meets the bare set, and the cycles of $`\psi`$
correspond to the cycles of the first-return map on it. We claim this map is
$`\beta_i\mapsto\beta_{i+k+1}`$ (indices modulo $`2k`$). For $`j<k`$: $`\psi(j)=h+j+1`$ is
bare; it is $`\beta_{k+j}`$ while $`j=\beta_{j-1}`$. Likewise $`\psi(h+j)=j+1=\beta_j`$ while
$`h+j=\beta_{k+j-1}`$. For $`j=k`$: $`\psi(k)=h+k+1`$, and the positions
$`h+k+1,\dots,2h,0`$ are marked (here $`k\le h-1`$ is used), so the orbit next meets the bare
set at $`1=\beta_0=\beta_{(k-1)+k+1-2k}`$. For $`h+k=\beta_{2k-1}`$: $`\psi(h+k)=k+1`$ and the
positions $`k+1,\dots,h`$ are marked, so the next bare position is $`h+1=\beta_k`$. The
translation $`i\mapsto i+k+1`$ of $`\mathbb Z/2k`$ has $`\gcd(k+1,2k)=\gcd(k+1,2)`$ cycles
(any common divisor of $`k+1`$ and $`2k`$ divides $`2(k+1)-2k=2`$). For $`k`$ odd the two cycles
are the even and the odd indices. Positions $`1,2`$ have indices $`0,1`$, and $`h+1,h+2`$
have indices $`k,k+1`$, of different parities. $`\square`$

(The parity here is that of the index $`i`$, not of the position number.)

**The switch, for odd $`k\ge3`$.** Take the matching of residues

```math
(3,4),\ (5,6),\ \dots,\ (m-2,m-1),\ (0,1),
```

which covers every residue except $`2`$. For each matched edge $`(b,b+1)`$ the steps
$`b\to b+1`$ at positions $`1`$ and $`2`$ lie in rows $`b-1`$ and $`b-2`$, and are paired with
the steps $`b+1\to b`$ at positions $`h+1`$ and $`h+2`$, in rows $`b+2`$ and $`b+3`$. Exchange
the partners: pair row $`b-1`$ with row $`b+3`$ and row $`b-2`$ with row $`b+2`$. This is
still a pairing, and rule 1 is untouched, so the system stays admissible.

**Lemma 2.4.** After all switches, for odd $`k\ge3`$, every link is a single cycle except
the link at residue $`2`$, which has two cycles, with rows $`0`$ and $`1`$ in different cycles.

*Proof.* A switch on $`(b,b+1)`$ changes only pairs of steps between $`b`$ and $`b+1`$, so it
changes only the links at $`b`$ and $`b+1`$. At $`b`$ the visits at positions $`1`$ and $`2`$ now
reach positions $`h+3`$ and $`h+2`$ instead of $`h+2`$ and $`h+3`$: the new $`\psi_b`$ is the
old one composed with the transposition of positions $`1`$ and $`2`$. At $`b+1`$, likewise,
positions $`h+1`$ and $`h+2`$ exchange their images. By Lemma 2.3 the exchanged points lie
in different cycles, so in both cases the two cycles merge into one. Every residue other
than $`2`$ lies in exactly one matched edge, and the links at marks are unchanged
(Lemma 2.1). At residue $`2`$ the two cycles of Lemma 2.3 remain; positions $`1`$ and $`2`$
there are the visits in rows $`2-P[1]=1`$ and $`2-P[2]=0`$. $`\square`$

**Summary.** For even $`k`$ (including $`k=0`$), the system is admissible with all links
single cycles. For odd $`k\ge3`$ it is admissible with exactly one split link, at residue
$`2`$, where rows $`0`$ and $`1`$ lie in different cycles.

## 3. The case $`k=1`$, $`m\ge11`$

When $`k=1`$ there is a single bare pair on each edge, so no switch is possible. Here
$`n=m-2`$, $`m\ge11`$, and in this section $`h=(m-3)/2\ge4`$ and $`P=P_h`$. Now the steps at
positions $`0,\dots,h-1`$ have size $`+1`$, those at positions $`h+1,\dots,m-2`$ (there are
$`(m-1)/2\ge5`$ of them) have size $`-1`$, and both jumps (positions $`h`$ and $`m-1`$) have
size $`(m+1)/2`$, a unit since $`2\cdot\frac{m+1}{2}-m=1`$.

**Positions.** Position $`1`$ is bare. The five positions $`h+1+i`$, $`i=0,\dots,4`$, are
*slots* $`0`$ to $`4`$. Every other position (there are $`m-6=n-4`$, among them $`0`$, $`2`$,
$`h`$ and $`m-1`$) is *fixed-marked*, with its own mark $`c_p`$ as in section 2. There are four
more marks $`v_1,v_2,v_3,v_4`$, the *variable marks*; so $`|C|=n`$.

**The word $`T`$.** Let $`T=T_0T_1\cdots T_{m-1}`$ (indices modulo $`m`$) be the cyclic word
whose letters are the following strings of the five digits $`0,\dots,4`$:

```
T  =  31204 14203 13204 14203 42301 12304 43102 (31204 41203)^((m-7)/2)
```

Write $`T_j[i]`$ for the digit in place $`i`$ ($`i=0,\dots,4`$) of $`T_j`$. Each letter is a
permutation of $`01234`$ with $`0`$ in place $`3`$.

**Rows.** Row $`r\in\mathbb Z/m`$ is $`P+r`$ with marks inserted: after $`P[p]+r`$ put $`c_p`$
if $`p`$ is fixed-marked, nothing if $`p=1`$, and, if $`p`$ is slot $`i`$, the following.
Slot $`i`$ of row $`r`$ is the step from $`u=P[h+1+i]+r=r-1-i`$ to $`u-1`$; put $`v_d`$ between
them where $`d=T_{3-u}[i]`$, and nothing if $`d=0`$.

**Lemma 3.1.** (a) Each row contains each symbol exactly once. (b) For each residue $`u`$
the five steps from $`u`$ to $`u-1`$ in slots carry the digits $`T_{3-u}[0],\dots,T_{3-u}[4]`$,
so for each variable mark $`v_d`$ exactly one row contains $`u,v_d,u-1`$, and exactly one row
(the one where $`u`$ is the tail of slot 3) contains the bare step $`u\to u-1`$.

*Proof.* (b) The steps from $`u`$ to $`u-1`$ in slot $`i`$ lie in row $`u+1+i`$, and carry the digit
$`T_{3-u}[i]`$; $`T_{3-u}`$ is a permutation with $`0`$ in place $`3`$. (a) Residues and fixed marks
appear once by construction. In row $`r`$ slot $`i`$ has $`u=r-1-i`$, so its digit is
$`T_{4-r+i}[i]`$, and the five slot digits of row $`r`$ form the *window*
$`T_j[0]\,T_{j+1}[1]\,T_{j+2}[2]\,T_{j+3}[3]\,T_{j+4}[4]`$ with $`j=4-r`$. It suffices that every
window is a permutation of $`01234`$. The tail $`(31204\ 41203)^{(m-7)/2}`$ has even length
$`m-7\ge4`$, so $`T_7,\dots,T_{10}`$ and $`T_{m-4},\dots,T_{m-1}`$ are
$`31204,41203,31204,41203`$ for every $`m\ge11`$. Hence the eleven windows with
$`j=m-4,\dots,m-1,0,\dots,6`$ do not depend on $`m`$; they are, in this order,

```
31204 41203 31204 41203 34201 13204 14302 12304 42103 13204 41203
```

and the remaining windows ($`7\le j\le m-5`$) lie inside the tail and equal $`31204`$ (when
$`T_j=31204`$) or $`41203`$. So the set of windows is
$`\{12304, 13204, 14302, 31204, 34201, 41203, 42103\}`$, all permutations. $`\square`$

**Pairing.** Every step between a residue and a mark occurs exactly once, and so does its
reverse (for fixed marks as in section 2; for variable marks by Lemma 3.1(b)); pair them.
By Lemma 3.1(b), each edge $`\{u-1,u\}`$ carries exactly one bare step $`u\to u-1`$ (slot 3)
and exactly one bare step $`u-1\to u`$ (position 1, in row $`u-2`$); pair them. The system is
admissible, as every $`b\to c`$ is paired with $`c\to b`$.

**Links at marks.** At a fixed mark the link is $`r\mapsto r-d_p`$ as in Lemma 2.1. At $`v_d`$,
let $`\rho(u)`$ be the row containing $`u,v_d,u-1`$; the step $`u\to v_d`$ of $`\rho(u)`$ is
paired with $`v_d\to u`$, which lies in $`\rho(u+1)`$, so the link is
$`\rho(u)\mapsto\rho(u+1)`$. Each row contains $`v_d`$ once (Lemma 3.1(a)), so $`\rho`$ is a
bijection from residues to rows, and the link is one $`m`$-cycle.

**Links at residues.** Fix $`u\in B`$ and label its visits by positions as before. Put
$`x=T_{2-u}`$ and $`y=T_{3-u}`$: the slot steps leaving $`u`$ carry the digits of $`y`$, and the
slot steps from $`u+1`$ to $`u`$ carry those of $`x`$. Write $`x^{-1}(d)`$ for the place of the
digit $`d`$ in $`x`$. Exactly as in Lemma 2.2:

* at a fixed-marked position $`p`$: $`\psi(p)=p+1`$;
* at position $`1`$: the step $`u\to u+1`$ is paired with the bare slot-3 step $`u+1\to u`$, which
  enters $`u`$ at position $`h+5`$;
* at slot $`3`$ (position $`h+4`$): the bare step $`u\to u-1`$ is paired with the step
  $`u-1\to u`$ at position $`1`$, entering $`u`$ at position $`2`$;
* at slot $`i\ne3`$: the step $`u\to v_{y[i]}`$ is paired with $`v_{y[i]}\to u`$, the second half
  of slot $`x^{-1}(y[i])`$ from $`u+1`$, entering $`u`$ at position $`h+2+x^{-1}(y[i])`$.

Call the positions $`h+1,\dots,h+6`$ the *labels* $`0,\dots,5`$ (label $`5`$, position
$`h+6\le m-1`$, is the head of slot 4). The positions that are not labels form two runs of
fixed-marked positions plus position 1, each traversed by $`\psi`$ from a label to a label:
from label $`3`$, $`\psi`$ goes to position $`2`$, then $`3,\dots,h`$, then label $`0`$; from
label $`5`$, through $`h+7,\dots,m-1,0`$ to position $`1`$, then to label $`4`$. So the cycles of
$`\psi_u`$ correspond to the cycles of the first-return map $`\tau_u`$ on the labels:

```math
\tau_u(i)=1+x^{-1}(y[i])\ \ (i=0,1,2,4),\qquad \tau_u(3)=0,\qquad \tau_u(5)=4 .
```

Compare it with the six-point permutation
$`\sigma_{x,y}(i)=1+x^{-1}(y[i])`$ ($`0\le i\le4`$), $`\sigma_{x,y}(5)=0`$. Since $`0`$ is in
place $`3`$ of $`x`$, $`\sigma_{x,y}(3)=4`$; hence $`\tau_u=\sigma_{x,y}\circ(3\;5)`$, which has one
cycle fewer than $`\sigma_{x,y}`$ if $`3`$ and $`5`$ lie in different cycles of $`\sigma_{x,y}`$,
and one more if they lie in the same cycle.

The pairs $`(x,y)=(T_j,T_{j+1})`$ that occur are, by the same sliding argument as in Lemma
3.1, exactly nine, and their cycles under $`\sigma_{x,y}`$ (digits denote labels) are:

```
x      y      cycles of sigma
12304  43102  (05)(1342)
13204  14203  (015)(234)
14203  13204  (015)(234)
14203  42301  (025)(134)
31204  14203  (023415)
31204  41203  (05)(1234)
41203  31204  (05)(1234)
42301  12304  (05)(1234)
43102  31204  (025)(134)
```

Each line is a five-digit computation the reader can redo by hand; the programs in
`scripts/` redo the table and the window list for every odd $`m`$ in their test range. In every
line except $`(31204,14203)`$, the labels $`3`$ and $`5`$ lie in different cycles, so $`\tau_u`$
is a single cycle. The pair $`(31204,14203)`$ occurs only as $`(T_0,T_1)`$, that is at
$`2-u=0`$, $`u=2`$. There $`\sigma=(0\,2\,3\,4\,1\,5)`$ and $`\tau_2`$ has the two cycles
$`(0\,2\,3)`$ and $`(1\,5\,4)`$. Position $`2`$ lies on the run after label $`3`$ and position $`1`$
on the run after label $`5`$, so they are in different cycles; these are the visits of
rows $`2-P[2]=0`$ and $`2-P[1]=1`$.

**Summary.** For $`k=1`$, $`m\ge11`$, the system is admissible with exactly one split link,
at residue $`2`$, where rows $`0`$ and $`1`$ lie in different cycles.

## 4. The two special rows

In both split systems (section 2 with odd $`k\ge3`$, section 3) look at rows $`0`$ and $`1`$.
In both, position $`1`$ is bare and positions $`0`$ and $`m-1`$ are marked. Row $`0`$ is
$`0,c_0,1,2,\dots`$ and ends with $`c_{m-1}`$; row $`1`$ is $`1,c_0,2,3,\dots`$ and also ends with
$`c_{m-1}`$. In **section 5 only**, the digits $`0,\dots,7`$ are *local names* of symbols,
not residues:

```
local 0 = residue 0     local 1 = c_0 (first mark)     local 2 = residue 1
local 3 = residue 2     local 7 = c_(m-1) (closing mark)
local 5, 6 = the last two symbols before 7 in row 0
```

and $`X`$ = row $`0`$, $`Y`$ = row $`1`$. Then, read cyclically,

```
X = 7 0 1 2 3 [4] 5 6          Y = 7 2 1 3 R
```

where $`[4]`$ is the interval of the remaining $`L=s-7`$ symbols of $`X`$ and $`R`$ is the
rest of $`Y`$. For odd $`k`$, $`s=2(m-k)`$ with $`m-k`$ even, so $`s\equiv0\pmod 4`$; for
$`k=1`$, $`s=2m-2\equiv0\pmod4`$. Hence $`L\equiv1\pmod4`$, and $`L\ge5`$ because
$`s\ge12`$. The split symbol is local $`3`$, and $`X`$, $`Y`$ lie in different cycles there.

## 5. One more row

**Relocations.** Let $`O`$ and $`N`$ be systems on the same symbols. A *relocation* is an
injective map $`\lambda`$ from the steps of $`O`$ to the steps of $`N`$ sending each occurrence
of $`u\to v`$ to an occurrence of $`u\to v`$ (possibly in another row), such that
$`\varepsilon_N(\lambda f)=\lambda(\varepsilon_O f)`$ for every step $`f`$ of $`O`$. Steps of $`N`$ outside the image are
*new*; they are paired among themselves. Fix a symbol $`w`$. For every visit $`\nu`$ of $`O`$
at $`w`$, the *chain* of $`\nu`$ starts at the visit of $`N`$ whose step in is
$`\lambda(\mathrm{in}(\nu))`$ and repeatedly applies $`\psi^N_w`$ as long as the current visit's
step out is new; it stops at a visit whose step out is $`\lambda(\mathrm{out}(\nu'))`$ for an
old visit $`\nu'`$. Put $`\beta_w(\nu)=\nu'`$.

**Lemma C.** (a) Chains are well defined and disjoint, and $`\beta_w`$ is a permutation of
the visits of $`O`$ at $`w`$. (b) If the chains contain every visit of $`N`$ at $`w`$, then
$`\psi^N_w`$ has as many cycles as $`\psi^O_w\circ\beta_w`$.

*Proof.* If a visit's step out is new, its partner is new, so the next visit has a new step
in; if the step out is old, the next visit has an old step in. Iterating the permutation
$`\psi^N_w`$ from a visit with an old step in must therefore reach a visit with an old step
out before returning, so chains are finite. A visit with a new step in has its unique
$`\psi^N_w`$-preimage on the same chain, so chains do not merge, and each visit with an old
step out ends exactly one chain (run $`\psi^N_w`$ backwards). The number of chains, of chain
ends and of old visits are equal, so $`\beta_w`$ is a bijection. For (b): the last visit of
the chain of $`\nu`$ has step out $`\lambda(\mathrm{out}(\beta_w \nu))`$, whose partner is
$`\lambda(\mathrm{in}(\psi^O_w\beta_w \nu))`$, the first step of the chain of
$`\psi^O_w\beta_w(\nu)`$. So $`\psi^N_w`$ runs through the chains in the order of
$`\psi^O_w\circ\beta_w`$, and there is no other visit. $`\square`$

If $`\beta_w`$ is the identity, the cycle count at $`w`$ is unchanged. If $`\beta_w`$
exchanges two visits lying in different cycles of $`\psi^O_w`$ and fixes the rest, those two
cycles merge.

**Expanding an interval.** For a list $`A=(a_1,\dots,a_L)`$ of distinct symbols with
$`L\equiv1\pmod4`$, define two orderings of $`A`$ recursively: for $`L=1`$,
$`A_I=A_J=(a_1)`$; for $`L\ge5`$, with $`A'=(a_5,\dots,a_L)`$,

```
in I:   a1 a4 A'_I a2 a3             in J:   a3 a4 a1 a2 A'_J
```

(for one step of the recursion, with $`e`$ standing for $`A'`$: $`a\,b\,c\,d\,e\mapsto a\,d\,e\,b\,c`$
in $`I`$ and $`c\,d\,a\,b\,e`$ in $`J`$). By induction, $`A_I`$ starts with $`a_1`$, $`A_J`$ ends
with $`a_L`$, and the last letter of $`A_I`$ equals the first letter of $`A_J`$; call it
$`\zeta(A)`$ ($`a_3`$ if $`L\ge5`$). The *old* steps $`a_1\to a_2`$, $`a_2\to a_3`$,
$`a_3\to a_4`$, $`a_4\to a_5`$ are assigned to $`J,I,J,I`$ (they occur there: $`a_4`$ is followed
by $`a_5`$, the first letter of $`A'_I`$), the old steps inside $`A'`$ recursively, and the
remaining consecutive pairs are *new*, paired as $`a_1\to a_4`$ (in $`I`$) with $`a_4\to a_1`$
(in $`J`$), $`\zeta(A')\to a_2`$ (in $`I`$) with $`a_2\to\zeta(A')`$ (in $`J`$), and recursively
inside $`A'`$.

**Expansion Lemma.** Suppose $`N`$ contains a row $`I`$ with consecutive entries
$`\alpha,A_I,z`$ and a row $`J`$ with consecutive entries $`z,A_J,\omega`$, the old interval being
$`\alpha,a_1,\dots,a_L,\omega`$ in some row of $`O`$, with $`\alpha\to a_1`$ relocated to $`I`$, $`a_L\to \omega`$ to
$`J`$, the internal old steps relocated as above, the new steps inside paired as above, and
$`\zeta(A)\to z`$ (in $`I`$) paired with $`z\to\zeta(A)`$ (in $`J`$). Then at each $`a_i`$ the chain
of the old visit runs through the visits of $`I`$ and $`J`$ at $`a_i`$ and ends at the old step
out of $`a_i`$, so it contains both new visits at $`a_i`$ and has $`\beta=\mathrm{id}`$.

*Proof.* Induction on $`L`$. For $`L=1`$: the visit of $`I`$ at $`a_1`$ has step in $`\alpha\to a_1`$
and step out $`a_1\to z`$ (new), whose partner $`z\to a_1`$ enters the visit of $`J`$, whose step
out is $`a_1\to\omega`$. For $`L\ge5`$ write $`a,b,c,d=a_1,\dots,a_4`$ and $`e=a_5`$. The chains are

```
at a:  I (in alpha->a, out a->d new)        then J (in d->a,       out a->b old)
at b:  J (in a->b,  out b->zeta(A') new)  then I (in zeta(A')->b, out b->c old)
at c:  I (in b->c,  out c->z new)        then J (in z->c,       out c->d old)
at d:  J (in c->d,  out d->a new)        then I (in a->d,       out d->e old)
```

and the letters of $`A'`$ satisfy the hypothesis with $`\alpha=d`$, $`z=b`$ and the same $`\omega`$, so
the induction hypothesis applies to them. $`\square`$

**The new rows.** Let $`O`$ be one of the two split systems, with $`X`$, $`Y`$, $`[4]`$ and
$`R`$ as in section 4, and $`[4]_I`$, $`[4]_J`$ the orderings just defined. The system $`N`$ has
the $`m-2`$ other rows of $`O`$ unchanged and the three rows

```
new X:  0 1 7 2 5 6 3 [4]_I
new Y:  7 1 2 3 R
W:      7 0 [4]_J 5 2 1 3 6
```

(cyclically; each contains every symbol once). The relocation is the identity on the
other rows and on the steps of $`Y`$ from $`3`$ through $`R`$ to $`7`$ (which stay in
new $`Y`$), and otherwise is given by:

```
old X step:   7->0  0->1  1->2  2->3  3->a1  inside [4]   aL->5  5->6  6->7
goes to:      W     X     Y     Y     X      I=X, J=W     W      X     W
old Y step:   7->2  2->1  1->3
goes to:      X     W     W
```

Here relocation is of occurrences: for instance the old $`X`$ step $`3\to a_1`$ goes to new
$`X`$ even if $`R`$ starts with $`a_1`$, in which case new $`Y`$ also has a step $`3\to a_1`$,
the relocated old $`Y`$ step. The new steps are $`1\to7`$, $`2\to5`$, $`6\to3`$, $`\zeta\to0`$ in new
$`X`$, $`7\to1`$ in new $`Y`$, $`0\to\zeta`$, $`5\to2`$, $`3\to6`$ in $`W`$ (with $`\zeta=\zeta([4])`$),
and those inside the expansion. They are paired as $`1\to7/7\to1`$, $`2\to5/5\to2`$,
$`3\to6/6\to3`$, $`\zeta\to0/0\to\zeta`$, and as in the expansion. One checks directly that
every step of the three new rows is either one of these new steps or exactly one relocated
old step, so $`N`$ is a system with $`m+1`$ rows.

**Lemma D.** $`N`$ is admissible and all its links are single cycles.

*Proof.* Admissibility: every old pair survives under the relocation, still joining the
same two symbols. Links: by Lemma C it suffices to compute the chains at every symbol.
Visits of unchanged rows, and visits of new $`Y`$ inside $`R`$, keep their old steps in and
out, so they are chains of length one with $`\beta=\mathrm{id}`$. At the letters of $`[4]`$ the
Expansion Lemma applies with $`I=`$ new $`X`$, $`\alpha=3`$, $`z=0`$, $`J=W`$, $`\omega=5`$. At the seven
other local symbols the visits of the three new rows are (step in / step out, "old" meaning
a relocated old step, with its old row):

```
new X:  at 0: zeta->0 new / 0->1 old X     at 1: 0->1 old X / 1->7 new
        at 7: 1->7 new / 7->2 old Y        at 2: 7->2 old Y / 2->5 new
        at 5: 2->5 new / 5->6 old X        at 6: 5->6 old X / 6->3 new
        at 3: 6->3 new / 3->a1 old X
new Y:  at 7: (last of R)->7 old Y / 7->1 new     at 1: 7->1 new / 1->2 old X
        at 2: 1->2 old X / 2->3 old X             at 3: 2->3 old X / 3->(first of R) old Y
W:      at 7: 6->7 old X / 7->0 old X      at 0: 7->0 old X / 0->zeta new
        at 5: aL->5 old X / 5->2 new       at 2: 5->2 new / 2->1 old Y
        at 1: 2->1 old Y / 1->3 old Y      at 3: 1->3 old Y / 3->6 new
        at 6: 3->6 new / 6->7 old X
```

Following new steps through their partners gives these chains (rows visited, then the old
row whose step out is reached):

```
symbol   from old X's step in     from old Y's step in
0        W, X   -> X              (Y's visit lies in R)
1        X, Y   -> X              W      -> Y
2        Y      -> X              X, W   -> Y
3        Y      -> Y              W, X   -> X
5        W, X   -> X              (in R)
6        X, W   -> X              (in R)
7        W      -> X              Y, X   -> Y
```

At each of these symbols the chains contain all visits of the three new rows, and
$`\beta=\mathrm{id}`$ except at $`3`$, where $`\beta`$ exchanges the visits of old $`X`$ and old $`Y`$.
Those lie in different cycles of the split link (section 4), so the link at $`3`$ becomes a
single cycle; every other link keeps its single cycle. $`\square`$

The programs in `scripts/` carry out this construction for the systems of sections 2 and 3
and confirm, for every case in their range, that the new system is valid, admissible, has
only single links, and gives an embedding of genus $`W(m+1,m,n)`$.

## 6. Six small maps ($`m=5,7,9`$, $`n=m-2`$)

Section 3 needs $`m\ge11`$. For $`(m,n)=(5,3),(7,5),(9,7)`$ and $`l=m,m+1`$ the file
`scripts/small_cases.json` gives six explicit rotation systems; the vertices are
$`a_0,\dots,a_{l-1}`$, $`b_0,\dots,b_{m-1}`$, $`c_0,\dots,c_{n-1}`$. These maps were found by
GPT-6.3 Astra (by computer searches, according to its notes); here they are
**verified, not derived**. The verification
consists of: (i) the list at every vertex names each vertex of the two other parts exactly
once, so the graph is exactly $`K_{l,m,n}`$; (ii) faces are traced with the rule of section
0, each dart being used once; (iii) the genus is computed from $`V-E+F=2-2g`$. The results:

| $`l`$ | $`m`$ | $`n`$ | $`V`$ | $`E`$ | $`F`$ | $`g`$ | $`W(l,m,n)`$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 5 | 3 | 13 | 55 | 34 | 5 | 5 |
| 6 | 5 | 3 | 14 | 63 | 39 | 6 | 6 |
| 7 | 7 | 5 | 19 | 119 | 76 | 13 | 13 |
| 8 | 7 | 5 | 20 | 131 | 83 | 15 | 15 |
| 9 | 9 | 7 | 25 | 207 | 134 | 25 | 25 |
| 10 | 9 | 7 | 26 | 223 | 143 | 28 | 28 |

By (F1) each gives $`\gamma(K_{l,m,n})\le W(l,m,n)`$ in these six cases.

## 7. Raising the number of rows

**Lemma 7.1.** Let $`m,n`$ be odd and $`s=m+n`$. If $`\gamma(K_{l,m,n})\le W(l,m,n)`$, then
$`\gamma(K_{l+2,m,n})\le W(l+2,m,n)`$.

*Proof.* Apply (F3) to an embedding of $`G=K_{l,m,n}`$ of genus $`W(l,m,n)`$ (one exists,
since $`\gamma(K_{l,m,n})\ge W(l,m,n)`$ by (F2)) with $`v`$ a vertex
of the part of size $`l`$ (degree $`s`$, neighbours all of $`B\cup C`$), and to an embedding of
$`G'=K_{4,s}`$ of genus $`(s-2)/2`$ (F2, $`s`$ even) with $`v'`$ in the part of size $`4`$, whose
neighbours are pairwise non-adjacent. In $`H`$ the three remaining vertices of that part are
joined to every vertex of $`B\cup C`$ and to nothing else, and $`G-v`$ is
$`K_{l-1,m,n}`$; so $`H=K_{l+2,m,n}`$. Finally
$`l(s-2)/4-(l-2)(s-2)/4=(s-2)/2`$ is an integer, so
$`W(l+2,m,n)=W(l,m,n)+(s-2)/2`$. $`\square`$

**Lemma 7.2.** If $`s=m+n\equiv2\pmod4`$ and $`\gamma(K_{l,m,n})\le W(l,m,n)`$, then $`\gamma(K_{l+1,m,n})\le W(l+1,m,n)`$.

*Proof.* The same with $`G'=K_{3,s}`$ of genus $`(s-2)/4`$ (F2), $`v'`$ in the part of size 3:
$`H=K_{l+1,m,n}`$. Since $`(s-2)/4`$ is an integer, $`W(l,m,n)=(l-2)(s-2)/4`$ and
$`W(l,m,n)+(s-2)/4=(l-1)(s-2)/4=W(l+1,m,n)`$. $`\square`$

## 8. Proof of the Theorem

Let $`l\ge m\ge n\ge3`$ with $`m,n`$ odd, $`s=m+n`$, $`k=(m-n)/2`$. By (F2) it suffices to show
$`\gamma(K_{l,m,n})\le W(l,m,n)`$, and by Lemma 7.1 it suffices to do so for $`l=m`$ and
$`l=m+1`$. Note $`s=2(m-k)`$.

* **$`k`$ even** (including $`k=0`$, that is $`m=n`$). Then $`m-k`$ is odd and $`s\equiv2\pmod4`$,
  so $`(m-2)(s-2)/4`$ is an integer. Section 2 gives an admissible system of $`m`$ rows with
  all links single; Lemma A gives $`\gamma(K_{m,m,n})\le(m-2)(s-2)/4=W(m,m,n)`$. Lemma 7.2
  gives $`l=m+1`$.
* **$`k`$ odd, $`k\ge3`$.** Then $`s\equiv0\pmod4`$, $`(m-2)(s-2)\equiv2\pmod4`$ ($`m-2`$ odd,
  $`s-2\equiv2`$). Section 2 gives an admissible system with one split link, and Lemma B gives
  $`\gamma(K_{m,m,n})\le W(m,m,n)`$. Section 5 gives an admissible system of $`m+1`$ rows
  with all links single, and Lemma A gives $`\gamma(K_{m+1,m,n})\le(m-1)(s-2)/4`$, which is
  an integer ($`m-1`$ and $`s-2`$ even) and so equals $`W(m+1,m,n)`$.
* **$`k=1`$, $`m\ge11`$.** Here $`s=2m-2\equiv0\pmod4`$, and the same two steps apply with
  section 3 in place of section 2.
* **$`k=1`$, $`m\in\{5,7,9\}`$.** Section 6. ($`k=1`$, $`m=3`$ would give $`n=1`$.)

In every case $`l=m`$ and $`l=m+1`$ are done, and Lemma 7.1 gives all $`l\ge m`$. $`\square`$

## 9. Literature used

| | Statement | Reference | Status |
|---|---|---|---|
| (F1) | rotation systems give orientable embeddings; Euler's formula | Heffter 1891, Edmonds 1960; Gross–Tucker 1987, Mohar–Thomassen 2001 | textbook |
| (F2) | $`\gamma(K_{p,q})=\lceil(p-2)(q-2)/4\rceil`$ | Ringel 1965 | refereed, textbook |
| (F3) | diamond sum: genus at most the sum | Bouchet 1978; Mohar–Parsons–Pisanski 1985; Kawarabayashi–Stephens–Zha 2004 | refereed (proof included above) |

Nothing else is taken from the literature; in particular the theorem does not use any
earlier result on tripartite graphs.

## 10. A consequence, with published results (not part of the claim)

Combined with two published results, the Theorem gives:

> White's formula $`\gamma(K_{l,m,n})=W(l,m,n)`$ holds for all $`l\ge m\ge n\ge1`$ with
> $`m`$ and $`n`$ both odd.

* $`n\ge3`$: the Theorem.
* $`n=1`$, $`m`$ odd. For $`l=m`$: S. Lv and Y. Chen, Constructing a minimum genus
  embedding of the complete tripartite graph $`K_{n,n,1}`$ for odd $`n`$, Discrete Math. 342
  (2019) 3017–3024. For $`l\ge m+1`$: M. N. Ellingham and D. C. Stephens, The
  orientable genus of some joins of complete graphs with large edgeless graphs, Discrete
  Math. 309 (2009) 1190–1198, Corollary 3.2: if $`G`$ is a simple graph on an even number
  $`p\ge2`$ of vertices and $`q\ge p`$, the join of $`G`$ with $`q`$ isolated vertices has
  the genus of $`K_{q,p}`$. With $`G`$ the star $`K_{m,1}`$ ($`p=m+1`$) and $`q=l`$, the join
  is $`K_{l,m,1}`$ and its genus is $`\lceil(l-2)(m-1)/4\rceil=W(l,m,1)`$.

Of these two papers, Ellingham–Stephens was read here in the authors' preprint of 2005
(the statement quoted is from it) and Lv–Chen only by title and abstract.

**Both smaller parts even: no statement is made here.** With $`G=K_{m,n}`$ the same
Corollary 3.2 gives White's formula for all $`m+n`$ even and $`l\ge m+n`$. For smaller
$`l`$ and $`m,n`$ even we found proofs in print only for special families. Kurauskas
(On the genus of the complete tripartite graph $`K_{n,n,1}`$, Discrete Math. 340 (2017),
arXiv:1612.07888) and Wan's survey (Symmetry 15 (2023) 322) say that the conjecture was
confirmed for three even parts by N. Hartsfield and G. Ringel, Quadrangular embeddings
of the complete even $`k`$-partite graph, Discrete Math. 81 (1990) 19–23. We could not
read that paper, and we do not rely on this: an embedding of $`K_{l,m,n}`$ with all faces
quadrangles has $`F=E/2`$ and therefore genus $`(l-2)(m+n-2)/4+mn/4`$, which is larger than
$`W(l,m,n)`$; and the list of proved cases in Ellingham, Stephens and Zha (J. Combin.
Theory Ser. B 96 (2006), preprint of 2003) does not contain the case of three even parts.
If that case is in fact proved somewhere, then a diamond sum with $`K_{3,m+n}`$, as in
Lemma 7.2, extends it from even $`l`$ to odd $`l`$ (because $`(l-3)(m+n-2)/4`$ is then an
integer), and together with the statement displayed above White's formula would hold
whenever $`m+n`$ is even.

## 11. What is not claimed here

White's conjecture is not proved here. Nothing on this page concerns the cases in which
$`m`$ or $`n`$ is even. GPT-6.3 Astra's work contains arguments for further cases (among
them $`n=1`$, and cases with $`m`$ even and $`n`$ odd); they are not written out on this
page and are not claimed by it.
