# Complete tripartite graphs split into 5-cycles: a written proof

This is the argument behind the Lean proof in this folder, written for a reader.
The machine-checked statement is `Claim` in [`Statement.lean`](Statement.lean);
[`README.md`](README.md) says what it covers and how it was checked. Comments in
the Lean files that mention "PROOF.md, section n" or "test (5)" refer to the
sections and displays of this file.

**Where the argument comes from.** The proof was found by OpenAI's GPT-6.3 Astra
on 11 December 2026, then reviewed and formalised in Lean with Claude (see the
README). This text was written afterwards, from scratch, in the session that
reviewed the proof and put it in Lean. The only
result taken from the literature is Hall's marriage theorem. The tables of
section 5 were found by a computer search; the search is not part of the proof,
because every property of the tables that is used is checked by Lean's kernel.

**Theorem.** Let $`r\le s\le t`$ be positive integers. The complete tripartite
graph $`K_{r,s,t}`$ has a decomposition into 5-cycles (a partition of its edge set
into cycles of length 5) if and only if

1. $`r`$, $`s`$, $`t`$ are all even or all odd,
2. $`5`$ divides $`rs+rt+st`$, and
3. $`t\le 4rs/(r+s)`$.

That the conditions are necessary is a theorem of Mahmoodian and Mirzakhani
(1995); section 1 repeats the short proof. That they are sufficient is their
conjecture, and it is what sections 2 to 7 prove and what Lean checks.

Throughout, $`A`$, $`B`$, $`C`$ are the three parts, with $`r`$, $`s`$, $`t`$ vertices.

## 1. The three kinds of cycle, and the plan

No two vertices of the same part are adjacent, so a 5-cycle has at most two
vertices in each part: it has two vertices in two of the parts and one in the
third. Call that third part the *single part* of the cycle. A cycle whose single
part is $`A`$ has the form $`a\,b\,c\,b'\,c'`$, so it uses one edge between $`A`$ and
$`B`$, one between $`A`$ and $`C`$, and three between $`B`$ and $`C`$; the other two kinds
are the same with the letters exchanged.

Suppose a decomposition exists, with $`x`$, $`y`$, $`z`$ cycles whose single part is
$`A`$, $`B`$, $`C`$. Counting the edges between each pair of parts gives

```math
rs=x+y+3z,\qquad rt=x+3y+z,\qquad st=3x+y+z,
```

and therefore

```math
z=\frac{4rs-t(r+s)}{10},\qquad y=z+\frac{r(t-s)}{2},\qquad x=z+\frac{s(t-r)}{2}.\qquad(1)
```

Necessity follows: every vertex has even degree, and the degrees are $`s+t`$,
$`r+t`$, $`r+s`$, which gives condition 1; the number of edges is $`5(x+y+z)`$, which
gives condition 2; and $`z\ge 0`$ is condition 3.

Conversely, under the three conditions the numbers in (1) are nonnegative
integers. Indeed $`4rs-t(r+s)=5rs-(rs+rt+st)`$ is divisible by 5, it is even
because $`r+s`$ is even, and it is nonnegative by condition 3; and $`t-s`$ and $`t-r`$
are even and nonnegative. From here on $`x`$, $`y`$, $`z`$ always denote the numbers
in (1). They satisfy the three edge equations above.

**The plan.** Cut each part into four *groups* of nearly equal size, twelve groups
in all. Describe a would-be decomposition only by the groups its cycles pass
through; call such a description a *table*. Section 2 shows that a table comes
from a real decomposition as soon as it uses every pair of groups the right number
of times and satisfies one local condition, and that the local condition survives
when tables are added. So it is enough to write the required table as a sum, with
nonnegative whole coefficients, of tables taken from a fixed finite list. Sections
4 to 6 do this whenever a simple test, (5), holds. Section 7 shows that the test
holds for every admissible triple with $`r\ge 100`$, apart from one explicit family.
That family, and one more, are handled directly in section 3, and the finitely
many remaining triples have tables of their own (section 5).

## 2. From groups to vertices

*Setting.* Take a finite set of groups. Each group $`g`$ lies in one of the three
parts and has a *weight* $`n_g\ge 0`$, the number of vertices it is to contain. A
*word* is a cyclic sequence of five different groups in which neighbouring groups
(the last and the first included) lie in different parts. A *table* is a finite
list of words with multiplicities. For groups $`g`$, $`h`$ in different parts, let
$`E(g,h)`$ be the number of times, counted with multiplicity, that $`g`$ and $`h`$ are
neighbours in a word of the table.

A *colouring* for the table gives, for every group $`g`$, a colouring $`\sigma_g`$ of
the other groups with two colours, such that whenever a word passes $`u,g,v`$ (so
$`u`$ and $`v`$ are the two neighbours of $`g`$ in that word), $`\sigma_g(u)\neq\sigma_g(v)`$.
In other words: draw, for each group $`g`$, the graph on the other groups that has
an edge $`uv`$ for every passage $`u,g,v`$; a colouring exists exactly when all these
graphs are bipartite.

**Splitting lemma.** Suppose a table has a colouring and $`E(g,h)=n_g n_h`$ for all
groups $`g`$, $`h`$ in different parts. Then the complete tripartite graph whose
parts have sizes $`\sum_{g\in A}n_g`$, $`\sum_{g\in B}n_g`$, $`\sum_{g\in C}n_g`$ has a
decomposition into 5-cycles.

*Proof.* If every weight is 1, the groups are the vertices, each word is a
5-cycle, and $`E(g,h)=1`$ says that every edge lies in exactly one of them. A group
of weight 0 is a neighbour of nothing, since $`E(g,h)=0`$ for all $`h`$, so it occurs
in no word and can be deleted. It remains to show that a group $`g`$ of weight
$`m\ge 2`$ can be replaced by $`m`$ groups $`g_1,\dots,g_m`$ of weight 1, in the same
part, keeping both hypotheses. Repeating this ends with all weights equal to 1.

Each word contains $`g`$ at most once. For every occurrence of $`g`$ we must decide
which $`g_i`$ takes its place, and the requirement $`E(g_i,u)=n_u`$ says: for every
other group $`u`$, among the occurrences of $`g`$ next to $`u`$, exactly $`n_u`$ go to
each $`g_i`$. Form the multigraph $`H`$ on the other groups with one edge $`uv`$ for
each passage $`u,g,v`$. It is bipartite, by $`\sigma_g`$, and the degree of $`u`$ in
$`H`$ is $`E(g,u)=m\,n_u`$. We need to colour the edges of $`H`$ with $`m`$ colours so
that every $`u`$ meets exactly $`n_u`$ edges of each colour. For this, cut every
vertex $`u`$ of $`H`$ into $`n_u`$ copies and share its edges among them, $`m`$ to each
copy, in any way. The result is a bipartite multigraph in which every vertex has
degree $`m`$. By Hall's theorem it has a perfect matching (a set $`S`$ of vertices on
one side sends $`m|S|`$ edges to its neighbours, which can absorb at most $`m`$ each,
so $`S`$ has at least $`|S|`$ neighbours; and the two sides have the same size).
Removing the matching leaves degree $`m-1`$ everywhere, so the edges split into $`m`$
perfect matchings. Give the edges of the $`i`$-th matching colour $`i`$: each copy of
$`u`$ meets one edge of each colour, so $`u`$ meets $`n_u`$ of each.

Now replace $`g`$ by $`g_i`$ in the passages of colour $`i`$. Words still consist of
five different groups with neighbours in different parts. We have
$`E(g_i,u)=n_u=1\cdot n_u`$, and no other count changes. For the colouring, let
$`\sigma_{g_i}=\sigma_g`$ (the passages through $`g_i`$ are some of those through $`g`$),
and for any other group $`u`$ give every $`g_i`$ the colour that $`g`$ had in
$`\sigma_u`$. A passage $`g_i,u,v`$ was a passage $`g,u,v`$ before, so its two ends
still have different colours; and no passage has the form $`g_i,u,g_j`$, because no
word contained $`g`$ twice. $`\square`$

**Adding tables.** If several tables on the same groups have one colouring in
common, then every sum of them with nonnegative whole coefficients has that
colouring too, and its counts $`E`$ are the same combination of theirs. So the
summands need not describe decompositions themselves: only the total has to
satisfy $`E(g,h)=n_g n_h`$.

*Earlier work.* Lemmas of this kind go back to Hilton's outline Latin squares
(1980), which are the case of triangles, and to the amalgamation method that grew
from them. The edge-colouring step is the theorem on balanced edge colourings of
bipartite multigraphs that goes back to König and de Werra. For 5-cycles, where
the local condition is needed, we did not find the lemma in the literature.

## 3. Two explicit families

From $`s\le t\le 4rs/(r+s)`$ we get $`s(r+s)\le 4rs`$, so $`s\le 3r`$; and if $`s=3r`$
then $`t\le 3r`$, so $`t=3r`$. Thus the triples with $`s=3r`$ are the triples
$`(r,3r,3r)`$. The triples $`(r,r,2r)`$ form the second family; there $`r`$ is even.

Both families are among the cases Mahmoodian and Mirzakhani settled in 1995. Here
they follow from the splitting lemma. $`K_{1,3,3}`$ is decomposed by the three
cycles

```math
A_0\,B_i\,C_i\,B_{i+1}\,C_{i+2}\qquad(i=0,1,2,\ \text{indices modulo }3),
```

and $`K_{2,2,4}`$ by the four cycles

```math
A_0B_0C_0B_1C_2,\qquad A_1B_1C_3B_0C_2,\qquad B_0C_1A_0C_0A_1,\qquad B_1C_1A_1C_3A_0 .
```

Take the vertices of $`K_{1,3,3}`$ as groups of weight $`m`$ and each of the three
cycles $`m^2`$ times. Then $`E(g,h)=m^2=n_gn_h`$ for all groups in different parts.
A colouring exists: at each group the passages form a set of pairwise disjoint
edges (three at $`A_0`$, two at every other vertex), which is a bipartite graph.
The lemma gives a decomposition of $`K_{m,3m,3m}`$. In the same way $`K_{2,2,4}`$
gives $`K_{2m,2m,4m}`$: its passages at each vertex are again pairwise disjoint.

## 4. Group sizes and the target

Write $`r=4a+e_A`$ with $`e_A\in\{-1,0,1,2\}`$, that is $`a=\lfloor (r+1)/4\rfloor`$,
and likewise $`s=4b+e_B`$, $`t=4c+e_C`$. Since $`r`$, $`s`$, $`t`$ have the same parity,
the *pattern* $`e=(e_A,e_B,e_C)`$ lies in $`\{-1,1\}^3`$ or in $`\{0,2\}^3`$: sixteen
patterns. Note $`a\le b\le c`$.

Each part gets four groups, numbered 0 to 3. The weights in part $`A`$ are
$`a+h_A(0),\dots,a+h_A(3)`$, where the vector $`h_A`$ depends on $`e_A`$:

| $`e_A`$ | $`-1`$ | $`0`$ | $`1`$ | $`2`$ |
|---|---|---|---|---|
| $`h_A`$ | $`(-1,0,0,0)`$ | $`(0,0,0,0)`$ | $`(1,0,0,0)`$ | $`(1,1,0,0)`$ |

and the same for $`B`$ and $`C`$. The weights add up to $`r`$, and they are
nonnegative (if $`e_A=-1`$ then $`r\ge 3`$ and $`a\ge 1`$).

The counts $`E`$ of a table on these twelve groups form three blocks of
$`4\times 4`$ numbers, one for each pair of parts. The target is the block of
products: for the $`i`$-th group of part $`I`$ and the $`j`$-th group of part $`J`$,

```math
(d_I+h_I(i))(d_J+h_J(j))=d_Id_J+\bigl[d_Ih_J(j)+d_Jh_I(i)+h_I(i)h_J(j)\bigr],\qquad d=(a,b,c).
```

The bracket carries the variation inside the block; the rest is a constant, fixed
once the sum of the block is known. This suggests the following family of
vectors. For a number $`\lambda`$, a triple $`d=(d_A,d_B,d_C)`$ and a triple
$`q=(q_A,q_B,q_C)`$, let $`D_\lambda(d,q)`$ have, in the block of the parts $`I`$, $`J`$
and in cell $`(i,j)`$, the entry

```math
d_Ih_J(j)+d_Jh_I(i)+\lambda\,h_I(i)h_J(j)+\text{const},\qquad(2)
```

where the constant, one for each block, is chosen so that the sixteen entries of
the block add up to $`q_A+q_B+q_C+2q_K`$, with $`K`$ the third part. (If a table has
$`q_A`$, $`q_B`$, $`q_C`$ words whose single part is $`A`$, $`B`$, $`C`$, these are its block
sums, as in section 1.) Two things are clear from the definition:

* for a fixed pattern, $`D_\lambda(d,q)`$ is linear in $`(\lambda,d,q)`$;
* the target is $`D_1\bigl((a,b,c),(x,y,z)\bigr)`$, because its blocks have the
  form (2) with $`\lambda=1`$ and, by (1), the block sums $`rs`$, $`rt`$, $`st`$.

So we must produce tables, with a common colouring, whose vectors add up to
$`D_1((a,b,c),(x,y,z))`$.

## 5. The finite list of tables

For digits $`i,j,k\in\{0,1,2,3\}`$ put $`d_0=(i,\,i+j,\,i+j+k)`$ and
$`(r',s',t')=4d_0+e`$, and define, with "mod" meaning the least nonnegative
remainder,

```math
\begin{aligned}
w&=\Bigl(5\cdot\frac{4r's'-t'(r'+s')}{2}\Bigr)\bmod 8,\\
v&=24+\Bigl(\bigl(w+\frac{r'(t'-s')}{2}\bigr)\bmod 8\Bigr),\\
u&=96+\bigl((r's'-v-3w)\bmod 16\bigr).
\end{aligned}\qquad(3)
```

(The two halves are whole numbers because $`r'`$, $`s'`$, $`t'`$ have the same parity.
The numbers $`r'`$, $`s'`$, $`t'`$ are only representatives of residues and may be
negative.)

**Finite lemma.** For each of the sixteen patterns there are 72 tables on the
twelve groups, with one colouring common to all of them, whose vectors are:

| Table | $`\lambda`$ | $`d`$ | $`q`$ |
|---|---|---|---|
| $`R_{ijk}`$, for the 64 choices of $`i,j,k`$ | 1 | $`d_0`$ | $`(u,v,w)`$ |
| $`M`$ | 0 | $`(4,4,4)`$ | $`(96,0,0)`$ |
| $`N`$ | 0 | $`(0,4,4)`$ | $`(64,0,0)`$ |
| $`L`$ | 0 | $`(0,0,4)`$ | $`(32,32,0)`$ |
| $`U`$ | 0 | $`(0,0,0)`$ | $`(16,0,0)`$ |
| $`V`$ | 0 | $`(0,0,0)`$ | $`(8,8,0)`$ |
| $`W`$ | 0 | $`(0,0,0)`$ | $`(8,0,8)`$ |
| $`P`$ | 0 | $`(0,0,0)`$ | $`(16,32,0)`$ |
| $`Q`$ | 0 | $`(0,0,0)`$ | $`(16,32,32)`$ |

Moreover, for each of the 551 admissible triples with $`r<100`$ that are outside
the two families of section 3 and fail test (5) of section 6, there is a table,
with the colouring of its pattern, whose counts are exactly the products
$`n_gn_h`$ of its group weights. (The largest $`r`$ among them is 80.)

*Proof.* The $`16\cdot 72+551=1703`$ tables are written out in the files
`Data00.lean` to `Data15.lean`, one file for each pattern, in the encoding of
`Codes.lean`. For each table, Lean's kernel checks that every word consists of
five different groups with neighbours in different parts, that it respects the
colouring of its pattern, and that all 48 counts $`E(g,h)`$ have the stated values.
That the list of 551 triples is complete is the scan in `Small.lean`, also run
inside the kernel. $`\square`$

Nothing else about the tables matters. They were found by a computer search
(integer programming over the words allowed by a chosen colouring).

## 6. Combining the tables

Divide with remainder:

```math
a=4m+i,\qquad b-a=4n+j,\qquad c-b=4\ell+k,\qquad 0\le i,j,k\le 3 .
```

By linearity, $`R_{ijk}+mM+nN+\ell L`$ has $`\lambda=1`$ and
$`d=d_0+m(4,4,4)+n(0,4,4)+\ell(0,0,4)=(a,b,c)`$. What is still missing lies in the
third argument only. In units of eight it is

```math
X=\frac{x-u-96m-64n-32\ell}{8},\qquad Y=\frac{y-v-32\ell}{8},\qquad Z=\frac{z-w}{8}.\qquad(4)
```

*These are whole numbers, $`X+Y+Z`$ is even, and $`Z\ge 0`$.* The numbers $`r'`$, $`s'`$,
$`t'`$ of section 5 are congruent to $`r`$, $`s`$, $`t`$ modulo 16. By (1),
$`5z=(4rs-t(r+s))/2`$, whose residue modulo 8 depends only on $`r,s,t`$ modulo 16;
since $`5\cdot 5\equiv 1`$ modulo 8, this gives $`z\equiv w`$ modulo 8. Then
$`y=z+r(t-s)/2\equiv v`$ modulo 8. Finally $`rs=x+y+3z`$ and the definition of $`u`$
give

```math
(x-u)+(y-v)+3(z-w)\equiv 0 \pmod{16},
```

so $`x\equiv u`$ modulo 8, and dividing by 8 shows that $`X+Y+Z`$ is even. Also
$`z\ge 0`$ and $`w`$ is the least residue of $`z`$, so $`Z\ge 0`$.

**The test.**

```math
Y\ge 0,\qquad 0\le Z\le Y+3,\qquad 2X\ge Y+18.\qquad(5)
```

*If (5) holds, the missing part is a sum of $`U`$, $`V`$, $`W`$, $`P`$, $`Q`$ with
nonnegative whole coefficients.* In units of eight these five tables supply
$`(2,0,0)`$, $`(1,1,0)`$, $`(1,0,1)`$, $`(2,4,0)`$, $`(2,4,4)`$. Take

* $`h=\lfloor\min(Y,Z)/4\rfloor`$ copies of $`Q`$,
* $`p=\lfloor (Y-4h)/4\rfloor`$ copies of $`P`$,
* $`f=Y-4h-4p`$ copies of $`V`$, where $`0\le f\le 3`$,
* $`g=Z-4h`$ copies of $`W`$, where $`0\le g\le 6`$ (if $`Z\le Y`$ then $`g\le 3`$;
  otherwise $`h=\lfloor Y/4\rfloor`$ and $`g\le (Y+3)-(Y-3)`$).

The second and third coordinates are now exact. The first coordinate used is
$`2h+2p+f+g=\tfrac12(Y-f)+f+g\le \tfrac12Y+\tfrac{15}{2}\le X`$. What is left of
the first coordinate is even, because $`X+Y+Z`$ is even and each of the vectors
used has an even coordinate sum. Supply it with copies of $`U`$.

So, when (5) holds, the sum

```math
R_{ijk}+mM+nN+\ell L+(\text{copies of }U,V,W,P,Q)
```

has the vector $`D_1((a,b,c),(x,y,z))`$, which is the target (section 4), and it
has a colouring (section 5 and the remark on adding tables). The splitting lemma
gives the decomposition.

*Example.* For $`(31,47,71)`$ the pattern is $`(-1,-1,-1)`$, $`(a,b,c)=(8,12,18)`$,
and the group weights are $`(7,8,8,8)`$, $`(11,12,12,12)`$, $`(17,18,18,18)`$. Here
$`(x,y,z)=(969,401,29)`$, $`(m,n,\ell)=(2,1,1)`$, $`(i,j,k)=(0,0,2)`$,
$`(u,v,w)=(105,25,5)`$ and $`(X,Y,Z)=(72,43,3)`$. Test (5) holds, and the sum is
$`R_{002}+2M+N+L+10P+3V+3W+23U`$: in all 1399 cycles, covering the 6995 edges.

## 7. The test holds for large triples

Let $`r\ge 100`$ and $`s\ne 3r`$; so $`s\le 3r-2`$. We prove (5).

*First two conditions.* We know $`Z\ge 0`$. By (4),
$`8(Y-Z)=(y-z)-(v-w)-32\ell`$.

If $`t>s`$, then $`t-s\ge 2`$ and $`y-z=r(t-s)/2\ge 50(t-s)`$. Also $`v-w\le 31`$, and
$`4\ell\le c-b=(t-s+e_B-e_C)/4\le (t-s+3)/4`$, so $`32\ell\le 2(t-s)+6`$. Hence
$`8(Y-Z)\ge 48(t-s)-37>0`$, so $`Y\ge Z\ge 0`$.

If $`t=s`$, then $`c=b`$, so $`\ell=0`$ and $`k=0`$; hence $`t'=s'`$, and (3) gives
$`v=w+24`$. Also $`y=z`$. So $`Y=Z-3`$, which is the equality case $`Z=Y+3`$, and it
remains to see $`Y\ge 0`$, that is $`z\ge w+24`$; as $`w\le 7`$, it is enough that
$`z\ge 31`$. Now $`z=s(3r-s)/10`$. If $`s\ge 5r/2`$ then $`z\ge 2s/10\ge r/2\ge 50`$. If
$`s<5r/2`$ then $`3r-s>r/2`$ and $`z>r^2/20\ge 500`$.

*Third condition.* By (4), $`2X\ge Y+18`$ is the same as

```math
x-\frac y2\ \ge\ u-\frac v2+96m+64n+16\ell+72 .
```

On the right, $`u\le 111`$ and $`v\ge 24`$; $`96m\le 24a\le 6(r+1)`$;
$`64n\le 16(b-a)\le 4(s-r+3)`$; and $`16\ell\le 4(c-b)\le t-s+3`$. So the right side
is at most $`192+2r+3s+t`$. On the left, (1) gives

```math
x-\frac y2=\frac{9st-rs-6rt}{20}=\frac{2r^2+8rD+3rF+9DF}{20},\qquad D=s-r,\ F=t-r .
```

In these letters the bound for the right side is $`192+6r+3D+F`$. Since $`r\ge 100`$
we have $`r^2/10\ge 192+6r`$, $`8rD/20\ge 3D`$ and $`3rF/20\ge F`$, and the inequality
follows.

**Conclusion.** Let $`(r,s,t)`$ satisfy the three conditions. If $`s=3r`$, or if
$`r=s`$ and $`t=2r`$, section 3 applies. Otherwise, if test (5) holds, section 6
applies; this covers every $`r\ge 100`$ by section 7. Otherwise $`r<100`$ and the
triple is one of the 551 with a table of their own (section 5), to which the
splitting lemma applies directly. $`\blacksquare`$

## Where each step is in Lean

| Section | Files |
|---|---|
| 1 (necessity) | not in Lean: the statement checked is sufficiency |
| 2 | `Matching.lean` (the balanced edge colouring, from Hall's theorem in Mathlib), `SplitDefs.lean`, `SplitCore.lean`, `SplitList.lean` |
| 3 | `Small.lean` (`family1`, `family2`) |
| 4 | `Defs.lean` (group weights, the vector $`D`$), `Arith.lean` (`wtZ_nonneg`, `wtN_sum`) |
| 5 | `Codes.lean`, `Data00.lean` to `Data15.lean`, `Data.lean`; the scan of $`r<100`$ in `Small.lean` |
| 6 | `Arith.lean` (`table_of_cond5`) |
| 7 | `Arith.lean` (`cond5_of_large`) |
| Conclusion | `Proof.lean` |
