# Integer Heffter array sets of widths three and five: a written proof

**Machine-checked since 18 December 2026.** The theorem of this text (Theorem 1) is also
proved in Lean, with no hypotheses: see [`Statement.lean`](Statement.lean),
[`Proof.lean`](Proof.lean) and the [machine check](README.md#machine-check) on the result's
page. The Lean proof follows sections 3 to 7 of this text and uses the same base records and
patterns. The remark of section 10 on Archdeacon's conjecture is not in Lean. The programs in
[`scripts/`](scripts/) test the construction as it is written here.

**Where the argument comes from.** The proof was found by OpenAI's GPT-6.3 Astra, then
reviewed with Claude. This text was written afterwards, from scratch; the construction and
its data (the sixteen base records and seven patterns of the appendices) are Astra's, the
words, the layout of the data and the programs are new.

**Contents.** 1 Definitions and the theorem · 2 Zero-sum blocks · 3 The shape of the
construction · 4 The base records and the free intervals · 5 Heights at least seven ·
6 Height five · 7 Proof of the theorem · 8 An example · 9 Literature used ·
10 A remark on Archdeacon's conjecture (conditional, not part of the claim) ·
Appendix A: the seven patterns · Appendix B: the sixteen base records.

## 1. Definitions and the theorem

All arrays here are rectangular and have integer entries. A *line* of an array is one of its
rows or one of its columns.

**Definition 1** (integer Heffter array set). Let a, b, c be positive integers. An
*integer Heffter array set* IHS(a, b; c) is a list of c arrays, each with a rows and b
columns and with every cell filled, such that

1. every line of every array sums to 0, and
2. the absolute values of the abc entries, taken over all c arrays together, are exactly
   1, 2, …, abc, each once.

In particular no entry is 0, and of each pair ±x with 1 ≤ x ≤ abc exactly one occurs, once.
This is Definition 1.7 of Pellegrini and Traetta (arXiv:2407.15183) and Definition 1.4 of
Morini and Pellegrini (arXiv:2510.08302). Both papers write the support condition as "{Ω, −Ω}
is a partition of {1, …, 2abc}", the wording used for Heffter arrays modulo 2abc + 1, where −x
stands for 2abc + 1 − x. For integer entries it means what is written here: the absolute values
are 1, …, abc, each once. Every construction in those papers, and their Definition 1.2 of an
integer Heffter array, use this meaning.

If an IHS(a, b; c) exists then abc ≡ 0 or 3 (mod 4): the sum of all entries is 0, so the sum
1 + 2 + … + abc = abc(abc + 1)/2 of their absolute values is even.

**Theorem 1.** Let c ≥ 1 and let m be odd with mkc ≡ 0 or 3 (mod 4). An IHS(m, k; c)
exists

* for k = 3 and every such m ≥ 5, and
* for k = 5 and every such m ≥ 7.

**The problems this answers.** Morini and Pellegrini (arXiv:2510.08302v1, page 3) ask for
(Problem 1) an IHS(m, 3; c) for every c ≥ 1 and every odd m ≥ 3 with gcd(m, 3) = 1 and
mc ≡ 0, 1 (mod 4), and (Problem 2) an IHS(m, 5; c) for every c ≥ 1 and every odd m ≥ 5 with
gcd(m, 5) = 1 and mc ≡ 0, 3 (mod 4). Since 3 ≡ −1 (mod 4), the condition mc ≡ 0, 1 is the
same as 3mc ≡ 0, 3; and since 5 ≡ 1 (mod 4), mc ≡ 0, 3 is the same as 5mc ≡ 0, 3. The
coprimality conditions exclude m = 3 in Problem 1 and m = 5 in Problem 2. So every case of
both problems is a case of Theorem 1. Theorem 1 does not need coprimality: it also gives,
for example, IHS(9, 3; c) and IHS(15, 5; c).

For c = 1 the theorem is not new: an IHS(m, k; 1) is a tight integer Heffter array, and these
exist exactly when mk ≡ 0, 3 (mod 4) (Archdeacon, Boothby and Dinitz, 2017; section 9).

## 2. Zero-sum blocks

A *block* is a filled array whose lines all sum to 0. Its *labels* are the absolute values of
its entries. An IHS(a, b; c) is thus a list of c blocks of size a × b whose labels, together,
are 1, …, abc, each once.

**Lemma 2.1 (stacking).** If A is a block with r rows and B a block with r′ rows, both with
k columns, then the array obtained by writing B under A is a block with r + r′ rows.

*Proof.* Each of its rows is a row of A or of B. Each of its columns is a column of A followed
by a column of B, so its sum is 0 + 0. ∎

**Affine entries.** The data of this proof are blocks whose entries are written as
±(affine expression) in some integer parameters, for example −(x + y + 1) or 14 + 4T. We say
that the line sums of such a block *vanish identically* if every line sum is the zero
polynomial. Then every line sums to 0 for every integer value of the parameters. Whether a
line sum vanishes identically is decided by adding up the coefficients of each parameter and
the constants separately; this is the check that the programs make.

## 3. The shape of the construction

Fix k ∈ {3, 5}, odd m, and c ≥ 1 with mkc ≡ 0, 3 (mod 4), with m ≥ 5 if k = 3 and m ≥ 7 if
k = 5. All blocks below have k columns.

**Case m ≥ 7.** Put h = 7 if m ≡ 3 (mod 4) and h = 9 if m ≡ 1 (mod 4), and p = (m − h)/4, an
integer ≥ 0. By Lemma 2.1 the task reduces to making

> c blocks of height h and pc blocks of height 4 whose labels together are 1, …, mkc, each once,

for then each block of height h, with p of the blocks of height 4 written under it, is a block
of height h + 4p = m. Write

```math
c=b+4q\quad(1\le b\le 4,\ q\ge 0),\qquad pc=e+f\quad(e\in\{0,1\},\ f\text{ even}),
\qquad T=hq+f,\qquad a=0 .
```

The *base* consists of b blocks of height h and e blocks of height 4; the rest, 4q blocks of
height h and f of height 4, has 4qh + 4f = 4T rows.

**Case m = 5** (so k = 3). Here 15c ≡ 3c ≡ 0, 3 (mod 4) means c ≡ 0, 1 (mod 4), so
c ≡ 0, 1, 4 or 5 (mod 8). Write c = b + 8q with b ∈ {1, 4, 5, 8} and q ≥ 0, and put
T = 10q, a = 1, h = 5, p = 0. The base consists of b blocks of height 5; the rest, 8q blocks
of height 5, has 40q = 4T rows.

**Lemma 3.** (a) In the case m ≥ 7 the pair (b, e) is one of those in the table below.

| k | h | hk mod 4 | c mod 4 | possible (b, e) |
|---|---|---|---|---|
| 3 | 7 | 1 | 0 or 3 | (3, 0), (3, 1), (4, 0) |
| 3 | 9 | 3 | 0 or 1 | (1, 0), (1, 1), (4, 0) |
| 5 | 7 | 3 | 0 or 1 | (1, 0), (1, 1), (4, 0) |
| 5 | 9 | 1 | 0 or 3 | (3, 0), (3, 1), (4, 0) |

(b) In both cases, if D is the number of cells of the base, then mkc = D + 4kT.

*Proof.* (a) Since m ≡ h (mod 4), mkc ≡ hkc (mod 4), and hk mod 4 is as in the table. If
hk ≡ 1 the hypothesis says c ≡ 0 or 3; if hk ≡ 3 it says 3c ≡ 0 or 3, that is c ≡ 0 or 1.
So b is 4 or 3 in the first case and 4 or 1 in the second. If b = 4 then c is a multiple of 4,
so pc is even and e = 0. If b is 1 or 3, both values of e occur (e is the parity of p).
(b) For m ≥ 7, D = k(bh + 4e) and
mc = ch + 4pc = (b + 4q)h + 4(e + f) = (bh + 4e) + 4T; multiply by k. For m = 5,
D = 15b and 15c = 15b + 120q = D + 12T, and 4kT = 12T. ∎

So the base has one of sixteen *shapes*: the twelve of the table, written as the width
followed by the heights (for example 3: 7, 7, 7, 4 for k = 3, h = 7, b = 3, e = 1), and the
four shapes 3: 5 (b times) with b = 1, 4, 5, 8. Appendix B gives one *base record* for each.

## 4. The base records and the free intervals

A base record of shape (k; heights) is a list of blocks of these heights and width k whose
entries have the form ±(i + jT), with integers i ≥ 1 and 0 ≤ j ≤ 12; we call i the
*position* and j the *weight* of the entry. Let D be the number of entries of the record and
g_j the number of entries of weight j (so g_0 + … + g_12 = D).

**Lemma 4 (the base records).** For each of the sixteen records of Appendix B, with a = 1 for
the four records of height 5 and a = 0 for the others:

1. the positions of the entries are exactly 1, 2, …, D, each once;
2. the weight is a nondecreasing function of the position;
3. the numbers g_j satisfy

   ```math
   g_1=g_3=0,\qquad g_6=g_0-a,\qquad g_{10}=g_0+1+a,\qquad g_5+g_7=g_2=g_9+g_{11}; \tag{R}
   ```

4. every line sum vanishes identically in T.

*Proof.* This is a finite check on the printed data, made by `scripts/check.py` (test C1).
Property 4 means: in every line, the signed positions add up to 0 and the signed weights add
up to 0. The program also checks that the shapes of the sixteen records are exactly the
sixteen shapes of section 3, and that every shape actually arises for some (m, k, c). ∎

Now fix the record of the shape given by section 3, and put T to the value given there.
Write G_j = g_0 + … + g_j (and G_{−1} = 0). By properties 1 and 2, the entries of weight j are
exactly those with positions G_{j−1} + 1, …, G_j. For j = 1, …, 12 define the *free interval*

```math
I_j=[\,G_{j-1}+(j-1)T+1,\ G_{j-1}+jT\,],
```

an interval of T consecutive integers (empty if T = 0). When k = 5 put also
E = [D + 12T + 1, D + 20T], an interval of 8T integers.

**Lemma 5 (the labels of the base).** Substitute the value of T into the record.

(a) The result is a list of blocks with the heights of the shape. Their labels are
D distinct positive integers, namely the numbers i + w(i)T, where w(i) is the weight of
position i.

(b) These D labels and the twelve free intervals partition [1, D + 12T]. If k = 3 this is
[1, mkc]; if k = 5, the D labels, the twelve free intervals and E partition [1, mkc].

*Proof.* (a) The lines sum to 0 by Lemma 4(4). The map i ↦ i + w(i)T is strictly increasing,
because i is and w(i) does not decrease (Lemma 4(2)); by Lemma 4(1) the positions are
1, …, D, so the labels are distinct, and they are positive.
(b) The labels of weight j form the interval [G_{j−1} + 1 + jT, G_j + jT] (empty if g_j = 0).
Reading upwards from 1: the labels of weight 0 fill [1, G_0]; then I_1 fills the next T
integers; then the labels of weight 1; then I_2; and so on, until I_12 and the labels of
weight 12, which end at G_12 + 12T = D + 12T. Each piece starts right after the previous one
ends. By Lemma 3(b), mkc = D + 12T for k = 3 and mkc = D + 20T for k = 5. ∎

So everything not used by the base is the twelve free intervals, and for k = 5 the interval E.
We now group the free intervals into two *lines of work*:

| line of work | low part | first pair (P, P*) | second pair (Q, Q*) |
|---|---|---|---|
| 1 | I_1 ∪ I_2 | I_6, I_7 | I_10, I_11 |
| 2 | I_3 ∪ I_4 | I_5, I_8 | I_9, I_12 |

and attach to each line of work three numbers:

```math
\text{line 1: } X=g_0,\ \ Y=G_5+6T,\ \ V=G_9+10T;\qquad
\text{line 2: } X=g_0+g_2+2T,\ \ Y=G_4+5T,\ \ V=G_8+9T .
```

**Lemma 6 (the shape of a line of work).** Suppose T ≥ 1. In each line of work,

* the low part is the interval [X + 1, X + 2T];
* P = [Y − T + 1, Y] and Q = [V − T + 1, V], that is, P ends at Y and Q ends at V;
* P* starts at X + Y + 1 − a and Q* starts at X + V + 2 + a.

*Proof.* Each statement is a computation with the definition of I_j and the relations (R).

Line 1. I_1 = [g_0 + 1, g_0 + T] and, since g_1 = 0, I_2 = [G_1 + T + 1, G_1 + 2T] =
[g_0 + T + 1, g_0 + 2T]; together [X + 1, X + 2T]. I_6 ends at G_5 + 6T = Y, and I_10 ends at
G_9 + 10T = V. I_7 starts at G_6 + 6T + 1 = Y + g_6 + 1 = X + Y + 1 − a, because g_6 = g_0 − a.
I_11 starts at G_10 + 10T + 1 = V + g_10 + 1 = X + V + 2 + a, because g_10 = g_0 + 1 + a.

Line 2. Since g_1 = 0, G_2 = g_0 + g_2. I_3 = [G_2 + 2T + 1, G_2 + 3T] and, since g_3 = 0,
I_4 = [G_2 + 3T + 1, G_2 + 4T]; together [X + 1, X + 2T]. I_5 ends at G_4 + 5T = Y and I_9
ends at G_8 + 9T = V. I_8 starts at G_7 + 7T + 1 = Y + (g_5 + g_6 + g_7) + 2T + 1, and
g_5 + g_6 + g_7 = g_2 + g_0 − a by (R), so it starts at X + Y + 1 − a. I_12 starts at
G_11 + 11T + 1 = V + (g_9 + g_10 + g_11) + 2T + 1, and g_9 + g_10 + g_11 = g_2 + g_0 + 1 + a by
(R), so it starts at X + V + 2 + a. ∎

The relations (R) are exactly what makes Lemma 6 true; they are the reason for the choice of
the base records.

## 5. Heights at least seven (a = 0)

In this section m ≥ 7, so a = 0. Fix a line of work, with its numbers X, Y, V. For a *step*
t = 0, 1, …, T − 1 consider the two triples

```math
\bigl(X+1+2t,\ \ Y-t,\ \ X+Y+1+t\bigr),\qquad \bigl(X+2+2t,\ \ V-t,\ \ X+V+2+t\bigr).
```

In each triple the third number is the sum of the first two. As t runs from 0 to T − 1, the
first entries of the two triples run through the odd and the even elements of
[X + 1, X + 2T]; the second entries run down through P and Q (Lemma 6); and the third entries
run up through P* = [X + Y + 1, X + Y + T] and Q* = [X + V + 2, X + V + T + 1]. Hence:

**Lemma 7.** The 6T numbers appearing in the triples of the T steps of a line of work are
distinct, and they are exactly the elements of its low part, P, P*, Q and Q*. ∎

**Segments.** A *segment* is a run of n consecutive steps t = s, s + 1, …, s + n − 1. Its
*parameters* are

```math
x=X+1+2s,\qquad y=Y-s,\qquad u=X+2+2s,\qquad v=V-s,
```

and, when k = 5, a further integer z (chosen below). Its *labels* are the 6n numbers

```math
x+2j,\ \ y-j,\ \ x+y+j,\ \ u+2j,\ \ v-j,\ \ u+v+j\qquad(0\le j<n),
```

which are the entries of its 2n triples, and, when k = 5, also the 4n numbers z + j
(0 ≤ j < 4n). By Lemma 7 these are 6n distinct integers; the 4n numbers z + j are distinct
from them as soon as they lie in E.

**Patterns.** A pattern is a list of blocks whose entries are ±(affine expression in x, y, u,
v, z). Appendix A lists six of them for this section; for k ∈ {3, 5} and n ∈ {2, h} the
pattern S(k, n) is meant for a segment of n steps:

| pattern | segment length n | blocks produced | height of each |
|---|---|---|---|
| S(3, 2) | 2 | 1 | 4 |
| S(5, 2) | 2 | 1 | 4 |
| S(3, 7), S(3, 9) | h | 2 | h |
| S(5, 7), S(5, 9) | h | 2 | h |

S(3, 7) and S(3, 9) are printed as one block in x and y; the pattern consists of that block
and of a second copy of it with u and v in place of x and y.

**Lemma 8 (the patterns).** For each of the six patterns:

1. the blocks have the heights of the table and k columns;
2. the absolute values of the entries, as affine expressions, are exactly the labels of a
   segment of n steps listed above (each one once), including the 4n expressions z + j when
   k = 5;
3. every line sum vanishes identically in x, y, u, v, z.

*Proof.* A finite check on the printed data (`scripts/check.py`, test C2), made with the
entries as affine expressions, so that it holds for all values of the parameters at once. ∎

For instance S(3, 2) is the block

```text
   x        y       -(x+y)
 -(x+2)   -(y-1)     x+y+1
  -u       -v        u+v
   u+2      v-1    -(u+v+1)
```

whose rows sum to 0 because each row is a triple with signs, and whose columns sum to 0
because the first two rows have column sums (−2, 1, 1) and the last two (2, −1, −1). Its first
two rows form the two-row block of Lemma 4.3 of Morini and Pellegrini (arXiv:2510.08302), up
to the order of the columns.

**Consequence.** If a segment of n steps is given its parameters, and (for k = 5) z is chosen
so that z, …, z + 4n − 1 lie in E, then substituting the parameters into S(k, n) gives blocks
whose lines sum to 0 and whose labels are exactly the labels of the segment, each once
(Lemma 8 and the distinctness above).

**Cutting the lines of work.** In each line of work, cut the steps 0, …, T − 1 into f/2
segments of 2 steps followed by q segments of h steps; this uses 2·(f/2) + hq = T steps. For
k = 5, give the segments, taken in order (line 1 first, then line 2), consecutive runs of E:
the first segment gets z = D + 12T + 1, and each next segment starts where the previous one's
4n numbers ended. Two lines with T steps each need 4T + 4T = 8T numbers, which is the length
of E, so E is used up exactly.

Each line of work gives f/2 blocks of height 4 and 2q blocks of height h; the two lines
together give f blocks of height 4 and 4q blocks of height h.

## 6. Height five (a = 1)

In this section m = 5, k = 3, a = 1 and T = 10q. Fix a line of work. Cut its steps into q
*groups* of ten, starting at t = 0, 10, …, T − 10, and give the group starting at t the
parameters x = X + 2t, y = Y − t, v = V − t (note that x is X + 2t here, not X + 1 + 2t).
The *labels* of the group are the sixty numbers

```math
x+1,\dots,x+20;\qquad y-9,\dots,y;\qquad x+y,\dots,x+y+9;\qquad v-9,\dots,v;\qquad x+v+3,\dots,x+v+12 .
```

**Lemma 9.** (a) The groups of a line of work have, together, the labels of its low part,
P, P*, Q and Q*, each exactly once. (b) The pattern F of Appendix A consists of four blocks of
height 5 and width 3; the absolute values of its entries, as affine expressions in x, y, v,
are exactly the sixty labels of a group, each once; and its line sums vanish identically.

*Proof.* (a) With a = 1, Lemma 6 gives: low part [X + 1, X + 2T], P ending at Y, P* starting
at X + Y, Q ending at V, Q* starting at X + V + 3. The group at t takes [X + 2t + 1, X + 2t + 20]
from the low part, [Y − t − 9, Y − t] from P, [X + Y + t, X + Y + t + 9] from P*,
[V − t − 9, V − t] from Q and [X + V + 3 + t, X + V + 12 + t] from Q*. As t runs through
0, 10, …, T − 10 these pieces tile the five intervals. (b) A finite check on the printed data
(`scripts/check.py`, test C2). ∎

So each group gives four blocks of height 5 on exactly its sixty labels, each line of work gives
4q blocks, and the two lines give 8q blocks.

## 7. Proof of Theorem 1

Let k, m, c be as in Theorem 1 and take h, p, b, q, e, f, T, a and the base record as in
sections 3 and 4.

*Case m ≥ 7.* The base record, with T substituted, gives b blocks of height h and e blocks of
height 4 (Lemma 5(a)). The two lines of work give 4q blocks of height h and f blocks of
height 4 (section 5). That makes b + 4q = c blocks of height h and e + f = pc blocks of
height 4, all of width k, with all line sums 0.

Their labels are: the base labels; in each line of work, the labels of its segments, which by
Lemma 7 are exactly its low part, P, P*, Q and Q*; and, when k = 5, the numbers of E. The two
lines of work together contain each of the twelve free intervals once. By Lemma 5(b) these sets
partition [1, mkc], so every number 1, …, mkc is a label exactly once.

Finally write p of the blocks of height 4 under each block of height h, using each block of
height 4 once (pc of them, p for each of the c tall blocks). By Lemma 2.1 the result is c
blocks of size m × k, and their labels are still 1, …, mkc, each once: an IHS(m, k; c).

*Case m = 5.* The base record gives b blocks of height 5 and the two lines of work give 8q more
(section 6), c in all, of width 3. Their labels are the base labels and, by Lemma 9(a), the
twelve free intervals, which by Lemma 5(b) partition [1, 15c] = [1, mkc]. This is an
IHS(5, 3; c).

If T = 0 the base alone is the set. ∎

## 8. An example

Take m = 7, k = 5, c = 5 (175 ≡ 3 mod 4). Then h = 7, p = 0, b = 1, q = 1, e = f = 0, T = 7,
and the base record is the one of shape 5: 7, with D = 35 and
(g_0, …, g_12) = (0, 0, 3, 0, 11, 3, 0, 0, 6, 2, 1, 1, 8). With T = 7 its labels are 15–17,
32–42, 50–52, 74–79, 87, 88, 96, 104 and 112–119, and the free intervals are

| I_1 | I_2 | I_3 | I_4 | I_5 | I_6 | I_7 | I_8 | I_9 | I_10 | I_11 | I_12 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1–7 | 8–14 | 18–24 | 25–31 | 43–49 | 53–59 | 60–66 | 67–73 | 80–86 | 89–95 | 97–103 | 105–111 |

with E = [120, 175]. Line 1 has (X, Y, V) = (0, 59, 95): low part 1–14, P = 53–59 ending at
Y, P* = 60–66 starting at X + Y + 1, Q = 89–95 ending at V, Q* = 97–103 starting at
X + V + 2. Line 2 has (X, Y, V) = (17, 49, 86): low part 18–31, P = 43–49, P* = 67–73
starting at 67 = X + Y + 1, Q = 80–86, Q* = 105–111 starting at 105 = X + V + 2. Each line is
one segment of seven steps; S(5, 7) with (x, y, u, v, z) = (1, 59, 2, 95, 120) on line 1 and
(18, 49, 19, 86, 148) on line 2 gives two blocks of size 7 × 5 each. With the base block that
makes five blocks of size 7 × 5 on the labels 1, …, 175. (`python3 scripts/construct.py 7 5 5`
prints them.)

## 9. Literature used

**For Theorem 1: none.** The proof above is complete in itself; it uses only the data of the
appendices, which the reader can check by hand or with `scripts/check.py`.

Two earlier results are mentioned for credit only and are not used:

* the case c = 1 of Theorem 1 is a case of the theorem of D. S. Archdeacon, T. Boothby and
  J. H. Dinitz, "Tight Heffter arrays exist for all possible values", J. Combin. Des. 25 (2017)
  (refereed): a tight integer Heffter array H(m, n) exists if and only if m, n ≥ 3 and
  mn ≡ 0, 3 (mod 4);
* the two-row block inside the pattern S(3, 2) is Lemma 4.3 of F. Morini and M. A. Pellegrini,
  "An update on the existence of integer Heffter arrays", arXiv:2510.08302v1 (2025), up to the
  order of the columns.

**For the remark of section 10** (not part of the claim), the following are used. Status as
found on 12 December 2026.

| reference | statement used | refereed? |
|---|---|---|
| [MP22] F. Morini, M. A. Pellegrini, "Rectangular Heffter arrays: a reduction theorem", Discrete Math. 345 (2022) 113073; arXiv:2107.08857 (v3 read) | Theorem 1.4 (gcd(s, k) > 1, four classes) and Theorem 1.5 (s ≡ 0 mod 4, k ≠ 5 odd) | yes |
| [PT] M. A. Pellegrini, T. Traetta, "Toward a solution of Archdeacon's conjecture on integer Heffter arrays", J. Combin. Des. 33 (2025) 310–323; arXiv:2407.15183 (v1 read; numbering as in v1) | Theorem 1.8 (IHS(m, n; c) for odd m, n ≥ 7 with mnc ≡ 0, 3 mod 4) | yes |
| [MP25] F. Morini, M. A. Pellegrini, "An update on the existence of integer Heffter arrays", arXiv:2510.08302v1 (October 2025) | Theorem A (gcd(s, k) ≡ 1 mod 4, ≥ 5, Nk ≡ 0 mod 4), and Lemmas 4.1 and 4.2 (IHS(4, 5; c) for every c ≥ 1) | **no**: a preprint; no journal version was found |
| [A15] D. S. Archdeacon, "Heffter arrays and biembedding graphs on surfaces", Electron. J. Combin. 22 (2015) #P1.74; arXiv:1412.0949 | the statement of Conjecture 6.3 only | yes |

The elementary facts used there (transposing, placing blocks on a diagonal, stacking two
blocks) are proved in section 10.

## 10. A remark on Archdeacon's conjecture (conditional; not part of the claim)

This section is **not** part of what this proof claims. It explains why Theorem 1 was asked
for, and what it gives together with the results listed in section 9, one of which has not
been refereed.

**Definition 2** (integer Heffter array; [MP22, Definition 1.2]). Let M, N, s, k be positive
integers. An *integer Heffter array* H(M, N; s, k) is an M × N array, some of whose cells are
empty and the others filled with integers, such that every row has s filled cells, every
column has k filled cells, every line sums to 0, and the absolute values of the filled cells
are exactly 1, …, Nk, each once. (There are Ms = Nk filled cells.)

**The integer clause of Archdeacon's Conjecture 6.3**, in the form in which [MP22,
Conjecture 1.3], [PT] and [MP25] state it: if 3 ≤ s ≤ N, 3 ≤ k ≤ M, Ms = Nk and
Nk ≡ 0, 3 (mod 4), then an integer H(M, N; s, k) exists. ([A15] prints the bounds as
3 ≤ s ≤ m, 3 ≤ t ≤ n; the later papers state them as here, with s bounded by the number of
columns, which is what his own example H(6, 12; 8, 4), with s = 8 and m = 6, requires. Conjecture 6.3 has two other clauses, about Heffter arrays
modulo 2nk + 1 and about shiftable arrays; nothing is said about them here.)

**Claim (conditional).** Assume Theorem 1 and the results of section 9, including the
unrefereed [MP25] Theorem A and Lemmas 4.1–4.2. Then an integer H(M, N; s, k) exists if and
only if 3 ≤ s ≤ N, 3 ≤ k ≤ M, Ms = Nk and Nk ≡ 0, 3 (mod 4).

*Necessity* (elementary). Counting filled cells by rows and by columns gives Ms = Nk. A line
with one filled cell has a nonzero sum, and a line with two filled cells of different absolute
values cannot sum to 0, so s, k ≥ 3; clearly s ≤ N and k ≤ M. The sum 1 + … + Nk must be even,
as in section 1, which is Nk ≡ 0, 3 (mod 4).

*Sufficiency.* Three elementary facts:

* (F1) *Transposing.* The transpose of an integer H(M, N; s, k) is an integer H(N, M; k, s), and
  the hypotheses are symmetric under (M, N, s, k) ↦ (N, M, k, s), because Ms = Nk. Likewise the
  transposes of the arrays of an IHS(a, b; c) form an IHS(b, a; c).
* (F2) *Diagonal.* If M = ck and N = cs and an IHS(k, s; c) exists, then writing its c arrays
  (each k × s) down the diagonal of an M × N array, and leaving all other cells empty, gives an
  integer H(M, N; s, k): each row meets one array in s cells, each column meets one array in k
  cells, and the labels are 1, …, cks = Nk.
* (F3) *Stacking pairs.* If an IHS(a, b; 2c) exists, then writing its arrays 2i − 1 and 2i one
  above the other (i = 1, …, c) gives an IHS(2a, b; c), by Lemma 2.1. (This is [PT] Lemma 4.2
  with e = 2, up to transposition.)

Now let M, N, s, k satisfy the conditions, and put d = gcd(s, k).

*d > 1.* If d ≡ 0 (mod 4), or d ≡ 1 (mod 4) and Nk ≡ 3, or d ≡ 2 (mod 4), or d ≡ 3 (mod 4),
[MP22] Theorem 1.4 gives the array. (When d ≡ 2 (mod 4), s and k are even, so Nk is even and
the hypothesis Nk ≡ 0, 3 forces Nk ≡ 0, which is what Theorem 1.4 asks in that class.) The class
left over is d ≡ 1 (mod 4), d > 1 (so d ≥ 5) and Nk ≡ 0 (mod 4), which is [MP25] Theorem A.

*d = 1.* From Ms = Nk and gcd(s, k) = 1, k divides M; put c = M/k, so that M = ck and N = cs.
As s and k are coprime they are not both even; by (F1) we may assume k is odd. By (F1) and (F2) it suffices to
find an IHS(s, k; c), or directly the array.

* *4 divides s.* If k ≠ 5, [MP22] Theorem 1.5 gives the array. If k = 5, [MP25] Lemmas 4.1 and
  4.2 give an IHS(4, 5; c′) for every c′ ≥ 1; taking c′ = cs/4 and writing the arrays under one
  another in groups of s/4 (Lemma 2.1) gives an IHS(s, 5; c).
* *s odd.* Then s and k are odd, coprime and at least 3, so s ≠ k. If both are at least 7,
  [PT] Theorem 1.8 gives an IHS(s, k; c), since skc = Nk ≡ 0, 3 (mod 4). Otherwise let
  r = min(s, k) ∈ {3, 5} and R = max(s, k); R is odd and coprime to r, so R ≥ 5 if r = 3 and
  R ≥ 7 if r = 5, and Rrc = Nk ≡ 0, 3 (mod 4). Theorem 1 with width r and height R gives an
  IHS(R, r; c), and by (F1) an IHS(s, k; c).
* *s ≡ 2 (mod 4).* Then s′ = s/2 is odd, s′ ≥ 3 (as s ≥ 6), and gcd(s′, k) = 1. The
  previous case, applied to s′, k and 2c blocks (note s′k·2c = skc ≡ 0, 3 mod 4), gives an
  IHS(s′, k; 2c), and (F3) turns it into an IHS(s, k; c).

This covers every case. ∎ (conditional)

**What this rests on.** Every case with gcd(s, k) = 1 in which the smaller of the two odd
numbers involved is 3 or 5 uses Theorem 1; Morini and Pellegrini state in [MP25] that these are
the only cases left open by the earlier work, and that solving their Problems 1 and 2 would
complete the proof. The reduction also uses two results that are in a preprint only:
[MP25] Theorem A (the class d ≡ 1 mod 4, d ≥ 5, Nk ≡ 0 mod 4) and [MP25] Lemmas 4.1 and 4.2 (the
coprime case k = 5, 4 | s). The reviewers of this proof checked both: the arrays of Lemmas 4.1
and 4.2 were read from the preprint's source and verified for every c (their line sums are
identically 0 and their labels are exactly 1, …, 20c), and the proof of Theorem A was read line
by line and found correct, with one step that the preprint only sketches written out, and was
tested by building and checking all 4,128 arrays of its class with M, N ≤ 150 that are not
tight (the tight ones are covered by Archdeacon, Boothby and Dinitz). That is a check by the
reviewers, not a refereed publication. So the remark is: *Theorem 1, together with the
published literature and the preprint arXiv:2510.08302 of Morini and Pellegrini, gives the
integer clause of Archdeacon's Conjecture 6.3.* `scripts/reduction.py` checks that the case
analysis above leaves no admissible (M, N, s, k) with M, N ≤ 150 uncovered, and builds and
tests every array in that range that it obtains from Theorem 1.

## Appendix A: the seven patterns

Entries are written ±(affine expression); `-(x+y)` means −(x + y). Blocks of one pattern are
separated by a blank line. S(3, 7) and S(3, 9) are used twice: as printed, and with u, v in
place of x, y (section 5). F is the pattern of section 6, in the parameters x, y, v.

#### Pattern S(3, 2)

```text
          x          y     -(x+y)
     -(x+2)     -(y-1)      x+y+1
         -u         -v        u+v
        u+2        v-1   -(u+v+1)
```

#### Pattern S(5, 2)

```text
      z+7      y-1   -(x+y)   -(z+6)        x
   -(z+4)       -y    x+y+1      z+5   -(x+2)
   -(z+3)   -(u+v)      z+1        v      u+2
        z    u+v+1   -(z+2)   -(v-1)       -u
```

#### Pattern S(3, 7)

```text
          x          y     -(x+y)
        y-1        x+2   -(x+y+1)
        y-2   -(x+y+2)        x+4
   -(x+y+3)        y-3        x+6
     -(y-4)      x+y+4     -(x+8)
    -(x+10)     -(y-5)      x+y+5
       x+12   -(x+y+6)        y-6
```

#### Pattern S(3, 9)

```text
          x          y     -(x+y)
        x+2        y-1   -(x+y+1)
     -(x+4)     -(y-2)      x+y+2
     -(x+6)     -(y-3)      x+y+3
        y-4        x+8   -(x+y+4)
        y-5   -(x+y+5)       x+10
   -(x+y+6)        y-6       x+12
     -(y-7)      x+y+7    -(x+14)
       x+16   -(x+y+8)        y-8
```

#### Pattern S(5, 7)

```text
        x+2        y-5   -(x+y+1)        z+9     -(z+5)
        y-4   -(x+y+3)       z+10    -(z+11)        x+8
   -(x+y+4)        z+8    -(z+12)       x+10        y-2
       z+14     -(z+6)        x+4        y-6   -(x+y+6)
     -(z+7)       x+12        y-3   -(x+y+5)        z+3
        y-1          x        z+2     -(z+1)     -(x+y)
         -y     -(x+6)         -z        z+4      x+y+2

        u+2        v-4   -(u+v+2)       z+21    -(z+17)
          v   -(u+v+4)       z+20    -(z+24)        u+8
   -(u+v+6)       z+25    -(z+27)       u+10        v-2
       z+13    -(z+23)       u+12        v-1   -(u+v+1)
    -(z+15)        u+4        v-6   -(u+v+5)       z+22
        u+6        v-3     -(u+v)    -(z+19)       z+16
         -u     -(v-5)      u+v+3       z+18    -(z+26)
```

#### Pattern S(5, 9)

```text
       x+10        y-5   -(x+y+1)        z+8    -(z+12)
        y-8   -(x+y+8)       z+18    -(z+14)       x+12
   -(x+y+7)        z+6     -(z+3)        x+8        y-4
        z+4     -(z+1)        x+6        y-6   -(x+y+3)
    -(z+15)       x+14          y   -(x+y+6)        z+7
       z+16        y-3    -(z+10)   -(x+y+5)        x+2
     -(z+5)     -(y-1)        z+2      x+y+2         -x
        y-2   -(x+y+4)        x+4       z+13    -(z+11)
     -(y-7)        x+y    -(x+16)         -z        z+9

          u        v-1   -(u+v+3)       z+35    -(z+31)
        v-5     -(u+v)       z+25    -(z+34)       u+14
   -(u+v+5)       z+23    -(z+27)       u+16        v-7
       z+24    -(z+20)       u+10        v-8   -(u+v+6)
    -(z+28)        u+2        v-3   -(u+v+4)       z+33
       u+12    -(z+32)   -(u+v+2)       z+26        v-4
     -(u+4)       z+30      u+v+1    -(z+29)     -(v-2)
          v    -(z+19)       z+21        u+6   -(u+v+8)
     -(v-6)       z+17    -(z+22)     -(u+8)      u+v+7
```

#### Pattern F

```text
         x+9         y-5    -(x+y+4)
         y-6    -(x+y+8)        x+14
    -(x+y+5)        x+12         y-7
        x+19   -(x+v+10)         v-9
     -(x+17)      x+v+11      -(v-6)

        x+4        y-3   -(x+y+1)
          v   -(x+v+3)        x+3
   -(x+v+6)        x+7        v-1
       x+10   -(x+y+6)        y-4
     -(x+8)      x+v+5     -(v-3)

         x+2           y    -(x+y+2)
         y-9    -(x+y+9)        x+18
    -(x+y+7)        x+15         y-8
        x+20         v-8   -(x+v+12)
      -(x+6)      -(v-2)       x+v+4

        x+1        y-1     -(x+y)
        v-4   -(x+v+7)       x+11
   -(x+v+8)       x+13        v-5
       x+16        v-7   -(x+v+9)
     -(x+5)     -(y-2)      x+y+3
```

## Appendix B: the sixteen base records

Entries are ±(i + jT) with position i and weight j (an entry without T has weight 0). For each
record the line gives the width k, the heights, D and the group sizes (g_0, …, g_12); blocks
are separated by a blank line.

#### Record B1: k = 3, heights 5; D = 15; g = (1, 0, 2, 0, 3, 0, 0, 2, 1, 1, 3, 1, 1)

```text
   -(14+11T)        6+4T        8+7T
     -(7+7T)     -(3+2T)       10+9T
      15+12T   -(13+10T)     -(2+2T)
     -(5+4T)        9+8T     -(4+4T)
      11+10T           1   -(12+10T)
```

#### Record B2: k = 3, heights 5, 5, 5, 5; D = 60; g = (1, 0, 3, 0, 23, 3, 0, 0, 14, 3, 3, 0, 10)

```text
     -(6+4T)           1        5+4T
       36+8T   -(57+12T)       21+4T
      51+12T     -(2+2T)   -(49+10T)
    -(44+8T)      48+10T     -(4+2T)
    -(37+8T)       10+4T       27+4T

   -(53+12T)        3+2T      50+10T
       19+4T   -(59+12T)       40+8T
       17+4T       28+5T    -(45+9T)
       47+9T    -(18+4T)    -(29+5T)
    -(30+5T)       46+9T    -(16+4T)

    -(31+8T)        7+4T       24+4T
       22+4T    -(35+8T)       13+4T
        8+4T       25+4T    -(33+8T)
   -(54+12T)       15+4T       39+8T
      55+12T    -(12+4T)    -(43+8T)

   -(32+8T)       9+4T      23+4T
     52+12T   -(11+4T)   -(41+8T)
     60+12T   -(34+8T)   -(26+4T)
   -(38+8T)   -(20+4T)     58+12T
   -(42+8T)     56+12T   -(14+4T)
```

#### Record B3: k = 3, heights 5, 5, 5, 5, 5; D = 75; g = (1, 0, 3, 0, 32, 0, 0, 3, 21, 0, 3, 3, 9)

```text
     -(6+4T)           1        5+4T
       16+4T       55+8T   -(71+12T)
        2+2T   -(61+10T)       59+8T
        3+2T   -(63+10T)       60+8T
    -(15+4T)      68+12T    -(53+8T)

   -(62+10T)        4+2T       58+8T
    -(14+4T)       44+8T    -(30+4T)
      64+11T    -(37+7T)    -(27+4T)
       38+7T       28+4T   -(66+11T)
    -(26+4T)    -(39+7T)      65+11T

    -(40+8T)        7+4T       33+4T
   -(72+12T)       22+4T       50+8T
        8+4T       34+4T    -(42+8T)
       35+4T    -(45+8T)       10+4T
      69+12T    -(18+4T)    -(51+8T)

    -(41+8T)        9+4T       32+4T
   -(70+12T)       24+4T       46+8T
       47+8T    -(11+4T)    -(36+4T)
       12+4T    -(43+8T)       31+4T
       52+8T       21+4T   -(73+12T)

   -(67+12T)       13+4T       54+8T
       17+4T       57+8T   -(74+12T)
       56+8T   -(75+12T)       19+4T
    -(29+4T)    -(20+4T)       49+8T
       23+4T       25+4T    -(48+8T)
```

#### Record B4: k = 3, heights 5, 5, 5, 5, 5, 5, 5, 5; D = 120; g = (1, 0, 4, 0, 51, 2, 0, 2, 34, 2, 3, 2, 19)

```text
      -(6+4T)         2+2T         4+2T
         8+4T        55+4T     -(63+8T)
      -(3+2T)       97+10T     -(94+8T)
     -(58+5T)     -(38+4T)        96+9T
        59+7T   -(116+12T)        57+5T

    -(99+10T)            1       98+10T
        77+8T     -(42+4T)     -(35+4T)
        95+9T   -(100+11T)         5+2T
   -(101+11T)        60+7T        41+4T
        28+4T        81+8T   -(109+12T)

   -(61+8T)       7+4T      54+4T
   -(87+8T)    105+12T   -(18+4T)
      62+8T    -(9+4T)   -(53+4T)
    102+12T   -(11+4T)   -(91+8T)
   -(16+4T)   -(92+8T)    108+12T

   -(66+8T)      10+4T      56+4T
   -(80+8T)    110+12T   -(30+4T)
      64+8T   -(12+4T)   -(52+4T)
    106+12T   -(20+4T)   -(86+8T)
   -(24+4T)   -(88+8T)    112+12T

   -(103+12T)        13+4T        90+8T
     -(82+8T)      115+12T     -(33+4T)
        65+8T     -(14+4T)     -(51+4T)
        50+4T     -(67+8T)        17+4T
        70+8T     -(47+4T)     -(23+4T)

   -(104+12T)        15+4T        89+8T
        32+4T   -(111+12T)        79+8T
        68+8T     -(19+4T)     -(49+4T)
     -(21+4T)        69+8T     -(48+4T)
        25+4T        46+4T     -(71+8T)

   -(107+12T)        22+4T        85+8T
        40+4T   -(118+12T)        78+8T
        26+4T        93+8T   -(119+12T)
     -(34+4T)      117+12T     -(83+8T)
        75+8T   -(114+12T)        39+4T

     -(72+8T)        27+4T        45+4T
        73+8T     -(29+4T)     -(44+4T)
     -(74+8T)        31+4T        43+4T
        36+4T        84+8T   -(120+12T)
        37+4T   -(113+12T)        76+8T
```

#### Record B5: k = 3, heights 7, 7, 7; D = 63; g = (0, 0, 3, 0, 26, 0, 0, 3, 17, 0, 1, 3, 10)

```text
   -(57+12T)       15+4T       42+8T
       38+8T    -(14+4T)    -(24+4T)
    -(34+8T)        7+4T       27+4T
    -(36+8T)       10+4T       26+4T
      55+12T    -(11+4T)    -(44+8T)
        5+4T       28+4T    -(33+8T)
       29+4T    -(35+8T)        6+4T

   -(52+11T)       20+4T       32+7T
      61+12T    -(45+8T)    -(16+4T)
   -(63+12T)       23+4T       40+8T
   -(58+12T)       39+8T       19+4T
      60+12T    -(17+4T)    -(43+8T)
       30+7T   -(51+11T)       21+4T
       22+4T       31+7T   -(53+11T)

   -(59+12T)       18+4T       41+8T
     -(9+4T)    -(47+8T)      56+12T
      50+10T     -(2+2T)    -(48+8T)
        1+2T        3+2T     -(4+4T)
       12+4T       25+4T    -(37+8T)
     -(8+4T)    -(46+8T)      54+12T
       13+4T       49+8T   -(62+12T)
```

#### Record B6: k = 3, heights 7, 7, 7, 4; D = 75; g = (0, 0, 4, 0, 31, 2, 0, 2, 20, 2, 1, 2, 11)

```text
     -(5+4T)        1+2T        4+2T
        3+2T       59+8T   -(62+10T)
    -(42+8T)        7+4T       35+4T
    -(60+9T)       23+4T       37+5T
      63+11T     -(2+2T)    -(61+9T)
       11+4T    -(43+8T)       32+4T
       30+4T    -(45+8T)       15+4T

   -(74+12T)       36+5T       38+7T
       25+4T       39+7T   -(64+11T)
   -(66+12T)       12+4T       54+8T
    -(44+8T)       13+4T       31+4T
      69+12T    -(14+4T)    -(55+8T)
      68+12T    -(16+4T)    -(52+8T)
       22+4T   -(70+12T)       48+8T

   -(75+12T)       17+4T       58+8T
    -(18+4T)    -(28+4T)       46+8T
       19+4T       53+8T   -(72+12T)
       49+8T    -(20+4T)    -(29+4T)
       51+8T    -(24+4T)    -(27+4T)
       21+4T   -(71+12T)       50+8T
    -(47+8T)      73+12T    -(26+4T)

    -(41+8T)        8+4T       33+4T
       10+4T   -(67+12T)       57+8T
       40+8T     -(6+4T)    -(34+4T)
     -(9+4T)      65+12T    -(56+8T)
```

#### Record B7: k = 3, heights 7, 7, 7, 7; D = 84; g = (0, 0, 4, 0, 35, 3, 0, 1, 22, 3, 1, 1, 14)

```text
   -(72+12T)        9+4T       63+8T
       62+8T   -(76+12T)       14+4T
    -(56+8T)       25+4T       31+4T
   -(74+12T)       10+4T       64+8T
      78+12T    -(20+4T)    -(58+8T)
       16+4T       59+8T   -(75+12T)
       46+8T     -(7+4T)    -(39+4T)

   -(77+12T)       23+4T       54+8T
       51+8T    -(19+4T)    -(32+4T)
    -(49+8T)       15+4T       34+4T
   -(82+12T)       30+4T       52+8T
       26+4T       29+4T    -(55+8T)
       48+8T    -(13+4T)    -(35+4T)
      83+12T    -(65+8T)    -(18+4T)

   -(71+12T)        2+2T      69+10T
    -(33+4T)       50+8T    -(17+4T)
    -(45+8T)        8+4T       37+4T
      70+11T     -(3+2T)    -(67+9T)
      73+12T    -(12+4T)    -(61+8T)
       66+9T    -(24+4T)    -(42+5T)
    -(60+8T)    -(21+4T)      81+12T

    -(44+8T)        6+4T       38+4T
       57+8T       22+4T   -(79+12T)
        4+2T     -(5+4T)        1+2T
    -(40+5T)    -(28+4T)       68+9T
    -(47+8T)       36+4T       11+4T
       43+7T   -(84+12T)       41+5T
       27+4T       53+8T   -(80+12T)
```

#### Record B8: k = 3, heights 9; D = 27; g = (0, 0, 3, 0, 8, 3, 0, 0, 4, 3, 1, 0, 5)

```text
     -(4+4T)        1+2T        3+2T
      22+10T   -(24+12T)        2+2T
        7+4T       12+5T    -(19+9T)
    -(13+5T)       21+9T     -(8+4T)
    -(20+9T)        6+4T       14+5T
   -(23+12T)        5+4T       18+8T
      25+12T    -(16+8T)     -(9+4T)
       17+8T       10+4T   -(27+12T)
    -(11+4T)    -(15+8T)      26+12T
```

#### Record B9: k = 3, heights 9, 4; D = 39; g = (0, 0, 3, 0, 14, 3, 0, 0, 8, 3, 1, 0, 7)

```text
    -(23+8T)        6+4T       17+4T
      33+12T     -(7+4T)    -(26+8T)
       27+8T   -(35+12T)        8+4T
    -(11+4T)       29+9T    -(18+5T)
    -(31+9T)       12+4T       19+5T
       30+9T    -(20+5T)    -(10+4T)
   -(38+12T)       13+4T       25+8T
       28+8T   -(37+12T)        9+4T
    -(15+4T)      39+12T    -(24+8T)

   -(34+12T)        2+2T      32+10T
       14+4T       22+8T   -(36+12T)
        4+4T     -(3+2T)     -(1+2T)
       16+4T    -(21+8T)        5+4T
```

#### Record B10: k = 3, heights 9, 9, 9, 9; D = 108; g = (0, 0, 5, 0, 49, 2, 0, 3, 30, 2, 1, 3, 13)

```text
      -(6+4T)         1+2T         5+2T
        79+8T        23+4T   -(102+12T)
     -(65+8T)        16+4T        49+4T
     -(75+8T)        37+4T        38+4T
     -(56+5T)        90+9T     -(34+4T)
      106+12T     -(29+4T)     -(77+8T)
         9+4T     -(61+8T)        52+4T
     -(47+4T)     -(20+4T)        67+8T
        55+5T     -(57+7T)         2+2T

   -(104+12T)        28+4T        76+8T
   -(108+12T)        89+8T        19+4T
    -(96+12T)        10+4T        86+8T
     -(60+8T)         7+4T        53+4T
       98+12T     -(11+4T)     -(87+8T)
        25+4T   -(103+12T)        78+8T
        71+8T     -(31+4T)     -(40+4T)
        73+8T        32+4T   -(105+12T)
      101+12T     -(21+4T)     -(80+8T)

   -(100+12T)        15+4T        85+8T
        48+4T     -(66+8T)        18+4T
     -(74+8T)        30+4T        44+4T
        69+8T     -(24+4T)     -(45+4T)
        41+4T        42+4T     -(83+8T)
     -(33+4T)        72+8T     -(39+4T)
     -(62+8T)         8+4T        54+4T
       97+12T     -(13+4T)     -(84+8T)
        14+4T     -(64+8T)        50+4T

     -(63+8T)        12+4T        51+4T
     -(70+8T)        43+4T        27+4T
    -(93+11T)        35+4T        58+7T
        91+9T    -(94+11T)         3+2T
       92+10T      -(4+2T)     -(88+8T)
       99+12T     -(82+8T)     -(17+4T)
     -(36+4T)     -(59+7T)       95+11T
     -(46+4T)        68+8T     -(22+4T)
        26+4T        81+8T   -(107+12T)
```

#### Record B11: k = 5, heights 7; D = 35; g = (0, 0, 3, 0, 11, 3, 0, 0, 6, 2, 1, 1, 8)

```text
      32+12T       15+5T    -(13+4T)    -(10+4T)    -(24+9T)
        5+4T    -(23+8T)     -(8+4T)      30+12T     -(4+4T)
     -(2+2T)   -(27+11T)       20+8T    -(17+5T)      26+10T
     -(3+2T)     -(1+2T)        6+4T      33+12T   -(35+12T)
    -(11+4T)      29+12T     -(9+4T)       16+5T    -(25+9T)
    -(14+4T)       19+8T    -(18+8T)    -(21+8T)      34+12T
     -(7+4T)    -(12+4T)       22+8T   -(31+12T)      28+12T
```

#### Record B12: k = 5, heights 7, 4; D = 55; g = (0, 0, 3, 0, 16, 1, 0, 2, 10, 1, 1, 2, 19)

```text
      42+12T       11+4T    -(12+4T)    -(20+5T)    -(21+7T)
      44+12T    -(22+7T)       10+4T   -(35+11T)        3+2T
     -(7+4T)      36+11T   -(34+10T)      38+12T    -(33+9T)
    -(18+4T)    -(14+4T)      48+12T       27+8T   -(43+12T)
    -(19+4T)    -(30+8T)     -(2+2T)      50+12T        1+2T
    -(17+4T)      47+12T   -(55+12T)    -(29+8T)      54+12T
    -(25+8T)    -(28+8T)      45+12T    -(31+8T)      39+12T

   -(46+12T)        9+4T     -(5+4T)       16+4T       26+8T
      37+12T     -(4+4T)        6+4T    -(15+4T)    -(24+8T)
       32+8T        8+4T      52+12T   -(41+12T)   -(51+12T)
    -(23+8T)    -(13+4T)   -(53+12T)      40+12T      49+12T
```

#### Record B13: k = 5, heights 7, 7, 7, 7; D = 140; g = (0, 0, 4, 0, 58, 2, 0, 2, 28, 1, 1, 3, 41)

```text
      100+12T      104+12T     -(68+8T)     -(67+8T)     -(69+8T)
         5+4T     -(17+4T)      -(1+2T)    -(96+10T)      109+12T
      -(2+2T)     -(95+9T)   -(103+12T)       98+11T      102+12T
      -(4+2T)        63+5T      101+12T     -(94+8T)     -(66+7T)
      -(6+4T)     -(32+4T)       99+11T     -(64+5T)         3+2T
     -(62+4T)        70+8T   -(125+12T)      131+12T     -(14+4T)
     -(31+4T)     -(93+8T)       97+11T        92+8T     -(65+7T)

         7+4T        71+8T   -(105+12T)        35+4T      -(8+4T)
        72+8T   -(106+12T)         9+4T     -(11+4T)        36+4T
   -(107+12T)        10+4T     -(12+4T)        18+4T        91+8T
        13+4T     -(15+4T)        34+4T        89+8T   -(121+12T)
     -(16+4T)        20+4T        87+8T   -(110+12T)        19+4T
   -(108+12T)        42+4T   -(124+12T)      117+12T        73+8T
      139+12T     -(22+4T)      111+12T   -(138+12T)     -(90+8T)

        21+4T        74+8T   -(112+12T)        40+4T     -(23+4T)
        84+8T   -(113+12T)        24+4T     -(25+4T)        30+4T
   -(114+12T)        26+4T     -(27+4T)        29+4T        86+8T
        28+4T     -(33+4T)        47+4T        85+8T   -(127+12T)
     -(39+4T)        38+4T        77+8T   -(122+12T)        46+4T
   -(115+12T)        49+4T      120+12T   -(130+12T)        76+8T
      135+12T     -(41+4T)   -(129+12T)      123+12T     -(88+8T)

        43+4T        78+8T   -(116+12T)        45+4T     -(50+4T)
        80+8T   -(118+12T)        52+4T     -(51+4T)        37+4T
   -(119+12T)        44+4T     -(60+4T)        56+4T        79+8T
        48+4T     -(61+4T)        58+4T        81+8T   -(126+12T)
     -(54+4T)        53+4T        75+8T   -(133+12T)        59+4T
   -(132+12T)   -(136+12T)      128+12T        57+4T        83+8T
      134+12T      140+12T   -(137+12T)     -(55+4T)     -(82+8T)
```

#### Record B14: k = 5, heights 9, 9, 9; D = 135; g = (0, 0, 4, 0, 55, 1, 0, 3, 26, 2, 1, 2, 41)

```text
        72+8T        68+8T      -(1+2T)      -(4+2T)   -(135+12T)
        30+4T   -(103+12T)   -(125+12T)      111+12T        87+8T
        22+4T        57+4T     -(70+8T)        73+8T     -(82+8T)
        12+4T      115+12T        58+4T    -(94+11T)     -(91+9T)
        46+4T      105+12T        56+4T   -(132+12T)     -(75+8T)
      -(3+2T)   -(119+12T)       92+10T     -(63+7T)       93+11T
      -(2+2T)   -(128+12T)      102+12T     -(62+7T)        90+9T
     -(76+8T)   -(104+12T)        17+4T      110+12T        53+4T
   -(101+12T)      109+12T   -(129+12T)        61+7T        60+5T

        21+4T        86+8T   -(118+12T)        43+4T     -(32+4T)
        81+8T   -(114+12T)        25+4T     -(28+4T)        36+4T
   -(112+12T)        47+4T     -(38+4T)        23+4T        80+8T
        39+4T     -(52+4T)        45+4T        88+8T   -(120+12T)
     -(44+4T)        48+4T        85+8T   -(126+12T)        37+4T
        54+4T        83+8T   -(131+12T)   -(127+12T)      121+12T
     -(40+4T)     -(84+8T)      130+12T      117+12T   -(123+12T)
        79+8T        35+4T   -(122+12T)        34+4T     -(26+4T)
     -(78+8T)     -(49+4T)      124+12T     -(24+4T)        27+4T

         7+4T        69+8T    -(98+12T)        33+4T     -(11+4T)
        74+8T    -(95+12T)        29+4T     -(13+4T)         5+4T
   -(100+12T)        18+4T     -(16+4T)         9+4T        89+8T
        51+4T     -(50+4T)        55+4T        77+8T   -(133+12T)
     -(15+4T)        14+4T        67+8T   -(108+12T)        42+4T
   -(134+12T)        59+4T        64+8T        19+4T      -(8+4T)
      107+12T     -(31+4T)     -(66+8T)     -(20+4T)        10+4T
      116+12T    -(97+12T)         6+4T    -(96+12T)        71+8T
   -(106+12T)      113+12T     -(41+4T)       99+12T     -(65+8T)
```

#### Record B15: k = 5, heights 9, 9, 9, 4; D = 155; g = (0, 0, 4, 0, 67, 1, 0, 3, 30, 2, 1, 2, 45)

```text
        76+8T        77+8T      -(1+2T)      -(2+2T)   -(150+12T)
         5+4T   -(111+12T)   -(112+12T)      113+12T       105+8T
         6+4T        47+4T     -(78+8T)       104+8T     -(79+8T)
        43+4T      115+12T        57+4T   -(109+11T)    -(106+9T)
        71+4T      152+12T        17+4T   -(151+12T)     -(89+8T)
      -(3+2T)   -(140+12T)      108+10T     -(75+7T)      110+11T
      -(4+2T)   -(145+12T)      116+12T     -(74+7T)       107+9T
     -(80+8T)   -(117+12T)        46+4T      121+12T        30+4T
   -(114+12T)      122+12T   -(153+12T)        73+7T        72+5T

         7+4T        81+8T   -(118+12T)        38+4T      -(8+4T)
        82+8T   -(119+12T)         9+4T     -(11+4T)        39+4T
   -(120+12T)        10+4T     -(12+4T)        19+4T       103+8T
        13+4T     -(14+4T)        22+4T       102+8T   -(123+12T)
     -(15+4T)        16+4T        83+8T   -(124+12T)        40+4T
        18+4T   -(125+12T)     -(20+4T)        28+4T        99+8T
     -(23+4T)      126+12T        34+4T     -(36+4T)    -(101+8T)
     -(24+4T)        50+4T   -(131+12T)        84+8T        21+4T
        62+4T     -(25+4T)      133+12T    -(100+8T)     -(70+4T)

        26+4T        85+8T   -(127+12T)        45+4T     -(29+4T)
        86+8T   -(128+12T)        27+4T     -(33+4T)        48+4T
   -(129+12T)        31+4T     -(32+4T)        35+4T        95+8T
        37+4T     -(41+4T)        44+4T        96+8T   -(136+12T)
     -(49+4T)        51+4T        90+8T   -(134+12T)        42+4T
      142+12T   -(132+12T)        56+4T   -(154+12T)        88+8T
   -(130+12T)      135+12T     -(53+4T)      146+12T     -(98+8T)
        69+4T        54+4T   -(144+12T)     -(66+4T)        87+8T
     -(52+4T)     -(55+4T)      139+12T        65+4T     -(97+8T)

        67+4T     -(63+4T)        92+8T        59+4T   -(155+12T)
     -(64+4T)        68+4T     -(93+8T)     -(58+4T)      147+12T
        91+8T   -(148+12T)        61+4T      137+12T   -(141+12T)
     -(94+8T)      143+12T     -(60+4T)   -(138+12T)      149+12T
```

#### Record B16: k = 5, heights 9, 9, 9, 9; D = 180; g = (0, 0, 4, 0, 74, 1, 0, 3, 39, 2, 1, 2, 54)

```text
        83+8T        84+8T      -(1+2T)      -(2+2T)   -(164+12T)
         5+4T   -(127+12T)   -(128+12T)      129+12T       121+8T
         6+4T        45+4T     -(86+8T)       120+8T     -(85+8T)
        52+4T      133+12T        63+4T   -(125+11T)    -(123+9T)
        78+4T      179+12T        10+4T   -(174+12T)     -(93+8T)
      -(4+2T)   -(165+12T)      124+10T     -(81+7T)      126+11T
      -(3+2T)   -(168+12T)      131+12T     -(82+7T)       122+9T
     -(87+8T)   -(132+12T)        67+4T      135+12T        17+4T
   -(130+12T)      151+12T   -(180+12T)        80+7T        79+5T

         7+4T        88+8T   -(134+12T)        47+4T      -(8+4T)
        89+8T   -(136+12T)         9+4T     -(11+4T)        49+4T
   -(137+12T)        12+4T     -(13+4T)        19+4T       119+8T
        14+4T     -(15+4T)        21+4T       118+8T   -(138+12T)
     -(16+4T)        18+4T        90+8T   -(140+12T)        48+4T
   -(139+12T)        20+4T      158+12T       117+8T   -(156+12T)
      157+12T     -(23+4T)   -(160+12T)    -(115+8T)      141+12T
       116+8T        64+4T   -(142+12T)     -(60+4T)        22+4T
     -(91+8T)     -(28+4T)      171+12T        25+4T     -(77+4T)

        24+4T        92+8T   -(143+12T)        53+4T     -(26+4T)
        94+8T   -(144+12T)        27+4T     -(31+4T)        54+4T
   -(145+12T)        29+4T     -(30+4T)        32+4T       114+8T
        33+4T     -(34+4T)        35+4T       112+8T   -(146+12T)
     -(36+4T)        37+4T        95+8T   -(147+12T)        51+4T
   -(148+12T)      152+12T        97+8T        71+4T   -(172+12T)
      162+12T   -(149+12T)     -(98+8T)     -(68+4T)      153+12T
   -(159+12T)       113+8T        72+4T   -(176+12T)      150+12T
      175+12T     -(96+8T)     -(55+4T)      154+12T   -(178+12T)

        38+4T        99+8T   -(155+12T)        57+4T     -(39+4T)
       100+8T   -(161+12T)        40+4T     -(41+4T)        62+4T
   -(163+12T)        42+4T     -(43+4T)        56+4T       108+8T
        76+4T     -(58+4T)        44+4T       111+8T   -(173+12T)
     -(50+4T)        66+4T       105+8T   -(167+12T)        46+4T
       106+8T   -(169+12T)        65+4T     -(75+4T)        73+4T
    -(103+8T)      170+12T     -(59+4T)        61+4T     -(69+4T)
        70+4T   -(166+12T)    -(107+8T)       102+8T       101+8T
     -(74+4T)      177+12T       110+8T    -(104+8T)    -(109+8T)
```
