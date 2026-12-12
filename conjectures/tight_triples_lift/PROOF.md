# Two steps for tight Hamilton decompositions of triples: from m to 2m and from t to 7t

**Status.** This file proves two statements on paper. They are **not machine-checked**.
What Lean checks in this folder is a different, finite statement: a decomposition exists
for every admissible order from 5 to 64 ([`Statement.lean`](Statement.lean)). The two
steps here carry that to infinitely many larger orders. They are not in Lean because a
formal proof would have to handle cyclic orders of arbitrary length, their windows across
the end, and the passage between several ways of indexing them; that is a separate
project. The program [`scripts/check_steps.py`](scripts/check_steps.py) builds both
constructions as written here and tests them on orders up to 539.

The proof was found by OpenAI's GPT-6.3 Astra. This text was written afresh during the
review with Claude, which read the original argument line by line; the layout and the
wording are new, the constructions and the tables are the original ones.

## 1. Definitions and statements

Fix n ≥ 5 points. A *cyclic order* lists all n points once, in a circle. Its *windows*
are its n sets of three cyclically consecutive points. A *tight Hamilton decomposition*
is a set of cyclic orders such that every set of three points is a window of exactly one
of them, at exactly one position. Write **H(n)** for "there is one on n points". Counting
windows, H(n) needs n to divide C(n, 3), which for n ≥ 5 means that 3 does not divide n,
and then the number of orders is (n − 1)(n − 2)/6.

**Theorem A (doubling).** If m ≥ 5 and H(m) holds, then H(2m) holds.

**Theorem B (sevenfold step).** If t ≥ 5 is odd and H(t) holds, then H(7t) holds.

**Corollary.** H(n) holds for every n ≥ 5 not divisible by 3 of the form n = 2^a · 7^b · r
with r ≤ 61, where r is the part of n prime to 14.

*Proof of the corollary from A, B and the Lean theorem.* If r ≥ 5, then H(r) is in the
Lean range; apply B b times (the order stays odd and at least 5) and then A a times. If
r = 1 and b ≥ 1, start from H(7), apply B b − 1 times and A a times. If r = 1 and b = 0,
then n = 2^a ≥ 8; start from H(8) and apply A a − 3 times. The value r = 3 is excluded. ∎

The cases m = 5 of Theorem A and t = 5 of Theorem B are H(10) and H(35), which are in
the Lean range. H(6) does not exist. So from here on **m ≥ 7 and t ≥ 7**.

**Taken from the literature:** nothing. The decomposition of a complete graph on an odd
number of points into Hamilton cycles used in Section 4 is Walecki's classical
construction; it is proved again there, in the form needed.

In both theorems every old point g is replaced by a *group* of new points (g, x): x in
{0, 1} for doubling, x in the field F_7 for the sevenfold step. A set of three new points
lies on three, two or one groups. Section 2 handles three groups for both theorems;
Sections 3 and 4 handle the rest.

## 2. Triples on three different groups

Let m ≥ 7 with 3 ∤ m, and write m = 3u + 4v with v = m mod 3, so v is 1 or 2 and
u = (m − 4v)/3 ≥ 0. Give the positions 0, …, m − 1 of a cyclic order of length m the
*digits* w_0, …, w_{m−1} obtained by writing the block 0 1 2 3 v times and then the block
0 1 2 u times.

**Lemma 1.** Any three cyclically consecutive digits are distinct.

*Proof.* Inside and across the blocks, and around the end, the triples of consecutive
digits are 012, 123, 230, 301, 120 and 201 only. ∎

Let an old decomposition on m points be given, and let g_0, …, g_{m−1} be one of its
orders.

* **Two labels.** Read the digits 0, 1, 2, 3 as the four vectors of the plane F_2². For
  each vector a of that plane form the new order that runs through the old order twice,
  *lap* l = 0 and then lap l = 1, putting at position i of lap l the point
  (g_i, l + a·w_i), where a·w is the dot product. That is four new orders for each old
  one.
* **Seven labels.** Read the digits in F_7. For each pair (a, b) in F_7² form the new
  order that runs through the old order seven times, laps l = 0, …, 6, putting at
  position i of lap l the point (g_i, l + a·w_i + b·w_i²). That is 49 new orders for each
  old one.

**Lemma 2.** Each of these is a cyclic order of all new points. All its windows lie on
three different groups. Together, over all old orders, they contain every set of three
new points on three different groups exactly once.

*Proof.* At a fixed position i the labels over the laps are l + (a constant), so each
point of the group of g_i occurs once. A window covers three cyclically consecutive
positions of the old order, hence three different groups; this is also true where one lap
ends and the next begins, and where the last lap returns to lap 0.

Take three new points on three different groups. The three groups are a window of
exactly one old order at exactly one position i, in the order g_i, g_{i+1}, g_{i+2}
(indices modulo m). A window of a new order on these groups starts at position i of some
lap l; the lap number of its second or third point is l + 1 if that point lies past the
end of the lap, and this is also right from the last lap to lap 0 because lap numbers
are added modulo 2, respectively 7. Subtract 1 from the labels of the points past the end.
The window is the given triple exactly when the corrected labels are the values of
x ↦ l + a·x (two labels) or x ↦ l + a·x + b·x² (seven labels) at the three digits
w_i, w_{i+1}, w_{i+2}. By Lemma 1 these digits are distinct. Three distinct points of
F_2² are affinely independent, so exactly one affine function takes prescribed values on
them; three distinct elements of F_7 determine exactly one polynomial of degree at most
2. So there is exactly one (l, a), respectively (l, a, b): the triple is a window of
exactly one new order, once. ∎

## 3. Doubling: a whole pair and one more point

Here the groups are pairs. A set of three new points not on three groups is a whole
pair together with one point of another pair; there are 2m(m − 1) of them.

Put q = m − 1 and name the old points ∞ and the residues modulo q. Let

    x_{2i} = i,   x_{2i+1} = −1 − i   (mod q),

for the indices 0, …, q − 1. This is the zigzag 0, −1, 1, −2, 2, …; it lists every
residue once. Let b_j = 0 for all j if q is even, and b_j = j mod 2 if q is odd. For each
residue s form the cyclic order

    (∞,0), (∞,1), then for j = 0, …, q − 1: (x_j + s, b_j), (x_j + s, 1 − b_j).

These are q orders of all 2m points. Call the pair at index j *slot* j.

**Lemma 3.** These q orders contain every set "a whole pair and one point of another
pair" exactly once.

*Proof.* The orders have 2m·q = 2m(m − 1) windows, the number of sets to cover, so it is
enough to find every set at least once. Where a pair P is followed by a pair Q, the two
windows across the boundary are: P with the first listed point of Q, and Q with the last
listed point of P.

*Both pairs finite.* For 1 ≤ i < q the step from slot i − 1 to slot i is
D_i = x_i − x_{i−1} = (−1)^i · i. Fix a residue y, to supply the single point. Over the q
orders, y stands in each slot once. When y is in slot i − 1, the boundary to slot i gives
the pair y + D_i with the last listed point of y, which has bit 1 − b_{i−1}. When y is in
slot i, the boundary from slot i − 1 gives the pair y − D_i with the first listed point
of y, which has bit b_i. So the single points of y are paired with

    (displacement D_i, bit 1 − b_{i−1})   and   (displacement −D_i, bit b_i),   1 ≤ i < q,

and we must see every non-zero displacement with both bits.

If q is even, all b are 0, and i ↦ D_i is a permutation of the non-zero residues (it
fixes the even ones and negates the odd ones). So every displacement occurs once in the
first family, with bit 1, and once in the second, with bit 0.

If q is odd, 1 − b_{i−1} = b_i = i mod 2, and D_{q−i} = D_i while i and q − i have
different parity. So in each family every value that occurs, occurs twice, with both
bits. The values D_1, …, D_{(q−1)/2} are ±1, ±2, …, one sign each, so the first family
has exactly one of each pair {d, −d} and the second family has the other.

*One of the pairs is ∞.* Slots 0 and q − 1 are the neighbours of ∞, and b_0 = b_{q−1} = 0
in both cases. The boundary from ∞ to slot 0 gives the pair ∞ with the point
(x_0 + s, 0) and the pair x_0 + s with (∞, 1). The boundary from slot q − 1 to ∞ gives
the pair x_{q−1} + s with (∞, 0) and the pair ∞ with the point (x_{q−1} + s, 1). As s
runs over the residues this is every finite pair with both points of ∞, and the pair ∞
with both points of every finite pair. ∎

**Proof of Theorem A.** Take the orders of Lemma 2 (two labels) and of Lemma 3. Every set
of three new points is a window exactly once. (Count: 4(m − 1)(m − 2)/6 + (m − 1) =
(2m − 1)(2m − 2)/6.) ∎

## 4. The sevenfold step: one or two groups

Now the groups have seven points, labelled by F_7, and t = 2k + 1 ≥ 7 is odd. What is
left after Lemma 2 are the sets of three points inside one group and those on exactly
two groups.

### 4.1 Rings

Name the groups ∞ and the residues modulo 2k, and use the zigzag of Section 3 with
q = 2k. For b = 0, …, k − 1 the *ring* b is the cyclic order of groups

    ∞, x_0 + b, x_1 + b, …, x_{2k−1} + b.

**Lemma 4 (Walecki).** Every pair of groups is adjacent in exactly one ring.

*Proof.* The neighbours of ∞ in ring b are b and b + k, and these are all residues as b
varies. Two consecutive finite groups of ring b have sum 2b − 1 (k of the steps) or 2b
(the other k − 1). There are exactly k pairs of residues with a given odd sum, and
exactly k − 1 pairs of distinct residues with a given even sum, and the steps of one ring
are different pairs; so ring b contains all pairs with sum 2b − 1 or 2b. Every residue is
2b − 1 or 2b for exactly one b. ∎

Index the places of a ring by the integers modulo t, in the direction written. A set of
three points on exactly two groups belongs to the ring in which the two groups are
adjacent, and its *anchor* is the place of the first of the two in that direction (rings
have length at least 7, so this is well defined). Ring 0 is called *special* and also
takes the sets inside one group, anchored at the place of that group.

### 4.2 The walk and the orders

Let f(i) = min(i, t + 7 − i) mod 7 for 0 ≤ i ≤ t. Going from i to i + 1 it rises by 1 for
the first (t + 7)/2 steps and falls by 1 for the remaining (t − 7)/2, and f(t) = f(0). So
f is a function on the places of a ring whose every step, the closing one included, is
+1 or −1 in F_7.

A *row* consists of a permutation p_0 … p_6 of the labels, heights h_0, …, h_6, an
advance d (1 or 2) and a slope s (0, 1 or −1). A row and a shift c in F_7 give the cyclic
order made of blocks u = 0, …, t − 1, block u listing for j = 0, …, 6

    the point with label p_j + s·f(i) + c in the group at place i = d·u + h_j (mod t).

Since d is prime to t, for each j the place i runs over the ring once; and at one place
the seven labels are p shifted by a constant. So this is a cyclic order of all 7t points.

The tables (a dash is the height −1; "±1" means the row is used with slope 1 and with
slope −1):

    ordinary ring          labels    heights   advance  slope   shifts
                           0543261   0-0-001      1      ±1     all seven
                           0213645   0--0011      2      ±1     all seven
                           0546312   0-00-00      1       0     all seven
                           0613524   0--0011      2       0     all seven

    special ring           0135462   0-00-00      1      ±1     all seven
                           0613425   0--0-00      1      ±1     all seven
                           0416253   0-00000      1       0     all seven
                           0246531   0-0-000      1       0     all seven
                           1234560   0-0-000      1       0     only c = 0
                           4560123   0-0-000      1       0     only c = 0
                           5601234   0-00011      2       0     only c = 0
                           2345601   0-00111      2       0     only c = 0
                           0123456   0-00000      1       0     only c = 0

That is 42 orders on an ordinary ring and 47 on the special ring.

### 4.3 The same finite list at every place

Extend the heights of a row by h_7 = d + h_0 and h_8 = d + h_1 and repeat p with period
7. The window that starts at slot j of block u consists of the slots j, j + 1, j + 2
(slots 7 and 8 being slots 0 and 1 of the next block, also from the last block to the
first, because d·t ≡ 0). Let M be the smallest of h_j, h_{j+1}, h_{j+2} and e_a =
h_{j+a} − M.

**Lemma 5 (finite).** In every row and for every j, each e_a is 0 or 1. Fix δ in
{1, −1}, and for every row, every j and every shift of the row record the set of the
three numbers

    7·e_a + ((p_{j+a} + c + s·δ·e_a) mod 7),   a = 0, 1, 2.

For the ordinary table the records are exactly the 294 sets of three numbers among
0, …, 13 that meet both 0..6 and 7..13, each once. For the special table they are those
and the 35 sets inside 0..6, each once.

*Proof.* A finite check: 42·7 = 294 and 47·7 = 329 records. It is the first test of
`scripts/check_steps.py`. ∎

**Lemma 6.** The orders of an ordinary ring contain every set of three points on two
adjacent groups of the ring exactly once. The orders of the special ring contain these
and every set inside one group exactly once.

*Proof.* The window above lies on the places I + e_a with I = d·u + M, that is on the
places I and I + 1 or on I alone. For a fixed row and a fixed j, as u runs over the
blocks, I runs over the ring once. Fix I and let δ = f(I + 1) − f(I). The labels of the
window are

    p_{j+a} + s·f(I + e_a) + c = p_{j+a} + s·δ·e_a + (c + s·f(I)).

If the row is used with all seven shifts, c ↦ c + s·f(I) permutes them; if it is used
with c = 0 only, its slope is 0. So the windows anchored at I are exactly the records of
Lemma 5 for this δ, read with 0..6 as the group at place I and 7..13 as the group at
place I + 1. Every window of every order of the ring is anchored at some place. By
Lemma 5 the windows anchored at I are all sets meeting both groups, once each, and on
the special ring also all sets inside the group at I. ∎

**Proof of Theorem B.** Take the orders of Lemma 2 (seven labels), the special table on
ring 0 and the ordinary table on the other rings. A set on three groups is covered once
by Lemma 2. A set on two groups is covered once by Lemmas 4 and 6, in the ring where its
groups are adjacent. A set in one group is covered once by Lemma 6 on ring 0. (Count:
49(t − 1)(t − 2)/6 + 42(t − 1)/2 + 5 = (7t − 1)(7t − 2)/6.) ∎
