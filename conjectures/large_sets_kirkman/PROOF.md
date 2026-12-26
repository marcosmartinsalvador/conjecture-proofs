# Large sets of Kirkman triple systems for every v ≡ 3 mod 6, except possibly for at most 14,326 values, all at most 5,103,495: the proof

**Theorem.** For every v = 3 mod 6, except possibly for at most 14,326 values, all of them at most 5,103,495, there is a large set of Kirkman triple systems of order v: v - 2 timetables for v schoolgirls that together use every group of three exactly once.

This is a partial answer to Sylvester's problem, which asks for every v = 3 mod 6. The 14,326 values are sizes that this proof does not reach. They are not sizes that are open: many of them, every one below 200 included, are known from other work.

The whole proof is in Lean, and this page is its readable version. Nothing is taken from the literature without proof: every block and every small large set that is used is in the Lean files, and Lean's kernel checks it. The same data is in [`blocks/`](blocks/), in a format that is easier to read.

Where to find what: Theorems A, B, C, D and the recursion are in `Basic.lean` to `Main.lean`; the blocks are in `P5.lean` to `P46.lean` (first kind) and `S4.lean` to `S17.lean` (second kind), with a checker that is proved right in `Chk.lean` to `Out.lean`; the direct systems are in `D2.lean` to `D37.lean`; S(3,6,22) and S(3,6,86) in `S22.lean` and `S86.lean`; the arithmetic in `Bit.lean` and `Cnt.lean`; the tail in `Tail.lean`; the last step in `Last.lean`.

## 1. Words

X has v = 6n + 3 points. A **Kirkman system** KTS(v): a set of triples covering every pair once, split into (v-1)/2 classes, each a partition of X. A **large set** LKTS(v): v - 2 Kirkman systems that contain every triple of X exactly once.
W is a set of six elements, S (the stem) a set of three. For a set I of "groups" the points are I x W, and also S where it is said. g(p) is the group of a point.

- **F1(k)**, |I| = k: every triple with points in three different groups gets a *member* m(T), a point of I x W whose group T does not meet, and a *class* c(T) = (h, j), h a group outside T and different from g(m(T)), j = 1, 2, 3, so that
  (P) for every point p and all points x, y in different groups other than g(p) exactly one z has m(xyz) = p;
  (C) for every p, every class (h, j) with h not g(p), every point x outside g(p) and h lies in exactly one T with m(T) = p, c(T) = (h, j).
  (This is OLKF(6^k).) By convention F1(1) and F1(2) hold: there are no triples.
- **F2(n)**, |I| = n, points I x W and S: every triple not inside H_g = {g} x W u S for any g gets a member, a point p or the word F (frame), and a class, so that
  (P) for every p, all pairs x, y not both in H_g(p) have exactly one z with m(xyz) = p; triples of F lie in I x W, meet three groups, and every pair of points from different groups is in exactly one of them;
  (C) the classes of p are (h, j), h a group other than g(p), j = 1, 2, 3, each a partition of ALL points, and four more, each a partition of the points outside H_g(p); the classes of F are (h, j), h any group, each a partition of the points of the groups other than h.
  (This is RPCS(6^n:3).) F2(1) holds: no triples.
- **L(n)**: LKTS(6n+3) exists. L(0) holds (one triple), L(1) is LKTS(9).
- A **3-design** on a set Y of points: a family of subsets (blocks) such that every three points lie in exactly one block. If a point "infinity" is marked, K0 is the set of sizes of blocks through it and K1 the set of the other sizes.

## 2. Gluing

Let D be a 3-design on Y u {inf}, |Y| = n. In a design the blocks through two points partition the others.

**Theorem A.** If F1(k) for every k in K1 and F2(k-1) for every k in K0 with k > 2, then F2(n).
*Proof.* Groups are the points of Y. For a block B not through inf take F1(|B|) on B x W, for a block B through inf take F2(|B|-1) on (B - inf) x W u S. Send a point of W to itself and a point of S to inf. A triple T that is in no H_g has an image with at least two different points of Y, and:
if the image has three different points, T is a triple of the structure on the unique block through them and of no other; if the image is {x, y}, T is a triple exactly on the block through x, y, inf. So every T gets one member and one class; members and classes are named by points and groups, so they are well defined.
(P) for p with group x, and y, z points with images y', z', not both in H_x. If x, y', z' are three different points (one may be inf), only the block through them can contain a triple with y, z and member p, because the structure on a block B has members only from B, and there it is exactly one. If two of the three coincide (y' = z', or y' = x, z' not in {x, inf}, or y' = x and so on) the block through x, inf and the remaining point does it: triples with two points in one group occur only in blocks through inf.
(C) for p with group x and the class (h, j), h not x: the blocks through x and h partition Y u inf without x, h. The one through inf gives a partition of (all its points) x W u S, x and h included, each other block B gives a partition of (B - x - h) x W. Together a partition of everything. The four more classes: the blocks through x and inf partition Y - x.
Frame: the union of the frames of the blocks through inf: two groups lie in exactly one of them; the class (h, j): the blocks through h and inf partition Y - h. QED

**Theorem B.** If D has all blocks of sizes k with F1(k) (or k <= 2) then F1(number of points). *Proof.* The same without the stem.

**Theorem C.** Let some blocks through inf, L_1, ..., L_s, be such that every point of Y is in exactly one of them. If L(|L_i| - 1) for every i, F2(k-1) for all other blocks through inf (k > 2), and F1(k) for the blocks not through inf, then L(n). In particular F2(n) implies L(n) (blocks {g, inf} for all g).
*Proof.* Write L for |L_i| - 1 and H_i = (L_i - inf) x W u S, 6L + 3 points. Do the construction of Theorem A on all blocks but the L_i. Exactly the triples inside some H_i are left. For p with group x in L_i the pairs not inside H_i are covered once; the class (h, j) is a partition of all points if h is not in L_i,
and a partition of the points outside H_i if h is in L_i; the four more classes are partitions of the points outside H_i too. That makes 3(n - L) full classes and 3(L-1) + 4 = 3L + 1 classes that miss H_i.
A large set on H_i has 6L + 1 systems. One of them contains the triple S; call it K_i, and name the other 6L by the points of (L_i - inf) x W. Each has 3L + 1 classes; put them into the classes that miss H_i. So every p gives a Kirkman system on all points, 6n of them.
The last one: the frame, all K_i without S, and S. The frame covers the pairs of points of I x W that are in no common H_i; for h in L_i the class (h, j) is a partition of the points outside H_i, 3L classes in all; K_i has 3L classes without S; put them together. The class of K_i with S is S and a partition of (L_i - inf) x W; all i together give the last class.
Count: 6n + 1 = v - 2 systems, every triple once. QED

## 3. The master design

**Lemma 1 (conics).** F a field with p elements. There is c with a^2 - a - c not 0 for all a (a -> a^2 - a is not injective, so not surjective). Q(x, y) = x^2 - xy - cy^2 is 0 only at (0,0). For b = (b1, b2, b3) let C_b = {Q(x, y) + b1 x + b2 y + b3 = 0} in F^2. Then
(i) three points not on a line lie in exactly one C_b; (ii) every line meets C_b in at most two points; (iii) if C_b has at least two points it has exactly p + 1.
*Proof.* (i) three linear equations for b with an invertible matrix (x_i, y_i, 1). (ii) on a line the leading coefficient is Q(direction), not 0. (iii) from a point A of C_b, the line in direction d meets C_b again at the parameter -l(d)/Q(d), l linear in d. If l = 0 then A is the only point. Otherwise l vanishes for exactly one of the p + 1 directions, and the other p give p different points. QED

**Lemma 2 (arrays of strength 3).** For a set C of at most p + 1 elements there is a family of functions C -> F such that for three different elements of C and any three values exactly one function of the family has these values. *Proof.* Number C by F and one more symbol e; take f(t) = a t^2 + b t + c, f(e) = a. QED

**Theorem D.** Let p_1 <= ... <= p_m be prime powers, w = p_1 ... p_m, u + t <= p_1, and 0 <= r_1, ..., r_t <= w. There is a 3-design on uw + r_1 + ... + r_t points and inf such that
(a) the blocks through inf are: *layers*, u of size w + 1 and one of size r_i + 1 for each i, disjoint outside inf and covering everything; and *lines*, of sizes between u + 1 and u + t + 1;
(b) every other block has at most p_m + 1 points, and it has at most two, or at least 2u - p_i + 1 for some i and at most p_i + 1.
*Proof.* A = F_1 x ... x F_m. U a set of u + t names of layers with an injection into every F_i. The points are (a, y) in A x U; for the last t names only r_i chosen values a are kept, at the end of the proof. Blocks:
layers with inf; lines {(cy + d, y) : y in U} with inf, c, d in A; and for every i, every line in each coordinate j < i, every conic C of F_i^2 with at least two points, every function f_j from the family of Lemma 2 for each j > i, with C as index set (p_i + 1 <= p_j + 1):
the set of (a, y) with (a_i, y) in C, a_j = c_j y + d_j for j < i, a_j = f_j(a_i, y) for j > i.
Two points in different layers lie on exactly one line, two points in one layer on none. Now three points not in one layer and not on one line. Let i be the first coordinate in which their images in F_i x U are not on a common line x = cy + d. In coordinates j < i they are on such a line, exactly one, since at least two layers occur.
In coordinate i the three images are different and not on any line of the plane: if two points are in the same layer y and the third is not, their a_i differ, otherwise the images would be on one line x = cy + d. So exactly one conic, and then exactly one function for each j > i. Any block of this kind that contains the three points has the same i: three points of a conic are never on a line.
Sizes: the conic has p_i + 1 points, at most two in each layer, and only p_i - u layers of F_i^2 are not among the u full ones. Deleting points of the last t layers keeps everything. QED
Blocks with at most two points can be left out.

**Corollary (the recursion).** Suppose F1(k) for all k from min_i(2u - p_i + 1) to p_m + 1 that lie in one of the ranges [2u - p_i + 1, p_i + 1], all of these at least 5. Put N = uw + r_1 + ... + r_t.
- F2(u), ..., F2(u+t), L(w), L(r_i) give L(N). F2(u), ..., F2(u+t), F2(w), F2(r_i) give F2(N).
- F1(u+1), ..., F1(u+t+1), F1(w+1), F1(r_i + 1) (or r_i <= 1) give F1(N+1). Without inf: F1(u), ..., F1(u+t), F1(w), F1(r_i) (or r_i <= 2) give F1(N).
If the only partial layer misses one point, a conic loses at most one point more: 2u - p_i + 2 is enough instead of 2u - p_i + 1.

## 4. A few more 3-designs

The plane of order p with inf (lines and inf, and the conics) is a 3-design on p^2 + 1 points with all blocks of size p + 1: Lemma 1. Orders 4, 5: 17 points, blocks of 5; 26 points, blocks of 6. The Steiner system S(3,6,22). Any point can be inf; leaving out a point keeps a 3-design.
So F1(17), F2(16) from F1(5), F2(4); F1(26), F1(25), F1(22), F1(21) from F1(5), F1(6); F2(25), F2(24), F2(21), F2(20) from these and F2(4), F2(5).
**From a design with blocks of 6 on v + 1 points to one on 4v + 2 points.** Let D be a 3-design with all blocks of size 6 on a set G u {*}, |G| = v. New points: G x {1,2,3,4} and two more, e and e'. Blocks:
(i) for every block of D without *: 64 blocks with one point in each of its six groups, so that any three points in three of these groups are in exactly one (an orthogonal array of strength 3: the values of the polynomials a t^2 + b t + c at the points of F_4, and a, and b);
(ii) for every block {*, g_1, ..., g_5} of D: a copy of S(3,6,22) on the 20 points of the groups g_i and e, e', placed so that its five blocks through e and e' are the sets {g_i} x {1,2,3,4} u {e, e'}; these five are left out;
(iii) the v sets {g} x {1,2,3,4} u {e, e'}.
Three points in three groups: their block in D is of the kind (i) or (ii), and only there they are covered, once. Points in two groups g, h, with or without e, e': only in the copy (ii) of the block through g, h, *. Points in one group with e, e': only in (iii). So this is a 3-design with blocks of 6. From S(3,6,22) (v = 21) comes S(3,6,86), which with F1(5), F1(6), F2(4), F2(5) gives F1(86), F1(85), F2(85), F2(84).

## 5. The tail

Let E be such that L(n) for every n > E up to M. With P = {8, 9}, u = 7, t = 1: sizes 6 to 10 of the first kind and 7, 8 of the second give L(7w + r) for w = 8^a 9^b with L(w), L(r), r <= w. For a + b = m >= 17 neighbours w < w' = 9w/8 have 7w' + E < 8w as soon as w > 8E, and 7 * 8^(m+1) + E < 8 * 9^m; so everything from 7 * 8^17 + E on follows by induction.
Below that, 186 intervals [uw + E + 1, uw + w] lead from 21300000 to 8 * 9^17 (the list `cl` in `Cnt.lean`).

## 6. Blocks and numbers

Blocks of the first kind ([`blocks/`](blocks/), `OLKF_k.json` and `OLKF2_k.json`): k = 5 to 16, 18, 19, 20, 21, 23, 24, 28, 29, 31, 32, 38, 46. The files `OLKF2` hold a block with groups of two points; the block with groups of six comes from it by tripling (`Trip.lean`): a point over a gets a height in Z_3, and the triples over a member are split by the sum of their heights.

Blocks of the second kind (`RPCS_n.json`): n = 4 to 11, 13, 14, 17. The second kind with n groups gives a large set on 6n + 3 points at once.

They were found by computer. For most of them a group of symmetries is fixed, and a search looks for one member of each orbit. How they were found does not matter for the proof, because Lean checks each block in full. Some were known before, for example the second kind for n = 4, 5, 7 and 13 and several of the first kind; all were made again here. The second kind for n = 9 and 14 gives 57 and 87 girls, which [kialo29](https://github.com/kialo29/kirkman-57-87) had first (16 December 2026).

**Small large sets** ([`blocks/direct/`](blocks/direct/)): v = 15, 21, 33, 75, 81, 105, 141, 165, 201, 225. Each is one Kirkman system on the field with q = v - 2 elements and two more points; its q translates have no triple in common, so together they are the large set. All of these sizes were known.

**The arithmetic** (`Cnt.lean`): 696 uses of the recursion with at most three partial layers, on sets of sizes that are written as the bits of one large number, up to n = 21,300,000. Not reached are 14,326 values of n; the largest is n = 850,582, that is v = 5,103,495. They are listed in `Cnt.lean` as `gaps`, in 1,054 runs, and as values of v in [`sizes_not_reached.txt`](sizes_not_reached.txt).
From n = 850,583 on everything is reached, by Section 5.

## 7. Tests outside Lean

These programs share no code with the Lean proof.

- `code/verify_olkf.py`, `code/verify_olkf2.py` and `code/verify_rpcs.py` check the blocks in `blocks/` from the definitions in Section 1; `code/verify_direct.py` checks the small large sets.
- `code/master.py` builds Theorem D's design in seven small cases, the largest with 143 points, and checks that every triple is in exactly one block.
