# The Klarner-Rivest upper bounds do not close in on the growth constant

The whole theorem is checked in Lean ([`Statement.lean`](Statement.lean), [`Proof.lean`](Proof.lean)). This page gives the same proof in words.

**The question.** t(n) is the number of polyominoes with n cells (translations only) and theta = lim t(n)^(1/n).
Klarner and Rivest (Canad. J. Math. 25, 1973, 585-602) build upper bounds lambda_1, lambda_2, ... for theta from
"twigs", and write on page 599: "Of course, this implies lim lambda_i = lambda exists, but we only know that
lambda >= theta. We conjecture that lambda = theta."

**Theorem.** There is a c > theta with lambda_i >= c for every large i. So the conjecture is false.

**The reason in one sentence.** A large twig can have a fixed share of its cells open, what grows on different open cells may
overlap, and near 1/theta an open cell is worth more than any fixed price.

## The method

A twig is a queue of open cells, each with a heading f and a known side s, and a set of known cells (cells of the twig
and forbidden cells). Write o = -s. At the start: one open cell u; the four cells of its "L-context" are known: behind u,
behind-left, behind-right, and on side s. A step takes the first open cell u off the queue, makes it dead, and does one of five
things. Put y = u+f, w = u+o, x = u+f+o.

| | new open cells, in this order | forbidden from now on |
|---|---|---|
| L1 | none | y, w |
| L2 | y (heading f, side o) | w, x |
| L3 | y (f, o), then x (o, -f) | w |
| L4 | w (o, -f) | y |
| L5 | w (o, -f), then y (f, o) | |

A step is allowed when none of its new open cells is known. C_i is the set of twigs with exactly i dead cells, together with
those with fewer dead cells and no open cell. l_i(n) counts the finite sequences of twigs from C_i with n dead cells in all and
sum of (b - 1) equal to -1, where b is the number of open cells; lambda_i = limsup l_i(n)^(1/n).
Let G(y) be the sum of y^(dead cells) over all twigs without open cells.

## Step 1. Every rooted set is counted ([`Guided.lean`](Guided.lean))

Let X be finite, connected, with u in X and the L-context of u outside X. Follow the method and always tell the truth about X. Then
some twig without open cells has dead set X. What has to be kept: when the turn of an open cell comes, the cell behind it, the one on its
known side, and the one behind it on the other side are known, or will be after the turns of the cells before it in the queue.
So at the end all neighbours of dead cells are known, and X is all dead.

## Step 2. Sizes ([`Rows.lean`](Rows.lean))

Let D(X) be the largest difference of a coordinate between two cells of X. Then the sum of D(X) y^(|X|+2) over all polyominoes is at
most 4 G(y). Take two neighbouring rows of X. In the one whose first cell is further to the left or level, add two cells in front of
its first cell. The outer one of them has an empty L-context (if needed after turning the picture upside down), so step 1
applies. The rows give at least the height of X; exchange rows and columns for the width. X and the row can be read off from
the result, once it is known which of the four symmetries was used.

## Step 3. Cutting ([`Cut.lean`](Cut.lean))

S_k(y) = sum of y^|X| over the polyominoes with 2^k <= D(X) < 2^(k+1), a polynomial. V_k = 2^k S_k. Then

  V_(k+2) <= 1024 (V_k + V_(k+1) + V_(k+2))^2.

Let p, q be cells of X at distance D = D(X) (largest coordinate difference). For r < D let Z be the part of X joined to p within
distance r of p, B the part of X - Z joined to q, and A = X - B. Both are connected, D(A) >= r, D(B) >= D - r - 1, and different
r give different A. Take r from 2^k to 2^(k+1) - 1, for 2^(k+2) <= D < 2^(k+3). That is 2^k ways to cut X, and X is
known from the shapes of A and B and the translation between them, for which there are at most 256 * 4^k choices.
(This is where the plane is used: 2^k * 2^k = 4^k.)

## Step 4. At 1/theta the closed twigs have infinite weight ([`Limit.lean`](Limit.lean))

Let e = 1/10240, so that 1024 (3e)^2 < e. Suppose V_j and V_(j+1) are both below e at 1/theta. Then also at some z > 1/theta, and so
on [0, z]. V_(j+2) starts at 0, is continuous, and cannot take the value e there, by step 3. So it is below e on [0, z] too, and so are all
later ones. Then the sum of S_k(z) converges, so t(n) z^n < 1 for large n, against theta > 1/z.
So among two neighbours V_j, V_(j+1) one is at least e at 1/theta, the sum of all V_k(1/theta) is infinite, and by step 2 G(1/theta) is
infinite.

## Step 5. Twigs with many open cells ([`Forest.lean`](Forest.lean), [`HTree.lean`](HTree.lean))

For every i >= 13 there is a twig with exactly i dead and at least i/26 open cells: the H-tree ([`code/htree.py`](code/htree.py) grows it
and checks every step). T_0 is one open cell. T_(m+1): L5; then the cell w goes P+2 steps straight on (L2) and grows T_m; the cell y does
L4, then goes P+1 steps straight on and grows T_m. Here P bounds how far T_m reaches along its heading and Q across it, and the
next bounds are Q+1 and 2P+3. All branches always make the same number of steps, so at the end all 2^m tips are open together. With N dead
cells, N + 2P + Q + 10 at most doubles, so N <= 13 * 2^m. A straight trunk in front gives every i.

## Step 6. The end ([`End.lean`](End.lean))

By step 4 there are y0 < 1/theta, y0 <= 1, and N with y0^52 G_N(y0) >= 1, where G_N counts the closed twigs with at most N dead
cells. Let i >= N + 52 and let H be the twig of step 5, with b >= i/26 open cells, so 52 (b-1) >= i. The sequences "H, k
times, then k(b-1)+1 closed twigs with at most N dead cells" are counted by l_i, so the part of the sum of l_i(n) y0^n with n >= k i is at
least y0^(k i) G_N(y0)^(k(b-1)+1) >= 1, for every k. So the sum diverges, and lambda_i >= 1/y0 > theta. The number y0 does not
depend on i.

## Remark

The numbers here are far too small to say where the limit is: only that it is above theta. In high dimension the sum of
n t(n) theta^(-n) is expected to be finite, and there the guess could be true for a method of this kind. (Not proved, not in the claim.)
