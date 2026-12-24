# K_{n,n} fits in a book with about 0.586 n pages

**Theorem.** For every ε > 0 and every large n, K_{n,n} has a book embedding with at most (2 − √2 + ε) n pages.

2 − √2 = 0.5857... Before: ⌊2n/3⌋ + 1 (Enomoto, Nakamigawa, Ota 1997). At least n/2 pages are needed (Bernhart, Kainen 1979).
The whole theorem is checked in Lean ([`Statement.lean`](Statement.lean), [`Proof.lean`](Proof.lean)). This page is the argument for a reader.

## 1. The order of the vertices

Fix a rational λ = a/b a little below 1 − √2/2, a number s of blocks, a large q and any m ≥ 1. There are N = s·h beads in a row,
h = 2bm·q^(2s), in s blocks of h beads. Block i (0 ≤ i < s) is coloured like this:

- **runs**: stretches of R_i = bm·q^(s+i) beads, alternately white and black;
- **dust**: in each stretch of d_i = b·e_i beads, where e_i = m·q^(s−i), the first a·e_i beads get the *other* colour.

So later blocks have much longer runs and much finer dust. Half the beads are black: n' = N/2 of each colour. (Vertex orders of
this kind come from Csóka, Blázsik, Király and Lenger, *Upper bounds for the necklace folding problems*, arXiv 2005.12603,
Construction 2, where they serve another purpose: to make every non-crossing matching across a line small.)

## 2. The page of an edge between two blocks

Let θ = (1 − λ)/(3 − 2λ). Then 2θ + θ/(1−λ) = 1, and θ ≥ λ because λ ≤ 1 − √2/2. As λ → 1 − √2/2, 2θ → 2 − √2.

Take blocks i < j, a bead x in block i and a bead y of the other colour in block j (both counted from the start of the block). Let

  L(x, y) = F(y) + 2θ·C(x) + (1 + 2d_j)·⌊x/e_i⌋ + (1 + 2d_j + 4R_i)·⌊y/R_j⌋, where

- F(y) = (θ/λ)·(dust beads before y) if y is dust, and (θ/(1−λ))·(beads before y that are not dust) if it is not;
- C(x) = the number of beads before x in block i of the colour opposite to the main colour of y's run.

**(a) If x < x' and y < y' then L(x', y') ≥ L(x, y) + 1.** F(y) is θy up to d_j, and C(x) is x/2 up to R_i. So:

1. y and y' in different runs: the last term grows by 1 + 2d_j + 4R_i, more than the others can lose.
2. Same run, ⌊x/e_i⌋ ≠ ⌊x'/e_i⌋: the third term grows by 1 + 2d_j, F loses at most 2d_j, C grows.
3. Same run and same ⌊x/e_i⌋: then x and x' have the same colour, so y and y' do too, and both are dust or neither is.
   If dust, F grows by at least θ/λ ≥ 1. If not, x has the colour that C counts, so 2θC grows by at least 2θ and F by at
   least θ/(1−λ), together 1.

**(b) L(x, y) = θ(x + y) up to E = (9 + 3b)h/q**, because d_j/e_i ≤ b/q and R_i/R_j ≤ 1/q.

## 3. The page of any edge

Let p < r be the two places of the edge in the whole row, in blocks α ≤ β.

- **Same block:** the page is the place of p inside its block. These are h pages. Two edges on one of them lie in different blocks or
  share an end, so they do not cross.
- **Different blocks:** the page is the whole part of
  Φ(p, r) = L(p mod h, r mod h) + (θh + 1 + 2E)·(α + β + s·[p + r < N]), up to a fixed shift, on pages of their own.

**Crossing edges get different pages.** Let p < p' < r < r'. If both edges use the same two blocks and [p + r < N] = [p' + r' < N],
use (a). Otherwise α + β + s·[...] differs by at least 1, in the same direction as θ(p + r + N·[...]) (when p + r < N ≤ p' + r' the first
edge has the larger value, because p + N > r' and r > p'). By (b), Φ differs by at least 1 + 2E − 2E = 1.

**Count.** p + r + N·[p + r < N] lies between N and 2N, so Φ takes values in an interval of length θN + (s+1)(1 + 2E) + 2E. With
q = (2s+4)(9+3b) the total, with the h pages of the first kind, is at most θN + 3h = (2θ + 6/s)·n'.

## 4. All n

n' = m·M with M = s·b·q^(2s), and m is free. For a given n take the first multiple of M above n: K_{n,n} is inside K_{n',n'} and
n' ≤ n + M. So (2θ + 6/s)(n + M) pages are enough, and this is at most (2 − √2 + ε)n when λ is close to 1 − √2/2, s is large, and
then n is large. ∎

## Remarks

- ⌊2n/3⌋ + 1 is larger than (2 − √2 + ε)n for large n, so the bound of 1997 is not exact in general. The size of n at which it first fails is not
  known; from this proof it is enormous.
- The order alone, with long and short runs but no dust, gives nothing better than 2/3 in this argument. The dust is what gains.
- The true constant, between 1/2 and 2 − √2, stays open.

[`code/check_potential.py`](code/check_potential.py) tries random crossing edges with exact fractions and checks that they never get the same page.
