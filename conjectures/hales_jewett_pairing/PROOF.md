# Tic-tac-toe on the n^d board: twice as many cells as lines is enough for a pairing draw

**Theorem.** Let n >= 2, d >= 1 and 2 n^d >= (n+2)^d (the board has at least twice as many cells as winning lines). Then
every winning line can be given two cells of its own, no cell being given to two lines. So the second player always draws,
by answering each move in one cell of a pair with the other cell.

The converse is trivial (count cells). So the pairing draw exists exactly when the count allows it, that is when
n >= 2/(2^(1/d) - 1).

## Notation
Cells are p in {1..n}^d. A line is a word w over {1..n, x, x'} with at least one letter x or x' (the *active* coordinates), up
to exchanging x and x'; its n cells w(v) come from x = v, x' = n+1-v. There are ((n+2)^d - n^d)/2 lines.
Pair the values v and n+1-v into a *class*. There are m = floor(n/2) classes of two values, and for odd n the middle value,
which is in no class here.
For a cell p, or for the fixed coordinates of a line: z = number of classes that do not occur; M(p) = number of classes that
occur at least twice in p. Put G(p) = M(p)/(z(p)+1).

## Weights
By Hall's theorem (each line taken twice) it is enough to find weights a(p,L) >= 0 for p in L, with sum 2 over the cells of
each line and sum at most 1 over the lines through each cell.

1. **Lines with two or more active coordinates.** Let z be the number of classes that do not occur in the fixed coordinates.
   Give a(w(v), L) = 1/z when the class of v is one of those, and 0 otherwise. The sum is 2z/z = 2. (z >= 1, since at most
   d-2 coordinates are fixed and m >= d-1, see the end.)
   *What a cell p receives:* L passes through p and gives it weight exactly when the active coordinates of L are **all** the
   coordinates of p in one class; that class must occur at least twice, and then L is determined and z(L) = z(p)+1. In all,
   p receives G(p).
2. **Lines with one active coordinate i.** Let g_i(p) be the average of G over all cells that agree with p in coordinates
   1..i, so g_0 is the average of G over the board and g_d = G. Give a(p, L) = 2/n - g_i(p) + g_(i-1)(p).
   The sum over the line is 2, because g_(i-1)(p) is the average of g_i over the i-th coordinate, and g_i does not look at later
   ones.
   *What p receives* from its d lines of this kind: 2d/n - g_d(p) + g_0 = 2d/n - G(p) + g_0.

So every cell receives 2d/n + g_0 in all: **the same for all cells**. The total is 2 x (number of lines), so each cell receives
((n+2)^d - n^d)/n^d, which is at most 1 by the assumption.

## The weights of the second kind are not negative
g_i(p) - g_(i-1)(p) is an average, over the coordinates after i, of G(q with v in place i) - (average over u of G(q with u in
place i)). So it is enough to show, for every choice q of d-1 coordinates and every v,

  G(q,v) - avg_u G(q,u) <= 2/n.   (*)

Let z, s, M be the numbers of classes that occur 0 times, once, and at least twice in q; z + s + M = m and s + 2M <= d-1.
G(q,u) is M/z, (M+1)/(z+1) or M/(z+1) when the class of u occurs 0 times, once, or more often (or u is the middle value).
Hence avg_u G(q,u) = M/(z+1) + (2/n)(M+s)/(z+1) = M/(z+1) + (2/n)(m-z)/(z+1).
- class occurring once: the difference is (1 - (2/n)(m-z))/(z+1) <= 2/n, since n/2 <= m+1 = (z+1) + (m-z).
- class not occurring: the difference is (M/z - (2/n)(m-z))/(z+1) <= 2/n, since M <= z and n/2 <= m+1.
  (M <= z because z = m-s-M >= m-(d-1)+M >= M.)
- otherwise the difference is not positive.

**Where m >= d-1 comes from.** 2 >= (1+2/n)^d >= 1 + 2d/n gives n >= 2d, so m >= d. QED

## Remarks
- Weights of this kind ("fractional pairings") were used on this problem before, by R. Schroeppel, for n >= 3d (d even) and
  n >= 3d-1 (d odd); see J. Beck, *Combinatorial Games: Tic-Tac-Toe Theory* (2008), section 48. The weights above are different ones.
- Not in Lean: the argument only uses floor(n/2) >= d-1. For all those boards it gives every cell the same load, so among all families of
  winning lines the whole family has the smallest number of cells per line. O. Patashnik conjectured this for all boards (1980); D. Christofides
  found counterexamples for every n >= 3. In dimension d they have n < 2d.
- `code/proofcheck.py` builds these weights with exact fractions on 36 small boards (d <= 5) and finds equal loads and no
  negative weight. `code/flow.py` tests the statement by exact maximum flow for d <= 22.
