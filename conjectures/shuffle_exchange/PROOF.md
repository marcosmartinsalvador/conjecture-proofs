# 2n-1 shuffle-exchange stages are not enough

**Theorem.** (1) For k = 2 and every n >= 5, and (2) for every k >= 3 and n >= 3, some order of the k^n inputs cannot be realised by 2n-1 stages of
"perfect shuffle, then one column of k-way switches". So the shuffle-exchange conjecture is false in all these cases; in the others (n = 2; k = 2 and n = 3, 4) it is known to be true.
The Lean files: `Columns.lean` (setting), `CoreTwo.lean`, `OrderTwo.lean`, `TwoWay.lean` (part 1), `CoreK.lean`, `BigSwitches.lean` (part 2).

**The orders.**
(1) Write an input as i = 8u + t, 0 <= t < 8. Let r swap 2 with 4 and 5 with 6 and fix 0, 1, 3, 7. Then p(8u + t) = 2^(n-3) r(t) + u, except that the values
at the inputs 1 and 3 are exchanged. For n = 5: 0 12 16 4 8 24 20 28 1 5 17 13 9 25 21 29 2 6 18 14 10 26 22 30 3 7 19 15 11 27 23 31.
(2) Write an input as a word u b c, with u of length n-2. It goes to c b u if b is not 0, and to c' b u if b = 0, where c' comes from c by the cycle 0 -> 1 -> 2 -> 0. Then the images of
0...000 and 0...012 are exchanged.

Without the last exchange both orders can be routed (tested for small sizes).

## Setting

Write a_1..a_n for the bits of the input place and b_1..b_n for the bits of the output place of an element, most significant
first. A stage drops the first bit and appends a new one. So 2n-1 stages realise p exactly when there are
n-1 two-valued functions m_1..m_{n-1} on the N elements such that in the sequence

    a_1 .. a_n  m_1 .. m_{n-1}  b_1 .. b_n

every n consecutive columns tell all elements apart ("separate").

# Part 1: two-way switches, n >= 5

## The elements, in coordinates

Put r = a_n, q = a_{n-1}, p = a_{n-2}, u = (a_1..a_{n-3}). Give each element
α = r, and (β, γ) = (q, p) if r = 0, (p, q) if r = 1. Then for the unswapped order
b_1 = β, (b_2, b_3) = (α, γ) if β = 1, (γ, α) if β = 0, and b_4..b_n = u.
(This is the order above: r(t) lists b_1 b_2 b_3.) The cell (α, β, γ) has 2^(n-3) elements. The two exchanged elements are x (input 1, in cell (1,0,0)) and
y (input 3, in cell (1,0,1)). After the exchange the cells seen from the output side are the same,
except that x sits in y's cell and y in x's. Note x and y still have equal α and equal β on both sides.

## Proof

Suppose m_1..m_{n-1} exist. Put w = (m_2..m_{n-2}) (that is n-3 bits), M = (m_1, w, m_{n-1}) and N = (m_1, w).

1. Windows (a_n, M) and (M, b_1) separate. So on α = 0 the map M is a bijection onto the 2^(n-1) values, the same on α = 1, on
   β = 0 and on β = 1. Hence M is injective on α = β = 0; call its image S. The images of the classes (α, β) are:
   S for (0,0) and (1,1), the complement of S for (0,1) and (1,0).
2. Window (a_{n-1}, a_n, N) separates, so on the class (0,0) (there a_n = 0, a_{n-1} = 0) N is a bijection
   onto all 2^(n-2) values. Window (w, m_{n-1}, b_1, b_2) separates, so on the class (1,1) (there b_1 = 1, b_2 = 1)
   (w, m_{n-1}) is a bijection. So S is the graph of a function of (m_1, w), and of (w, m_{n-1}):
   for each w there is k(w) with S = { m_{n-1} = m_1 + k(w) }. So m_{n-1} = m_1 + k(w) + α + β for every element.
3. Let P be the set of N-values of the cell (1,0,0) (for inputs), and Q that of (0,0,0).
   Class (1,0): N is injective there (its M-image is the complement of S), so N takes on (1,0,1) the complement P'.
   Now the window (w, m_{n-1}, b_1, b_2), b_1 = 0, b_2 = 0: from the output side this is the cell (0,0,0) together with the cell (1,0,0) with
   x replaced by y. It says that (w, m_{n-1}) is injective on this union, where m_{n-1} = m_1 + k(w) on the first and m_1 + k(w) + 1 on the second.
   So with T = P - N(x) + N(y): Q and flip(T) are disjoint, where flip changes m_1. Q is flip of the complement of T.
4. Window (a_{n-2}, a_{n-1}, a_n, m_1..m_{n-3}) separates, so on each input cell (m_1..m_{n-3}) is a bijection onto all values. So
   P has exactly one element for each value of (m_1..m_{n-3}); so has Q, hence the complement of T, hence T. As T = P - N(x) + N(y),
   N(x) and N(y) agree in m_1..m_{n-3}. They differ (N is injective on the class (1,0)), so they differ in m_{n-2}.
5. Window (a_{n-1}, a_n, N) on the class a_n = 1, a_{n-1} = 1, which is made of the input cells (1,0,1) and (1,1,1): N is a bijection there and takes
   P' on (1,0,1), so it takes P on (1,1,1).
6. Window (m_3..m_{n-1}, b_1, b_2, b_3) separates, so on each output cell (m_3..m_{n-1}) is a bijection onto all values. On the cell (1,1,1), where
   N takes P and m_{n-1} = m_1 + k(w), this says that g(m_1, w) = (m_3..m_{n-2}, m_1 + k(w)) is a bijection on P. The output
   cell (1,0,0) consists of the elements of the input cell (1,0,0) with x replaced by y; N takes T there and
   m_{n-1} = m_1 + k(w) + 1, so g is a bijection on T = P - N(x) + N(y) too. Hence g(N(x)) = g(N(y)). But m_{n-2} is one of the
   entries of g, because n - 2 >= 3, and N(x), N(y) differ there. Contradiction. QED

Only the windows (a_n,M), (M,b_1), (a_{n-1},a_n,m_1..m_{n-2}), (m_2..m_{n-1},b_1,b_2), (a_{n-2},a_{n-1},a_n,m_1..m_{n-3}), (m_3..m_{n-1},b_1,b_2,b_3)
were used. For n = 4 the last step fails (m_2 is not in g), as it must.
b_4..b_n were not used, so the same proof works for a very large family of orders.

Checked by program for n = 5 (two encodings, two solvers): no routing in 9 stages, a routing in 10, and a routing in 9 without the exchange.

# Part 2: k >= 3 letters, n >= 3

The idea, bundles whose value sets share all but one point, is Chojecki's (arXiv 2607.15296), who has the case n = 3. The middle letters m_2..m_{n-2} are carried along and change nothing.

For an element let b, c be the last two input letters, d, e the first two output letters, and M = (m_1, s, m_{n-1}) with s = (m_2..m_{n-2}). Then e = b, and d = c if b is not 0, d = c' if b = 0, for all elements but
x = 0...000 and y = 0...012, for which (d,e) = (2,1) and (1,0). Let P_c be the set of M-values of the elements with b = 0 and last letter c.

1. (c, M) and (M, d) are one to one and onto. An element with b not 0 (other than y) has d = c. So for a value M, the element with last letter c and the element with first output letter c are the same one or both have b = 0
   (up to x, y). For c = 0 this gives P_0 = P_2. For c = 1 it gives: P_1 is P_0 with M(x) replaced by M(y).
2. (b, c, m_1, s) is one to one and onto. So (m_1, s) takes every value exactly once on P_0 and on P_1, hence is the same at x and y.
3. (s, m_{n-1}, d, e) is one to one and onto. So (s, m_{n-1}) takes every value exactly once on P_2 (output letters 0,0) and on P_1 (output letters 2,0), hence is the same at x and y.
4. So M(x) = M(y). Then M(y) is in P_0 = P_2, so some element with b = 0, c = 2 has the same M as y, which has c = 2 and b = 1. That contradicts that (c, M) is one to one. QED

The cycle needs three letters. For k = 2 the first part does the same work with the last three letters instead of the last two, and that costs n >= 5.
