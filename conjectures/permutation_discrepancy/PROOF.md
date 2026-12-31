# The proof in words

Everything here is checked in Lean; this page says what the files do.

**The things.** Pairs (z, w): z in V = F_3^m, w a string of h digits 0, 1, 2. That is n = 3^{m+h} things; a larger n only adds things that come last in every order.

**The orders.** One for each linear form a on V and each shift i in F_3, so k = 3^{m+1}; for other k take the largest such number and repeat orders.
Order (a, i): first by the value a.z (three classes), inside a class by the string w, read as a number in base 3 after adding i to every digit, and ties by z.

1. **One level: some class is far off** (`Kernel.lean`, `cls_sq`, `cls_large`). Let X be odd on V. For a form a and value t let cls(a, t) be the sum of X over a.z = t. Then
   3 sum cls(a, t)^2 = 3^m (2 sum X^2 + (sum X)^2) >= 2 * 9^m, because a nonzero z is killed by exactly a third of the forms. There are 3 * 3^m classes,
   so the mean square of a class sum is at least a constant times 3^m, that is, a constant times k.
2. **Levels add up** (`Tree.lean`, `energy_step`). Fix a class (a, t) and let x_w be the sum of the colours of its things with string w. In a colouring where all prefix sums are at most D, the
   sums "before w minus after w" are at most a constant times D for each shift i, hence so is their sum over the three shifts. For two strings that first differ in digit j, that sum
   over shifts is chi(difference), with chi(0) = 0, chi(1) = 1, chi(2) = -1 (`cyc`). So F(w) = sum over levels j of sum_c chi(w_j - c) S(w_1 .. w_{j-1} c), with S the sum of x over a subtree. The level j term
   has mean zero over w_j (chi has sum zero), so the levels are orthogonal, like the steps of a martingale, and the mean of F^2 is the sum of the mean squares of the levels.
   At one node the square is 3 sum s_c^2 - (sum s_c)^2 (`node`); the subtracted part is what the next level up gives back.
3. **Together** (`Bound.lean`, `core`). For each node of the string tree, X(z) = sum of the colours of (z, w) over w below the node is odd (3^j odd numbers), so step 1 applies at every node and
   every level gives a constant times k. So h * 3^m <= 549 D^2.
4. **Back to permutations** (`Fin.lean`, `Proof.lean`). With 3^{m+1} <= k and 3^{m+h} <= n this gives D >= sqrt(k (1 + log(n/k))) / 122. For the second half of
   the claim take k = R^2 and n = R^2 3^R: the bound is at least a constant times R^{3/2}, while sqrt k + log n is at most a constant times R.
