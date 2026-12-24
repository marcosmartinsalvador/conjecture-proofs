# Proof: the smallest normality measure has order log N

**Theorem.** There are c, C > 0 such that for all large N every E in {0,1}^N has normality measure at least c log N, and some E has at most C log N.
(In Lean: c = 1/32, C = 12, N ≥ 16, natural logarithm.)

**Lower bound** (Proposition 16(ii) of the 2006 paper, by the same idea with the better constant 1/2). Let k be half of log_2 N. If the word 0^k never starts in E, its count 0 is far
from the expected number, about N/2^k ≥ sqrt(N)/2. If it starts at place n, then between the prefixes of length n and n+k the number of zeros grows by k
and the expected number by k/2, so one of the two prefixes is off by at least k/4.

**Upper bound.** Let m be a power of two with log_2 N < m ≤ 2 log_2 N. Write down the words X(0), X(1), X(2), ... of length m, where digit i of X(n) is
the sum modulo 2 of n_j binom(i+j, j) over j < m, and n_j are the binary digits of n. Take the first N digits. Fix k ≤ log_2 N < m and a word W of length k.

1. *Pascal rows.* If f(s) = sum over j < k of d_j binom(c+s+j, j) (mod 2, c any integer) vanishes at k consecutive s, all d_j are 0: the differences
   f(s+1) - f(s) have the same form with k-1 terms (Pascal's rule), so use induction.
2. *Corner.* binom(i+j, j) is even for i, j < m ≤ i+j, because m is a power of two.
3. *One offset i, windows inside a word (i+k ≤ m).* (Steps 3 and 4 give the exact count in aligned groups of Becher and Carton, arXiv 1805.03713, Proposition 7.) Among 2^k consecutive n with the same n div 2^k, the k digits from offset i on differ, by 1. So W appears
   exactly once in each such group, and among the first q words q/2^k times, up to 1.
4. *One offset i, windows across the end of a word.* The window has r = m-i digits of X(n-1) and k-r digits of X(n). By 2 the last r digits of X(n-1) depend only on
   n-1 modulo 2^r, so on n modulo 2^r, and by 1 they determine it. Given that, the first k-r digits of X(n) determine the other digits of n below 2^k: again 1, with
   c = -r, where the rows s < r vanish on the columns j ≥ r. So W appears exactly once in each group of 2^k consecutive n, up to 2 for the first q words.
   (Grouping by the *second* word of the window is what is new here: nothing is lost at the ends of the groups. Read as circles, as in Becher and Carton,
   each group is off by up to about 2k at its ends, and a prefix has about log N groups, which gives (log N)^2 again.)
5. *Sum.* The m offsets give at most 2m, an unfinished word at most m: |T(E, M, W) - M/2^k| ≤ 3m ≤ 6 log_2 N.

For an interval instead of one word W one adds this error over about log N words, which gives Levin's (log N)^2 back.

**Files.** `Digits.lean` (1, 2), `Windows.lean` (3, 4 and the count in groups), `Upper.lean` (5), `Proof.lean` (lower bound, result), `Checks.lean` (small tests of the definitions).
Exact computer test of the block: [`code/normmeas.c`](code/normmeas.c) (`normmeas m 100000000 0 1`); measure 2.25, 5.25, 12.25 for m = 4, 8, 16, below 3m.
