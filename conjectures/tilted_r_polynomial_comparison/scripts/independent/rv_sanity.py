"""Sanity checks: can the tests fail, and are the conventions pinned down?

1. HY Example 4.16 (u = 512346, v = 246513, l(u,v) = 8, wt = alpha_1^vee + alpha_2^vee,
   their polynomial). The same data for the inverse permutations: if the values differ,
   the example fixes the identification of conventions.
2. Mutations. Each one changes one ingredient of the comparison "recurrences = path
   formula" in a way that should be wrong; the count of mismatches must be positive.
   (a) an ordering of the reflections that is not a reflection ordering;
   (b) paths of every weight instead of minimal weight (HY's graph without Lemma 1/2);
   (c) the inverse permutations on one side;
   (d) rule (3) of GGG Proposition 6.19 with the two cases exchanged.
3. How many pairs have a nonzero polynomial, a nonconstant one, and a polynomial that
   differs from the classical R-polynomial pattern (u, v not comparable in Bruhat order),
   so that "0 mismatches" is not an empty statement.

usage: python3 rv_sanity.py n
"""
import sys
from rv_core import *

n = int(sys.argv[1])
G = QBG(n)
P = G.P
lex = lex_ordering(n)


def pinv(z):
    r = [0] * len(z)
    for i, x in enumerate(z):
        r[x - 1] = i + 1
    return tuple(r)


# ---- 1
G6 = QBG(6)
u6, v6 = (5, 1, 2, 3, 4, 6), (2, 4, 6, 5, 1, 3)
lex6 = lex_ordering(6)
for name, (a, b) in (("as printed", (u6, v6)), ("inverses", (pinv(u6), pinv(v6)))):
    L = G6.l(a, b)
    print(f"HY Example 4.16 {name}: l = {L}, wt = {G6.wt(a, b)}, "
          f"path formula = {z_to_q(interval_graph_pathsum(G6, a, b, lex6), L)}")

# ---- 2
rec = Rec(check_all_i=False)
truth = {}
for u in P:
    for v in P:
        truth[(u, v)] = rec.R(u, v, some_a(u, v))


def count(f):
    return sum(1 for k, t in truth.items() if f(*k) != t)


def safe(pz, L):
    try:
        return z_to_q(pz, L)
    except AssertionError:
        return "parity"


base = count(lambda u, v: z_to_q(interval_graph_pathsum(G, u, v, lex), G.l(u, v)))
print(f"n={n}: {len(truth)} pairs; unmutated mismatches: {base}")

# (a) exchange two neighbours of the lexicographic ordering that are not allowed to move
bad = list(lex)
k = next(i for i in range(len(bad) - 1)
         if not is_reflection_ordering(bad[:i] + [bad[i + 1], bad[i]] + bad[i + 2:], n))
bad[k], bad[k + 1] = bad[k + 1], bad[k]
assert not is_reflection_ordering(bad, n)
print("(a) not a reflection ordering:",
      count(lambda u, v: safe(interval_graph_pathsum(G, u, v, bad), G.l(u, v))))


# (b) all weights
def allw(u, v):
    tot = ()
    for (x, lam), p in tbg_pathsums(n, u, lex).items():
        if x == v:
            tot = padd(tot, p)
    return safe(tot, G.l(u, v))


print("(b) paths of every weight:", count(allw))

# (c) inverses
print("(c) inverse permutations:",
      count(lambda u, v: z_to_q(interval_graph_pathsum(G, pinv(u), pinv(v), lex),
                                G.l(pinv(u), pinv(v)))))


# (d) rule (3) with the cases exchanged
class BadRec(Rec):
    def R(self, u, v, a):
        key = (u, v, a)
        if key in self.memo:
            return self.memo[key]
        if u == v:
            res = (1,)
        elif not lesssim(u, v, a):
            res = ()
        else:
            D = des_a(v, a)
            if D:
                i = D[0]
                us, vs = swap(u, i, i + 1), swap(v, i, i + 1)
                if i not in set(des_a(u, a)):
                    res = self.R(us, vs, a)
                else:
                    res = padd(pshift(self.R(us, vs, a)), pmul((-1, 1), self.R(u, vs, a)))
            else:
                res = self.R(u, v, flatten(a))
        self.memo[key] = res
        return res


br = BadRec()
print("(d) rule (3) with the cases exchanged:",
      sum(1 for (u, v), t in truth.items() if br.R(u, v, some_a(u, v)) != t))

# ---- 3
nz = sum(1 for t in truth.values() if t != ())
nc = sum(1 for t in truth.values() if len(t) > 1)
quantum = sum(1 for (u, v), t in truth.items() if any(G.wt(u, v)))
print(f"pairs with nonzero polynomial: {nz} of {len(truth)}; nonconstant: {nc}; "
      f"pairs with wt(u,v) != 0 (not a classical Bruhat pair): {quantum}")
