"""Column form of the question (Linial and Tarsi 1989).

Packets are the words a1..an over k letters (their input places); p[v] is the output place of packet v.
2n-1 rounds realise p exactly when one can choose middle letters m1..m_{n-1} for every packet so that,
in the columns a1..an m1..m_{n-1} b1..bn, every n consecutive columns tell all packets apart.
routable(k, n, p, mid) asks a SAT solver whether such letters exist with `mid` middle columns
(mid = n - 1 for 2n - 1 rounds, mid = n for 2n rounds)."""
import itertools
from pysat.solvers import Solver

def routable(k, n, p, mid, name='cadical195'):
    N = k ** n
    dig = lambda v, i: (v // k ** (n - 1 - i)) % k
    A = [[dig(v, i) for v in range(N)] for i in range(n)]
    B = [[dig(p[v], i) for v in range(N)] for i in range(n)]
    cols = A + [None] * mid + B
    s = Solver(name=name)
    X = lambda c, v, a: (c - n) * N * k + v * k + a + 1          # middle column c, packet v, letter a
    nv = N * mid * k
    for c in range(n, n + mid):
        for v in range(N):
            s.add_clause([X(c, v, a) for a in range(k)])
            for a in range(k):
                for b in range(a):
                    s.add_clause([-X(c, v, a), -X(c, v, b)])
    D = {}
    def differ(c, u, v):                                     # implies: u and v differ in column c
        nonlocal nv
        if (c, u, v) not in D:
            nv += 1; D[c, u, v] = nv
            for a in range(k):
                s.add_clause([-nv, -X(c, u, a), -X(c, v, a)])
        return D[c, u, v]
    for st in range(1, n + mid):
        w = range(st, st + n)
        fixed = [c for c in w if cols[c] is not None]
        free = [c for c in w if cols[c] is None]
        groups = {}
        for v in range(N):
            groups.setdefault(tuple(cols[c][v] for c in fixed), []).append(v)
        for g in groups.values():
            for u, v in itertools.combinations(g, 2):
                s.add_clause([differ(c, u, v) for c in free])
    r = s.solve(); s.delete()
    return r
