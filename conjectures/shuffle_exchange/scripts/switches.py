"""The network itself, for two-way switches: each round is a perfect shuffle of the 2^n places
(place q goes to 2q mod (2^n - 1), i.e. its bits are rotated left), then a switch on each pair of
places (2h, 2h+1) that swaps its two packets or not. Packet i starts at place i and must end at p[i].
routable(n, p, T) asks a SAT solver for switch settings in T rounds, and replays any it finds."""
from pysat.solvers import Solver

def routable(n, p, T, name='glucose4'):
    N = 1 << n
    V = lambda t, q, i: t * N * N + q * N + i + 1                 # after round t, packet i is at place q
    sw = lambda t, h: (T + 1) * N * N + t * (N // 2) + h + 1      # switch h of round t is set to swap
    unshuffle = lambda q: (q >> 1) | ((q & 1) << (n - 1))
    cl = []
    for q in range(N):
        for i in range(N):
            cl.append([V(0, q, i) if q == i else -V(0, q, i)])
            cl.append([V(T, q, i) if q == p[i] else -V(T, q, i)])
    for t in range(T):
        for q in range(N):
            s = sw(t, q >> 1); a, b = unshuffle(q), unshuffle(q ^ 1)
            for i in range(N):
                x = V(t + 1, q, i); u, v = V(t, a, i), V(t, b, i)
                cl += [[s, -x, u], [s, x, -u], [-s, -x, v], [-s, x, -v]]
    with Solver(name=name, bootstrap_with=cl) as solver:
        if not solver.solve():
            return False
        m = solver.get_model()
    pos = list(range(N))                                          # replay the switch settings found
    for t in range(T):
        pos = [((q << 1) | (q >> (n - 1))) & (N - 1) for q in pos]
        pos = [q ^ 1 if m[sw(t, q >> 1) - 1] > 0 else q for q in pos]
    assert pos == list(p), 'switch settings found do not replay'
    return True
