"""Quotient graph of T(beta), beta = a + b*alpha, written independently of tri.py.

Lattice L = Z[alpha], alpha = exp(i pi/3); a point x + y*alpha is the integer pair (x, y).
omega = alpha^2 = alpha - 1;  omega*(x, y) = (-x - y, x).
G = { z -> omega^k z + t : k in Z/3, t in Lam },  Lam = (1 - omega) * beta * L   (see ../PROOF.md, Lemma 0).
Objects are canonicalised at a scale s (vertices s = 1, edge midpoints s = 2, face centroids s = 3):
the canonical form of p (in s-scaled coordinates) is the least of the three reduced points
reduce(omega^k p) mod s*Lam.

Directions: u_0 = 1, u_1 = alpha, u_2 = omega = alpha - 1, u_3 = -1, u_4 = -alpha, u_5 = -omega
(angles 0, 60, 120, 180, 240, 300 degrees).
"""
from math import gcd

U = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]


def rot(p):
    x, y = p
    return (-x - y, x)


def mul(p, q):
    a, b = p
    c, d = q
    return (a * c - b * d, a * d + b * c + b * d)


def hexnorm(p):
    x, y = p
    return (abs(x) + abs(y) + abs(x + y)) // 2


class Q:
    def __init__(self, a, b):
        self.a, self.b = a, b
        self.N = a * a + a * b + b * b
        lam1 = mul((2, -1), (a, b))          # (1 - omega) * beta ; 1 - omega = 2 - alpha
        lam2 = mul(lam1, (0, 1))             # alpha * lam1
        self.lam = (lam1, lam2)
        self.det = lam1[0] * lam2[1] - lam1[1] * lam2[0]
        assert abs(self.det) == 3 * self.N
        R = 2 * (abs(a) + abs(b)) + 3
        box = [(x, y) for x in range(-R, R + 1) for y in range(-R, R + 1)]
        # vertices
        self.verts = sorted({self.canon(p, 1) for p in box})
        assert len(self.verts) == self.N + 2, (len(self.verts), self.N)
        self.vid = {v: i for i, v in enumerate(self.verts)}
        # edges (midpoints, scale 2)
        emid = sorted({self.canon((2 * x + u[0], 2 * y + u[1]), 2) for (x, y) in box for u in U[:3]})
        assert len(emid) == 3 * self.N, (len(emid), self.N)
        self.edges = emid
        self.eid = {m: i for i, m in enumerate(emid)}
        # incidence: for each vertex rep v, the 6 edge ids in directions 0..5 (lift at the rep point)
        self.inc = []
        for v in self.verts:
            self.inc.append([self.eid[self.canon((2 * v[0] + u[0], 2 * v[1] + u[1]), 2)] for u in U])
        # edge endpoints
        self.ends = [None] * len(emid)
        for i, v in enumerate(self.verts):
            for d, e in enumerate(self.inc[i]):
                w = self.vid[self.canon((v[0] + U[d][0], v[1] + U[d][1]), 1)]
                self.ends[e] = tuple(sorted((i, w))) if self.ends[e] is None else self.ends[e]
        self.cone = [i for i in range(len(self.verts)) if len(set(self.inc[i])) < 6]
        assert len(self.cone) == 3, self.cone
        for c in self.cone:
            assert len(set(self.inc[c])) == 2
        cA = self.vid[self.canon((0, 0), 1)]
        cB = self.vid[self.canon((a, b), 1)]
        cC = self.vid[self.canon((-a, -b), 1)]
        assert sorted((cA, cB, cC)) == sorted(self.cone)
        self.A, self.B, self.C = cA, cB, cC
        # faces (centroids, scale 3): up face at z: 3z + (1,1); down face at z: 3z + (2,2)
        self.faces = sorted({self.canon((3 * x + e, 3 * y + e), 3) for (x, y) in box for e in (1, 2)})
        assert len(self.faces) == 2 * self.N
        self.fid = {f: i for i, f in enumerate(self.faces)}

    def reduce(self, p, s):
        (l1x, l1y), (l2x, l2y) = self.lam
        l1x, l1y, l2x, l2y = s * l1x, s * l1y, s * l2x, s * l2y
        D = l1x * l2y - l1y * l2x
        u = p[0] * l2y - p[1] * l2x
        t = l1x * p[1] - l1y * p[0]
        if D < 0:
            u, t, D = -u, -t, -D
        u //= D
        t //= D
        return (p[0] - u * l1x - t * l2x, p[1] - u * l1y - t * l2y)

    def canon(self, p, s):
        best = None
        for _ in range(3):
            q = self.reduce(p, s)
            if best is None or q < best:
                best = q
            p = rot(p)
        return best

    def adj(self):
        nb = [[] for _ in self.verts]
        for e, (i, j) in enumerate(self.ends):
            nb[i].append(j)
            nb[j].append(i)
        return nb

    def bfs(self, src, nb=None):
        nb = nb or self.adj()
        dist = {src: 0}
        q = [src]
        for v in q:
            for w in nb[v]:
                if w not in dist:
                    dist[w] = dist[v] + 1
                    q.append(w)
        return dist

    def faces_of_edge(self, x, y, d):
        """3x-coordinates (uncanonicalised) of the two faces on either side of the edge from z=(x,y) in direction d<3."""
        X, Y = 3 * x, 3 * y
        if d == 0:
            return (X + 1, Y + 1), (X + 2, Y - 1)
        if d == 1:
            return (X + 1, Y + 1), (X - 1, Y + 2)
        if d == 2:
            return (X - 2, Y + 1), (X - 1, Y + 2)
        raise ValueError

    def creases_from_colouring(self, col, canon_face):
        """col indexed by some face numbering; canon_face maps 3x-centroid -> index into col.
        Returns the set of creased edge ids."""
        K = set()
        for i, v in enumerate(self.verts):
            for d in range(6):
                if d < 3:
                    f1, f2 = self.faces_of_edge(v[0], v[1], d)
                else:
                    f1, f2 = self.faces_of_edge(v[0] + U[d][0], v[1] + U[d][1], d - 3)
                if col[canon_face(f1)] != col[canon_face(f2)]:
                    K.add(self.inc[i][d])
        return K


def h_beta(a, b):
    return hexnorm((a, b))
