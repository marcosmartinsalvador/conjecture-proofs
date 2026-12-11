"""Tiny sparse multivariate polynomial arithmetic over F_p, with optional
nilpotency relations v^k = 0 for chosen variables.  Used by part1a and part2.

A polynomial is a dict {exponent tuple: coefficient in 0..p-1}.
"""


class Ring:
    def __init__(self, p, names, nil=None):
        # nil: dict name -> k meaning name^k = 0
        self.p = p
        self.names = list(names)
        self.idx = {n: i for i, n in enumerate(self.names)}
        self.n = len(self.names)
        self.nil = [None] * self.n
        for k, v in (nil or {}).items():
            self.nil[self.idx[k]] = v

    def var(self, name):
        e = [0] * self.n
        e[self.idx[name]] = 1
        return self._norm({tuple(e): 1})

    def const(self, c):
        return self._norm({(0,) * self.n: c % self.p})

    def _norm(self, d):
        out = {}
        for e, c in d.items():
            c %= self.p
            if c == 0:
                continue
            bad = False
            for i, k in enumerate(self.nil):
                if k is not None and e[i] >= k:
                    bad = True
                    break
            if bad:
                continue
            out[e] = (out.get(e, 0) + c) % self.p
            if out[e] == 0:
                del out[e]
        return out

    def add(self, a, b):
        d = dict(a)
        for e, c in b.items():
            d[e] = (d.get(e, 0) + c) % self.p
            if d[e] == 0:
                del d[e]
        return d

    def neg(self, a):
        return {e: (-c) % self.p for e, c in a.items()}

    def sub(self, a, b):
        return self.add(a, self.neg(b))

    def mul(self, a, b):
        d = {}
        for e1, c1 in a.items():
            for e2, c2 in b.items():
                e = tuple(x + y for x, y in zip(e1, e2))
                ok = True
                for i, k in enumerate(self.nil):
                    if k is not None and e[i] >= k:
                        ok = False
                        break
                if not ok:
                    continue
                d[e] = (d.get(e, 0) + c1 * c2) % self.p
        return {e: c for e, c in d.items() if c}

    def pow(self, a, k):
        r = self.const(1)
        for _ in range(k):
            r = self.mul(r, a)
        return r

    def scal(self, c, a):
        return self._norm({e: c * v for e, v in a.items()})

    def is_zero(self, a):
        return len(a) == 0

    def subs_zero(self, a, name):
        """set variable name = 0"""
        i = self.idx[name]
        return {e: c for e, c in a.items() if e[i] == 0}

    def coeff_in(self, a, name):
        """return dict power -> poly (coefficient of name^power)"""
        i = self.idx[name]
        out = {}
        for e, c in a.items():
            k = e[i]
            e2 = list(e)
            e2[i] = 0
            out.setdefault(k, {})[tuple(e2)] = c
        return out
