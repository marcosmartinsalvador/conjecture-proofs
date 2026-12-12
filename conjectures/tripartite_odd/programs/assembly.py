"""Construct the group table in PROOF.md, using integer arithmetic only.

Groups are (type, clone). A cycle is a tuple of groups. A Counter of cycles
stores a multiset without expanding large multiplicities. This algorithm
is meant for testing the proof, not for printing quadratically many edges.
"""
from collections import Counter, deque
from itertools import combinations, product

from verify import DATA, SIGNS, EDGES, labels, turns, verify, check_squares


def edge(u, v):
    return (u, v) if u < v else (v, u)


def add_cycle(counts, word, scale):
    for a, b, _ in turns(word):
        counts[edge(a, b)] += scale


def part(g):
    return g[0]//4


def weights(k, sizes):
    m = k+1
    result = {}
    for i, size in enumerate(sizes):
        base, remainder = divmod(size, 4)
        for t, extra in enumerate(((remainder+1)//2, remainder//2, 0, 0)):
            q, r = divmod(base+extra, m)
            for j in range(m):
                result[4*i+t, j] = q + int(j < r)
    return result


def products(weight):
    return Counter({edge(u, v): weight[u]*weight[v] for u, v in combinations(weight, 2)
                    if part(u) != part(v)})


def inject(word, m, fixed=None, omit=None):
    """Distinguish repeated visits to a type, respecting some prescribed clones."""
    fixed = fixed or {}
    used = set(fixed.values())
    if omit is not None:
        used.add(omit)
    out = []
    for pos, t in enumerate(word):
        if pos in fixed:
            g = fixed[pos]
            assert g[0] == t
        else:
            g = next((t, j) for j in range(m) if (t, j) not in used)
            used.add(g)
        out.append(g)
    assert len(set(out)) == len(word)
    return tuple(out)


class System:
    def __init__(self, k):
        assert k >= 4
        self.k, self.m = k, k+1
        self.base = 4+k%2
        self.seed = DATA[str(self.base)]
        self.h = (k-self.base)//2
        self.H = 64*self.m**2
        check_squares()
        self.inverse = verify(self.base)
        self.squares = [[labels(c) for c in row] for row in DATA["squares"]]
        self.uniform = [Counter() for _ in range(3)]
        self.support = set()
        for i in range(3):
            for code, scale in self.seed["uniform"][i].items():
                word = labels(code)
                self.uniform[i][self.extend(word, i)] += scale
                if i == 0:
                    for keep in (1, -1):
                        self.support.add(self.extend(word, i, keep))
        self.links = {}
        for word in sorted(self.support):
            for j, (a, t, b) in enumerate(turns(word)):
                self.links[t, a, b] = word, j, 1
                self.links[t, b, a] = word, j, -1

    def square(self, i, t):
        # Four-cycle on the pair of types containing t and the first pair
        # of the other part if t is even, or its second pair if t is odd.
        # Each of the four squares must be used equally often. Use a
        # bijection from the four possible t to the four squares.
        return next(w for w in self.squares[i] if t in w and
                    any(x//4 != t//4 and x%4//2 == t%2 for x in w))

    def extend(self, word, i, pos=1):
        """Insert at the first or the last neighbour of the singleton."""
        if self.h == 0:
            return word
        j = pos % len(word)
        t = word[j]
        sq = self.square(i, t)
        p = sq.index(t)
        step = 1 if SIGNS[t][sq[(p+1)%4]] != SIGNS[t][word[j-1]] else -1
        lap = tuple(sq[(p+step*d)%4] for d in range(1, 5))
        return word[:j+1] + lap*self.h + word[j+1:]

    def mixed(self, side, g):
        """The extra A visit occurs at position 3. Insert away from it."""
        word = labels(self.seed["mixed"][side][g[0]])
        # The last position belongs to B or C, never to A.
        return inject(self.extend(word, 0, -1), self.m, {3: g})

    def orbit(self, word):
        for a, b in product(range(self.m), repeat=2):
            shifts = a, b, a+b
            yield tuple((t, (j+shifts[t//4]) % self.m) for t, j in word)

    def packet(self, i, pos=1):
        words = Counter()
        for code, scale in self.seed["uniform"][i].items():
            word = self.extend(labels(code), i, pos)
            lift = inject(word, self.m)
            for w in self.orbit(lift):
                words[w] += scale
        return words

    def bulk(self, weight, sizes):
        """Remove large multiples of the B and C tables and individual mixed words."""
        r, s, t = sizes
        n, rem = divmod(r*s + r*t + s*t, 2*self.k+1)
        assert not rem and (s-r)%2 == (t-s)%2 == 0 and n <= r*s
        p = (self.k-1)*self.H
        z = (r*s-n)//2
        blocks_c, z0 = divmod(z, p)
        least = min(v for g, v in weight.items() if part(g) == 0)
        diff = 4*self.m*least*((t-s)//2)//p
        blocks_b = blocks_c + diff
        out = Counter()
        for i, num in [(1, blocks_b), (2, blocks_c)]:
            if num:
                out.update({w: num*c for w, c in self.packet(i).items()})
        for g, val in weight.items():
            if part(g) == 0:
                extra = val*((t-s)//2) - diff*p//(4*self.m)
                assert extra >= 0
                if extra:
                    out[self.mixed(0, g)] += extra
        if z0:
            for i in range(2):
                out[self.mixed(i, (0, 0))] += z0
        return out, n-sum(out.values())

    def solve_types(self, target):
        """Undo square insertions on the projected vector and use the unit minor."""
        collapsed = Counter()
        for (u, v), n in target.items():
            collapsed[u[0], v[0]] += n
        for b in range(4, 8):
            amount = sum(collapsed[a, b] for a in range(4))
            add_cycle(collapsed, self.square(0, b), -self.h*amount)
        rhs = [collapsed[EDGES[j]] for j in self.seed["rows"]]
        answer = Counter()
        for code, row in zip(self.seed["basis"], self.inverse):
            c = sum(x*y for x, y in zip(row, rhs))
            assert c.denominator == 1
            if c:
                answer[inject(self.extend(labels(code), 0), self.m)] += int(c)
        return answer

    def transfers(self, target):
        """target sums to zero over the clones of each type pair."""
        result = Counter()
        for t in range(12):
            # Previous types already have distinct clones. Collapse later
            # types temporarily to their clone 0, retaining the current row.
            rows = [Counter() for _ in range(self.m)]
            for (a, b), n in target.items():
                if a[0] == t or b[0] == t:
                    u, v = (a, b) if a[0] == t else (b, a)
                    rows[u[1]][v if v[0] < t else (v[0], 0)] += n
            # A spanning forest of the projected link.
            vertices = [(v, j) for v in range(12) if v//4 != t//4
                        for j in range(self.m if v < t else 1)]
            parents = {}
            for v in vertices:
                if v in parents:
                    continue
                parents[v] = None
                queue = deque([v])
                while queue:
                    u = queue.popleft()
                    for z in vertices:
                        if z not in parents and (t, u[0], z[0]) in self.links:
                            parents[z] = u
                            queue.append(z)
            for clone in range(1, self.m):
                row = rows[clone]
                for v in reversed(parents):
                    value = row[v]
                    if not value:
                        continue
                    u = parents[v]
                    assert u is not None
                    row[u] -= value
                    word, j, step = self.links[t, u[0], v[0]]
                    fixed = {(j-step) % len(word): u, j: (t, 0),
                             (j+step) % len(word): v}
                    minus = inject(word, self.m, fixed, (t, clone))
                    plus = minus[:j] + ((t, clone),) + minus[j+1:]
                    result[plus] += value
                    result[minus] -= value
        return result

    def assemble(self, sizes):
        weight = weights(self.k, sizes)
        out, n = self.bulk(weight, sizes)
        blocks = n//self.H
        target = products(weight)
        for w, value in out.items():
            add_cycle(target, w, -value)
        for (u, v) in target:
            target[u, v] -= blocks*4*(1 if 0 in (part(u), part(v)) else 2*self.k-1)
        fix = self.solve_types(target)
        for w, value in fix.items():
            add_cycle(target, w, -value)
        fix.update(self.transfers(target))
        needed = sum(-v for v in fix.values() if v < 0)
        if needed > blocks:
            raise ValueError(f"Outside the guaranteed range ({needed} packets needed, {blocks} available)")
        # To include a prescribed lift we change only one orbit in a
        # packet, so aggregate the common parts before expanding.
        packets = Counter({1: blocks-needed})
        for w, value in fix.items():
            if value < 0:
                base = tuple(t for t, j in w)
                pos = 1 if base in self.uniform[0] else -1
                packets[pos] -= value
                for c in self.orbit(inject(base, self.m)):
                    out[c] += value
                for c in self.orbit(w):
                    out[c] -= value
            out[w] += value
        for pos, num in packets.items():
            if num:
                for w, scale in self.packet(0, pos).items():
                    out[w] += num*scale
        assert min(out.values()) >= 0
        return weight, +out
