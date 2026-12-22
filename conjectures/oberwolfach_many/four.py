"""Generate a four-table Oberwolfach schedule, one JSON array per night."""
import argparse
import json
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import permutations

from finite import HERE, develop, finite

# Forms 0,1,2 have four growth slots. The other forms grow only at
# the first and last boundaries (form 9 only at the last).
STEPS = {
    0: (4, 8, 8, 16), 1: (4, 8, 8, 16), 2: (8, 8, 8, 16),
    3: (0, 0, 8, 16), 4: (0, 0, 8, 8), 5: (0, 0, 8, 16),
    6: (0, 0, 8, 8), 7: (0, 0, 16, 16), 9: (0, 0, 0, 16),
}
PERMS = list(permutations(range(4)))


def coordinates(form, x):
    a, b, c, d = x
    if form == 0:
        return a, b-a, c-a-b, d-c+a+b
    if form == 1:
        return a, c-2*a, a+b-c, d-a-b+c
    if form == 2:
        return c, 2*a-c, b-a, d-a-b+c
    if form == 3:
        return a, b, c, d-c
    if form == 4:
        return b-a, d-c, a, c
    if form == 5:
        return a, c-b, b, d
    if form == 6:
        return a, d-b-c, b, c
    if form in (7, 9):
        return x
    raise ValueError(form)


def residue(form, coords):
    return tuple(x % s if s else x for x, s in zip(coords, STEPS[form]))


def allocate(form, diff):
    """Solve for nonnegative loop counts in canonical order."""
    out = []
    for x, s in zip(coordinates(form, diff), STEPS[form]):
        if not s:
            if x:
                return None
        elif x < 0 or x % s:
            return None
        else:
            out.append(x // s)
    return tuple(out)


@dataclass(frozen=True)
class Frame:
    n: int
    width: int  # number of mandatory pieces per strip
    t: int
    offset: int
    ends: bytes

    def lift(self, x, r):
        m = (self.n - 1) // 2
        row, col = divmod(x, m)
        q = m // 2 + self.offset
        w = 2 * self.width
        d = self.t + 2*w
        cuts = (w, d-w+1, q+w, q+d-w+1)
        return x + 2*r*(4*row + sum(col >= cut for cut in cuts))

    def vertex(self, strip, code, r):
        m = (self.n - 1) // 2 + 8*r
        q = m // 2 + self.offset
        d = self.t + 4*(self.width+r)
        i, u = divmod(code, 4)
        return m*(u % 2) + (strip*q + (i if u < 2 else d-i)) % m

    def edges(self, script):
        r = len(script) - self.width
        it = (self.lift(x, r) for x in self.ends)
        out = list(zip(it, it))
        for j, piece in enumerate(script):
            for s, paths in enumerate(pieces()[piece]):
                for path in paths:
                    v = [self.vertex(s, z + 8*j, r) for z in path]
                    out.extend(zip(v, v[1:]))
        return out


@dataclass(frozen=True)
class Rule:
    sizes: tuple
    form: int
    reverse: int
    frame: Frame
    program: tuple

    def slots(self):
        """A loop ID or None at each cut, plus the mandatory pieces."""
        if self.form == 9:
            event, loop = self.program
            return (None, loop), (event,)
        loops = list(self.program[::2])
        if self.form >= 3 and len(loops) == 3:
            loops[1] = None
        return tuple(loops), self.program[1::2]

    def script(self, counts):
        it = iter(reversed(counts) if self.reverse else counts)
        loops, events = self.slots()
        out = []
        for i, loop in enumerate(loops):
            if loop is not None:
                out.extend([loop] * next(it))
            if i < len(events):
                out.append(events[i])
        return out


@lru_cache(None)
def pieces():
    with (HERE / 'pieces.jsonl').open() as f:
        return [json.loads(line) for line in f]


@lru_cache(None)
def frames():
    with (HERE / 'frames.txt').open() as f:
        out = []
        for line in f:
            *header, data = line.split()
            out.append(Frame(*map(int, header), bytes.fromhex(data)))
        return out


@lru_cache(None)
def rules():
    groups = defaultdict(list)
    with (HERE / 'rules.txt').open() as f:
        for line in f:
            a, b, c, d, form, rev, k, *program = map(int, line.split())
            sizes = a, b, c, d
            rule = Rule(sizes, form, rev, frames()[k], tuple(program))
            v = coordinates(form, sizes)
            groups[form, residue(form, v)].append((v, rule))
    return groups


def permute(x, p):
    i, j, k, l = p
    return x[i], x[j], x[k], x[l]


def select(sizes, options=None):
    if options is None:
        options = ((form, p) for p in PERMS for form in STEPS)
    for form, p in options:
        x = permute(sizes, p)
        v = coordinates(form, x)
        for u, rule in rules().get((form, residue(form, v)), ()):
            if u[0] <= v[0] and u[1] <= v[1] and u[2] <= v[2] and u[3] <= v[3]:
                diff = tuple(a-b for a, b in zip(x, rule.sizes))
                return rule, p, allocate(form, diff)
    return None


def schedule(sizes):
    sizes = tuple(sorted(sizes))
    if len(sizes) != 4 or sizes[0] < 3:
        raise ValueError("give four table sizes of at least three")
    if sizes == (3, 3, 3, 3):
        raise ValueError("four triangles are the known exception")
    n = sum(sizes)
    if n <= 76:
        return finite(sizes)
    rule, _, counts = select(sizes)
    return develop(n, rule.frame.edges(rule.script(counts)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sizes", type=int, nargs=4)
    args = parser.parse_args()
    try:
        for tables in schedule(args.sizes):
            print(json.dumps(tables, separators=(",", ":")))
    except ValueError as exc:
        parser.error(str(exc))
