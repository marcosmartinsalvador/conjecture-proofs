"""Write an Oberwolfach schedule as one JSON array of cyclic orders per night."""
import argparse
import json
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

from rotate import develop
from small import small


HERE = Path(__file__).parent
BLOCKS = [json.loads(line) for line in (HERE / "blocks.jsonl").read_text().splitlines()]


@dataclass(frozen=True)
class Template:
    sizes: tuple
    pattern: int
    p: int
    t: int
    offset: int
    owners: str
    ends: bytes

    def allocate(self, sizes):
        """Return (number of added blocks per strip, numbers before each turn)."""
        r, rem = divmod(sum(sizes) - sum(self.sizes), 16)
        if r < 0 or rem:
            return None
        if self.owners == "-":
            if r % 2 == 0 and sizes[:2] == self.sizes[:2]:
                return r, None
            return None
        need = []
        for x, y in zip(sizes[:2], self.sizes[:2]):
            count, rem = divmod(x - y, 8)
            if rem or count < 0:
                return None
            need.append(count)
        before = []
        for pair in (self.owners[:2], self.owners[2:]):
            # Each strip can grow table 2 at one end or both.
            if pair == "22":
                before.append(0)
            else:
                i = int(pair.replace("2", ""))
                take = min(need[i], r)
                need[i] -= take
                before.append(take if pair[1] == "2" else r - take)
        if not any(need):
            return r, before
        return None

    def lift(self, x, r):
        """Transport a vertex of the end graph from width 4 to width 4+2r."""
        m = (sum(self.sizes) - 1) // 2
        row, col = divmod(x, m)
        start = m // 2 + self.offset
        d = 8 + self.t
        cuts = (4, d - 3, start + 4, start + d - 3)
        return x + 2 * r * (4 * row + sum(col >= cut for cut in cuts))

    def paths(self, strip, r, before, insertions=(), slot=0):
        straight, turn = BLOCKS[self.pattern][strip]
        m = (sum(self.sizes) - 1) // 2 + 8 * (r + len(insertions))
        start = strip * (m // 2 + self.offset)
        d = 8 + 4 * (r + len(insertions)) + self.t

        def vertex(z):
            i, u = divmod(z, 4)
            return m * (u % 2) + start + (i if u < 2 else d - i)

        if before is None:
            pieces = [straight] * (r + 2)
        else:
            pieces = [straight] * before + [turn] + [straight] * (r - before)
        if insertions:
            # Slot counts units of width two. A turn occupies two units.
            index = slot
            if before is not None and slot > before:
                assert slot >= before + 2
                index -= 1
            pieces[index:index] = [pair[strip] for pair in insertions]
        shift = 0
        for block in pieces:
            for path in block:
                yield [vertex(z + shift) for z in path]
            shift += 16 if block is turn else 8

    def edges(self, allocation, insertions=(), slot=0):
        r, before = allocation
        it = (self.lift(x, r + len(insertions)) for x in self.ends)
        edges = list(zip(it, it))
        for s in range(2):
            for path in self.paths(s, r, None if before is None else before[s], insertions, slot):
                edges.extend(zip(path, path[1:]))
        return edges


def residue(sizes):
    return sum(sizes) % 16, sizes[0] % 8, sizes[1] % 8


@lru_cache(None)
def templates():
    index = defaultdict(list)
    with (HERE / "ends.txt").open() as f:
        for line in f:
            a, b, c, pattern, p, t, offset, owners, ends = line.split()
            sizes = int(a), int(b), int(c)
            index[residue(sizes)].append(Template(
                sizes, int(pattern), int(p), int(t), int(offset), owners, bytes.fromhex(ends)))
    return index


def select(sizes):
    for template in templates()[residue(sizes)]:
        if any(x >= 20 and str(i) not in template.owners for i, x in enumerate(sizes[:2])):
            continue
        allocation = template.allocate(sizes)
        if allocation is not None:
            return template, allocation
    raise AssertionError(f"uncovered sizes {sizes}")


def schedule(sizes):
    sizes = tuple(sorted(sizes))
    if len(sizes) != 3 or sizes[0] < 3:
        raise ValueError("give three table sizes of at least three")
    if sizes == (3, 3, 5):
        raise ValueError("OP(3,3,5) has no solution")
    if sum(sizes) <= 100:
        return small(sizes)
    template, allocation = select(sizes)
    return develop(sum(sizes), template.edges(allocation))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sizes", type=int, nargs=3)
    args = parser.parse_args()
    try:
        nights = schedule(args.sizes)
    except ValueError as exc:
        parser.error(str(exc))
    for tables in nights:
        print(json.dumps(tables, separators=(",", ":")))
