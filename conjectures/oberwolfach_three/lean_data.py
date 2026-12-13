"""Reproduce the packed starters, strip patterns and exception certificates.

Run from the conjecture directory. The default compares generated Lean with
the committed files. Use --write to replace the generated files. Neither this
encoder nor the Python solver is invoked by the repository's Lean checker.
"""
import argparse
from itertools import combinations, permutations
from pathlib import Path

from construct import BLOCKS
from small import small, starters
from test import triples


def pack(tables):
    seats = sum(sorted(tables, key=len), [])
    return sum(x << (7*i) for i, x in enumerate(seats))


def starter(sizes):
    n = sum(sizes)
    m = (n-1)//2
    days = small(sizes)
    first = next(days)
    if n % 4 == 0:
        # Put the omitted mixed difference at zero.
        missing = set(range(m))
        for table in first:
            for i, y in enumerate(table):
                u, v = sorted([y, table[i-1]])
                if u < m <= v < 2*m:
                    missing.discard((v-u) % m)
        k, = missing
        first = [[m+(x-k) % m if m <= x < 2*m else x for x in t] for t in first]
    other = 0
    if n % 4 == 1:
        # Undo the translation on the first night of the second half.
        for _ in range(m//2):
            second = next(days)
        other = pack([[m*(x//m)+(x-m//2) % m if x < 2*m else x for x in t]
                      for t in second])
    return pack(first), other


def initial():
    prelude = Path("Initial.lean").read_text().split("  by_cases h : a = ")[0]
    yield prelude.rstrip()
    for n in range(9, 14):
        for sizes in triples(n):
            yield "  by_cases h : a = %d ∧ b = %d ∧ c = %d" % sizes
            yield "  · obtain ⟨rfl,rfl,rfl⟩ := h"
            if sizes in starters():
                t, u = starter(sizes)
                term = f"certify_sound (t:={t}) (u:={u})"
            else:
                term = f"direct_sound {[pack(day) for day in small(sizes)]}"
            yield f"    exact {term} (by decide) (by decide +kernel)"
    yield "  omega\n\nend Ober"


def row(n, a, indent):
    pairs = [starter((a,b,n-a-b)) for b in range(a,(n-a)//2+1)]
    return (",\n" + " "*indent).join(f"({t},{u})" for t,u in pairs)


def orders(lo, hi):
    yield "import conjectures.oberwolfach_three.Ranges\nnamespace Ober"
    yield "set_option maxHeartbeats 0\nset_option maxRecDepth 8192"
    for n in range(lo, hi+1):
        if hi <= 40:
            yield f"theorem order{n} : GoodOrder {n} := by"
            yield "  apply orderOK_sound ["
            yield ",\n".join(f"    [{row(n,a,5)}]" for a in range(3,n//3+1)) + "]"
            yield "  decide +kernel\n"
        else:
            end = n//3+1
            yield f"theorem row{n}_{end} : FromRow {n} {end} := beyond (by decide)"
            for a in range(n//3, 2, -1):
                yield f"theorem row{n}_{a} : FromRow {n} {a} := by"
                yield f"  refine addRow [\n    {row(n,a,4)}]"
                yield f"    (by decide) ?_ row{n}_{a+1}\n  decide +kernel\n"
            yield f"theorem order{n} : GoodOrder {n} := fromRows row{n}_3\n"
    yield "end Ober"


def tile(blocks):
    def link(p):
        return f"⟨{p[0]},{p[-1]},{p[1:-1]}⟩"

    def pair(paths):
        return "⟨" + ",".join(map(link, paths)) + "⟩"

    run, turn = blocks
    return f"⟨{run[0][0]},{run[1][0]},{pair(run)},{pair(turn)}⟩"


def patterns():
    yield "import conjectures.oberwolfach_three.TileCheck\n\nnamespace Ober"
    yield "\nset_option maxHeartbeats 0\n"
    for i, (left,right) in enumerate(BLOCKS):
        yield f"def left{i} : Tile := {tile(left)}"
        yield f"def right{i} : Tile := {tile(right)}"
        yield f"theorem pair{i} : Complement left{i} right{i} := pair_sound (by decide +kernel)\n"
    yield "end Ober"


def arcs(table):
    return sum((1 << (11*x+y)) + (1 << (11*y+x)) for i, x in enumerate(table)
               for y in [table[i-1]])


def insert_perms(l):
    # The order of List.permutations' in Mathlib.
    if not l:
        yield []
    else:
        for p in insert_perms(l[1:]):
            for i in range(len(l)):
                yield p[:i]+l[:1]+p[i:]


def candidates():
    first = arcs([0,1,2]) | arcs([3,4,5]) | arcs([6,7,8,9,10])
    tris = [t for t in combinations(range(11),3) if not arcs(t) & first]
    for a in tris:
        for b in tris:
            if arcs(a) > arcs(b) or set(a) & set(b):
                continue
            remaining = sorted(set(range(11)).difference(a,b))
            for m in dict.fromkeys(map(arcs,insert_perms(remaining))):
                if not first & m:
                    yield arcs(a) | arcs(b) | m


def render(numbers, n):
    rows = (", ".join(map(str,numbers[i:i+n])) for i in range(0,len(numbers),n))
    return "[\n  " + ",\n  ".join(rows) + "]"


def options(masks):
    yield "import conjectures.oberwolfach_three.Exclude\n\nnamespace Ober.Eleven"
    yield "set_option maxHeartbeats 0\nset_option maxRecDepth 16384\n"
    for i in range(12):
        yield f"def batch{i} : List ℕ := {render(masks[390*i:390*(i+1)],4)}\n"
    yield "def choices := " + " ++ ".join(f"batch{i}" for i in range(12))
    yield """
theorem choices_eq : candidates = choices := by
  apply eq_of_beq
  decide +kernel

end Ober.Eleven"""


def symmetries():
    for a in permutations(range(3)):
        for b in permutations(range(3,6)):
            for c in range(5):
                for d in (1,-1):
                    pent = tuple((c+d*i) % 5 + 6 for i in range(5))
                    yield a+b+pent
                    yield b+a+pent


def orbits(masks):
    reps, which = [], {}
    for v in masks:
        if v in which:
            continue
        reps.append(v)
        edges = [divmod(i,11) for i in range(121) if (v >> i) & 1]
        for p in symmetries():
            key = sum(1 << (11*p[x]+p[y]) for x,y in edges)
            which[key] = sum(p.index(i) << (4*i) for i in range(11))
    yield "import conjectures.oberwolfach_three.Options"
    yield "import conjectures.oberwolfach_three.Symmetry\n\nnamespace Ober.Eleven"
    yield "set_option maxHeartbeats 0\nset_option maxRecDepth 16384\n"
    yield "def reps : List ℕ := " + render(reps,6) + "\n"
    for i in range(12):
        maps = [which[v] for v in masks[390*i:390*(i+1)]]
        yield f"theorem covers{i} : Reduces reps batch{i} := by"
        yield f"  apply transport_sound {render(maps,6)}\n  decide +kernel\n"
    yield "theorem orbits : Reduces reps candidates := by\n  rw [choices_eq]"
    yield "  exact covers0" + "".join(f" |>.append covers{i}" for i in range(1,12)) + "\n"
    for i,k in enumerate(reps):
        yield f"theorem none{i} : noTriple (neighbors {k} choices) = true := by decide +kernel"
    yield """
theorem search (v : ℕ) (hv : v ∈ reps) : noTriple (neighbors v candidates) = true := by
  rw [choices_eq]
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at hv"""
    yield "  rcases hv with " + "|".join(["rfl"]*len(reps))
    for i in range(len(reps)):
        yield f"  · exact none{i}"
    yield "\nend Ober.Eleven"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    def emit(name, lines):
        path = Path(name + ".lean")
        text = "\n".join(lines)+"\n"
        if args.write:
            path.write_text(text)
        elif path.read_text() != text:
            raise ValueError(f"{path} differs")
        print(path, flush=True)

    emit("Initial", initial())
    lo = 14
    for hi in [40,50,60,70,80,85,90,95,100]:
        emit(f"Orders{hi}", orders(lo, hi))
        lo = hi+1
    emit("Patterns", patterns())
    masks = list(candidates())
    emit("Options", options(masks))
    emit("Orbits", orbits(masks))


if __name__ == "__main__":
    main()
