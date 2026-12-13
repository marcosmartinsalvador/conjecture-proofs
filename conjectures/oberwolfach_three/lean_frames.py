"""Generate the Lean growth certificates from the written proof's end graphs.

This is an untrusted encoder. Each output theorem checks the concrete frames,
both sets of differences, and the lengths after inserting all four paths.
Run from this directory. Use --write to replace the generated files.
"""
import argparse
from collections import defaultdict
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory

from construct import select
from rotate import cycles, halves
from test import triples


def strips(t):
    for s in range(2):
        if t.owners == "-":
            a, b, c, d = t.paths(s, 0, None)
            assert a[-1] == d[0] and b[-1] == c[0]
            yield a + d[1:]
            yield b + c[1:]
        else:
            yield from t.paths(s, 0, 0)


def encode_frame(t, paths, night):
    owners = "2222" if t.owners == "-" else t.owners
    tables = next(order for order in permutations(night)
                  if tuple(map(len, order)) == t.sizes and
                  all(path[0] in order[int(index)] for path, index in zip(paths, owners)))
    links = {}
    for i, p in enumerate(paths):
        for route in (p, p[::-1]):
            links[tuple(route[:2])] = i, route
    interior = {x for p in paths for x in p[1:-1]}
    frame, edges, counts = [], set(), []
    for table in tables:
        j = next(i for i, x in enumerate(table) if x not in interior)
        walk = table[j:] + table[:j+1]
        steps = []
        while len(walk) > 1:
            edge = tuple(walk[:2])
            if edge in links:
                index, route = links[edge]
                assert walk[:len(route)] == route
                walk = walk[len(route)-1:]
            else:
                index = 4
                edges.update((edge, edge[::-1]))
                walk = walk[1:]
            steps.append(walk[0]*8 + index)
        frame.append((walk[0], steps))
        counts.append([sum(k % 8 == i for k in steps) for i in range(5)])
    return frame, edges, counts


def bag(t, e, f):
    n = sum(t.sizes)
    m = (n-1)//2
    h = m//2
    fixed = range(2, 2+n-2*m)
    top = h if n % 2 else (m-1)//2
    low = 0 if n % 2 or not m % 2 else 1
    pure = [*range(1,t.t+1), *range(t.t+9,top+1)]
    mixed = [*range(low,t.t+1), *range(t.t+9,m-t.t-8), *range(m-t.t,m)]
    targets = [(i,i,d) for i in range(2) for d in pure]
    targets += [(0,1,d) for d in mixed]
    targets += [(i,j,0) for i in range(2) for j in fixed]
    result = {}
    for a,b in sorted(e | f):
        if a >= 2*m:
            continue
        i,x = divmod(a,m)
        j,y = divmod(b,m) if b < 2*m else (2+b-2*m,0)
        d = (y-x) % m if j < 2 else 0
        result[i,j,d] = x + 128*y
    return sum(result[key] << (14*k) for k,key in enumerate(targets))


def vec(v):
    return "⟨" + ",".join(map(str,v)) + "⟩"


def theorem(t, k):
    n = sum(t.sizes)
    straight = t.owners == "-"
    paths = list(strips(t))
    edges = t.edges((0,None if straight else [0,0]))
    if n % 4 == 1:
        first, second = halves(n,edges)
    else:
        first = second = cycles(n,edges)
    b,e,counts = encode_frame(t,paths,first)
    c,f,other = encode_frame(t,paths,second)
    assert counts == other
    q = (n-1)//4 + t.offset
    parts = " ".join(map(str,t.sizes))
    slots = " ".join(map(vec,counts))
    return (f"theorem seed{k} : CanGrow {str(straight).lower()} {parts} {slots} :=\n"
            f"  family pair{t.pattern} {q} {t.t} {b}\n    {c}\n    {bag(t,e,f)} (by decide +kernel)\n")


def selections():
    entries = defaultdict(list)
    for n in range(101,133):
        for sizes in triples(n):
            if n > 116 and sizes[1] >= 20:
                continue
            t,(r,v) = select(sizes)
            u,w = v if v is not None else (r//2, r//2)
            entries[t].append((sizes,r,vec([u,r-u,w,r-w,0])))
    return entries


header = """import conjectures.oberwolfach_three.Families
import conjectures.oberwolfach_three.Patterns

namespace Ober
set_option maxHeartbeats 0
set_option maxRecDepth 8192
"""


def generate_seeds(entries, folder):
    data = list(entries)
    for k in range(0,len(data),800):
        with (folder / f"Seeds{k//800}.lean").open("w") as out:
            print(header,file=out)
            for i,t in enumerate(data[k:k+800],k):
                print(theorem(t,i),file=out)
            print("end Ober",file=out)


def generate_rows(entries, folder):
    data = {s:(i,r,d) for i,t in enumerate(entries) for s,r,d in entries[t]}
    for start in range(101,133,4):
        with (folder / f"Bases{start}.lean").open("w") as out:
            print("import conjectures.oberwolfach_three.Cover", file=out)
            for k in range(4):
                print(f"import conjectures.oberwolfach_three.Seeds{k}",file=out)
            print("\nnamespace Ober\nset_option maxHeartbeats 0\nset_option maxRecDepth 8192\n",file=out)
            for n in range(start,start+4):
                last = n//3 if n <= 116 else 19
                for a in range(3,last+1):
                    print(f"theorem base{n}_{a} : Row {n} {a} {a} := by",file=out)
                    for b in range(a,((n-a)//2 if n <= 116 else 19)+1):
                        i,r,d = data[a,b,n-a-b]
                        print(f"  refine rowCons (realize seed{i} {r} {d} (by decide +kernel)) ?_",file=out)
                    print("  exact endRow (by decide)\n",file=out)
                print(f"theorem tri{n} : Tri {n} 3 := by",file=out)
                for a in range(3,last+1):
                    print(f"  refine triCons base{n}_{a} ?_",file=out)
                print("  exact endTri (by decide)\n",file=out)
            print("end Ober",file=out)
    with (folder / "AllBases.lean").open("w") as out:
        for start in range(101,133,4):
            print(f"import conjectures.oberwolfach_three.Bases{start}",file=out)
        print("\nnamespace Ober\ntheorem allBases : ∀ a b c, Base a b c → Region a b c := by",file=out)
        print("  have h100 := noBases",file=out)
        for n in range(101,133):
            print(f"  have h{n} := nextTri h{n-1} tri{n}",file=out)
        print("  exact covered h132\n\nend Ober",file=out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    selected = selections()
    with TemporaryDirectory() as temp:
        folder = Path(temp)
        generate_seeds(selected, folder)
        generate_rows(selected, folder)
        for src in sorted(folder.iterdir()):
            dest = Path(src.name)
            if args.write:
                dest.write_bytes(src.read_bytes())
            elif dest.read_bytes() != src.read_bytes():
                raise ValueError(f"{dest} differs")
            print(dest)
