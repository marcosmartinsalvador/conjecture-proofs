"""Reproduce the Lean certificates. Run here with --write to regenerate.
The Lean proofs check the data independently of this encoder and the solver.
"""
import argparse
from pathlib import Path
from finite import finite, starters

def pack(tables):
    seats = sum(sorted(tables, key=len), [])
    return sum(x << (7*i) for i, x in enumerate(seats))


def starter(sizes):
    n = sum(sizes)
    m = (n-1)//2
    days = finite(sizes)
    if starters()[sizes][0]:
        return [pack(day) for day in days]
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
    return [pack(first), other]


def orders(lo, hi):
    yield "import conjectures.oberwolfach_many.Ranges\nnamespace Ober"
    yield "set_option maxHeartbeats 0\nset_option maxRecDepth 8192"
    for n in range(lo, hi+1):
        yield f"theorem order{n} : GoodOrder {n} := by"
        yield "  apply orderOK_sound ["
        slabs = []
        for a in range(3, n//4 + 1):
            rows = []
            for b in range(a, (n-a)//3 + 1):
                row = [starter((a,b,c,n-a-b-c)) for c in range(b,(n-a-b)//2+1)]
                rows.append("[" + ",\n      ".join(map(str,row)) + "]")
            slabs.append("[" + ",\n     ".join(rows) + "]")
        yield "    " + ",\n    ".join(slabs) + "]"
        yield "  decide +kernel\n"
    yield "end Ober"


def mask(t):
    return sum(1 << (12*x+y) for x in t for y in t if x != y)


def triangles(people):
    if not people:
        yield []
        return
    x, *xs = people
    for y in xs:
        for z in xs:
            if y < z and len({x//3, y//3, z//3}) == 3:
                for rest in triangles([a for a in xs if a not in (y,z)]):
                    yield [(x,y,z)] + rest


def witness(night):
    # The table missing group i becomes column i of a 4x4 grid
    # without its diagonal. The three seats of each row retain that row.
    p = [None]*12
    for t in night:
        i, = set(range(4)) - {x//3 for x in t}
        for x in t:
            r = x//3
            p[x] = 3*r + i - (r < i)
    rep = sum(mask([p[x] for x in t]) for t in night)
    return rep, sum(y << (4*x) for x,y in enumerate(p))


def render(numbers, n):
    rows = (", ".join(map(str,numbers[i:i+n])) for i in range(0,len(numbers),n))
    return "[\n  " + ",\n  ".join(rows) + "]"


def orbits():
    nights = list(triangles(range(12)))
    assert len(nights) == 1296
    masks = [sum(map(mask, t)) for t in nights]
    representatives, perms = zip(*(witness(t) for t in nights))
    rep, = set(representatives)
    yield "import conjectures.oberwolfach_many.Symmetry\n\nnamespace Ober.Twelve"
    yield "set_option maxHeartbeats 0\nset_option maxRecDepth 16384\n"
    yield f"def reps := [{rep}]\n"
    for i in range(4):
        sl = slice(324*i,324*(i+1))
        yield f"def batch{i} : List ℕ := {render(masks[sl],4)}\n"
        yield f"theorem covers{i} : Reduces reps batch{i} := by"
        yield f"  apply transport_sound {render(perms[sl],6)}\n  decide +kernel\n"
    yield """def choices := batch0 ++ batch1 ++ batch2 ++ batch3

theorem choices_eq : candidates = choices := by
  apply eq_of_beq
  decide +kernel

theorem orbits : Reduces reps candidates := by
  rw [choices_eq]
  exact covers0 |>.append covers1 |>.append covers2 |>.append covers3

theorem search (v : ℕ) (hv : v ∈ reps) : noTriple (neighbors v candidates) = true := by
  rw [choices_eq]
  simp only [reps,List.mem_singleton] at hv
  subst v
  decide +kernel

end Ober.Twelve"""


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

    lo = 13
    for hi in [30, 37, 42, 45]:
        emit(f"Orders{hi}", orders(lo, hi))
        lo = hi+1
    emit("Orbits", orbits())


if __name__ == "__main__":
    main()
