"""Encode four-table strip programs and routes as Lean family certificates."""
from pathlib import Path
from verify import GROWTH, endpoints
from four import pieces, rules
from rotate import cycles, halves


def vector(v):
    return "⟨" + ",".join(map(str, v)) + "⟩"


def stages(rule):
    loops, events = rule.slots()
    tags = list(range(len(GROWTH[rule.form])))
    if rule.reverse:
        tags.reverse()
    out = []
    for i, loop in enumerate(loops):
        if loop is not None:
            out.append((tags.pop(0), i, loop))
        if i < len(events):
            out.append((4, i, events[i]))
    return out


def caps(rule, strip):
    """Trace the paths inside one strip, beginning at their turn."""
    clock = stages(rule)
    k = rule.frame.width
    used = set()

    def link(path):
        x, *middle, y = [2*(z+4)+strip for z in path]
        return vector((x, y, middle))

    def global_path(shift, path):
        return [x+8*shift for x in path]

    def render(path):
        return [rule.frame.vertex(strip, x, 0) for x in path]

    def paths(idx):
        return pieces()[idx][strip]

    def select(j, x, reverse):
        for i, data in enumerate(paths(clock[j][2])):
            if (j,i) in used:
                continue
            for p in (data, data[::-1]):
                if p[-1] == x:
                    used.add((j,i))
                    return p
        raise ValueError((j, x, reverse))

    loops, events = rule.slots()
    for s, (tag, start, idx) in enumerate(clock):
        if tag != 4:
            continue
        loop = loops[start+1]
        if loop is None:
            loop = rule.program[2]
        far = {8+p[0] for p in paths(loop)}
        for i, data in enumerate(paths(idx)):
            if (s,i) in used:
                continue
            up = data[0] in far
            if (data[-1] in far) != up:
                if k != 1:
                    continue
                p = data[::-1] if up else data
                used.add((s,i))
                t = select(s+1,p[-1],False)
                assert t[0]+8 == t[-1]
                expr = f".tail {s+1} {link(t)} (.start {s} false true {link(p)})"
                yield expr, render(p), {clock[s+1][0]:len(t)-1}
                continue
            used.add((s,i))
            side = str(up).lower()
            expr = f".start {s} {side} {side} {link(data)}"
            path = global_path(start, data)
            gains = {}
            direction = 1 if up else -1
            for j in range(s+direction, len(clock) if up else -1, direction):
                t, shift, _ = clock[j]
                fixed = t == 4
                base = 8*shift - (0 if fixed or up else 8)
                a = select(j,path[0]-base,up)
                b = select(j,path[-1]-base,up)
                expr = f".wrap {j} ⟨{side},{link(a)},{link(b)}⟩ ({expr})"
                if fixed:
                    path = global_path(shift,a[:-1])+path+global_path(shift,b[-2::-1])
                else:
                    gains[t] = len(a)+len(b)-2
                    if a[0]+8*(shift-up) == path[-1]:
                        path.reverse()
                    assert a[0]+8*(shift-up) == path[0] and b[0]+8*(shift-up) == path[-1]
            yield expr, render(path), gains
    assert len(used) == sum(len(paths(idx)) for _,_,idx in clock)


def encode_frame(rule, links, night):
    """Group tables by their complete growth signature, including ties."""
    lookup = {}
    for i, (_,p,_) in enumerate(links):
        for path in (p, p[::-1]):
            lookup[tuple(path[:2])] = i, path
    interior = {x for _,p,_ in links for x in p[1:-1]}
    routes, edges = [], set()
    for table in night:
        j = next(i for i, x in enumerate(table) if x not in interior)
        walk = table[j:] + table[:j+1]
        steps = []
        signature = [0]*4+[len(table)]
        while len(walk) > 1:
            edge = tuple(walk[:2])
            if edge in lookup:
                index, route = lookup[edge]
                assert walk[:len(route)] == route
                walk = walk[len(route)-1:]
                for i,n in links[index][2].items():
                    signature[i] += n
            else:
                index = 7
                edges.update((edge, edge[::-1]))
                walk = walk[1:]
            steps.append(walk[0]*8 + index)
        routes.append((tuple(signature), (walk[0], steps)))
    ordered = []
    for key in forms(rule):
        i = next(i for i,(k,_) in enumerate(routes) if k == key)
        ordered.append(routes.pop(i)[1])
    return ordered, edges


def bag(t, e, f):
    n = t.n
    m = (n-1)//2
    h = m//2
    fixed = range(2, 2+n-2*m)
    top = h if n % 2 else (m-1)//2
    low = 0 if n % 2 or not m % 2 else 1
    pure = [*range(1,t.t+1), *range(t.t+4*t.width+1,top+1)]
    mixed = [*range(low,t.t+1), *range(t.t+4*t.width+1,m-t.t-4*t.width), *range(m-t.t,m)]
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


def forms(rule):
    cols = GROWTH[rule.form]
    return list(zip(*cols, *((0,)*4 for _ in range(4-len(cols))),rule.sizes))


def arguments(rule):
    f = rule.frame
    m = (f.n-1)//2
    layout = vector((f.n, m, m//2+f.offset, f.t, f.width))
    clock = [t for t,_,_ in stages(rule)]
    links = [p for strip in (0,1) for p in caps(rule,strip)]
    edges = f.edges(rule.slots()[1])
    if f.n % 4 == 1:
        first, second = halves(f.n,edges)
    else:
        first = second = cycles(f.n,edges)
    b,e = encode_frame(rule,links,first)
    c,h = encode_frame(rule,links,second)
    code = bag(f,e,h)
    paths = ",\n    ".join(p for p,_,_ in links)
    return f"{layout} {clock} [\n    {paths}]\n    {b}\n    {c}\n    {code}"


def theorem(rule, name):
    lengths = " ".join(map(vector, forms(rule)))
    return (f"theorem {name} : Family {lengths} :=\n"
            f"  Layout.assemble {arguments(rule)} (by decide +kernel)\n")


header = """import conjectures.oberwolfach_many.Assembly

namespace Ober
set_option maxHeartbeats 0
set_option maxRecDepth 8192
"""
