"""Explore reachable states, certifying every sorted list above the cutoffs."""
from collections import deque
from carriers import paths
from verify import inventory, cap_paths, read, piece
from windows import windows, leftovers


def explore(w,record=lambda script:None):
    g = w.layout['order']
    missing = set()
    seen = set()
    # Keep short prefixes individually so failures there can be listed exactly.
    first = (23,) if w.isolated else ()
    start = ((w.a,),(),sum(first)%16,first)
    queue = deque([start])
    while queue:
        ys,recent,r,prefix = state = queue.popleft()
        if state in seen:
            continue
        seen.add(state)
        lo = recent[-1] if recent else w.lower
        assert lo<48
        for v in range(lo,64):
            residue = (r+v)%16
            if (recent or w.isolated) and residue==g%16:
                end = w.finish(ys,recent,v)
                if end is None:
                    assert prefix is not None and v<48, (g,state,v)
                    missing.add(prefix+(v,))
                else:
                    if not recent:
                        assert end[2]>=1
                    record(end[0])
            z,ds,script,_ = w.advance(ys,recent,v)
            record(script)
            if v>=32 and z[0]<=w.B:
                continue
            assert v<48, (g,state,v)
            new = prefix+(v,) if prefix is not None and len(prefix)<3 else None
            queue.append((z,ds,residue,new))
    return len(seen),missing


def verify():
    from construct import schedule
    from check import check
    required = [(g,23) for g in range(1,17)]+[(7,24),(8,24)]
    assert [(row[-1]['order'],row[0]) for row in read('windows')]==required
    states = turns = 0
    missing = set()
    for (g,L),w in windows().items():
        z = w.layout
        assert 3<=w.lower<=24 and 2<=w.depth<=4 and w.b+w.B<=47
        assert len(w.isolated)==(23 if g in (7,8) and L==23 else 0)
        inventory(z,g,split=True,isolated=w.isolated)
        for half in (0,1):
            row = half if g%4==1 else None
            assert cap_paths(z,half==1 and g%8==5,True,row,w.isolated)==[w.a,w.b]
        for p in z['pieces']:
            piece(z,(g-1)//2,*p)
        assert w.unit[:2]==[1,0] and len(w.unit)==4
        for p in z['pieces'][1:]:
            assert p[1]>0 and all(w.lower<=len(c)<32 for c in p[4:])
            turns += 1
        for i in range(16):
            assert any(p[1]+w.B<=47 and paths(p)-p[1]<=w.B
                       for p in w.turns[i,()])
        count,bad = explore(w)
        states += count
        missing.update(bad)
    assert sorted(missing)==sorted(tuple(s) for s,_ in read('leftovers'))
    for sizes in leftovers():
        check(sizes,schedule(sizes))
    print('Checked',turns,'turns,',states,'states and',len(missing),'direct schedules.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    verify()
