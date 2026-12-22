"""Generate compact transition tables, with a witness turn for every step."""
from collections import Counter, deque

from lean_caps import groups
from lean_data import HERE, lean
from windows import windows, leftovers, paths


def cutoff(w,state):
    return max(32,32+state[0][0]-w.B)


def lower(w,state):
    return state[1][-1] if state[1] else w.lower


def transitions(w,state):
    ys,recent,prefix = state
    for v in range(lower(w,state),cutoff(w,state)):
        exchange = None
        if (ys[0]+w.b-v)%16==0 and ys[0]+w.b>v:
            if recent or w.isolated:
                end = w.finish(ys,recent,v)
                if end is None:
                    assert not w.isolated and prefix+(v,) in leftovers()
                else:
                    exchange = end[0][0][1]
        z,ds,script,k = w.advance(ys,recent,v)
        assert len(script)==1
        successor = None
        if v<32 or z[0]>w.B:
            p = None
            if prefix is not None and not w.isolated:
                q = prefix+(v,)
                if any(t[:len(q)]==q for t in leftovers()):
                    p = q
            successor = z,ds,p
        yield v,k-1,script[0][1],exchange,successor


def compress(w):
    # A row needs old cuts used by one of its moves, and any earlier
    # cuts that will still be needed by a successor. Back-propagate
    # the latter requirement before identifying equal shortened rows.
    start = ((w.a,),(),())
    queue = deque([start])
    rows = {}
    depth = Counter()
    while queue:
        s = queue.popleft()
        if s in rows:
            continue
        rows[s] = list(transitions(w,s))
        for _,k,_,flip,t in rows[s]:
            depth[s] = max(depth[s],k,int(bool(flip)))
            if t:
                queue.append(t)
    change = True
    while change:
        change = False
        for s,options in rows.items():
            for *_,t in options:
                if t and depth[t]>depth[s]+1:
                    depth[s] = depth[t]-1
                    change = True

    def name(state):
        ys,recent,p = state
        old = tuple((ys[i],recent[-i:][::-1]) for i in range(1,1+depth[state]))
        return ys[0],lower(w,state),old,p

    def render(key):
        y,lo,old,p = key
        cuts = [(z,list(D)) for z,D in old]
        trace = 'none' if p is None else 'some '+lean(list(reversed(p)))
        return y,lo,cuts,trace

    chosen = {name(s):s for s in rows}
    keys = {key:i+1 for i,key in enumerate(chosen)}
    indices = {str(p):i for i,p in enumerate(w.layout['pieces'])}
    assert len(indices)<256

    def code(k,p,flip,t):
        target = keys[name(t)] if t else 0
        j = indices[str(flip)] if flip else 0
        return k+4*indices[str(p)]+1024*j+262144*target

    return [(render(key),[code(*step) for _,*step in rows[s]]) for key,s in chosen.items()]


def generate(w,tag,name,filename):
    scripts = [[w.layout['pieces'].index(next(p for p in w.turns[i,()]
                if p[1]+w.B<=47 and paths(p)-p[1]<=w.B))] for i in range(16)]
    rows = compress(w)
    D = [23] if w.isolated else []
    print(tag,len(rows),sum(len(c) for _,c in rows))
    with (HERE/filename).open('w') as f:
        print('import conjectures.oberwolfach_full.Machine',file=f)
        print(f'import conjectures.oberwolfach_full.{name}',file=f)
        print('\nnamespace Ober.Data\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 8192',file=f)
        print(f'\ndef rows{tag} : List Window.Row := [',file=f)
        print(',\n'.join('  '+lean(row) for row in rows)+']',file=f)
        print(f'theorem covers{tag} : Window.Works {w.a} {w.b} {w.lower} {lean(D)} :=',file=f)
        print(f'  Window.check_sound (B:={w.B}) (U:={lean(scripts)}) (rows:=rows{tag}) cert{tag} (by decide +kernel)',file=f)
        print('\nend Ober.Data',file=f)


if __name__=='__main__':
    for name,group in groups():
        for _,tag,z,*_ in group:
            if tag[0]!='A':
                w = windows()[z['order'],23 if tag[0]=='W' else 24]
                generate(w,tag,name,'Cases'+tag+'.lean')
