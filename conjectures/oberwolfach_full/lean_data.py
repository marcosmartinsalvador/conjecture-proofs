"""Translate the finite witnesses to closed Lean terms. No search is trusted."""
from collections import defaultdict
from pathlib import Path
import json

from layout import P, R

HERE = Path(__file__).resolve().parent


def read(name):
    with (HERE/(name+'.jsonl')).open() as f:
        return list(map(json.loads,f))


def lean(x):
    if isinstance(x,list):
        return '['+','.join(map(lean,x))+']'
    if isinstance(x,tuple):
        return '⟨'+','.join(map(lean,x))+'⟩'
    return str(x)


def layouts():
    for z,cap in zip(read('patterns'),read('split')):
        g,a,b,l,h,V,E = cap
        assert g==z['order']
        yield 'A'+str(g),a,b,dict(z,lo=l,hi=h,cap=V,edges=E)
    for lower,_,_,a,b,z in read('windows'):
        yield ('W' if lower==23 else 'U')+str(z['order']),a,b,z


def half(z,h):
    """Emit the actual end paths, including both half-night changes."""
    g = z['order']
    edges = z['edges']
    if g%8==5 and h:
        (a,b),(x,y) = edges[:2]
        edges = [[a,y],[x,b]]+edges[2:]
    V = z['cap']
    E = []
    m = (g-1)//2
    for i,j in edges:
        (r,s,b),(p,t,e) = V[i],V[j]
        if g%4==1 and p==r==h and (t-s)%8==4 and e-b-m*((t-s)//8)==m//2:
            E.extend([(i,len(V)),(len(V),j)])
        else:
            E.append((i,j))
    adj = defaultdict(list)
    for i,j in E:
        adj[i].append(j)
        adj[j].append(i)
    paths = []
    for i in (0,2):
        v = i
        p = [v]
        while v!=i+1:
            v = next(x for x in adj[v] if x not in p)
            p.append(v)
        paths.append((p[0],p[-1],p[1:-1]))
    Z = [z['extra']] if 'extra' in z else []
    return (*paths,Z)


def material(z):
    g,l,h = z['order'],z['lo'],z['hi']
    n = 16*(l+h)+g
    slots = []
    ids = {}
    for i,(s,v) in enumerate(P):
        for j in range(abs(v)):
            ids[i,j] = len(slots)
            b = z['shift'][i]+s*(l+h)+l*v+(j if v>0 else -j)
            slots.append((int(i>=4),(s,v,b)))
    ports = tuple(ids[tuple(t)] for t in z['port'])
    flow = [(r,4,f) for r,f in slots]
    for k,p,a in z['records']:
        r,s,v = R[k]
        b = a+s*(l+h)+v*(h if p else l)
        f = s+p*v,v*(1-2*p),b
        if r==2:
            flow.append((0,1,f))
        else:
            flow.extend([(r,r,f),(r,r,tuple(-d for d in f))])
    V = [(r,(s,0,b+s*(l+h))) if r<2 else (2+b,(0,0,0)) for r,s,b in z['cap']]
    if g%4==1:
        V.append((2,(0,0,0)))
    fixed = [(r,4,f) for r,f in V[2:]]
    E = z['edges'][:]
    if g%8==5:
        E[1] = [E[0][0],E[1][1]]
    if 'extra' in z:
        Z = z['extra']
        E.extend(zip(Z,Z[1:]+Z[:1]))
    for i,j in E:
        (r,u),(p,v) = sorted([V[i],V[j]])
        if p>=2:
            continue
        f = tuple(y-x for x,y in zip(u,v))
        fixed.append((r,p,f))
        if r==p:
            fixed.append((r,p,tuple(-d for d in f)))
    for s in range(2,2+n-2*((n-1)//2)):
        for r in range(2):
            fixed.append((r,s,(0,0,0)))
    return (n,flow,fixed),slots,ports,V,half(z,0),half(z,1)


def generate_ledgers():
    unique = {}
    with (HERE/'Ledgers.lean').open('w') as f:
        print('import conjectures.oberwolfach_full.Ledger\n\nnamespace Ober.Data',file=f)
        print('set_option maxHeartbeats 4000000\nset_option maxRecDepth 4096',file=f)
        for tag,a,b,z in layouts():
            data = lean(material(z)[0])
            first = unique.setdefault(data,tag)
            if tag==first:
                print(f'\ndef book{tag} : Ledger := {data}',file=f)
                print(f'theorem inventory{tag} : book{tag}.ok = true := by decide +kernel',file=f)
            else:
                print(f'\nabbrev book{tag} := book{first}',file=f)
                print(f'theorem inventory{tag} : book{tag}.ok = true := inventory{first}',file=f)
        print('\nend Ober.Data',file=f)


def generate_leftovers():
    import sys
    sys.path.insert(0,str(HERE.parent/'oberwolfach_three'))
    from rotate import halves,cycles
    with (HERE/'Leftovers.lean').open('w') as f:
        print('import conjectures.oberwolfach_full.Small\n\nnamespace Ober.Data',file=f)
        print('set_option maxHeartbeats 4000000\nset_option maxRecDepth 4096',file=f)
        data = read('leftovers')
        for j,(sizes,E) in enumerate(data):
            n = sum(sizes)
            S,T = list(halves(n,E)) if n%4==1 else [cycles(n,E)]*2
            S.sort(key=len)
            T.sort(key=len)
            print(f'\ntheorem base{j} : OP {lean(sizes)} :=',file=f)
            print(f'  checkBase_sound (S:={lean(S)}) (T:={lean(T)}) (by decide +kernel)',file=f)
        print(f'\ndef exceptions : List (List ℕ) := {lean([s for s,_ in data])}',file=f)
        print('\ntheorem direct {L} (h : L ∈ exceptions) : OP L := by',file=f)
        print('  simp only [exceptions,List.mem_cons,List.not_mem_nil,or_false] at h',file=f)
        print('  rcases h with '+'|'.join(['rfl']*len(data)),file=f)
        for j in range(len(data)):
            print('  · exact base'+str(j),file=f)
        print('\nend Ober.Data',file=f)


if __name__=='__main__':
    generate_ledgers()
    generate_leftovers()
