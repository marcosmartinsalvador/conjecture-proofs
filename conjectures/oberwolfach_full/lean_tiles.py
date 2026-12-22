"""Index local slots by 16 * layer + position. Produce Lean validity tests."""
from collections import Counter
from lean_data import HERE, lean, material, layouts, read
from layout import P as tracks


def shift(f,t):
    s,v,b=f
    return s,v,b+t*v


def convert(z,raw):
    w,x,p,q,*extra = raw
    # In the source the offsets for each track are consecutive.
    slots = []
    i = 0
    for _,v in tracks:
        d = abs(v)
        slots.extend(16*t+i+j for t in range(w) for j in range(d))
        i += d
    ids = [(i,j) for i,(_,v) in enumerate(tracks) for j in range(abs(v))]
    slots.extend(16*w+ids.index(tuple(t)) for t in z['port'])

    def link(p):
        return slots[p[0]],slots[p[-1]],[slots[j] for j in p[1:-1]]

    return w,(link(p),link(q),[[slots[i] for i in c] for c in extra])


def options(z,pieces):
    (n,flow,_),V,*_ = material(z)
    m = (n-1)//2

    def norm(a,b,f):
        s,v,x = f
        return a,b,s%8,v,x-m*(s//8)

    def pos(x):
        r,f=V[x%16]
        return r,shift(f,x//16)

    counts = [[Counter() for _ in flow] for _ in range(max(p[0] for p in pieces))]
    for w,(l,r,Z) in pieces:
        E = set()
        for i,j,path in (l,r):
            E.update(zip([i]+path,path+[j]))
        for c in Z:
            E.update(zip(c,c[1:]+c[:1]))
        D = {}
        for x,y in sorted(E|{(j,i) for i,j in E}):
            a,p=pos(x)
            b,q=pos(y)
            D[norm(a,4,p)] = x
            D[norm(a,b,tuple(t-s for s,t in zip(p,q)))] = 128+128*x+y
        for t in range(w):
            for j,(a,b,f) in enumerate(flow):
                counts[t][j][D[norm(a,b,shift(f,t))]] += 1
    return [[[i for i,n in c.most_common()] for c in level] for level in counts]


def allpieces():
    carriers = {g:p for g,B,p in read('carriers')}
    pairs = dict(read('pairs'))
    for tag,a,b,z in layouts():
        g=z['order']
        raw = z['pieces']
        if tag[0]=='A':
            raw = raw[:1]+carriers[g]+pairs[g]
        yield tag,z,[convert(z,v) for v in raw]


def pack(piece):
    w,((a,b,p),(c,d,q),extra)=piece
    x,y=(extra+[[],[]])[:2]
    fields=[w,a,b,c,d,len(p),len(q),len(x),len(y)]+p+q+x+y
    assert max(fields)<128 and len(extra)<=2
    return sum(t<<(7*i) for i,t in enumerate(fields))


def generate(tag,z,pieces,f):
    _,slots,entry,*_ = material(z)
    sheet = options(z,pieces)
    print(f'\ndef grid{tag} : Grid := ⟨book{tag},{lean(slots)},{lean(entry)}⟩',file=f)
    print(f'def sheet{tag} : Grid.Sheet := {lean(sheet)}',file=f)
    print(f'theorem good{tag} : grid{tag}.validSheet 0 sheet{tag} = true := by decide +kernel',file=f)
    print(f'def parts{tag} : List Piece := {lean(list(map(pack,pieces)))}.map Piece.decode',file=f)
    print(f'theorem checked{tag} : parts{tag}.all (Grid.validPiece grid{tag}.entry sheet{tag}) = true := by decide +kernel',file=f)


def generate_data(parts,filename):
    with (HERE/filename).open('w') as f:
        print('import conjectures.oberwolfach_full.Tiles\nimport conjectures.oberwolfach_full.Ledgers',file=f)
        print('\nnamespace Ober.Data\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 8192',file=f)
        for tag,z,P in parts:
            generate(tag,z,P,f)
        print('\nend Ober.Data',file=f)


def files():
    for index,(tag,z,P) in enumerate(allpieces()):
        name = 'Parts'+chr(65+index) if index<26 else 'PartsX'+str(index)
        yield name,tag,z,P


if __name__=='__main__':
    for name,tag,z,P in files():
        generate_data([(tag,z,P)],name+'.lean')
