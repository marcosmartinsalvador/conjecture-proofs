"""Supply local end-graph witnesses. Lean also compares every move to its decoded paths."""
from lean_data import HERE, lean, material, layouts
from lean_tiles import files


def arcs(end):
    l,r,Z = end
    E = set()
    for i,j,path in (l,r):
        E.update(zip([i]+path,path+[j]))
    for c in Z:
        E.update(zip(c,c[1:]+c[:1]))
    return E|{(j,i) for i,j in E}


def witnesses(z):
    (n,_,fixed),_,_,V,S,T = material(z)
    m = (n-1)//2
    A,B = arcs(S),arcs(T)

    def norm(f):
        s,v,b=f
        return s%8,v,b-m*(s//8)

    def diff(x,y):
        return norm(tuple(t-s for s,t in zip(V[x][1],V[y][1])))

    def half(x,y):
        return V[x][0]==V[y][0] and (V[x][0]>=2 or diff(x,y)==(4,0,m//2))

    def find(r,s,f):
        if s==4:
            i=next(i for i,(p,h) in enumerate(V) if p==r and norm(f)==norm(h))
            return i,0,0,0
        for x,y in sorted(A|B):
            if V[x][0]!=r or V[y][0]!=s or (s<2 and diff(x,y)!=norm(f)):
                continue
            if (x,y) in A&B:
                return x,y,0,0
            if m%2==0:
                for u,v in sorted(A if (x,y) in A else B):
                    if half(x,u) and half(y,v):
                        return x,y,u,v
        raise ValueError((n,r,s,f))

    return (V,S,T),[find(*a) for a in fixed]


def kind(piece):
    w,(l,r,Z)=piece
    x=0 if l[1]>=16*w else len(l[2])+1
    return x,len(l[2])+len(r[2])+2-x,list(map(len,Z))


def generate(group,filename):
    with (HERE/filename).open('w') as f:
        print('import conjectures.oberwolfach_full.Boundary',file=f)
        for name,*_ in group:
            print(f'import conjectures.oberwolfach_full.{name}',file=f)
        print('\nnamespace Ober.Data\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 8192',file=f)
        for name,tag,z,P,a,b in group:
            cap,W = witnesses(z)
            D = lean(list(map(len,cap[1][2])))
            print(f'\ndef cap{tag} : Cap := {lean(cap)}',file=f)
            print(f'def wit{tag} : List Witness := {lean(W)}',file=f)
            print(f'def moves{tag} : List Kind := {lean(list(map(kind,P)))}',file=f)
            print(f'theorem cert{tag} : Certified (menu moves{tag}) {a} {b} {D} := by',file=f)
            print(f'  rw [show moves{tag} = parts{tag}.map Piece.kind by decide +kernel]',file=f)
            print(f'  exact Grid.certified (g:=grid{tag}) (c:=cap{tag}) (W:=wit{tag}) inventory{tag} good{tag} checked{tag} (by decide +kernel)',file=f)
        print('\nend Ober.Data',file=f)


def groups():
    rows = []
    for (name,tag,z,P),(t,a,b,_) in zip(files(),layouts(),strict=True):
        assert tag==t
        rows.append((name,tag,z,P,a,b))
    for j in range(0,len(rows),4):
        yield 'Ends'+chr(65+j//4),rows[j:j+4]


if __name__=='__main__':
    for name,group in groups():
        generate(group,name+'.lean')
