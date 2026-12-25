# tame.py file.. : the condition `tame` of Build.lean for single pieces: with all white knights gone no black piece comes to a square of an open column or row
import sys
from kit import rd
S=[(1,0),(-1,0),(0,1),(0,-1)];D=[(1,1),(1,-1),(-1,1),(-1,-1)];J=[(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)]
def test(fn):
    st,g,cols,rows=rd(fn);R=set(rows[0])|set(rows[1]);g=dict(g);op=set();kn={}
    for s in st:
        seen=set()
        for z in s['st']:
            op.add(z[0])
            if len(z)==3 and isinstance(z[1],tuple):
                if z[1] not in seen:kn[z[1]]=1
                seen|={z[1],z[2]};op.add(z[2])
        op.add(s['end'])
        for z in s['st']:
            if isinstance(z[1],str) and z[1] in 'XY' and z[2][0] in 'UD':cols.append((z[2][0],z[2][1],0))
        for q in (s['X'],s['Y']):
            if q[0] in 'UD':cols.append((q[0],q[1],0))
    C=set(c[1] for c in cols);h=[l.split() for l in open(fn) if l.startswith('HALF')];a,b=(int(h[0][1]),int(h[0][2])) if h else (-999,999)
    a,b=(a if a<-90 else a+1),(b if b>90 else b-1) # HALF: a row that is open only up to the king's square; that square itself is no part of it
    def line(x,y):return x in C or (y in R and a<=x<=b)
    def sq(x,y):
        if line(x,y):return '.'
        if (x,y) in kn:return 'N'
        if (x,y) in op:return '.'
        if (x,y) in g:return g[(x,y)]
        return 'P' if y-1 in R else 'p'
    bad=[]
    for (x,y),c in g.items():
        c=sq(x,y)
        if c=='n':bad+=[(x,y,c,d) for d in J if line(x+d[0],y+d[1])]
        for d in (D if c=='b' else S if c=='r' else S+D if c=='q' else []):
            u,v=x,y
            while True:
                u+=d[0];v+=d[1]
                if line(u,v):bad.append((x,y,c,d));break
                if sq(u,v) not in '.N':break
    return sorted(C),sorted(R),bad
for f in sys.argv[1:]:
    print(f.split('/')[-1],*test(f))
