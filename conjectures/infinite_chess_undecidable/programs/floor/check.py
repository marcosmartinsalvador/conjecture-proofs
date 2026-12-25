# check.py : UOk (Build.lean) on a floor; b counted in rows of the picture
from comp import CODE
def uok(F,maxi=30):
    p=F.pic();H=F.H;m=F.m;bad=[]
    sq=lambda x,y:CODE[p[y][x]] if 0<=x<m and 0<=y<H else None
    def opn(x,y):
        if x==F.s or x==F.t:return True
        return any(y==r[1] and ((x<=r[2]) if r[0] else (r[2]<=x)) for r in F.rows)
    def enc(x,y,d): # a piece that is no white knight stands in the picture before any open square
        for _ in range(32):
            x+=d[0];y+=d[1]
            if opn(x,y):return False
            c=sq(x,y)
            if c is None:return False
            if c not in (0,10):return True
        return False
    S=[(1,0),(-1,0),(0,1),(0,-1)];D=[(1,1),(1,-1),(-1,1),(-1,-1)];J=[(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)]
    for y in range(32,H-32):
        for x in range(m):
            c=sq(x,y)
            if c==2:
                for d in J:
                    if opn(x+d[0],y+d[1]):bad.append((x,y,'n',d))
            for d in (D if c==3 else S if c==4 else S+D if c==5 else []):
                if not enc(x,y,d):bad.append((x,y,'?pnbrq'[c],d))
    for y in range(H):
        if sq(F.s,y) or sq(F.t,y):bad.append(('col',y))
    for l,y,e in F.rows:
        for x in (range(0,e+1) if l else range(e,m)):
            if sq(x,y) or sq(x,y+1)==1:bad.append(('row',x,y))
        if not 64<=y<H-64:bad.append(('row',y))
    for b in bad[:maxi]:print('  untame',b)
    return len(bad)
