# conv.py : Black's plans are written in the order of `moves` (Window.lean); here they are put in the order of `movesF` (Fast.lean),
# the fast check. plan(lines, state, certificate) takes the three texts of export.py and gives the new certificate.
# As a program: python3 conv.py FPlan0.lean .. rewrites old files in place.
import re,sys
sys.setrecursionlimit(100000)
DIRS=[1,-1,32,-32,33,-33,31,-31];HOPS=[65,-65,63,-63,34,-34,30,-30];LOW=[-33,-31];HIGH=[33,31]
cell=lambda w,i:(w>>(4*i))&15 if i>=0 else 0
def stp(D,i):return max(i+D,0)
def put(w,i,c):return w^((cell(w,i)^c)<<(4*i))
def inner(m,i):x,y=i%32,i//32;return m<=x and x+m<=31 and m<=y and y+m<=31
BAD=(0,0,0,0,0)
def walk(w,D,i):
    for _ in range(32):
        i=stp(D,i)
        if cell(w,i):return i
    return 0
def line(L,j,D):
    for n,l in enumerate(L):
        if l==(j,D):return n+2
    return 0
def seen(L,st,D,i):
    j=walk(st[0],D,i);c=cell(st[0],j)
    if c==13:return True
    if c!=8:return False
    n=line(L,j,D);return n==0 or n==st[2] or n==st[3]
def lift(w,a):return put(w,a-100,0) if a>=100 else w
def comes(L,w,t,a):
    for E in DIRS:
        j=walk(w,E,t)
        if a>=100:
            if j==a-100:return True
        elif cell(w,j)==8 and line(L,j,E) in (0,a):return True
    return False
def land(L,st,t):
    w,k,a,b,u=st;o=[]
    if a and comes(L,w,t,a):o.append((put(lift(w,a),t,13),k,100+t,b,1 if u==0 else 3))
    if b and comes(L,w,t,b):o.append((put(lift(w,b),t,13),k,a,100+t,2 if u==0 else 3))
    return o
def exitQ(st,l):
    w,k,a,b,u=st
    if l==0:return [BAD]
    o=[]
    if a and a!=l:o.append((lift(w,a),k,l,b,1 if u==0 else 3))
    if b and b!=l:o.append((lift(w,b),k,a,l,2 if u==0 else 3))
    return o
def mv(st,s,t,c):return (put(put(st[0],s,0),t,c),)+st[1:]
def disc(L,st,j,D):
    if not inner(3,j):return [BAD]
    if not seen(L,st,D,j):return []
    w=st[0]
    if cell(w,j)==10:return [mv(st,j,stp(E,j),10) for E in HOPS if cell(w,stp(E,j))<8]
    o=[mv(st,j,j+32,9)] if cell(w,j+32)==0 else []
    return o+[mv(st,j,stp(E,j),9) for E in HIGH if 0<cell(w,stp(E,j))<8]
def pawnM(st):
    w,k=st[:2];o=[]
    for D in LOW:
        t=stp(D,k);c=cell(w,t)
        if c==0:
            if cell(w,stp(-32,t))==9:o.append(mv(st,stp(-32,t),t,9))
        elif c<8:
            for E in LOW:
                if cell(w,stp(E,t))==9:o.append(mv(st,stp(E,t),t,9))
    return o
def moves(L,st):
    w,k=st[:2];o=[]
    if not inner(5,k):return [BAD]
    for D in HOPS:
        t=stp(D,k)
        if cell(w,t)<8:
            for E in HOPS:
                s=stp(E,t)
                if cell(w,s)==10:o.append(mv(st,s,t,10))
    o+=pawnM(st)
    for D in DIRS:
        i=k
        for n in range(33):
            if n==32:o.append(BAD);break
            i=stp(D,i);c=cell(w,i)
            if c==0:o+=land(L,st,i);continue
            if c<8:o+=land(L,st,i) if inner(1,i) else [BAD]
            elif c==8:o+=exitQ(st,line(L,i,D))
            elif c!=13:o+=disc(L,st,i,D)
            break
    return o
def movesF(L,st):
    # the same checks in the order of Rays.movesF: ends of the king's rays, queens (highest square first), knights, pawns
    w,k,a,b,u=st;o=[];V=set()
    for D in DIRS:
        i=k
        while True:
            i=stp(D,i);c=cell(w,i)
            if c<8:V.add(i)
            if c:break
        if c==8:o+=exitQ(st,line(L,i,D))
        elif c>8:assert c!=13;o+=disc(L,st,i,D)
        else:assert inner(1,i)
    V=sorted(V,reverse=True)
    if a:o+=[(put(lift(w,a),t,13),k,100+t,b,1 if u==0 else 3) for t in V if comes(L,w,t,a)]
    if b:o+=[(put(lift(w,b),t,13),k,a,100+t,2 if u==0 else 3) for t in V if comes(L,w,t,b)]
    for t in sorted((stp(D,k) for D in HOPS if cell(w,stp(D,k))<8),reverse=True):
        for f in sorted((stp(E,t) for E in HOPS if cell(w,stp(E,t))==10),reverse=True):o.append(mv(st,f,t,10))
    return o+pawnM(st)
def rep(st,s,t):
    w,k,a,b,u=st;c=cell(w,s);return (put(put(w,s,0),t,c),t if c==6 else k,0 if a==100+t else a,0 if b==100+t else b,u)
# ---- certificates: None or ('stop',s,t,i,r) or ('go',s,t,c,r)
def parse(x):
    tk=re.findall(r'\(|\)|[^\s()]+',x);p=[0]
    def node():
        t=tk[p[0]];p[0]+=1
        if t=='(':
            r=node();assert tk[p[0]]==')';p[0]+=1;return r
        if t in ('.nil','N'):return None
        if t in ('.stop','S'):
            q=[int(z) for z in tk[p[0]:p[0]+3]];p[0]+=3;return ('stop',*q,node())
        assert t in ('.go','G'),t
        q=[int(z) for z in tk[p[0]:p[0]+2]];p[0]+=2;c=node();return ('go',*q,c,node())
    r=node();assert p[0]==len(tk);return r
def flat(c):
    o=[]
    while c:o.append(c);c=c[-1]
    return o
def conv(L,ms,c,new):
    A={}
    c=flat(c);assert len(c)==len(ms),(len(c),len(ms))
    for m,x in zip(ms,c):A.setdefault(m,x)
    assert set(new)<=set(A),'Rays.movesF has a check that moves does not have: look at the window by hand';out=[]
    for m in new:
        x=A[m]
        if x[0]=='stop':out.append('.stop %d %d %d'%x[1:4])
        else:
            r=rep(m,x[1],x[2]);out.append('.go %d %d %s'%(x[1],x[2],conv(L,moves(L,r),x[3],movesF(L,r))))
    s='.nil'
    for x in reversed(out):s='('+x+' '+s+')'
    return s
D2={'(1, 0)':1,'(0, 1)':-1,'(32, 0)':32,'(0, 32)':-32,'(33, 0)':33,'(0, 33)':-33,'(31, 0)':31,'(0, 31)':-31}
def plan(L,st,c):
    L=[(int(a),D2[b]) for a,b in re.findall(r'\((\d+), (\(\d+, \d+\))\)',L)];w=st.split(',');st=(int(w[0],0),)+tuple(int(z) for z in w[1:])
    return conv(L,moves(L,st),parse(c),movesF(L,st))
def text(i,l,s,T,c):return 'def p%s : Plan := (%s, ⟨%s⟩,\n%s)\ntheorem p%s_ok : p%s.Ok := Rays.planF_ok\n  %s (by decide +kernel)'%(i,l,s,T,i,i,plan(l,s,c))
if __name__=='__main__':
    for f in sys.argv[1:]:
        s=open(f).read();s=re.sub(r'def p(\d+) : Plan := \((\[.*?\]), ⟨(.*?)⟩,\n(.*)\)\ntheorem p\d+_ok : p\d+\.Ok := ⟨(.*), by decide \+kernel⟩',lambda m:text(*m.groups()),s)
        open(f,'w').write(s.replace('undecidable.Floor\n','undecidable.FastCheck\n'))
