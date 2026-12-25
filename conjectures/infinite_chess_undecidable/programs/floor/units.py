# units.py : the floors. Every floor: its lines (32 rows on both sides), the lanes that only pass, and ways between lanes and pieces that router.py finds.
import sys,os
from comp import *
import check
import numpy as np
from router import Occ,route,cells,half,phase,dist,ends
OUT=os.environ.get('OUT','/tmp/')
# columns: S1, T1, width ; lanes of the two kinds of line: kind of corridor, column of the room 0, its row modulo 8 (counted from the line)
S1,T1,MM=map(int,os.environ.get('GEO','88,245,475').split(','))
LA,LS=map(int,os.environ.get('LANES','98,70').split(',')) # the lane a counted from T1, and the room that a lane going down needs on its right (its way over a row moves it to the side)
LANES={True:{'s':('Ur',S1+48,0),'a':('Dr',T1+LA,0),'r':('Dr',T1+LA+LS,0)},False:{'s':('Dr',S1+16,0),'a':('Ur',T1+LA,0),'b':('Dr',T1+LA+26,0),'r':('Ur',T1+LA+26+LS,0)}}
class Lane:
    # the lane of a line: the line lies between the rows y0-1 and y0
    def __init__(s,up,p,y0):s.k,s.x,ph=LANES[up][p];s.o=(s.x,y0+ph);s.up=s.k[0]=='U'
def through(F,up,p,y0,y1=None,who='',ext=32):
    # an unused lane from 32 rows below the line y0 to 32 rows above the line y1
    l=Lane(up,p,y0);a,b=y0-ext,(y1 if y1 is not None else y0)+ext
    if y1 is not None:assert (y1-y0)%8==0
    n0,n1=(a-l.o[1],b-l.o[1]) if l.up else (l.o[1]-b,l.o[1]-a)
    w=Way(F,l.k,l.o,(n0-7)//8*8,who);w.straight(((n1+7)//8*8-(n0-7)//8*8)//4);return w
_lines={}
def lines(up): # the 32 rows below and above a line of this kind
    if up not in _lines:
        F=Floor('x',(S1,T1,MM),64,up,up)
        for p in LANES[up]:through(F,up,p,32,None,ext=48).done()
        assert not F.bad;_lines[up]=F.pic()
    return _lines[up]
class No(Exception):pass
class Build:
    def __init__(s,name,H):
        s.up={'T':True,'F':False}.get(name[0]);lo,hi=(None if name=='F_last' else name[0]=='T' and name!='mid'),(None if name=='T_last' else name[0]=='T' or name=='mid')
        s.F=Floor(name,(S1,T1,MM),H,lo,hi);s.H=H;s.cols=(S1,T1);s.lo=lo;s.hi=hi;s.used=set();s.y={'lo':32,'hi':H-32};s.occ=Occ(MM,H);s.occ.box(S1,S1,0,H-1);s.occ.box(T1,T1,0,H-1)
        for side,k in (('lo',lo),('hi',hi)):
            if k is None:s.occ.box(0,MM-1,*((0,31) if side=='lo' else (H-32,H-1)));continue
            y=s.y[side]
            for p in LANES[k]:x=LANES[k][p][1];s.occ.box(x-8,x+10,*((0,63) if side=='lo' else (H-64,H-1)))
        s.F.edge=[(e[0],e[1],e[2]) for e in edges(name)]
    def lane(s,side,p):return Lane(s.lo if side=='lo' else s.hi,p,s.y[side])
    def through(s,p):
        # the lane passes the floor
        s.used|={('lo',p),('hi',p)};l=s.lane('lo',p);w=through(s.F,s.lo,p,32,s.H-32,p+':',ext=40);s.occ.box(l.x-8,l.x+10,0,s.H-1);w.done();d=lambda q:s.dist(q,p);up=l.up
        a=(lambda k:k[1]>=32) if up else (lambda k:k[1]<s.H-32);b=(lambda k:k[1]>=s.H-32) if up else (lambda k:k[1]<32)
        t='T' if s.lo else 'F';low,high=t+('0' if s.lo else '1')+p,t+('1' if s.lo else '0')+p
        i0,i1=(low,high) if up else (high,low);h=len(w.steps)//2
        w.way(lambda i:i0 if i<=h else i1,a,b);return w
    def enter(s,side,p):
        # a way that comes into the floor over the line `side` on the lane p, as far as 32 rows inside
        s.used.add((side,p));l=s.lane(side,p);y=s.y[side];n0=-48;w=Way(s.F,l.k,l.o,n0,p+':');w.lab=s.lab(side,p);w.fresh=True
        while (w.cut[1]<y+32) if l.up else (w.cut[1]>=y-32):w.straight(1)
        w.in_=(lambda k:k[1]>=y) if l.up else (lambda k:k[1]<y);w.mark=len(w.steps);return w
    def lab(s,side,p):
        k=s.lo if side=='lo' else s.hi;t='T' if k else 'F'
        if s.F.name=='mid':return t+'0'+p
        return t+('01' if k else '10')[side=='hi']+p
    def find(s,st,goal,extra=(),who=''):
        # the parts of a way from one state to another one ; its squares are taken
        ex=s.extras(extra)
        r=route(s.occ,st,goal,ex,free=s.free)
        if r is None:raise No('no way for %s from %s %s'%(who,st[0],st[1]))
        k,cut,ph=st
        for x in r[1]:
            if x[0]=='+':xs,ys,d=half(k,ph);s.occ.put(xs,ys,cut);cut=add(cut,d);ph=4-ph
            else:xs,ys=cells(x[0]);s.occ.put(xs,ys,x[1]);k,cut,ph=ends(x[0],x[1])[1]
        return r[1]
    def track(s,st,parts):
        # the squares of a way
        k,cut,ph=st;X=[];Y=[]
        for x in parts:
            if x[0]=='+':xs,ys,d=half(k,ph);X.append(xs+cut[0]);Y.append(ys+cut[1]);cut=add(cut,d);ph=4-ph
            else:xs,ys=cells(x[0]);X.append(xs+x[1][0]);Y.append(ys+x[1][1]);k,cut,ph=ends(x[0],x[1])[1]
        return (np.concatenate(X)+40,np.concatenate(Y)+40) if X else (np.zeros(0,int),)*2
    def all(s,L,exit_):
        # the parts of all the ways in L (from, to, what may be crossed). At first the ways may use the same squares, then this costs more and more until they are apart
        use=np.zeros_like(s.occ.a,dtype=np.int32);hist=np.zeros_like(use);P={};Q={};s.zone(*exit_,False);n=int(os.environ.get('ROUNDS','30'))
        for r in range(n):
            for i in range(len(L)):
                if i in P:
                    x,y=Q[i]
                    if r and not (use[y,x]>1).any():continue
                    np.subtract.at(use,(y,x),1)
                parts=route(s.occ,L[i][0],L[i][1],s.extras(L[i][2]),free=s.free,soft=(use>0)*(1+r)+hist)
                if parts is None:raise No('no way for leg %d'%i)
                P[i]=parts[1];Q[i]=x,y=s.track(L[i][0],P[i]);np.add.at(use,(y,x),1)
            if use.max()<=1:break
            hist+=(use>1)*2
        else:raise No('ways cross: %s'%','.join(str(i) for i in Q if (use[Q[i][1],Q[i][0]]>1).any()))
        for x,y in Q.values():s.occ.a[y,x]=True
        s.zone(*exit_,True);return P
    def extras(s,extra):
        def cond(c):return lambda d:any(d[0]==x if ax=='x' else d[1]==x for ax,x in c)
        g={};[g.setdefault(n,[]).extend(c) for n,c in extra];return [(n,cond(c)) for n,c in g.items()]
    def walk(s,w,parts):
        for x in parts:
            if x[0]=='+':w.straight(1)
            else:w.add(x[0],h=0);assert w.marks[x[0]][2]==x[1],(x,w.marks[x[0]])
        return w
    def go(s,w,goal,extra=()):return s.walk(w,s.find((w.k,w.cut,phase(w.k,w.o,w.cut)),goal,extra,w.who))
    def free(s,n,d):
        # a piece that crosses a column or a row (caps: both): the line itself is not in its way
        xs,ys=cells(n);a=s.occ.a;old=a.copy()
        if n[:5]!='cross':
            for c in (S1,T1):a[40+0:40+s.H,40+c]=False
        if n[:4]!='over':
            for r in s.F.rows:a[40+r[1]:42+r[1],40:40+MM]=False
        h=s.occ.hit(xs,ys,d);s.occ.a=old;return not h
    def exit(s,side,p):
        # the last cut before the zone
        l=s.lane(side,p);y=s.y[side];z=y-32 if l.up else y+32;n=-600
        while (C[l.k].step(l.o,n+4)[0][1]<=z) if l.up else (C[l.k].step(l.o,n+4)[0][1]>=z):n+=4
        return l.k,C[l.k].step(l.o,n)[0],n%8
    def leave(s,w,side,p,extra=(),room=0):
        # on to the lane p and out over the line `side`
        goal=s.exit(side,p);s.zone(side,p,False);s.go(w,goal,extra);s.zone(side,p,True);s.over(w,side,p);return w
    def zone(s,side,p,v):
        # the last half period of a way out reaches into the zone near the line, so the zone is opened for this lane
        l=s.lane(side,p);s.occ.box(l.x-8,l.x+10,*((0,63) if side=='lo' else (s.H-64,s.H-1)),v=v)
    def over(s,w,side,p):
        # a way that has come to the last cut before the zone goes over the line
        l=s.lane(side,p);y=s.y[side];s.used.add((side,p));w.o=l.o;w.n=C[w.k].num(l.o,w.cut)
        while abs(w.cut[1]-y)<=40 or (w.cut[1]>y)==(not l.up):w.straight(1)
        w.end_=(lambda k:k[1]>=y) if l.up else (lambda k:k[1]<y);w.lab2=s.lab(side,p);return w
    def port(s,w,name,d,i,extra=()):
        # to the way in number i of the piece `name` that stands at the displacement d
        m=M[name];(sc,k,o,ph),cut,_=m.inp[i];q=add(cut,d);p=phase(k,o,cut)
        s.go(w,(k,q,p),extra);return w
    def put(s,name,d):
        xs,ys=cells(name)
        if (not s.free(name,d) if name[:3] in ('cU_','cD_','rU_','rD_','ove','cro') else s.occ.hit(xs,ys,d)):raise No('no room for '+name)
        s.occ.put(xs,ys,d)
    def finish(s,ways):
        # ways: (way, number of the step where the label changes)
        for w,j in ways:
            w.done();a,b=w.lab,getattr(w,'lab2',w.lab);f=getattr(w,'from_',None);t=getattr(w,'to_',None);w.way(lambda i,a=a,b=b,j=j:a if i<=j else b,w.in_,getattr(w,'end_',None),f is None,t is None and hasattr(w,'end_'),f,t)
        F=s.F;H=s.H;d=0
        for side,k,y in (('lo',s.lo,0),('hi',s.hi,H-64)):
            if k is not None:
                L=lines(k)
                for i in range(64):
                    r=''.join(F.char(x,y+i) for x in range(MM));F.fix[y+i]=L[i]
                    for x in range(MM):
                        if r[x]!=L[i][x]:
                            d+=1
                            if not any(-10<=x-LANES[k][p][1]<=12 for p in LANES[k] if (side,p) not in s.used):F.bad+=1
        s.changed=d;return F
def dead(s,side,p):
    # a lane that ends inside the floor: no knights any more after 32 rows
    w=s.enter(side,p);s.used.discard((side,p));return w
def last(up):
    def f(H):
        s=Build('T_last' if up else 'F_last',H);side='lo' if up else 'hi'
        w=s.enter(side,'s');s.leave(w,side,'r',[('overT',[('x',T1)])]);W=[(w,w.marks['overT'][0]+8)]
        if not up:W.append((dead(s,side,'b'),0))
        return s,W
    return f
def loopS(up):
    # s from line 0 and a from line 1 join, out on s over line 1
    def f(H,d=None):
        s=Build('T_loopS' if up else 'F_loopS',H);s.through('r')
        if not up:s.through('b')
        i,o=('lo','hi') if up else ('hi','lo');return joined(s,(i,'s'),(o,'a'),(o,'s'),d)
    return f
def blockE(H,d=None):
    s=Build('F_blockE',H);s.through('r');r=joined(s,('hi','s'),('hi','b'),('lo','s'),d)
    return r[0],r[1]+[(dead(s,'lo','a'),0)]
def mate(H):
    # s comes in from the upper line and ends with a mate: the walls of the corridor go on, but the king's next square is closed
    s=Build('F_mate',H)
    for p in 'abr':s.through(p)
    w=s.enter('hi','s');w.flush()
    if w.cut[1]<80:raise No('too low')
    k,f,t=C[w.k].step(w.o,w.n);s.F.corr(w.k,w.o,w.cut,C[w.k].step(w.o,w.n+8)[0],'mate');s.F.g[C[w.k].step(w.o,w.n+1)[0]]='p';s.F.kn[f]=1;s.F.open[t]=1;s.F.mate=(k,f,t);return s,[(w,0)]
def joined(s,one,two,out,d):
    # the ways `one` (from the strip) and `two` (from the right) meet in the piece join' and leave on `out`.
    # up tower: in the strip, `one` from below, `two` from the right ; down tower: right of T1, `two` from below, `one` from the right
    up=s.up;w1=s.enter(*one);w2=s.enter(*two);n="join'";s.put(n,d);m=M[n];r=next(i for i,p in enumerate(m.inp) if p[0][1][0]=='L');b=1-r;L=[("overT'",[('x',T1)])];R=[('overT',[('x',T1)])]
    s.port(w1,n,d,b if up else r,[] if up else R);s.port(w2,n,d,r if up else b,L if up else [])
    w1.add(n,h=0,inp=b if up else r);w2.add(n,h=0,inp=r if up else b);k=len(w1.steps);k2=len(w2.steps);s.leave(w1,*out,[] if up else L)
    # both ways are the same from here on
    w2.steps+=w1.steps[k:];w2.cr+=[(x-k+k2,y-k+k2) for x,y in w1.cr if x>=k];w2.cut=w1.cut;w2.c0=w2.cut;w2.end_=w1.end_;w2.lab2=w1.lab2
    return s,[(w1,w1.mark),(w2,w2.mark)]
def copy(w):
    v=Way.__new__(Way);v.__dict__.update(w.__dict__);v.steps=list(w.steps);v.cr=list(w.cr);v.marks=dict(w.marks);v.hist=list(w.hist);return v
LATE=int(os.environ.get('LATE','24'))
def forks(s,w,name,d,extra=()):
    # the way w goes on to the fork `name` at d ; two ways after it, in the order of the ways out of the piece
    s.put(name,d);s.port(w,name,d,0,extra);v=copy(w);w.add(name,h=0);v.add(name,h=0,out=1)
    w.mark=len(w.steps)+LATE;v.mark=len(v.steps)+LATE;return w,v # until both ways part the label is the one before the fork
OV=[('overT',[('x',T1)]),("overT'",[('x',T1)])]
def forked(name,ins,first,second,thr=(),dead_=()):
    # s comes in on the lane `ins` and goes out on two lanes: `first` for the left or upper way out, `second` for the right one
    def f(H,d):
        (nm,x),y=d;s=Build(name,H)
        for p in thr:s.through(p)
        w=s.enter(*ins);a,b=forks(s,w,nm,(x,y),[] if s.up else OV);l=M[nm].out[0][0][1][0]
        if l=='R':a,b=b,a
        W=[]
        for z,o in ((a,first),(b,second)):s.leave(z,*o,OV);W.append((z,z.mark))
        return s,W+[(dead(s,*q),0) for q in dead_]
    return f
def mid(H,d):
    # both lanes r come in and join right of T1, then over T1 to the meeting place and on to the fork: left and down on s of the lower tower, right and up on s of the upper one
    (xj,nm,xf,dy),yj=d;s=Build('mid',H);J="join'";m=M[J];r=next(i for i,p in enumerate(m.inp) if p[0][1][0]=='L');b=1-r
    w1=s.enter('lo','r');w2=s.enter('hi','r');s.put(J,(xj,yj));s.put(nm,(xf,yj+dy));s.port(w1,J,(xj,yj),b);s.port(w2,J,(xj,yj),r);w1.add(J,h=0,inp=b);w2.add(J,h=0,inp=r);k=len(w1.steps);k2=len(w2.steps)
    for w in (w1,w2):w.lab2='meet'
    s.port(w1,nm,(xf,yj+dy),0,OV);K=[x[0] for x in w1.steps];cu=[i for i in standard(w1.steps) if i>k and i<len(K) and abs(K[i][0]-T1)>20]
    if not cu:raise No('no meeting place')
    at=min(cu,key=lambda i:abs(2*i-k-len(K)));w1.to_=at
    w2.steps+=w1.steps[k:];w2.cr+=[(x-k+k2,y-k+k2) for x,y in w1.cr if x>=k];w2.cut=w1.cut;w2.c0=w2.cut;w2.to_=at-k+k2
    a=copy(w1);v=copy(w1);a.add(nm,h=0);v.add(nm,h=0,out=1)
    if M[nm].out[0][0][1][0]=='L':a,v=v,a
    # a goes right, v goes left
    for z,o in ((a,('hi','s')),(v,('lo','s'))):z.from_=at;z.to_=None;z.lab='meet';z.mark=len(z.steps)+LATE;s.leave(z,*o,OV)
    return s,[(w1,w1.mark),(w2,w2.mark),(a,a.mark),(v,v.mark),(dead(s,'lo','a'),0),(dead(s,'hi','a'),0)]
def row(s,left,c):
    # an open row from the king's square in a cap to the border
    e=S1+1 if left else T1-1;s.F.rows.append((left,c,S1 if left else T1));s.occ.box(*((0,e) if left else (e,MM-1)),c,c+1)
def passes(s,p,rs,tries=int(os.environ.get('TRIES','12'))):
    # the lane p goes through the floor and over the open rows rs: the places of the crossings from the lengths of the ways in free space
    up=LANES[s.lo][p][0][0]=='U';i,o=('lo','hi') if up else ('hi','lo');w=s.enter(i,p);l=s.lane(o,p);st=(w.k,w.cut,phase(w.k,w.o,w.cut));n0='crossU' if up else 'crossD'
    z=s.exit(o,p);L=[[(n,(x,c)) for n in ((n0,n0+"'") if up else (n0,)) for x in range(l.x-7,l.x+8)] for c in (sorted(rs) if up else sorted(rs)[::-1])]
    B=[(0,st,())]
    for q in L:
        N=[]
        for n,d in q:
            a,b=ends(n,d);t=[(c+dist(e,a),h) for c,e,h in B];N+=[(c,b,h+((n,d),)) for c,h in t if c<60000]
        B=sorted(N,key=lambda x:x[0])[:400]
    B=sorted((c+dist(e,z),h) for c,e,h in B)[:tries]
    for c,h in B:
        if c>=60000:break
        occ=s.occ.a.copy();v=copy(w);v.F=s.F;g=dict(s.F.g),dict(s.F.own),s.F.bad,set(s.F.opt)
        try:
            for n,d in h:s.put(n,d)
            for n,d in h:s.port(v,n,d,0);v.add(n,h=0)
            s.leave(v,o,p);return v,len(v.steps)//2
        except No:s.occ.a=occ;s.F.g,s.F.own,s.F.bad,s.F.opt=g
    raise No('no way for %s over the rows'%p)
def opened(name):
    # which lines may be crossed before the first cap, after it, after the first room, ... ; a function of the rows
    T=[("overT",[('x',T1)]),("overT'",[('x',T1)])];Z=[("overT",[('x',S1)]),("overT'",[('x',S1)])];cr=lambda c:[(n+m,[('y',c)]) for n in ('crossU','crossD') for m in ("","'")]
    def f(R):
        if all(isinstance(x[1],(int,tuple,type(None))) and x[0][0] in 'cro' for x in SEQ[name]):return [[]]*9 # every crossing has its place in SEQ
        if name[2]=='x':E=[T,T,[],T,T]
        else:E=[T+cr(R[0])+cr(R[-1]),T+Z+cr(R[-1]),T+Z+cr(R[0])+cr(R[-1]),T+Z+cr(R[0]),T+cr(R[0])+cr(R[-1])]
        return [E[0],E[1],E[4]] if len(R)==1 else E
    return f
def rowsof(name,c):return [c] if name[2:] in ('xz','yz') else [c,c+D] if name[2:] in ('xp','ym') else [c,c-D]
def places(name,c,ys):
    # the pieces of an operation with their places. SEQ[name]: the pieces in turn, (name, where) ; where: None = a cap, it stands on the next row ; a column: the height ys is counted from c ; ('row', k): on the row number k, the column ys counted from S1 or T1
    left=name[2]=='x';R=rowsof(name,c);o=[];i=j=0
    for n,x in SEQ[name]:
        if x is None:o.append((n,(S1+1 if left else T1-1,R[i])));i+=1
        else:o.append((n,at_(name,c,x,ys[j])));j+=1
    return o
def at_(name,c,x,y):return ((S1 if name[2]=='x' else T1)+y,rowsof(name,c)[x[1]]) if isinstance(x,tuple) else (x,c+y)
def bare(name,H,c):
    s=Build(name,H)
    for r in rowsof(name,c):row(s,name[2]=='x',r)
    return s
def legs(s,name,c,ps):
    # the ways between the pieces: (from, to, what may be crossed)
    up=name[0]=='T';w=s.enter('lo' if up else 'hi','s');E=opened(name)(rowsof(name,c));st=(w.k,w.cut,phase(w.k,w.o,w.cut));k=0;L=[]
    for n,q in ps:
        a,b=ends(n,q);L.append((st,a,E[k]));st=b
        if n[1:3] in ('U_','D_'):k+=1
    o='hi' if up else 'lo';L.append((st,s.exit(o,'s'),E[-1]));return w,L,(o,'s')
def leg(a):
    # the length of one way if only the two pieces at its ends are there
    name,H,c,i,p,q=a;s=bare(name,H,c)
    try:
        for x in (p,q):
            if x:s.put(*x)
    except No:return a,None
    ps=[(m,(0,0)) for m,x in SEQ[name]]
    if p:ps[i-1]=p
    if q:ps[i]=q
    _,L,z=legs(s,name,c,ps);s.zone(*z,False);r=route(s.occ,L[i][0],L[i][1],s.extras(L[i][2]),free=s.free);return a,r and r[0]
def best(name,H,c,lohi,P,N=300,cache={}):
    # the best heights: all ways one by one, then the cheapest sums. lohi: for every height (lowest, highest), counted from c, or from the height before it if a third number is there
    seq=SEQ[name];n=len(seq);ys=[];j=0
    for m,x in seq:
        if x is None:ys.append([0])
        else:ys.append(lohi[j]);j+=1
    B=[(0,())]
    for i in range(n+1):
        nx=[]
        for t,h in B:
            if i==n:nx.append((t,h));continue
            if seq[i][1] is None:nx.append((t,h+(None,)));continue
            z=ys[i];b=h[-1] if len(z)>2 else 0
            for y in range(b+z[0],b+z[1]+1):nx.append((t,h+(y,)))
        def at(h,i):
            if i<0 or i>=n:return None
            k=sum(1 for m,x in seq[:i] if x is None);m,x=seq[i];left=name[2]=='x'
            return (m,(S1+1 if left else T1-1,rowsof(name,c)[k])) if x is None else (m,at_(name,c,x,h[i]))
        J={};
        for t,h in nx:J[(name,H,c,i,at(h,i-1),at(h,i))]=1
        J=[a for a in J if a not in cache]
        for a,l in P.imap_unordered(leg,J,chunksize=4):cache[a]=l
        B=[]
        for t,h in nx:
            l=cache[(name,H,c,i,at(h,i-1),at(h,i))]
            if l is not None:B.append((t+l,h))
        # keep the best ones for every last height
        g={};
        for t,h in sorted(set(B),key=lambda x:x[0]):
            v=g.setdefault(h[-1] if h else 0,[])
            if len(v)<N//10:v.append((t,h))
        B=[x for v in g.values() for x in v]
        if os.environ.get('SAY'):print('  leg',i,len(J),sorted(B,key=lambda x:x[0])[:2],flush=True)
    return [(t,(c,)+tuple(y for y in h if y is not None)) for t,h in sorted(B,key=lambda x:x[0])[:N]]
def op(name,zero=False):
    # an operation of a far queen ; d = (row of the first cap, heights)
    left=name[2]=='x';up=name[0]=='T'
    def f(H,d):
        c,*ys=d;R=rowsof(name,c);s=bare(name,H,c);W=[];ps=places(name,c,ys)
        for n,q in ps:s.put(n,q)
        for p in 'bar': # lanes that go down first, they have fewer ways over the rows
            if p in LANES[up]:
                if left:s.through(p)
                else:W.append(passes(s,p,R))
        w,L,z=legs(s,name,c,ps);P=s.all(L,z);at=[]
        for i,(n,q) in enumerate(ps):
            s.walk(w,P[i]);a=len(w.steps);w.add(n,h=0);assert w.marks[n][2]==q
            if n[1:3] in ('U_','D_'):at.append((a,len(w.steps)))
        # a queen that made the wrong step in the first room is caught in the second cap: until then wrong places are allowed on the way
        if not zero:w.cr.append((at[1][0],at[2][1]))
        qs=[i for i,z in enumerate(w.steps) if not isinstance(z[1],tuple)];s.walk(w,P[len(ps)]);s.over(w,*z);W.append((w,qs[0] if zero else qs[-1]))
        if zero:s.F.zr.append((left,c))
        return s,W
    return f
def why(n,H,d):
    # for tests: draws the floor and says what went wrong
    try:s,W=UN[n](H,d)
    except No as e:return None,str(e)
    F=s.finish(W);return F,'clashes %d steps %s'%(F.bad,[len(w.steps) for w,_ in W])
def one(a):
    f,H,d=a
    try:s,W=UN[f](H,d) if d is not None else UN[f](H)
    except No as e:return None
    F=s.finish(W);c=sum(len(w.steps) for w,_ in W)
    if F.bad:return None
    F.info=(H,c,d,s.changed);return (c+H,H,d,F)
def smallest(n,xs=(None,),H0=400,lo=128,y0=200,tops=2):
    # the floor with the fewest steps and rows. First the place of the piece modulo 8 in a high floor, then the height
    from multiprocessing import Pool
    with Pool(4) as P:
        if xs!=(None,):
            r=sorted([x for x in P.imap_unordered(one,[(n,H0,(x,y0//8*8+y)) for x in xs for y in range(8)]) if x],key=lambda x:x[:2])
            if not r:raise No('nothing at height %d'%H0)
            best=r[0];D=[b[2] for b in r[:tops]];jobs=lambda H:[(n,H,(x,64+y%8+8*j)) for x,y in D for j in range((H-128)//8+1)]
        else:best=None;jobs=lambda H:[(n,H,None)]
        # bisection for the height
        a,b=lo//8,H0//8
        while a<b:
            H=(a+b)//2;g=False
            for x in P.imap_unordered(one,jobs(8*H)):
                if x:
                    g=True
                    if best is None or x[0]<best[0]:best=x
            if g:b=H
            else:a=H+1
    if best is None:raise No('nothing')
    return best[3]
# The pieces that exist: caps cU_up, cD_up, rooms rD_up, rU_down, crossings of a column with its queen above or away (overT) or below (overB), of a row with nobody on it (crossU, crossD).
# A cap is entered from below and left above. Where the king comes from the other side, or a room has the wrong direction, he makes a hook round the column at whose side the cap or room stands.
CU,CD,RU,RD=os.environ.get('PIECES','cU_up cD_up rU_down rD_up').split();m_=lambda n:n+"'"
SEQ={'T_yz':[(m_(CU),None),(m_(RD),S1)],
 'T_ym':[(m_(CU),None),("overT'",S1),('overT',S1),(m_(RU),S1),(m_(CU),None),(m_(RD),S1)],
 'T_xp':[(CD,None),(RD,T1),(CD,None),('overT',T1),("overT'",T1),(RU,T1)],
 'F_xz':[("overB'",S1),("crossD'",('row',0)),('overB',S1),(CD,None),(RU,T1)],
 'F_xm':[("overB'",S1),("crossD'",('row',0)),('overB',S1),(CD,None),('overT',T1),("overT'",T1),(RD,T1),("overB'",S1),("crossD'",('row',1)),('overB',S1),(CD,None),(RU,T1)],
 'F_yp':[('overT',T1),('crossD',('row',0)),("overT'",T1),(m_(CU),None),(m_(RU),S1),('overT',T1),('crossD',('row',1)),("overT'",T1),(m_(CU),None),("overT'",S1),('overT',S1),(m_(RD),S1)]}
UN={**{n:op(n,n[2:] in ('xz','yz')) for n in SEQ},'mid':mid,'T_last':last(True),'F_last':last(False),'T_loopS':loopS(True),'F_loopS':loopS(False),'F_blockE':blockE,'F_mate':mate,'T_loopE':forked('T_loopE',('lo','s'),('hi','s'),('lo','a'),'r',[('hi','a')]),'F_loopE':forked('F_loopE',('hi','s'),('hi','a'),('lo','s'),'br',[('lo','a')]),'F_blockS':forked('F_blockS',('hi','s'),('lo','b'),('lo','s'),'r',[('hi','b'),('lo','a')])}
RIGHT=range(T1+30,T1+50,2)
FK=['forkLR',"forkLR'"] # forkUR is not finished (White gives up a knight that only the other branch needs)
U={'mid':lambda:smallest('mid',[(x,'forkLR',f,72) for x,f in ((231,123),(223,115),(231,115))],480,200,150),'T_loopE':lambda:smallest('T_loopE',[("forkLR'",x) for x in (105,109,113)],480,128,240),'F_loopE':lambda:smallest('F_loopE',[("forkLR'",x) for x in (126,127,134,135)],480,128,240),'F_blockS':lambda:smallest('F_blockS',[("forkLR'",x) for x in (126,127,134,135)],480,128,240),'F_mate':lambda:smallest('F_mate'),'T_last':lambda:smallest('T_last'),'F_last':lambda:smallest('F_last'),'T_loopS':lambda:smallest('T_loopS',range(S1+38,S1+50)),'F_loopS':lambda:smallest('F_loopS',RIGHT),'F_blockE':lambda:smallest('F_blockE',RIGHT)}
def show(F,y0=0,y1=None):
    p=F.pic()
    for y in range((y1 or F.H)-1,y0-1,-1):print('%4d '%y+p[y].replace('p',' '))
if __name__=='__main__':
    for n in sys.argv[1:]:
        F=U[n]()
        if os.environ.get('SHOW'):show(F)
        F.write(OUT+n+'.fl');print(n,'info',F.info,'untame',check.uok(F),'clashes',F.bad,'rows',F.H,'steps',[len(w['steps']) for w in F.ways])
