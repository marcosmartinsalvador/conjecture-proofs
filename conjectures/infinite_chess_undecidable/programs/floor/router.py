# router.py : finds a way of corridors, turns, joints and shifts between two ports, without touching what is already there
import heapq,os,subprocess
import numpy as np
from kit import C,M,red,OPT
def outside(m,q):
    from comp import along,lat
    return any(along(k[1],cut,q)<0 and lat(k[1],k[2],q)<=9 for k,cut,_ in m.inp) or any(along(k[1],cut,q)>=0 and lat(k[1],k[2],q)<=9 for k,cut,_ in m.out)
_cells={}
def cells(n):
    # squares of a piece, without the ends of the corridors that belong to its neighbours
    if n not in _cells:
        m=M[n];q=[p for p in m.g if p not in m.free and not outside(m,p)]+[s[0] for t in m.strands for s in t['st'] if not outside(m,s[0])];_cells[n]=(np.array([p[0] for p in q]),np.array([p[1] for p in q]))
    return _cells[n]
_half={}
def half(k,ph):
    # squares of half a period of a corridor, seen from the cut
    if (k,ph) not in _half:
        from comp import along,lat
        a=C[k].step((0,0),ph)[0];b=C[k].step((0,0),ph+4)[0];r=[]
        n=along(k,a,b)
        for x in range(-14,15):
            for y in range(-14,15):
                q=(a[0]+x,a[1]+y)
                if 0<=along(k,a,q)<n and lat(k,(0,0),q)<=9 and red(q[0],q[1],C[k].T) in C[k].fl and red(q[0],q[1],C[k].T) not in OPT[k]:r.append((x,y))
        _half[(k,ph)]=(np.array([p[0] for p in r]),np.array([p[1] for p in r]),(b[0]-a[0],b[1]-a[1]))
    return _half[(k,ph)]
def phase(k,o,cut):
    n=C[k].num(o,cut);return None if n is None else n%8
class Occ:
    def __init__(s,m,h):s.m=m;s.h=h;s.a=np.zeros((h+80,m+80),bool);s.a[:, :40]=1;s.a[:,m+40:]=1;s.a[:40]=1;s.a[h+40:]=1
    def hit(s,xs,ys,d):
        x=xs+(d[0]+40);y=ys+(d[1]+40)
        if x.min()<0 or y.min()<0 or x.max()>=s.m+80 or y.max()>=s.h+80:return True
        return bool(s.a[y,x].any())
    def put(s,xs,ys,d,v=True):s.a[ys+(d[1]+40),xs+(d[0]+40)]=v
    def box(s,x0,x1,y0,y1,v=True):s.a[max(y0+40,0):y1+41,max(x0+40,0):x1+41]=v
def squares(kind,x):
    # squares of one part of a way: ('+',cut) with the state before it, or (piece, displacement)
    if x[0]=='+':xs,ys,_=half(kind[0],kind[2])
    else:xs,ys=cells(x[0])
    return xs+x[1][0],ys+x[1][1]
def selfhit(par,pr):
    # does the last part touch a part of the same way that is not its neighbour?
    st,x=pr;c=st[1];near=[];y=par.get(st);i=0
    while y is not None:
        q=y[0][1];i+=1
        if i>1 and abs(q[0]-c[0])+abs(q[1]-c[1])<90 and (x[0]!='+' or y[1][0]!='+' or max(abs(q[0]-c[0]),abs(q[1]-c[1]))<24):near.append(y)
        y=par.get(y[0])
    if not near:return False
    xs,ys=squares(st,x);x0=xs.min();x1=xs.max();y0=ys.min();y1=ys.max();A=None
    for s2,x2 in near:
        X,Y=squares(s2,x2)
        if X.max()<x0 or X.min()>x1 or Y.max()<y0 or Y.min()>y1:continue
        if A is None:A=np.zeros((y1-y0+1,x1-x0+1),bool);A[ys-y0,xs-x0]=True
        k=(X>=x0)&(X<=x1)&(Y>=y0)&(Y<=y1)
        if A[Y[k]-y0,X[k]-x0].any():return True
    return False
MIDS=[n for n,m in M.items() if len(m.inp)==1 and len(m.out)==1 and n[:3]!='ove' and n[:5]!='cross' and n[:3] not in ('cU_','cD_','rU_','rD_')]
KI=['Ur','Ul','Dr','Dl','RA','RB','LA','LB'];R=int(os.environ.get('RAD','300'));TMP=os.environ.get('OUT','/tmp/');_D={}
def part(n):
    # a piece as a step between two states: kind and phase before, cut, kind and phase after, cut, length (without the straight ends of 8 steps in the file)
    m=M[n];(sc,k,o,ph),cut,_=m.inp[0];(sc,k2,o2,_),c2,_=m.out[0]
    return k,phase(k,o,cut),cut,k2,phase(k2,o2,c2),c2,sum(len(t['st']) for t in m.strands)-16+(4 if n[:2] in ('s_','j_') else 0)
CROSS=['overT',"overT'"]
def table(k,ph):
    # steps left from every state to the port (kind, phase), in free space
    g=2*KI.index(k)+ph//4
    if g not in _D:
        fn=TMP+'dist%d_%d.bin'%(R,g)
        if not os.path.exists(fn):
            L=[]
            for a in KI:
                for p in (0,4):d=half(a,p)[2];L.append((2*KI.index(a)+p//4,2*KI.index(a)+(4-p)//4,d[0],d[1],4))
            for n in MIDS+CROSS:
                a,p,c,b,q,c2,l=part(n)
                if p in (0,4) and q in (0,4):L.append((2*KI.index(a)+p//4,2*KI.index(b)+q//4,c2[0]-c[0],c2[1]-c[1],l))
            exe=TMP+'dist'
            if not os.path.exists(exe):subprocess.run(['g++','-O2','-o',exe,os.path.join(os.path.dirname(os.path.abspath(__file__)),'dist.cpp')],check=True)
            r=subprocess.run([exe],input=('%d %d %d\n'%(R,g,len(L))+'\n'.join('%d %d %d %d %d'%e for e in L)).encode(),stdout=subprocess.PIPE,check=True).stdout
            with open(fn+str(os.getpid()),'wb') as f:f.write(r)
            os.replace(fn+str(os.getpid()),fn)
        _D[g]=np.memmap(fn,dtype=np.uint16,mode='r',shape=(16,2*R+1,2*R+1))
    return _D[g]
def dist(st,goal):
    # steps from one state to another one in free space
    T=table(goal[0],goal[2]);x=st[1][0]-goal[1][0];y=st[1][1]-goal[1][1];e=0
    # further away than the table: from its border, whole periods
    if abs(y)>R:e=(abs(y)-R+7)//8*8;y-=e if y>0 else -e
    if abs(x)>R:return 65535
    return e+int(T[2*KI.index(st[0])+st[2]//4,y+R,x+R])
def ends(n,d,i=0,o=0):
    # way in and way out of the piece n at the displacement d, as states
    m=M[n];(sc,k,og,ph),cut,_=m.inp[i];(sc,k2,o2,_),c2,_=m.out[o]
    return (k,(cut[0]+d[0],cut[1]+d[1]),phase(k,og,cut)),(k2,(c2[0]+d[0],c2[1]+d[1]),phase(k2,o2,c2))
_L=None
def lib():
    # route.cpp as a library, with all the parts
    global _L
    if _L:return _L
    import ctypes
    src=os.path.join(os.path.dirname(os.path.abspath(__file__)),'route.cpp');so=TMP+'route.so'
    if not os.path.exists(so) or os.path.getmtime(so)<os.path.getmtime(src):
        t=so+str(os.getpid());subprocess.run(['g++','-O2','-march=native','-std=c++17','-shared','-fPIC','-o',t,src],check=True);os.replace(t,so)
    l=ctypes.CDLL(so);names=[];p=lambda a:np.ascontiguousarray(a,dtype=np.int32).ctypes.data_as(ctypes.c_void_p)
    for k in KI:
        for ph in (0,4):
            xs,ys,d=half(k,ph);xs=np.ascontiguousarray(xs,np.int32);ys=np.ascontiguousarray(ys,np.int32);l.rt_add(2*KI.index(k)+ph//4,2*KI.index(k)+(4-ph)//4,0,0,int(d[0]),int(d[1]),4,0,len(xs),p(xs),p(ys));names.append('+')
    for n in MIDS+[n for n in M if n[:4]=='over' or n[:5]=='cross']:
        k,q,ci,k2,q2,c2,ln=part(n)
        if q in (0,4) and q2 in (0,4):
            xs,ys=(np.ascontiguousarray(z,np.int32) for z in cells(n));l.rt_add(2*KI.index(k)+q//4,2*KI.index(k2)+q2//4,int(ci[0]),int(ci[1]),int(c2[0]-ci[0]),int(c2[1]-ci[1]),int(ln),2 if n[:4]=='over' else 3 if n[:5]=='cross' else 1,len(xs),p(xs),p(ys));names.append(n)
    _L=(l,names);return _L
def route(occ,start,goal,extra=(),limit=int(os.environ.get('POPS','300000')),free=None,soft=None,lines=None):
    # soft: what a square costs that another way uses as well
    # start, goal = (kind,cut,phase) ; extra: (piece, condition on the displacement): pieces that may cross a line ; free.__self__ = the floor (units.Build), its open lines are not in the way of these pieces
    import ctypes
    l,names=lib();H,W=occ.a.shape;pt=lambda a:a.ctypes.data_as(ctypes.c_void_p);A=np.ascontiguousarray(occ.a,dtype=np.uint8);ov=A;cr=A;E=dict(extra)
    col=np.zeros(W,np.uint8);row=np.zeros(H,np.uint8);allow=np.zeros(len(names),np.uint8);bit={}
    if E:
        if free is not None:
            b=free.__self__;ov=A.copy();cr=A.copy()
            for c in b.cols:ov[40:40+b.H,40+c]=0
            for r in b.F.rows:cr[40+r[1]:42+r[1],40:W-40]=0
        for i,n in enumerate(E):
            bit[n]=1<<i;assert i<8
            if n[:4]=='over':col|=np.array([bit[n] if E[n]((x-40,0)) else 0 for x in range(W)],np.uint8)
            else:row|=np.array([bit[n] if E[n]((0,y-40)) else 0 for y in range(H)],np.uint8)
    for i,n in enumerate(names):allow[i]=1 if n=='+' or n in _mids else bit.get(n,0)
    T=table(goal[0],goal[2]);S=None if soft is None else np.ascontiguousarray(soft,np.int32);out=np.zeros(6000,np.int32);info=np.zeros(4,np.int32);st=lambda s:(2*KI.index(s[0])+s[2]//4,int(s[1][0]),int(s[1][1]))
    n=l.rt_route(pt(A),pt(ov),pt(cr),None if S is None else pt(S),W,H,pt(T),R,*st(goal),*st(start),pt(col),pt(row),pt(allow),int(limit),pt(out),pt(info));route.pops=int(info[1])
    if n<0:return None
    return int(info[0]),[(names[out[3*i]],(int(out[3*i+1]),int(out[3*i+2]))) for i in range(n)],goal
_mids=set(MIDS)
