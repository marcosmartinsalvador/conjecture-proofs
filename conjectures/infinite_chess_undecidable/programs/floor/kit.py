# kit.py : the finished pieces as modules with ports. A port = (kind, origin, cut): kind of straight corridor (Ur Ul Dr Dl RA RB LA LB: direction and walls),
# origin = square of the room number 0 of that kind (modulo the period), cut = square of the king where the module begins or ends (all knights in their standard places).
import os,math
Q=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','queens')
def sol(fn):
    w=open(os.path.join(Q,fn)).read().split();L,Tx,Ty=map(int,w[:3]);i=3;R=[(int(w[i+2*k]),int(w[i+2*k+1])) for k in range(L)];i+=2*L;n=int(w[i]);i+=1;dv=[]
    for _ in range(n):dv.append(tuple(map(int,w[i:i+6])));i+=6
    fl={}
    while i+2<len(w):fl[(int(w[i]),int(w[i+1]))]=w[i+2];i+=3
    return (Tx,Ty),R,dv,fl
def red(x,y,T):
    q=math.floor((x*T[0]+y*T[1])/(T[0]**2+T[1]**2)+0.5);return (x-q*T[0],y-q*T[1])
class Cor:
    def __init__(s,T,R,dv,fl):
        s.T=T;s.R=R;s.fl=fl;s.mv={}
        for a,b,c,d,i,j in dv:s.mv[i]=((a,b),(c,d));s.mv[j]=((c,d),(a,b))
    def mir(s):
        m=lambda p:(-p[0],p[1]);c=Cor.__new__(Cor);c.T=m(s.T);c.R=[m(p) for p in s.R];c.fl={red(-x,y,c.T):v for (x,y),v in s.fl.items()};c.mv={i:(m(a),m(b)) for i,(a,b) in s.mv.items()};return c
    def step(s,o,n): # step number n (any integer) of the corridor with origin o
        q,i=divmod(n,8);d=(o[0]+q*s.T[0],o[1]+q*s.T[1]);ad=lambda p:(p[0]+d[0],p[1]+d[1]);f,t=s.mv[i];return ad(s.R[i]),ad(f),ad(t)
    def wall(s,o,p):return s.fl.get(red(p[0]-o[0],p[1]-o[1],s.T),'p')
    def num(s,o,p): # number of the room p, or None
        for i,r in enumerate(s.R):
            d=(p[0]-o[0]-r[0],p[1]-o[1]-r[1]);T=s.T;u=T[0]+T[1]
            e=d[0]+d[1]
            if e%8==0 and (e//u*T[0],e//u*T[1])==d:return e//u*8+i
C={}
for n,f in {'Ur':'sol_V_up.txt','Dr':'sol_V_down_a.txt','RA':'sol_H_right_archup.txt','RB':'sol_H_right_archdown.txt'}.items():C[n]=Cor(*sol(f))
MK={'Ur':'Ul','Ul':'Ur','Dr':'Dl','Dl':'Dr','RA':'LA','LA':'RA','RB':'LB','LB':'RB'}
for n in ('Ur','Dr','RA','RB'):C[MK[n]]=C[n].mir()
# one square of the wall of a level corridor may be empty instead: a corridor 10 rows above it may use it (cap cU_up: way in and way out). Tested both for White and for Black.
OPT={k:set() for k in C};OPT['LB']={red(-4,5,C['LB'].T)};OPT['RB']={red(4,5,C['RB'].T)}
def rd(fn):
    S=[];g={};cols=[];rows=([],[]);L=open(fn).read().split('\n');i=0
    while i<len(L):
        w=L[i].split();i+=1
        if not w:continue
        if w[0]=='S':
            n=int(w[1]);c=L[i].split();st=[];bad=False
            for l in L[i+1:i+1+n]:
                k=l.split()
                if k[2]=='E':bad=True;break
                st.append(((int(k[0]),int(k[1])),(int(k[3]),int(k[4])),(int(k[5]),int(k[6]))) if k[2]=='N' else ((int(k[0]),int(k[1])),k[2],(k[3],int(k[4]))))
            # the same strand again with the queens in other places, and the ends for the king's escape, are only there for the search
            if not bad and all(z['st']!=st for z in S):S.append(dict(end=(int(w[2]),int(w[3])),ctx=c[0]=='J',X=(c[1],int(c[2])),Y=(c[3],int(c[4])),st=st))
            i+=1+n
        elif w[0] in 'FZ':g[(int(w[1]),int(w[2]))]=w[3]
        elif w[0]=='C':cols.append((w[1],int(w[2]),int(w[3])))
        elif w[0]=='ROWS':
            a=int(w[1]);r=list(map(int,w[2:2+a]));b=int(w[2+a]);l=list(map(int,w[3+a:3+a+b]));rows=(r,l)
    return S,g,cols,rows
def kindof(st,g):
    # kind and origin of a strand of 8 or 4 steps; the walls of the file decide between kinds with the same rooms
    best=[]
    for n,c in C.items():
        for ph in range(8):
            o=(st[0][0][0]-c.R[ph][0],st[0][0][1]-c.R[ph][1])
            if all(c.step(o,ph+j)==st[j] for j in range(len(st))):
                T=c.T;p0=st[0][0];m=t=0
                for (x,y),v in g.items():
                    d=((x-p0[0])*T[0]+(y-p0[1])*T[1])/8
                    if 0<=d<len(st) and red(x-o[0],y-o[1],T) in c.fl:t+=1;m+=c.wall(o,(x,y))==v
                best.append((m/max(t,1),n,o,ph))
    return max(best) if best else None
class Mod:pass
def load(name,fn,mirror=False):
    S,g,cols,rows=rd(fn);m=Mod();m.name=name;m.cols=cols;m.rows=rows
    # strands -> ways: a way starts at a strand whose first square is no end of another strand
    if mirror:
        # left and right change, and so do the two queens
        f=lambda p:(-p[0],p[1]);Z={'X':'Y','Y':'X'};fq=lambda p:({'L':'R','R':'L'}.get(p[0],p[0]),p[1] if p[0] in 'LR' else -p[1])
        for s in S:s['end']=f(s['end']);s['st']=[(f(a),f(b),f(c)) if isinstance(b,tuple) else (f(a),Z[b],fq(c)) for a,b,c in s['st']]
        m.rows=(rows[1],rows[0])
        g={f(p):v for p,v in g.items()};m.cols=[(u,-x,y) for u,x,y in cols];m.name=name+"'"
    m.g=g;ends={s['end']:i for i,s in enumerate(S)};m.strands=S;m.inp=[];m.out=[];m.steps={}
    starts={}
    for i,s in enumerate(S):starts.setdefault(s['st'][0][0],[]).append(i)
    for i,s in enumerate(S):
        if s['st'][0][0] not in ends:
            k=kindof(s['st'],g);m.inp.append((k,s['end'],i))
        if s['end'] not in starts:
            k=kindof(s['st'],g);m.out.append((k,s['st'][0][0],i))
    m.starts=starts;return m
def ports(m):
    r=[]
    for k,c,i in m.inp:r.append(('in',k,c))
    for k,c,i in m.out:r.append(('out',k,c))
    return r
FILES={'overT':'done/over_T1.s','overB':'done/over_T1_below.s','URt':'done/turn_up_right.s','DRt':'done/turn_down_right.s','RUt':'done/turn_right_up.s','RDt':'done/turn_right_down.s','join':'done/join_right_up_to_up.s','forkLR':'done/fork_up_to_left_right.s','forkUR':'done/fork_up_to_up_right.s','crossU':'done/cross_up.s','crossD':'done/cross_down_both.s'}
for n in ('Dla_Dra','Dra_Dla','RA_RB','RB_RA','Ul_Ur','Ur_Ul'):FILES['j_'+n]='done/joint/%s.s'%n
for n in ('down_x-1_y0','down_x0_y1','down_x1_y0','right_x0_y1_BB','right_x2_y2_AB','right_x3_y0_AB','right_x4_y-1_AB','right_x4_y-3_AB','right_x4_y2_BA','right_x7_y-2_BB','up_x-1_y0','up_x-1_y4','up_x-3_y0','up_x-3_y7'):FILES['s_'+n]='done/shift/%s.s'%n
M={}
for n,f in FILES.items():
    M[n]=load(n,os.path.join(Q,f));M[n+"'"]=load(n,os.path.join(Q,f),True)
# the queen rooms and caps: all files of the folder rooms ; env ROOMS: a folder with stand-ins for rooms that are not finished yet
def rooms(d):
    for f in sorted(os.listdir(d)):
        n,e=os.path.splitext(f)
        if e in ('.z','.s','.g'):M[n]=load(n,os.path.join(d,f));M[n+"'"]=load(n,os.path.join(d,f),True)
rooms(os.path.join(Q,'rooms'))
if os.environ.get('ROOMS'):rooms(os.environ['ROOMS'])
# free.txt (from free.py): squares of the walls that do not matter. They are drawn only where no other way needs the square, so ways may run closer together.
FREE=os.path.join(os.path.dirname(os.path.abspath(__file__)),'free.txt')
for m in M.values():m.free=set()
if os.path.exists(FREE) and not os.environ.get('NOFREE'):
    for l in open(FREE):
        w=l.split();n=w[0];S=[tuple(map(int,q.split(','))) for q in w[1:]]
        if n in C:OPT[n]|={red(*q,C[n].T) for q in S}
        elif n in M:M[n].free=set(S);M[n+"'"].free={(-q[0],q[1]) for q in S}
if __name__=='__main__':
    for n,m in M.items():
        if "'" in n:continue
        print(n,[(p[0],p[1] and (round(p[1][0],2),)+p[1][1:],p[2]) for p in ports(m)],'q' if 'q' in m.g.values() else '')
