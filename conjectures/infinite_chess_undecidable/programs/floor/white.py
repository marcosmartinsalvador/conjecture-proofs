# white.py : White's ways through a floor as legs (Road.lean: wayOk), with the rules of Forced.lean
import sys
from comp import standard,after
ORTH=[1,-1,32,-32];DIAG=[33,-33,31,-31];DIRS=ORTH+DIAG;HOPS=[65,-65,63,-63,34,-34,30,-30];LOW=[-33,-31];HIGH=[33,31]
CODE={'.':0,'p':1,'n':2,'b':3,'r':4,'q':5,'P':9,'N':10}
def inner(m,i):return i>=0 and i<1024 and m<=i%32<=31-m and m<=i//32<=31-m
class Fl:
    def __init__(s,fn):
        L=open(fn).read().split('\n');i=0;s.rows=[];s.zr=[];s.ways=[];s.edges=[];s.cuts=[]
        while i<len(L):
            w=L[i].split();i+=1
            if not w:continue
            if w[0]=='FLOOR':s.name=w[1]
            elif w[0]=='GEO':s.s,s.t,s.m,s.H=map(int,w[1:])
            elif w[0]=='KM':s.km=((int(w[1]),int(w[2])),(int(w[3]),int(w[4])))
            elif w[0]=='DD':s.D=int(w[1])
            elif w[0]=='ROW':s.rows.append(tuple(map(int,w[1:])))
            elif w[0]=='ZR':s.zr.append(tuple(map(int,w[1:])))
            elif w[0]=='EDGE':s.edges.append((w[1],None if w[2]=='-' else w[2],w[3]))
            elif w[0]=='E':s.E=[[CODE[c] for c in L[i+y]] for y in range(s.H)];i+=s.H
            elif w[0]=='WAY':
                n=int(w[1]);W=dict(st=[],lab=[]);
                for l in L[i:i+n]:
                    k=l.split();W['st'].append(((int(k[0]),int(k[1])),)+(((int(k[3]),int(k[4])),(int(k[5]),int(k[6]))) if k[2]=='N' else (k[2],(k[3],int(k[4])))));W['lab'].append(k[-2])
                k=L[i+n].split();W['end']=(int(k[0]),int(k[1]));W['lab'].append(k[2]);i+=n+1;s.ways.append(W)
    def view(s,ox,oy): # corner -> the lines of the window
        r=[]
        for z in (0,1):
            x=(s.t if z else s.s)-ox
            if 0<x<31:r+=[(31*32+x,(0,z,1,0,0)),(x,(0,z,0,0,0))]
        for y in range(1,31):
            R=s.E[oy+y]
            for l,x in ((1,ox),(0,ox+31)): # the row runs out of the window: to the end of the picture or to a pawn with something behind
                if R[x]:continue
                d=-1 if l else 1;p=x
                while 0<=p<s.m and not R[p]:p+=d
                if not 0<=p<s.m:r.append((y*32+x-ox,(1,l,0,oy+y,0)))
                elif R[p]==9 and 0<=p+d<s.m and R[p+d]:r.append((y*32+x-ox,(2,l,0,oy+y,p)))
        return r
    def shut(s,ox,ls):
        for e,l in ls:
            if l[0]==0:continue
            if l[0]==2 or not any(r[0]==l[1] and r[1]==l[3] and ((ox+e%32+2<=r[2]) if l[1] else (r[2]+2<=ox+e%32)) for r in s.rows):return False
        return True
def ldir(l):return (32 if l[2] else -32) if l[0]==0 else (-1 if l[1] else 1)
class St:
    def __init__(s,w,k,a,b,L):s.w=w;s.k=k;s.a=a;s.b=b;s.L=L
    def walk(s,D,i):
        while True:
            i+=D
            if s.w[i]:return i
    def lineOf(s,j,D):return s.L.get((j,D),0)
    def seen(s,z,D,i):
        e=s.walk(D,i)
        if s.w[e]==13:return True
        if s.w[e]!=8:return False
        l=s.lineOf(e,D);return z if l==0 else l in (s.a,s.b)
    def att(s,z):return any(s.seen(z,D,s.k) for D in DIRS) or any(s.w[s.k+D]==10 for D in HOPS) or any(s.w[s.k+D]==9 for D in LOW)
    def hit(s,t):
        if any(s.w[t+D]==2 for D in HOPS):return True
        for D in DIRS:
            e=s.walk(D,t);c=s.w[e]
            if c==5 or (c==3 and D in DIAG) or (c==4 and D in ORTH) or (c==8 and s.lineOf(e,D)==0):return True
        return s.w[t+32] in (1,7) if s.w[t]==0 else any(s.w[t+D] in (1,7) for D in HIGH)
    def ray(s,D,i):
        while True:
            j=i+D
            if inner(3,j):
                if s.hit(j):return False
                if s.w[j]:return True
                i=j
            else:return inner(2,j) and s.lineOf(j+2*D,D)!=0
    def king(s,t):
        w=list(s.w);w[t]=w[s.k];w[s.k]=0;return St(w,t,0 if s.a==100+t else s.a,0 if s.b==100+t else s.b,s.L)
    def knightly(s):return any(inner(2,s.k+D) and s.w[s.k+D]==10 and not s.hit(s.k+D) for D in HOPS)
    def checked(s):return s.knightly() or any(s.seen(False,D,s.k) and s.ray(D,s.k) for D in DIRS)
    def forced(s,k2):
        if not inner(5,s.k) or not (inner(3,k2) and (s.w[k2]==0 or s.w[k2]>=9) and k2-s.k in DIRS) or s.king(k2).att(True):return False
        for D in DIRS:
            t=s.k+D
            if t==k2 or 0<s.w[t]<8 or s.king(t).att(False):continue
            return False
        return s.checked()
    def mate(s,f,t): # Legs.lean: kmate
        if not(inner(2,f) and inner(1,t) and s.w[f]==10 and s.w[t]==0 and t!=s.k and t-f in HOPS and inner(5,s.k)):return False
        w=list(s.w);w[f]=0;w[t]=10;m=St(w,s.k,s.a,s.b,s.L)
        return all(0<m.w[m.k+D]<8 or m.king(m.k+D).att(False) for D in DIRS) and m.checked()
    def kstep(s,f,t,k2,only=False):
        if not(inner(2,f) and inner(1,t) and s.w[f]==10 and s.w[t]==0 and t!=s.k and t-f in HOPS):return None
        w=list(s.w);w[f]=0;w[t]=10;m=St(w,s.k,s.a,s.b,s.L)
        if m.w[k2]!=0 or only and not m.knightly() or not m.forced(k2):return None
        return m.king(k2)
    def queen(s,z,n,k2): # Queen.lean: qout ; the queen z goes to the line number n
        if n<2 or s.w[k2]!=0:return None
        m=St(s.w,s.k,n if z else s.a,s.b if z else n,s.L)
        return m.king(k2) if m.forced(k2) else None
OFFS=[(0,0)]+[(a,b) for a in (0,-4,4,-8,8,-11,11) for b in (0,-4,4,-8,8,-11,11) if a or b]
def start(F,ox,oy,k): # the state of a window at a cut, no knight away from home
    ls=F.view(ox,oy)
    if not(0<=ox and 0<=oy and ox+32<=F.m and oy+32<=F.H and F.shut(ox,ls) and ox<k[0]<ox+31 and oy<k[1]<oy+31):return None
    w=[F.E[oy+y][ox+x] for y in range(32) for x in range(32)]
    for j in range(1024):
        if not inner(1,j) and w[j]==0:w[j]=8
    w[(k[1]-oy)*32+k[0]-ox]=6;num=lambda z:next((j+2 for j,(e,l) in enumerate(ls) if l==(0,z,z,0,0)),1)
    return St(w,(k[1]-oy)*32+k[0]-ox,num(1),num(0),{(e,ldir(l)):j+2 for j,(e,l) in enumerate(ls)})
def mateView(F,k): # the window for the mate: corner and the two places of the knight
    for q in OFFS:
        ox,oy=k[0]-16+q[0],k[1]-16+q[1];s=start(F,ox,oy,k);ix=lambda p:(p[1]-oy)*32+p[0]-ox
        if s and s.mate(ix(F.km[0]),ix(F.km[1])):return (ox,oy),ix(F.km[0]),ix(F.km[1])
    raise Exception('no mate')
def lineof(z,q):
    # Kinds.lean: QK.line ; z: the queen X
    return {'home':(0,z,z,0,0),'dn':(0,z,1-z,0,0)}.get(q[0]) or (1,z,0,q[-1],0)
def spots(F,W):
    # all places on the way: king, what is different from the picture, places of both queens
    d={};X=Y=('home',);o=[]
    def put(q,c):
        if F.E[q[1]][q[0]]==c:d.pop(q,None)
        else:d[q]=c
    for st in W['st']+[(W['end'],)]:
        o.append((st[0],tuple(sorted(((x,y,c) for (x,y),c in d.items()),key=lambda t:(t[1],t[0]))),X,Y))
        if len(st)>1:
            if isinstance(st[1],tuple):put(st[1],0);put(st[2],10)
            else:X,Y=after(X,Y,st)
    return o
def legs(F,W,skip=None): # skip: a list; steps without a leg are noted there and left out
    # -> list of (corner of the window, leg, place after it) ; a leg is ('kn',moves) or ('qu',queen,line,king)
    st=W['st'];P=spots(F,W);n=len(st);i=0;out=[]
    def window(ox,oy,p,ls):
        # the window with the place p in it, or None if something stands outside
        ins=lambda q:ox<q[0]<ox+31 and oy<q[1]<oy+31
        if not all(ins(q) for q in p[1]) or not ins(p[0]):return None
        w=[F.E[oy+y][ox+x] for y in range(32) for x in range(32)]
        for j in range(1024):
            if not inner(1,j) and w[j]==0:w[j]=8
        for x,y,c in p[1]:w[(y-oy)*32+x-ox]=c
        k=(p[0][1]-oy)*32+p[0][0]-ox;w[k]=6;num=lambda z,q:next((j+2 for j,(e,l) in enumerate(ls) if l==lineof(z,q)),1)
        return St(w,k,num(1,p[2]),num(0,p[3]),{(e,ldir(l)):j+2 for j,(e,l) in enumerate(ls)})
    while i<n:
        best=None;kn=isinstance(st[i][1],tuple)
        for q in OFFS:
            mid=P[min(n,i+8)][0] if kn else P[i][0];ox,oy=mid[0]-16+q[0],mid[1]-16+q[1]
            if ox<0 or oy<0 or ox+32>F.m or oy+32>F.H:continue
            ls=F.view(ox,oy)
            only=not F.shut(ox,ls) # then every check by a knight (kwalkN)
            if only and not kn:continue
            s=window(ox,oy,P[i],ls)
            if s is None:continue
            ix=lambda p:(p[1]-oy)*32+p[0]-ox;ins=lambda p:ox<=p[0]<ox+32 and oy<=p[1]<oy+32
            if not kn:
                z=int(st[i][1]=='X');l=lineof(z,P[i+1][2 if z else 3]);m=next((j+2 for j,(e,x) in enumerate(ls) if x==l),0)
                if ins(P[i+1][0]) and s.queen(z,m,ix(P[i+1][0])) and window(ox,oy,P[i+1],ls):best=(1,(ox,oy),('qu',z,m,ix(P[i+1][0])));break
                continue
            j=i;mv=[];good=0
            while j<n and isinstance(st[j][1],tuple):
                f,t=st[j][1],st[j][2];k2=P[j+1][0]
                if not(ins(f) and ins(t) and ins(k2)):break
                s2=s.kstep(ix(f),ix(t),ix(k2),only)
                if s2 is None:break
                s=s2;mv.append((ix(f),ix(t),ix(k2)));j+=1
                if window(ox,oy,P[j],ls):good=j-i
            if good and (best is None or good>best[0]):best=(good,(ox,oy),('kn',mv[:good]))
        if best is None:
            if skip is None:return out,i
            skip.append(i);i+=1;continue
        i+=best[0];out.append((best[1],best[2],P[i]))
    return out,n
if __name__=='__main__':
    for fn in sys.argv[1:]:
        F=Fl(fn)
        for W in F.ways:
            sk=[];l,i=legs(F,W,sk);print(F.name,W['lab'][0],W['lab'][-1],'steps',len(W['st']),'done',i,'legs',len(l),[len(x[1][1]) if x[1][0]=='kn' else 'XY'[1-x[1][1]] for x in l],'fails at',sk)
