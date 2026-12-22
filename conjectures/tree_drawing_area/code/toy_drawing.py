# Toy version of the drawing in PROOF.md (6.1, 6.2, 6.3, 3.1, 2.1-2.3), thresholds small, planarity checked exactly.
import random, math, sys
from fractions import Fraction as Fr
sys.setrecursionlimit(10**5)
class T:
    __slots__=('ch','w')
    def __init__(s,ch): s.ch=ch; s.w=1+sum(c.w for c in ch)
def path(t):  # heavy path as list of forests
    P=[]
    while True:
        if not t.ch: P.append([]); return P
        i=max(range(len(t.ch)),key=lambda i:t.ch[i].w); P.append(t.ch[:i]+t.ch[i+1:]); t=t.ch[i]
# a drawing is a list of edges (p,q); functions return (edges, end info)
def std_forest(O,F,E):   # children of O=(x,y): columns x+1.., rows y+1..  returns used width
    x=O[0]+1
    for t in F: E.append((O,(x,O[1]+1))); x+=std_tree((x,O[1]+1),t,E)
    return x-O[0]-1
def std_tree(p,t,E):
    x0=p[0]; first=True; prev=None; x=x0
    for F in path(t):
        q=(x,p[1]); 
        if prev: E.append((prev,q))
        c=std_forest(q,F,E); prev=q; x=q[0]+c+1
    return x-x0
def lg(F): return max([math.floor(math.log2(t.w))+1 for t in F],default=0)
def box(F,L,d):  # Box(F;L,d) by the standard drawing, either way round, or by triangles; None if it does not fit
    s=sum(t.w for t in F)
    if s<=L and lg(F)<=d: E=[]; std_forest((0,0),F,E); return E
    if s<=d and lg(F)<=L: E=[]; std_forest((0,0),F,E); return [((b,a),(f,e)) for (a,b),(e,f) in E]
    return star(F,L,d)
def leaves(a,b,D,K,M):
    st=[(a,b,M)]; out=[]
    while st:
        a,b,(u,v)=st.pop(); w=(u[0]+v[0],u[1]+v[1])
        if a+b<=Fr(1,D): st+=[(a,a+b,(u,w)),(a+b,b,(w,v))]
        elif min(a,b)>=Fr(1,D*K): out.append((a,b,(u,v)))
    return out
def cones(P,Q,a,b):  # unimodular cones of cone((P,Q),(0,1)); u is the ray nearer to (P,Q)
    out=[]; M=((1,0),(0,1))  # current coordinates -> real: columns
    while True:
        e1,e2=M
        if P==0: return out
        if Q==0: out.append((a/P,b,(e1,e2))); return out
        if P<Q: Q-=P; e1=(e1[0]+e2[0],e1[1]+e2[1]); M=(e1,e2); continue
        c=a/P+(1-Fr(Q,P))*b; w=(e1[0]+e2[0],e1[1]+e2[1])
        out.append((c,b,(w,e2))); P,Q,b=P-Q,Q,c; M=(e1,w)
def star(F,L,d):
    s=sum(t.w for t in F); 
    if min(L,d)<3: return None
    for D in (3,5,8,12,18):
        if min(L,d)<D: break
        if L*d>600*D*D: continue
        g=Fr(D*4)
        if min(L,d)<g: g=Fr(min(L,d))
        P,Q=L//g,d//g
        C=cones(P,Q,1/g,1/(Q*g)); C2=cones(Q,P,1/g,1/(P*g))
        C+= [(a,b,((u[1],u[0]),(v[1],v[0]))) for a,b,(u,v) in C2]
        leaf=[l for (a,b,M) in C for l in leaves(a,b,D,6,M)]
        kids=sorted(F,key=lambda t:-t.w); E=[]; k=0
        for (a,b,(u,v)) in leaf:
            y=1
            while k<len(kids):
                t=kids[k]; done=False
                w,r=t.w,math.floor(math.log2(t.w))+1
                for (cw,rh,fl) in ((w,r,0),(r,w,1)):
                    if a*cw+b*(y+rh-1)<=1:
                        e=[]; std_tree((0,0),t,e)
                        if fl: e=[((q,p),(x,z)) for (p,q),(z,x) in e]
                        e=[((1,1),(1,1))][:0]+[((1+p,y+q),(1+z,y+x)) for (p,q),(z,x) in e]+[((0,0),(1,y))]
                        f=lambda p:(p[0]*u[0]+p[1]*v[0],p[0]*u[1]+p[1]*v[1])
                        E+=[(f(p),f(q)) for p,q in e]; y+=rh; done=True; break
                if not done: break
                k+=1
        if k==len(kids): 
            assert all(1<=q[0]<=L and 1<=q[1]<=d for p,q in E); return E
    return None
STAT={'star':0,'block':0,'large':0}
class Par: pass
def vertex(P,v,F,side,j1,j2,E): # 6.1; returns columns used
    x,y=v; sg=1 if side==0 else -1; d=P.h-j1-j2
    small=[t for t in F if t.w<P.X0]; large=[t for t in F if t.w>=P.X0]; c=0
    if small:
        L=max(1,sum(t.w for t in small)//d)
        while True:
            e=box(small,L,d-1)
            if e is not None: break
            L+=max(1,L//6)
        if L>1 and sum(t.w for t in small)>max(L,d): STAT['star']+=1
        E+=[((x+p,y+sg*q),(x+r,y+sg*s)) for (p,q),(r,s) in e]; c=max(max(p[0],q[0]) for p,q in e)
    for t in large:
        STAT['large']+=1
        r=(x+c+1,y+sg); E.append((v,r))
        c+=fillpath(P,path(t),r,side,j1+(side==0),j2+(side==1),E)[0]+1
    return c
def fillpath(P,Fs,p0,side,j1,j2,E): # 6.2; returns (columns used, last vertex, side)
    x0=p0[0]; x=x0; i=0; prev=None; H=P.h
    while i<len(Fs):
        y=j1 if side==0 else H-j2; v=(x,y)
        if prev: E.append((prev,v))
        k=i; tot=0
        while k<len(Fs) and sum(t.w for t in Fs[k])<P.X0 and tot+1+sum(t.w for t in Fs[k])<=P.X1: tot+=1+sum(t.w for t in Fs[k]); k+=1
        if k-i>=2:
            L=H-j1-j2; w=max(3,tot//L); 
            while True:
                r=chain(P,Fs[i:k],L,w)
                if r: break
                w+=max(1,w//6)
            STAT['block']+=1
            e,end=r; sg=1 if side==0 else -1
            f=lambda p:(x+p[1],y+sg*p[0])
            E+=[(f(p),f(q)) for p,q in e]; prev=f(end); assert end[0]==L
            x+=w+1; side=1-side; i=k
        else:
            x+=vertex(P,v,Fs[i],side,j1,j2,E)+1; prev=v; i+=1
    return x-1-x0,prev,side
def chain(P,Fs,l,h): # Chain in l x h: recursion with smaller thresholds, or standard
    n=len(Fs)+sum(t.w for F in Fs for t in F)
    if P.sub and P.sub_h(h):
        Q=Par(); Q.h=h; Q.X0=max(3,h//4); Q.X1=max(4,h//2); Q.sub=False; Q.sub_h=lambda h:False
        try:
            E=[]; c,last,side=fillpath(Q,Fs[:-1],(0,0),0,0,0,E); y=0 if side==0 else h
            E1=[]; c1=vertex(Q,(0,y),Fs[-1],side,0,0,E1)
        except (AssertionError,RecursionError): return None
        if c+c1+2>l: return None
        E.append((last,(l,y))); E+=[((l-p[0],p[1]),(l-q[0],q[1])) for p,q in E1]
        if any(not(0<=q[1]<=h and 0<=p[1]<=h) for p,q in E): return None
        return E,(l,y)
    if n-1>l or max([lg(F) for F in Fs])>h: return None
    E=[]; x=0; prev=None
    for F in Fs[:-1]:
        q=(x,0); 
        if prev: E.append((prev,q))
        x+=std_forest(q,F,E)+1; prev=q
    E1=[]; std_forest((0,0),Fs[-1],E1); E+=[((l-p[0],p[1]),(l-q[0],q[1])) for p,q in E1]; E.append((prev,(l,0)))
    return E,(l,0)
def orient(a,b,c): 
    v=(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]); return (v>0)-(v<0)
def onseg(a,b,c): return orient(a,b,c)==0 and min(a[0],b[0])<=c[0]<=max(a[0],b[0]) and min(a[1],b[1])<=c[1]<=max(a[1],b[1])
def check(E,n):
    V=set(p for e in E for p in e); assert len(E)==n-1 and len(V)==n,(len(E),len(V),n)
    E=sorted((min(e),max(e)) for e in E)
    for i,(a,b) in enumerate(E):
        for j in range(i+1,len(E)):
            c,d=E[j]
            if c[0]>b[0]: break
            sh={a,b}&{c,d}
            if sh:
                s=sh.pop(); o1=b if s==a else a; o2=d if s==c else c
                assert not onseg(a,b,o2) and not onseg(c,d,o1),(a,b,c,d)
            else:
                bad=(orient(a,b,c)*orient(a,b,d)<0 and orient(c,d,a)*orient(c,d,b)<0) or onseg(a,b,c) or onseg(a,b,d) or onseg(c,d,a) or onseg(c,d,b)
                assert not bad,(a,b,c,d)
def rnd(n,kind):
    par=[None]; 
    hubs=[0]
    for i in range(1,n):
        if kind=='uniform': par.append(random.randrange(i))
        elif kind=='deep': par.append(random.randrange(max(0,i-6),i))
        elif kind=='hubs':
            if random.random()<0.02: hubs.append(i)
            par.append(random.choice(hubs) if random.random()<.8 else random.randrange(i)); 
            if par[-1]>=i: par[-1]=0
        elif kind=='path': par.append(i-1 if random.random()<.7 else random.randrange(max(0,i-30),i))
        elif kind=='star': par.append(0 if random.random()<.5 else random.randrange(i))
    ch=[[] for _ in range(n)]; t=[None]*n
    for i in range(n-1,-1,-1):
        t[i]=T(ch[i])
        if i: ch[par[i]].append(t[i])
    return t[0]
if __name__=='__main__':
    random.seed(int(sys.argv[1])); NS=[int(a) for a in sys.argv[3:]]
    for kind in [sys.argv[2]]:
        for n in NS:
            t=rnd(n,kind)
            for h,sub in ((24,False),(60,False),(60,True),(120,True)):
                P=Par(); P.h=h; P.X0=(h//4 if not sub else 2*h); P.X1=(h//2 if not sub else 5*h); P.sub=sub; P.sub_h=lambda h:h>=9
                E=[]; c,_,_=fillpath(P,path(t),(0,0),0,0,0,E)
                check(E,n); assert all(0<=p[1]<=h for e in E for p in e)
                print(kind,n,'h',h,'sub',sub,'columns',c,'area/n',round((c+1)*(h+1)/n,1),STAT)
                for k in STAT: STAT[k]=0
