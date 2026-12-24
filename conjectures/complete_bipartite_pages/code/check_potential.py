"""Exact check, on random crossing edges, of the page function of PROOF.md: two crossing edges never get the same page.
usage: check_potential.py a b s q m trials"""
import sys,random
from fractions import Fraction as Q
a,b,s,q,m,T=map(int,sys.argv[1:7]);lam=Q(a,b);th=(1-lam)/(3-2*lam);assert th>=lam and 0<a<b
e=[m*q**(s-i) for i in range(s)];d=[b*x for x in e];R=[b*m*q**(s+i) for i in range(s)];h=2*b*m*q**(2*s);N=s*h
E=Q((9+3*b)*h,q)
dust=lambda j,t:t%d[j]<a*e[j]
col=lambda j,t:(t//R[j])%2 ^ int(dust(j,t))
def D(j,y):return a*e[j]*(y//d[j])+min(y%d[j],a*e[j])      # dust before y
PR=[]
for j in range(s):                                           # beads of colour 1 before t, inside one double run
    r=[0]
    for t in range(2*R[j]):r.append(r[-1]+col(j,t))
    assert r[-1]==R[j];PR.append(r)
def C(i,c,x):
    k,r=divmod(x,2*R[i]);o=k*R[i]+PR[i][r];return o if c else x-o
def L(i,j,x,y):
    F=th/lam*D(j,y) if dust(j,y) else th/(1-lam)*(y-D(j,y))
    v=F+2*th*C(i,1-(y//R[j])%2,x)+(1+2*d[j])*(x//e[i])+(1+2*d[j]+4*R[i])*(y//R[j])
    assert abs(v-th*(x+y))<=E
    return v
def page(p,r):
    if p>r:p,r=r,p
    A,x=divmod(p,h);B,y=divmod(r,h)
    if A==B:return ('in',x)
    return ('out',(L(A,B,x,y)+(th*h+1+2*E)*(A+B+(s if p+r<N else 0)))//1)
colour=lambda p:col(p//h,p%h)
rnd=random.Random(1);cr=0
def near(p):
    w=rnd.choice([3,d[-1],d[0],R[0],R[-1],h,N]);return (p+rnd.randint(1,max(1,w)))%N
for _ in range(T):
    p,r=rnd.randrange(N),rnd.randrange(N);p2,r2=near(p),near(r)
    if colour(p)==colour(r) or colour(p2)==colour(r2):continue
    x,y=sorted((p,r));u,v=sorted((p2,r2))
    if not (x<u<y<v or u<x<v<y):continue
    cr+=1;assert page(p,r)!=page(p2,r2),(p,r,p2,r2)
print('a/b',lam,'s',s,'q',q,'m',m,'N',N,'2 theta %.4f'%(2*th),'crossing pairs tried',cr,'no two on one page')
