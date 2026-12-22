import sys, random
from fractions import Fraction as Fr
sys.setrecursionlimit(10**6)
# 2.2: fraction of area lost by the subdivision, and 2.3 areas and legs
def lost(a,b,D,K):
    st=[(a,b)]; good=bad=0; phi=1/(D*K); n=0
    while st:
        a,b=st.pop()
        if a+b<=1/D: st+= [(a,a+b),(a+b,b)]
        else:
            n+=1
            if a>=phi and b>=phi: good+=1/(2*a*b)
            else: bad+=1/(2*a*b)
    return bad/(good+bad), n
for D,K,p,q in [(10,4,40,40),(10,4,400,400),(10,8,3000,900),(5,16,2000,2000),(7,10,70,20000),(3,30,5000,3000)]:
    r,n=lost(1/p,1/q,D,K); print(D,K,p,q,'lost',round(r,4),'bound',4/K,'pieces',n); assert r<=4/K
def euclid(P,Q,a,b):  # cone((P,Q),(0,1)), f=a at (P,Q), b at (0,1): list of unimodular (f,f')
    out=[]
    while True:
        if Q==0: out.append((a/P,b)); return out
        if P==0: return out
        if P<Q: Q-=P; continue     # shear (x,y)->(x,y-x) fixes (0,1)
        c=a/P+(1-Fr(Q,P))*b
        out.append((c,b)); P,Q,b=P-Q,Q,c
        if P==0: return out
for _ in range(2000):
    P=random.randint(1,40);Q=random.randint(1,40);g=Fr(random.randint(1,50))
    L=euclid(P,Q,1/g,1/(Q*g)); 
    assert all(x<=1/g and y<=1/g for x,y in L), (P,Q,L)
    assert sum(1/(2*x*y) for x,y in L)==Fr(P*Q)*g*g/2
print('2.3 ok')
