# seams.py [name..] : White's test for every piece of kit.py between two straight corridors (pieces without queen steps): is every step of the king forced, also at both ends?
import sys,os
import comp
from comp import *
from white import Fl,legs
def test(n,i=0,o=0,V=False):
    m=M[n];(sc,k,og,ph),cut,_=m.inp[i];X=[x for u,x,y in m.cols];S,T=(100,500);bad=[]
    dx=(T-X[0] if X else 300)-0;dy=200;F=Floor('x',(S,T,600),420,None,None)
    if n[:5]=='cross':
        for r in m.rows[0]or m.rows[1]:F.rows.append((1,r+dy,450));F.g[(451,r+dy)]='P'
    og=add(og,(dx,dy));w=Way(F,k,og,C[k].num(og,add(cut,(dx,dy)))-32,'w');w.straight(8);w.add(n,h=0,inp=i,out=o);E0=w.cut;w.straight(8);w.done();n1=len(w.steps)-16;K=w.steps+[(w.cut,)]
    for (sc,k2,o2,ph2),c2,_ in m.inp: # the other ways in and out
        if c2!=cut:z=Way(F,k2,add(o2,(dx,dy)),C[k2].num(o2,c2)-32,'z');z.straight(8);z.done()
    for (sc,k2,o2,ph2),c2,_ in m.out:
        if add(c2,(dx,dy))!=E0:z=Way(F,k2,add(o2,(dx,dy)),C[k2].num(o2,c2),'z');z.straight(8);z.done()
    p=F.pic();G=Fl.__new__(Fl);G.name=n;G.s,G.t,G.m,G.H=S,T,600,420;G.rows=[(l,c,e) for l,c,e in F.rows];G.zr=[];G.E=[[CODE[c] for c in r] for r in p]
    l,d=legs(G,dict(st=w.steps[16:n1],end=K[n1][0],lab=['a','a']));return F.bad,d,n1-16,[(a-16,b-16) for a,b in w.cr]
if __name__=='__main__':
    for n in sys.argv[1:] or list(M):
        if n[1:3] in ('U_','D_') or any(not isinstance(z[1],tuple) for s in M[n].strands for z in s['st']):continue
        for i in range(len(M[n].inp)):
            for o in range(len(M[n].out)):
                try:b,d,t,cr=test(n,i,o)
                except Exception as e:print(n,i,o,'ERR',repr(e)[:100]);continue
                if b or d<t:print(n,i,o,'clashes',b,'stops at',d,'of',t,'piece',cr,flush=True)
