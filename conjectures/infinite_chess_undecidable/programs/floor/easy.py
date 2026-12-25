# easy.py name : draws one of the floors without queen rooms; scans the places of its piece (fork, join) and the height, writes the best to $OUT/name.fl
import sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import units
from units import *
from multiprocessing import Pool
Z=int(os.environ.get('Z','56'))
old=Build.__init__
def init(s,name,H):
    old(s,name,H)
    for side,k in (('lo',s.lo),('hi',s.hi)):
        if k is not None:s.occ.box(0,MM-1,*((0,Z) if side=='lo' else (H-1-Z,H-1)))
Build.__init__=init
def f(a):
    n,H,d=a
    try:s,W=UN[n](H,d) if d is not None else UN[n](H)
    except No as e:return None
    F=s.finish(W);F.info=(H,sum(len(w.steps) for w,_ in W),d,s.changed);return None if F.bad else (F.info[1],H,d,F)
def cand(n):
    if n in ('T_last','F_last','F_mate'):return [None]
    if n=='T_loopS':return list(range(S1+30,T1-20,3))
    if n in ('F_loopS','F_blockE'):return list(range(T1+24,T1+90,3))
    if n=='mid':return [(xj,nm,xf,dy) for nm in FK for xj in range(T1+31,T1+80,8) for xf in range(S1+40,T1-30,16) for dy in (40,72)]
    return [(k,x) for k in FK for x in range(S1+24,T1-20,6)]
if __name__=='__main__':
    n=sys.argv[1];H0=int(os.environ.get('H0','400'));X=cand(n);TOP=int(os.environ.get('TOP','6'))
    with Pool(4) as P:
        if X==[None]:jobs=lambda H:[(n,H,None)];B=[]
        else:
            ys=[int(v) for v in os.environ.get('YS',','.join(str(H0//2+j) for j in range(0,8,2))).split(',')]
            R=[x for x in P.imap_unordered(f,[(n,H0,(x,y)) for x in X for y in ys],chunksize=4) if x];R.sort(key=lambda x:x[0]);print(n,'places',len(R),[(x[0],x[2]) for x in R[:4]],flush=True)
            if not R:sys.exit()
            D=[x[2] for x in R[:TOP]];D=[(x,y+e) for x,y in D for e in (-1,0,1)];B=R[:1];jobs=lambda H:[(n,H,(x,40+y%8+8*j)) for x,y in set(D) for j in range((H-80)//8+1)]
        a,b=112//8,H0//8;best=B[0] if B else None
        while a<b:
            H=(a+b)//2;r=[x for x in P.imap_unordered(f,jobs(8*H),chunksize=4) if x]
            if r:
                b=H;m=min(r,key=lambda x:x[0])
                if best is None or m[0]<=best[0]+8*0+(best[1]-m[1])//4:best=m
            else:a=H+1
            print('  height',8*H,len(r),best and best[:3],flush=True)
    F=best[3];F.write(OUT+n+'.fl');print(n,'info',F.info,'untame',check.uok(F),'clashes',F.bad,'rows',F.H,'steps',[len(w['steps']) for w in F.ways])
