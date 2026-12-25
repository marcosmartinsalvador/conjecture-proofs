# free.py : which squares of the walls of a corridor or a piece do not matter: with any pieces on them White's way stays forced and Black's list stays closed.
# Writes free.txt (name, squares); kit.py leaves these squares out of the walls, so that ways may run closer together.
import sys,os,random,subprocess
os.environ['NOFREE']='1'
from comp import *
from white import Fl,legs
import kit
OUT=os.environ.get('OUT','/tmp/');FL=os.environ['FL'];COL='pppnbrqP.N'
def floor(n):
    # the corridor or the piece between two straight corridors ; -> floor, origin
    F=Floor('F_last',(20,560,600),420,None,None);dx,dy=300,200
    if n in C:
        w=Way(F,n,(dx,dy),0,'a');w.straight(20);w.done();w.way(lambda i:'F0b',a0=16,b0=len(w.steps)-16);return F,(dx,dy)
    m=M[n]
    for r in m.rows[0] or m.rows[1]:F.rows.append((0,r+dy,199));F.g[(198,r+dy)]='P'
    if m.cols:F.t=dx+m.cols[0][1]
    for i in range(len(m.inp)):
        for o in range(len(m.out)):
            (sc,k,og,ph),cut,_=m.inp[i];og=add(og,(dx,dy));w=Way(F,k,og,C[k].num(og,add(cut,(dx,dy)))-32,'w');w.straight(8);w.add(n,h=0,inp=i,out=o);w.straight(8);w.done();w.way(lambda i:'F0b',a0=16,b0=len(w.steps)-16)
    return F,(dx,dy)
def test(n,free,seeds=3,tag=''):
    F,d=floor(n)
    for sd in range(seeds):
        R=random.Random(sd)
        if n in C:cells=[q for q in F.g if red(q[0]-d[0],q[1]-d[1],C[n].T) in free]
        else:cells=[add(q,d) for q in free]
        for q in cells:
            if q not in F.open and q not in F.kn:F.g[q]=R.choice(COL)
        fn=OUT+'free'+tag+n.replace("'",'m');F.write(fn+'.fl');G=Fl(fn+'.fl')
        if any(legs(G,W)[1]<len(W['st']) for W in G.ways):return False
        try:r=subprocess.run([FL,fn+'.fl',fn+'.tab'],capture_output=True,text=True,timeout=20)
        except subprocess.TimeoutExpired:return False
        if 'closed entries' not in r.stdout+r.stderr:return False
    return True
from kit import red
def run(n):
    F,d=floor(n)
    if n in C:L=list(C[n].fl);path=[C[n].step((0,0),i)[0] for i in range(-8,16)]
    else:
        m=M[n];from router import outside
        L=[q for q in m.g if not outside(m,q)];path=[s[0] for t in m.strands for s in t['st']]
    if not test(n,set(),1):return n,None
    dist=lambda q:min(max(abs(q[0]-p[0]),abs(q[1]-p[1])) for p in path)
    L=sorted([q for q in L if dist(q)>=3],key=lambda q:-dist(q));free=set();st=[L[i:i+16] for i in range(0,len(L),16)][::-1]
    while st:
        S=st.pop()
        if test(n,free|set(S)):free|=set(S)
        elif len(S)>1:h=len(S)//2;st+=[S[h:],S[:h]]
    return n,(len(L),sorted(free))
if __name__=='__main__':
    from multiprocessing import Pool
    with Pool(4) as P:
        for n,r in P.imap_unordered(run,sys.argv[1:],chunksize=1):
            print(n,'does not pass at all' if r is None else '%d of %d'%(len(r[1]),r[0]),flush=True)
            if r:open(OUT+'free.txt','a').write(n+' '+' '.join('%d,%d'%q for q in r[1])+'\n')
