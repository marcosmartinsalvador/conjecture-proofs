# floors.py : the floors with queen rooms, from the plan (SEQ in units.py) to the finished table.  Work files go to $OUT (default /tmp/), the programs floor and dist are built there.
#   python3 floors.py find T_yz 384 168 -20:40 12        heights: H, row c, for every room (not caps) the range of its height over c ; prints the best ones without a clash
#   python3 floors.py draw T_yz 384 168,21               draws one, writes $OUT/T_yz.fl, tame, White's test ("fails at []" is good)
#   python3 floors.py ways T_yz 384 168,21               the pieces on each way and their steps
#   python3 floors.py black T_yz [way a b]               Black's test (only the steps a to b of one way) ; "closed" is good. Test the parts first, each room with the 20 steps before and after it
#   python3 floors.py why T_yz way step                  the picture round one step of White that fails, and the reason
import sys,os,time,subprocess
HERE=os.path.dirname(os.path.abspath(__file__));OUT=os.environ.get('OUT','/tmp/')
def floorprog():
    p=OUT+'floorprog';s=os.path.join(HERE,'floor.cpp')
    if not os.path.exists(p) or os.path.getmtime(p)<os.path.getmtime(s):subprocess.run(['g++','-O2','-std=c++17','-o',p,s],check=True)
    return p
def find(n,H,c,lohi,tries=12):
    from units import best,one,why
    from multiprocessing import Pool
    H,c=int(H),int(c);r=[tuple(map(int,x.split(':'))) for x in lohi.split(',')];t=time.time()
    with Pool(int(os.environ.get('CORES','3'))) as P:
        G=best(n,H,c,r,P);print(len(G),G[:5],round(time.time()-t),'s',flush=True)
        ok=sorted(x[:3] for x in P.imap_unordered(one,[(n,H,d) for f,d in G[:int(tries)]]) if x);print('without a clash (length, H, heights):',ok[:8],round(time.time()-t),'s')
        if not ok:print([why(n,H,d)[1] for f,d in G[:6]])
def draw(n,H,d):
    from units import why
    import check
    from white import Fl,legs
    F,w=why(n,int(H),tuple(map(int,d.split(','))));print(w)
    if not F:return
    for again in range(4): # a wall square that does not matter for its own piece may take a checking knight of a neighbour: a pawn stands there instead
        F.write(OUT+n+'.fl');print('not tame:',check.uok(F));G=Fl(OUT+n+'.fl');ch=[]
        for W in G.ways:
            sk=[];l,_=legs(G,W,sk);print(' ',W['lab'][0],W['lab'][-1],'steps',len(W['st']),'legs',len(l),'fails at',sk)
            for i in sk:
                if isinstance(W['st'][i][1],tuple):x,y=W['st'][i][2];ch+=[(x+a,y+b) for a in range(-2,3) for b in range(-2,3) if a*a+b*b==5 and (x+a,y+b) in F.opt and F.g.get((x+a,y+b))=='n']
        if not ch:break
        print('  pawns at',ch)
        for q in ch:F.g[q]='p'
def ways(n,H,d):
    from units import UN
    s,W=UN[n](int(H),tuple(map(int,d.split(','))));F=s.finish(W)
    for w,z in zip(F.ways[-len(W):],W):
        v=z[0];o=next((i for i in range(len(v.steps)) if v.steps[i:i+3]==w['steps'][:3]),0);print(w['labs'][0],w['labs'][-1],[(a-o,b-o,x) for x,(a,b) in zip(v.hist,v.cr)])
def black(n,way=None,a=0,b=0):
    fn=OUT+n
    if way is not None:
        L=open(fn+'.fl').read().split('\n');cut=[int(l.split()[2]) for l in L if l.startswith('CUT %s '%way)];a=max(c for c in cut if c<=max(int(a),cut[0]));b=min(c for c in cut if c>=min(int(b),cut[-1]))
        L=[l for l in L if l and not l.startswith(('CUT','IN ','OUT '))]+['CUT %s %d'%(way,c) for c in cut if a<=c<b]+['OUT %s %d'%(way,b)];fn+='_%s_%d_%d'%(way,a,b);open(fn+'.fl','w').write('\n'.join(L)+'\n')
    with open(fn+'.log','w') as f:subprocess.run([floorprog(),fn+'.fl',fn+'.tab'],stdout=f,stderr=f,env=dict(os.environ,V='1',MAXE=os.environ.get('MAXE','30000')))
    print(open(fn+'.log',errors='replace').read().strip().split('\n')[-1][:300],' log',fn+'.log')
if __name__=='__main__':{'find':find,'draw':draw,'ways':ways,'black':black,'why':lambda n,w,i:subprocess.run([sys.executable,os.path.join(HERE,'whystep.py'),OUT+n+'.fl',w,i])}[sys.argv[1]](*sys.argv[2:])
