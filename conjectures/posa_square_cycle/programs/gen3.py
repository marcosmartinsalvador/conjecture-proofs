"""gen3.py n ty W clausefile outdir [nproc] [nopen] [ncand] : parallel LP branch and bound with certificates.
outdir/top.txt : tree of the first levels, leaves 'X path'; outdir/<path>.txt : subtree. Restartable."""
import sys,os,time,math,numpy as np,highspy
from multiprocessing import Pool
from lpbb import load
sys.setrecursionlimit(10000)
n,ty,W,fn,out=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],sys.argv[4],sys.argv[5]
NP=int(sys.argv[6]) if len(sys.argv)>6 else 4;NO=int(sys.argv[7]) if len(sys.argv)>7 else 64;NC=int(sys.argv[8]) if len(sys.argv)>8 else 24
os.makedirs(out,exist_ok=True)
ids,rows,cl=load(n,ty,W,fn,99);nv=len(ids);cap=np.array([c for r,c in rows]);inf=highspy.kHighsInf;S=nv
CM=np.zeros((len(cl),nv),dtype=np.float32)
for i,c in enumerate(cl):CM[i,c]=1
RM=np.zeros((len(rows),nv),dtype=int)
for i,(r,c) in enumerate(rows):RM[i,r]=1
class LP:
  def __init__(s):
    h=s.h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1);h.setOptionValue('presolve','off')
    for v in range(nv):h.addVar(0,inf)
    h.addVar(-9,inf);h.changeColCost(S,1.0)
    for r,c in rows:h.addRow(-inf,c,len(r)+1,np.array(r+[S],dtype=np.int32),np.array([1.0]*len(r)+[-1.0]))
    s.act=[];s.inlp=np.zeros(len(cl),bool);s.age=[];s.occ=np.zeros(nv);s.nlp=0;s.lim=False
    for i,c in enumerate(cl):
      if len(c)<=2:s.add(i)
  def add(s,i):
    c=cl[i];s.h.addRow(1,inf,len(c),np.array(c,dtype=np.int32),np.ones(len(c)));s.act.append(i);s.age.append(0);s.inlp[i]=True;s.occ[c]+=1
  def limit(s,x):
    if s.lim!=x:s.h.setOptionValue('simplex_iteration_limit',200 if x else 2147483647);s.lim=x
  def trial(s):
    s.limit(True);s.h.run();s.nlp+=1;return s.h.getInfo().objective_function_value
  def solve(s):
    s.limit(False);h=s.h
    while 1:
      h.run();s.nlp+=1
      sol=np.array(h.getSolution().col_value)
      if sol[S]>2e-4:return sol[S],sol
      viol=CM@sol[:nv];viol[s.inlp]=9;o=np.argsort(viol)[:40];kk=0
      for i in o:
        if viol[i]<1-1e-6:s.add(i);kk+=1
      if kk==0:return sol[S],sol
  def purge(s):
    d=np.array(s.h.getSolution().row_dual)[len(rows):]
    for j in range(len(s.act)):s.age[j]=0 if j<len(d) and abs(d[j])>1e-9 else s.age[j]+1
    if len(s.act)<700:return
    o=[j for j in range(len(s.act)) if s.age[j]>25 and len(cl[s.act[j]])>2]
    if len(o)<150:return
    s.h.deleteRows(len(o),np.array([j+len(rows) for j in o],dtype=np.int32))
    for j in o:s.inlp[s.act[j]]=False;s.occ[cl[s.act[j]]]-=1
    g=set(o);s.act=[x for j,x in enumerate(s.act) if j not in g];s.age=[x for j,x in enumerate(s.age) if j not in g]
  def cert(s,P,N):
    d=np.array(s.h.getSolution().row_dual);nr=len(rows);mu=np.maximum(-d[:nr],0);lam=np.maximum(d[nr:],0)
    sup=[j for j in range(len(lam)) if lam[j]>1e-9];act=s.act
    for D in [3,5,8,12,16,24,32,48,64,96,128,192,256,384,512,768,1024,1536,2048,3072,4096,6144,8192]:
     for rd in (0,1):
      m=mu*D;l=lam[sup]*D
      mi=np.round(m).astype(int) if rd==0 else np.ceil(m-1e-6).astype(int);li=np.round(l).astype(int) if rd==0 else np.floor(l+1e-6).astype(int)
      R=mi@RM;L=np.zeros(nv,dtype=int)
      for a,j in zip(li,sup):
        if a:L[cl[act[j]]]+=a
      bad=[v for v in range(nv) if v not in P and L[v]>R[v]];g=0
      while bad and g<60:
        g+=1;v=bad[0];c=[q for q,j in enumerate(sup) if li[q]>0 and v in cl[act[j]]]
        q=max(c,key=lambda q:li[q]);li[q]-=1
        for w in cl[act[sup[q]]]:L[w]-=1
        bad=[v for v in range(nv) if v not in P and L[v]>R[v]]
      if bad:continue
      nu={v:int(R[v]-L[v]) for v in N if R[v]>L[v]}
      if li.sum()+sum(nu.values())>int((mi*cap).sum()):
        return 'L '+' '.join(map(str,mi))+' | '+' '.join('%d:%d'%(a,act[j]) for a,j in zip(li,sup) if a>0)+' | '+' '.join('%d:%d'%(a,v) for v,a in nu.items())+'\n'
    return None
  def fix(s,v,b):s.h.changeColBounds(v,b,inf if b else 0)
  def free(s,v):s.h.changeColBounds(v,0,inf)
  def node(s,P,N):
    """leaf text or branching variable"""
    x,sol=s.solve()
    if x>2e-4:
      c=s.cert(P,N)
      if c:s.purge();return c,None
    s.purge()
    y=sol[:nv];fr=np.minimum(y,abs(1-y));best=None
    if fr.max()<1e-7 and x<1e-7:raise Exception("solution "+str([v for v in range(nv) if y[v]>.5]))
    cand=sorted((v for v in range(nv) if v not in P and v not in N),key=lambda v:-fr[v]-0.001*s.occ[v]/len(s.act))[:NC]
    for v in cand:
      sc=[]
      for b in(0,1):s.fix(v,b);sc.append(s.trial());s.free(v)
      val=min(sc[0],.3)+min(sc[1],.3)+5*min(min(sc),0.3)
      if best is None or val>best[0]:best=(val,v,min(sc))
    return None,best[1]
lp=None
def work(a):
  global lp
  path,P,N=a
  if lp is None:lp=LP()
  f=[];cnt=[0,0];t0=time.time()
  for v in P:lp.fix(v,0)
  for v in N:lp.fix(v,1)
  P=set(P);N=set(N)
  def rec():
    cnt[0]+=1
    c,v=lp.node(P,N)
    if c:cnt[1]+=1;f.append(c);return
    f.append('N %d\n'%v)
    for b in(0,1):lp.fix(v,b);(N if b else P).add(v);rec();(N if b else P).discard(v);lp.free(v)
  rec()
  for v in list(P)+list(N):lp.free(v)
  tmp=out+'/'+path+'.tmp';open(tmp,'w').write(''.join(f));os.rename(tmp,out+'/'+path+'.txt')
  return path,cnt[0],cnt[1],time.time()-t0
if __name__=='__main__':
  t0=time.time()
  if not os.path.exists(out+'/top.txt'):
    m=LP();tree={};op=[('',(),())]
    while op and len(op)<NO:
      op.sort(key=lambda z:len(z[0]));path,P,N=op.pop(0)
      for v in P:m.fix(v,0)
      for v in N:m.fix(v,1)
      c,v=m.node(set(P),set(N))
      for u in P+N:m.free(u)
      if c:tree[path]=c;continue
      tree[path]='N %d\n'%v;op+=[(path+'0',P+(v,),N),(path+'1',P,N+(v,))]
    def dump(p):
      if p in tree:return tree[p]+(dump(p+'0')+dump(p+'1') if tree[p][0]=='N' else '')
      return 'X %s\n'%p
    open(out+'/top.txt','w').write(dump(''))
  L=open(out+'/top.txt').read().split('\n');pos=0;jobs=[]
  def par(path,P,N):
    global pos
    l=L[pos];pos+=1
    if l[0]=='N':v=int(l[2:]);par(path+'0',P+(v,),N);par(path+'1',P,N+(v,))
    elif l[0]=='X':jobs.append((path,P,N))
  par('',(),())
  todo=[j for j in jobs if not os.path.exists(out+'/'+j[0]+'.txt')]
  print('jobs',len(jobs),'todo',len(todo),'%.0f'%(time.time()-t0),flush=True);nn=ll=0
  with Pool(NP) as p:
    for i,(path,a,b,t) in enumerate(p.imap_unordered(work,todo)):
      nn+=a;ll+=b;print(i+1,path,'nodes',a,'leaves',b,'t %.0f'%t,'total',nn,ll,'%.0f'%(time.time()-t0),flush=True)
  print('done n',n,'ty',ty,'nodes',nn,'leaves',ll,'%.0f'%(time.time()-t0))
