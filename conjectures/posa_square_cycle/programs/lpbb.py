import sys,numpy as np,time
from scipy.optimize import linprog,milp,LinearConstraint,Bounds
from scipy.sparse import lil_matrix,csr_matrix
def load(n,ty,W,fn,mx=99):
  W=[int(x)%n for x in W.split(',')];k=n//3
  base=lambda i,j:min((i-j)%n,(j-i)%n)<=2 and {i,j}!={0,ty}
  ids={};rows=[]
  for i in W:
    r=[];z=0
    for j in range(n):
      if j==i:continue
      if {i,j}=={0,ty}:z+=1;continue
      if base(i,j):continue
      p=(min(i,j),max(i,j))
      if p not in ids:ids[p]=len(ids)
      r.append(ids[p])
    rows.append((r,k-1-z))
  cl=[]
  for l in open(fn):
    e=[tuple(sorted(map(int,t.split('-')))) for t in l.split('|')[0].split()]
    if len(e)<=mx:cl.append([ids[x] for x in e])
  return ids,rows,cl
if __name__=='__main__':
  n,ty,W,fn,mx=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],sys.argv[4],int(sys.argv[5])
  ids,rows,cl=load(n,ty,W,fn,mx);nv=len(ids)
  A=lil_matrix((len(rows)+len(cl),nv));lo=[];hi=[]
  # y = 1-x (zeros): row: sum y<=cap ; clause: sum y>=1
  for i,(r,c) in enumerate(rows):
    for v in r:A[i,v]=1
    lo.append(-np.inf);hi.append(c)
  for i,c in enumerate(cl):
    for v in c:A[len(rows)+i,v]=1
    lo.append(1);hi.append(np.inf)
  t=time.time();r=milp(np.zeros(nv),constraints=LinearConstraint(csr_matrix(A),lo,hi),integrality=np.ones(nv),bounds=Bounds(0,1),options=dict(disp=True,time_limit=100))
  print(r.message,r.get('mip_node_count'),time.time()-t)
