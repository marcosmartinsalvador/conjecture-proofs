# like allcl.py, with cycles on more than L points: n ty W mc L; all clauses with at most mc edges, minimal ones
import sys,subprocess
n,ty=int(sys.argv[1]),int(sys.argv[2]);W=[int(x)%n for x in sys.argv[3].split(',')];mc=int(sys.argv[4])
base=set()
for i in range(n):
  for d in(1,2):
    j=(i+d)%n
    if not(i==0 and j==ty):base.add((min(i,j),max(i,j)))
rows=[]
for i in range(n):
  rows.append(''.join('1' if j!=i and not {i,j}=={0,ty} and ((min(i,j),max(i,j)) in base or i in W or j in W) else '0' for j in range(n)))
out=subprocess.run(['./all64',str(n),str(ty),sys.argv[5],str(mc),'100000000'],input=' '.join(rows)+'\n',capture_output=True,text=True).stdout.split('\n')
cl=[]
for l in out[1:]:
  l=list(map(int,l.split()))
  if not l:continue
  r=l[0];cl.append((frozenset((l[1+2*i],l[2+2*i]) for i in range(r)),l[2+2*r:]))
cl.sort(key=lambda x:len(x[0]))
from itertools import combinations
S={};k=0
for e,c in cl:
  if e in S:continue
  if any(frozenset(s) in S for r in range(1,len(e)) for s in combinations(e,r)):continue
  S[e]=c
open('al_%d_%d.txt'%(n,ty),'w').write('\n'.join(' '.join('%d-%d'%x for x in sorted(e))+' | '+' '.join(map(str,c)) for e,c in S.items()))
from collections import Counter
print(n,ty,len(cl),len(S),Counter(len(e) for e in S))
