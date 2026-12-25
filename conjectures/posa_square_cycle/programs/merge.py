import sys
from itertools import combinations
S={}
for f in sys.argv[2:]:
  for l in open(f):
    e,c=l.strip().split('|');e=frozenset(e.split());S.setdefault(e,c.strip())
K=sorted(S,key=len);A=set();o=open(sys.argv[1],'w')
for e in K:
  if any(frozenset(s) in A for r in range(1,len(e)) for s in combinations(e,r)):continue
  A.add(e);o.write(' '.join(sorted(e))+' | '+S[e]+'\n')
print(len(A))
