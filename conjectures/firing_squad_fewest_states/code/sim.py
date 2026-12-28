import sys
s=sys.argv[1]; T={}; i=0
for l in range(4):
  for c in range(3):
    for r in range(4):
      if l<3 or r<3: T[l,c,r]=s[i]; i+=1
def run(n,show=False):
  x=[1]+[0]*(n-1); seen={}; t=0
  while 1:
    if show: print(t,''.join('.12'[a] for a in x))
    k=tuple(x)
    if k in seen: return 'loop',t
    seen[k]=t; p=[3]+x+[3]
    y=[T[p[j-1],p[j],p[j+1]] for j in range(1,n+1)]; t+=1
    if 'x' in y: return 'hole',t,y
    y=[int(a) for a in y]
    if 3 in y: return ('FIRE' if all(a==3 for a in y) else 'part '+''.join(map(str,y))),t
    x=y
for n in range(2,22): print(n,run(n))
run(14,True)
