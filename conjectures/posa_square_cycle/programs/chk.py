import sys
n,ty,fn=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3];bad=short=tot=0
for l in open(fn):
  e,c=l.split('|');c=[int(x) for x in c.split()];L=len(c);f=set();e={tuple(sorted(map(int,t.split('-')))) for t in e.split()}
  for i in range(L):
    for d in(1,2):
      a,b=sorted((c[i],c[(i+d)%L]))
      if min((a-b)%n,(b-a)%n)>2 or {a,b}=={0,ty}:f.add((a,b))
  tot+=1;bad+=f!=e;short+=L<=2*(n//3) or len(set(c))<L
  if f!=e and bad<3:print(f-e,e-f,c)
print(fn,tot,'bad',bad,'short',short)
