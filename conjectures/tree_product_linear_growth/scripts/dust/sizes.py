import sys
def gap(i,s,D):
    v=(i&-i).bit_length()-1
    num=(1<<v)*s
    return max(1,(2*num+D)//(2*D))
def size(n,M,D,s0):
    N=1<<M; s=[s0]
    for k in range(n):
        s.append((2+N)*s[k]+sum(gap(i,s[k],D) for i in range(1,N)))
    V=s[n]+1; cnt=1
    for k in range(n,-1,-1):
        V+=cnt*(s[k]-1); cnt*=N
    return V,cnt//N
for n in (1,2,3,4):
  for M in (2,3,4,5,6):
    for mult in (1,4,16):
      D=M*mult
      for s0 in sorted({D, 2*D, 4*D, M, 2*M, 4*M}):
        if s0*1 < D: continue
        V,a=size(n,M,D,s0)
        if V<5e6: print(n,M,D,s0,V,a)
