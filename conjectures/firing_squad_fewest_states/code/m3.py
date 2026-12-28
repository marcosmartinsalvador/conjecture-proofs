# exact number of tables good for the lines 2..G, plain Python, written without looking at the C layout: rule = dict, lines = strings
import sys
from fractions import Fraction
G=int(sys.argv[1]); R={}; tot=[0]*(G+1); free=[43]; nod=[0]
def step(x):                     # returns new line, or the first unknown triple
    p='#'+x+'#'; out=''
    for j in range(1,len(x)+1):
        k=p[j-1:j+2]
        if k not in R: return None,k
        out+=R[k]
    return out,None
def line(n,x,t,seen):
    nod[0]+=1; seen=set(seen)
    while 1:
        if x in seen: return
        seen.add(x); y,k=step(x)
        if k: break
        if 'F' in y:
            if y!='F'*n or t+1<2*n-2: return
            tot[n]+=4**free[0]
            if n<G: line(n+1,'G'+'q'*n,0,set())
            return
        x=y; t+=1
    seen.discard(x); free[0]-=1
    for v in 'qGwF': R[k]=v; line(n,x,t,seen)
    del R[k]; free[0]+=1
R['qqq']='q'; R['qq#']='q'; line(2,'Gq',0,set()); print(tot[2:],nod)
