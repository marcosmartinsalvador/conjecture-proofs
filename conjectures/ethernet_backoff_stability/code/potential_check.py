"""Exact test of the key inequality of PROOF.md on random states with 1 to 5 stations.

For each state the mean change of the potential W in one whole step (arrivals, then sending) is
computed exactly with fractions, over all sets of arrivals and all sets of senders. The proof says
that it is at most -1/4 for each station with a message. Run: python3 potential_check.py (1 second).
Each line: n, k, the load, the worst change per station with a message, and the state (queues, collisions).
"""
import random, itertools
from fractions import Fraction as Fr
from math import log2, ceil
def W(q,b,k,al):
    act=[i for i in range(len(q)) if q[i]>0]; A=len(act)
    return sum(2**b[i] for i in act)+al*sum(max(x-1,0) for x in q)+(2*k+1)*(A*A+A)-2*A*sum(min(b[i],k) for i in act)
def drift(q,b,p,k,al):
    n=len(q); w0=W(q,b,k,al); tot=Fr(0)
    for z in itertools.product([0,1],repeat=n):
        pz=Fr(1)
        for x in z: pz*= p if x else 1-p
        q1=[a+c for a,c in zip(q,z)]
        act=[i for i in range(n) if q1[i]>0]
        for s in itertools.product([0,1],repeat=len(act)):
            ps=pz
            for i,x in zip(act,s):
                r=Fr(1,2**b[i]); ps*= r if x else 1-r
                if ps==0: break
            if ps==0: continue
            snd=[i for i,x in zip(act,s) if x]; q2=q1[:]; b2=b[:]
            if len(snd)==1: q2[snd[0]]-=1; b2[snd[0]]=0
            elif snd:
                for i in snd: b2[i]+=1
            tot+=ps*(W(q2,b2,k,al)-w0)
    return tot
random.seed(5)
for n in [1,2,3,4,5]:
    k=ceil(log2(8*n)); al=2*n*(k+1)+1; lam=Fr(1,24*k+20); p=lam/n
    worst=None
    for t in range([200,400,400,250,60][n-1]):
        top=random.choice([1,2,k,2*k])
        q=[random.choice([0,1,1,2,3,9]) for _ in range(n)]; b=[random.randint(0,top) if x else 0 for x in q]
        if not any(q): continue
        A=sum(x>0 for x in q); d=drift(q,b,p,k,al)/A
        if worst is None or d>worst[0]: worst=(d,q,b)
    print(n,k,float(lam),"worst drift per active station",float(worst[0]),worst[1:],flush=True)
