"""Grow the H-tree of step 5 of PROOF.md with the method of Klarner and Rivest and check every step is allowed.
All open cells move together. A cell carries the list of what it still has to do."""
def add(p,d,k=1): return (p[0]+k*d[0],p[1]+k*d[1])
def neg(d): return (-d[0],-d[1])
P=[1];Q=[1]                       # bounds: along the heading, across it
def a(m): return P[m]+1           # length of the arms that carry copies of T_m
for m in range(14):
    P.append(Q[m]+1); Q.append(2*P[m]+3)
def grow(M):
    u=(0,0); f=(0,1); s=(-1,0)
    cells={u}; forb={add(u,neg(f)),add(u,s),add(add(u,neg(f)),s),add(add(u,neg(f)),neg(s))}
    front=[(u,f,s)]; dead=0
    def put(new,no):
        for c in new:
            assert c not in cells and c not in forb, c
        cells.update(new); forb.update(no)
    for m in range(M-1,-1,-1):    # every open cell is the junction of a copy of T_(m+1)
        n1=[]
        for p,f,s in front:                       # L5
            o=neg(s); w=add(p,o); y=add(p,f); put([w,y],[]); dead+=1
            n1+= [(w,o,neg(f),'w'),(y,f,o,'y')]
        front=[]
        for p,f,s,k in n1:
            o=neg(s); w=add(p,o); y=add(p,f); x=add(y,o); dead+=1
            if k=='w': put([y],[w,x]); front.append((y,f,o))      # L2
            else: put([w],[y]); front.append((w,o,neg(f)))        # L4
        for _ in range(a(m)):                     # L2, a_m times
            new=[]
            for p,f,s in front:
                o=neg(s); w=add(p,o); y=add(p,f); x=add(y,o); put([y],[w,x]); dead+=1; new.append((y,f,o))
            front=new
        xs=[c[0] for c in cells]; ys=[c[1] for c in cells]
    return dead,len(front)
for M in range(1,13):
    d,b=grow(M); print(M,'dead',d,'open',b,'dead per open cell %.2f'%(d/b))
