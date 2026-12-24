import sys
def patch(first,ops):
    """start with a face of length first; ops: list of (gap index, length)"""
    b=[(i,1) for i in range(first)] # boundary: (vertex, dangling?)
    e=[(i,(i+1)%first) for i in range(first)]; n=first
    for g,l in ops:
        D=[i for i,(v,f) in enumerate(b) if f]
        i=D[g%len(D)]; j=D[(g+1)%len(D)]
        L=len(b); p=(j-i)%L or L
        new=l-p-1
        if new<0: raise ValueError
        u=b[i][0]; w=b[j][0]
        nv=list(range(n,n+new)); n+=new
        ch=[u]+nv+[w]; e+=list(zip(ch,ch[1:]))
        # new boundary: from j around to i, then new
        rest=[]; t=j
        while True:
            rest.append(b[t]); 
            if t==i: break
            t=(t+1)%L
        rest[0]=(w,0); rest[-1]=(u,0)
        b=rest+[(v,1) for v in nv]
    return n,e,[v for v,f in b if f]
def s(first,ops):
    n,e,d=patch(first,ops); return '%d;%s;%s'%(n,','.join('%d-%d'%x for x in e),','.join(map(str,d)))
def k(first,ops): return len(patch(first,ops)[2])
