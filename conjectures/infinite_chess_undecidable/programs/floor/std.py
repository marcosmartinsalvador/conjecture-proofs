# std.py in.s out.g : a room or cap as it will stand in a floor: outside its two cuts the walls of the straight corridors of kit.py, fixed (Z), two periods long
# (strands J); inside the walls of the file as start (F). For xs and sag5. Then a list of positions made for it is also good in the floor.
import sys,os
from kit import C,OPT,load,red,rd
from comp import along,lat
def main(fn,out,per=2):
    m=load('x',fn);S,g,cols,rows=rd2(fn);Z={};nb=0;W={}
    for q,c in m.g.items():W[q]=c
    ends=[(k,cut,-1) for k,cut,i in m.inp]+[(k,cut,1) for k,cut,i in m.out]
    print(os.path.basename(fn),[(k[1],round(k[0],2),cut,s) for k,cut,s in ends])
    rng=[(x,y) for x in range(-40,41) for y in range(-40,41)]
    beyond=lambda k,cut,s,q:(along(k[1],cut,q)<0 if s<0 else along(k[1],cut,q)>=0) and lat(k[1],k[2],q)<=9
    for k,cut,s in ends:
        for q in rng:
            if not beyond(k,cut,s,q):continue
            r=red(q[0]-k[2][0],q[1]-k[2][1],C[k[1]].T);v=C[k[1]].fl.get(r)
            if v is None:Z.setdefault(q,[]);continue
            Z.setdefault(q,[]).append((v,r in OPT[k[1]]))
    F={}
    for q,l in Z.items():
        v={a for a,o in l}
        if len(v)>1:
            w={a for a,o in l if not o}
            if '.' in v and any(o for a,o in l):v={'.'}
            elif len(w)==1:v=w
            else:nb+=1;print('clash',q,l)
        F[q]=v.pop() if v else 'p'
    # outer strands: per periods on each side
    J=[]
    used=set()
    for k,cut,s in ends:
        c=C[k[1]];n0=c.num(k[2],cut)
        for p in range(per):
            a=n0-8*(p+1) if s<0 else n0+8*p
            st=[c.step(k[2],a+j) for j in range(8)];e=c.step(k[2],a+8)[0];J.append((s,p,k,st,e))
    head=[l for l in open(fn).read().split('\n') if l.split() and l.split()[0] in('ROWS','HALF','C')]
    T=open(fn).read().split('\n');i=0;I=[]
    while i<len(T):
        w=T[i].split()
        if w and w[0]=='S':
            b=T[i:i+2+int(w[1])];i+=len(b)
            if b[1].split()[0]!='J':I.append(b)
            continue
        i+=1
    # places of the queens at the two ends
    old=[]
    i=0
    while i<len(T):
        w=T[i].split()
        if w and w[0]=='S':
            b=T[i:i+2+int(w[1])];i+=len(b)
            if b[1].split()[0]=='J':old.append(((int(w[2]),int(w[3])),tuple(map(int,b[2].split()[:2])),b[1]))
            continue
        i+=1
    def stat(s,cut):
        for e,a,t in old:
            if (e if s<0 else a)==cut:return t
        raise Exception('no strand at the cut %s'%(cut,))
    def txt(j):
        s,p,k,st,e=j;cut=[c for kk,c,ss in ends if kk==k and ss==s][0]
        return ['S 8 %d %d'%e,stat(s,cut)]+['%d %d N %d %d %d %d'%(a+b+c) for a,b,c in st]
    A=[l for j in sorted([j for j in J if j[0]<0],key=lambda j:-j[1]) for l in txt(j)];B=[l for j in J if j[0]>0 for l in txt(j)]
    # exits come directly after the last right strand; the order of the file is kept: first J, planned strands, wrong states, last J
    o=head+A+[l for b in I for l in b]+B
    occ=set()
    for j in J:
        for a,b,c in j[3]:occ|={a,b,c}
        occ.add(j[4])
    inner={q:c for q,c in W.items() if q not in F}
    for q,c in inner.items():
        if q not in occ:o.append('%s %d %d %s'%('Z' if q[1]==0 and q==(1,0) and c=='P' else 'F',q[0],q[1],c))
    for q,c in F.items():
        if q not in occ and abs(q[0])<42 and abs(q[1])<30:o.append('Z %d %d %s'%(q[0],q[1],c))
    open(out,'w').write('\n'.join(o)+'\n');ch=sum(1 for q in W if q in F and q not in occ and W[q]!=F[q]);print('fixed',len(F),'changed',ch,'clashes',nb)
def rd2(fn):return rd(fn)
if __name__=='__main__':main(sys.argv[1],sys.argv[2])
