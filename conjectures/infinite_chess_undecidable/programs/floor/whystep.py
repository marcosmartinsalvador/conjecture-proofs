# whystep.py file.fl way step : why White cannot make a planned step, window by window
import sys
from white import *
F=Fl(sys.argv[1]);W=F.ways[int(sys.argv[2])];i=int(sys.argv[3]);P=spots(F,W);st=W['st'];p=P[i];print('king',p[0],'away',p[1],'queens',p[2],p[3],'step',st[i])
k=p[0]
for y in range(k[1]+16,k[1]-17,-1):
    print('%4d %s'%(y,''.join('K' if (x,y)==k else {0:'.',1:'p',2:'n',3:'b',4:'r',5:'q',9:'P',10:'N'}[dict(((a,b),c) for a,b,c in p[1]).get((x,y),F.E[y][x])] for x in range(k[0]-18,k[0]+19) if 0<=x<F.m)))
f,t=st[i][1],st[i][2];k2=P[i+1][0]
seen=set()
for q in OFFS:
    ox,oy=k[0]-16+q[0],k[1]-16+q[1]
    if ox<0 or oy<0 or ox+32>F.m or oy+32>F.H:continue
    ls=F.view(ox,oy);sh=F.shut(ox,ls)
    w=[F.E[oy+y][ox+x] for y in range(32) for x in range(32)]
    for j in range(1024):
        if not inner(1,j) and w[j]==0:w[j]=8
    ins=lambda q:ox<q[0]<ox+31 and oy<q[1]<oy+31
    if not all(ins(z) for z in p[1]):continue
    for x,y,c in p[1]:w[(y-oy)*32+x-ox]=c
    ix=lambda p:(p[1]-oy)*32+p[0]-ox;kk=ix(k);w[kk]=6;num=lambda z,q:next((j+2 for j,(e,l) in enumerate(ls) if l==lineof(z,q)),1)
    s=St(w,kk,num(1,p[2]),num(0,p[3]),{(e,ldir(l)):j+2 for j,(e,l) in enumerate(ls)})
    if not inner(5,kk) or not isinstance(f,tuple):continue
    w=list(s.w);w[ix(f)]=0;w[ix(t)]=10;m=St(w,s.k,s.a,s.b,s.L);r=[]
    xy=lambda j:(j%32+ox,j//32+oy)
    if not m.checked():r.append('no check')
    if m.king(ix(k2)).att(True):r.append('answer square attacked')
    for D in DIRS:
        z=kk+D
        if z==ix(k2) or 0<m.w[z]<8 or m.king(z).att(False):continue
        r.append('free '+str(xy(z)))
    blk=[xy(e) for e,l in ls if l[0]==2]
    key=(sh,str(r))
    if key not in seen:seen.add(key);print('window',ox,oy,'shut' if sh else 'open',blk,m.knightly(),r)
