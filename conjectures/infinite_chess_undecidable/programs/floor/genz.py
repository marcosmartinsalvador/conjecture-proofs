# genz.py piece out [x,y:c ..] : the piece with the real corridors of the floors at its ends, as a file for sag / set / xs (code/check): outside the cuts the walls are fixed (Z), inside they may change (F)
import sys
from kit import *
from comp import along,lat,add
def gen(n,changes=()):
    m=M[n];o=[];L=lambda st:'%d %d '%st[0]+('N %d %d %d %d'%(st[1]+st[2]) if isinstance(st[1],tuple) else '%s %s %d'%(st[1],st[2][0],st[2][1]))
    r,l=m.rows;o.append('ROWS %d %s %d %s'%(len(r),' '.join(map(str,r)),len(l),' '.join(map(str,l))))
    if r or l:o.append('HALF %d %d'%((-999,m.cols[0][1]+1) if l else (m.cols[0][1]-1,999)))
    ctx={m.inp[0][2]:0,m.out[0][2]:0}
    def S(st,end,k,s):o.append('S %d %d %d'%(len(st),end[0],end[1]));o.append('%s %s %d %s %d'%(k,s['X'][0],s['X'][1],s['Y'][0],s['Y'][1]));o.extend(L(x) for x in st)
    (_,k,og,ph),cut,i=m.inp[0];s=m.strands[i];a=s['st'][0][0];n0=C[k].num(og,a);S([C[k].step(og,n0-8+j) for j in range(8)],a,'J',s);fx={}
    for z in m.strands:S(z['st'],z['end'],'I',z)
    (_,k2,o2,ph2),c2,j=m.out[0];s=m.strands[j];e=s['end'];n1=C[k2].num(o2,e);S([C[k2].step(o2,n1+q) for q in range(8)],C[k2].step(o2,n1+8)[0],'J',s)
    for x in range(-47,48):
        for y in range(-47,48):
            q=(x,y)
            z=[(lat(kk,oo,q),C[kk].wall(oo,q)) for kk,oo,b in ((k,og,along(k,cut,q)<0),(k2,o2,along(k2,c2,q)>=0)) if b and lat(kk,oo,q)<=9]
            if z:fx[q]=min(z)[1] # both corridors near: the nearer one
    for a in changes:p,c=a.split(':');fx[tuple(map(int,p.split(',')))]=c
    path={s2 for z in m.strands for st in z['st'] for s2 in st if isinstance(s2,tuple) and isinstance(st[1],tuple)}|{st[0] for z in m.strands for st in z['st']}
    for (u,x,y) in m.cols:o.append('C %s %d %d'%(u,x,y))
    for q,c in sorted(fx.items()):
        if q not in path:o.append('Z %d %d %s'%(q+(c,)))
    for q,c in sorted(m.g.items()):
        if q not in fx and q not in path:o.append('F %d %d %s'%(q+(c,)))
    return '\n'.join(o)+'\n'
def back(n,fn,out):
    # the walls inside the cuts from a solved file fn, with the strands of the piece n: a file for rooms/
    import glob
    m=M[n];(_,k,og,ph),cut,i=m.inp[0];(_,k2,o2,ph2),c2,j=m.out[0];src=[f for f in glob.glob(os.path.join(Q,'rooms',n+'.[zs]'))][0]
    o=[l for l in open(src).read().split('\n') if l and l[0] not in 'FZ']
    for l in open(fn):
        w=l.split()
        if w and w[0] in 'FZ' and len(w)==4:
            q=(int(w[1]),int(w[2]))
            if not(along(k,cut,q)<0 and lat(k,og,q)<=9) and not(along(k2,c2,q)>=0 and lat(k2,o2,q)<=9):o.append('F %d %d %s'%(q+(w[3],)))
    # the outer corridor walls, so that kit.py knows the kinds
    for l in gen(n).split('\n'):
        w=l.split()
        if w and w[0]=='Z' and max(abs(int(w[1])),abs(int(w[2])))<=34:o.append(l)
    open(out,'w').write('\n'.join(o)+'\n')
if __name__=='__main__':
    if sys.argv[1]=='back':back(*sys.argv[2:5]) # back piece solved.z out.z
    else:open(sys.argv[2],'w').write(gen(sys.argv[1],sys.argv[3:]))
