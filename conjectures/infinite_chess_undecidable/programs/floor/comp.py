# comp.py : puts pieces together to one floor. A Way is a list of planned steps (king on k, white knight f -> t); Floor paints corridors and pieces into one picture and writes the file for floor.cpp
import sys,os
from kit import C,M,OPT
CODE={'.':0,'p':1,'n':2,'b':3,'r':4,'q':5,'P':9,'N':10}
add=lambda p,d:(p[0]+d[0],p[1]+d[1]);sub=lambda p,d:(p[0]-d[0],p[1]-d[1])
def along(k,cut,q):T=C[k].T;return ((q[0]-cut[0])*T[0]+(q[1]-cut[1])*T[1])//8
def lat(k,cut,q):return abs(q[0]-cut[0]) if C[k].T[0]==0 else abs(q[1]-cut[1])
def standard(steps):
    # the numbers of the steps before which all knights stand where they stood at the start
    d={};r=[0]
    for i,st in enumerate(steps):
        if isinstance(st[1],tuple):
            f,t=st[1],st[2];h=d.pop(f,f)
            if h!=t:d[t]=h
        if not d:r.append(i+1)
    return r
class Floor:
    def __init__(s,name,g,H,lo,hi):
        s.name=name;s.s,s.t,s.m=g;s.H=H;s.lo=lo;s.hi=hi;s.g={};s.own={};s.top=10**9;s.low=-10**9;s.open={};s.kn={};s.fix={};s.ways=[];s.rows=[];s.zr=[];s.bad=0;s.loud=False;s.opt=set();s.placed=[]
    def paint(s,q,c,who,ov=False,opt=False):
        if not s.low<=q[1]<s.top:return
        if opt: # a square that does not matter: any other way may have it
            if q in s.g:return
            s.opt.add(q)
        elif q in s.opt:ov=True;s.opt.discard(q)
        if q in s.g and s.g[q]!=c and not ov:
            s.bad+=1
            if s.loud and s.bad<40:print('clash',s.name,q,s.g[q],s.own[q],c,who,file=sys.stderr)
        s.g[q]=c;s.own[q]=who
    def corr(s,k,o,a,b,who=''):
        # walls of a straight corridor from the cut a to the cut b
        n=along(k,a,b)
        for q in [(x,y) for x in range(min(a[0],b[0])-9,max(a[0],b[0])+10) for y in range(min(a[1],b[1])-9,max(a[1],b[1])+10)]:
            if 0<=along(k,a,q)<n and lat(k,o,q)<=9:
                from kit import red
                r=red(q[0]-o[0],q[1]-o[1],C[k].T)
                if r in C[k].fl:s.paint(q,C[k].fl[r],who+k,opt=r in OPT[k])
    def lane(s,k,o,n0,n1,who=''):
        # an unused straight corridor, steps n0 to n1 (multiples of 4)
        w=Way(s,k,o,n0,who);w.straight((n1-n0)//4);w.done();return w
    def piece(s,m,d,inp,out,who):
        s.placed.append((m.name,d))
        for q,c in m.g.items():
            if any(along(k[1],cut,q)<0 and lat(k[1],k[2],q)<=9 for k,cut in inp) or any(along(k[1],cut,q)>=0 and lat(k[1],k[2],q)<=9 for k,cut in out):continue
            s.paint(add(q,d),c,who,opt=q in m.free)
    def squares(s,steps,end=None):
        first={}
        if end is not None and s.low<=end[1]<s.top:s.open[end]=1
        for st in steps:
            if len(st)==3 and isinstance(st[1],tuple):
                k,f,t=st
                if not (s.low<=f[1]<s.top and s.low<=t[1]<s.top and s.low<=k[1]<s.top):continue
                if f not in first and t not in first:first[f]=1;s.kn[f]=1;s.open[t]=1
            if s.low<=st[0][1]<s.top:s.open[st[0]]=1
    def char(s,x,y):
        q=(x,y)
        if y in s.fix:return s.fix[y][x]
        if x in (s.s,s.t):return '.'
        if any(y==r[1] and (x<=r[2] if r[0] else x>=r[2]) for r in s.rows):return '.'
        if q in s.kn:return 'N'
        if q in s.open:return '.'
        if q in s.g:return s.g[q]
        if any(y-1==r[1] and (x<=r[2] if r[0] else x>=r[2]) for r in s.rows):return 'P'
        return 'p'
    def pic(s,x0=0,x1=None,y0=0,y1=None):
        x1=s.m if x1 is None else x1;y1=s.H if y1 is None else y1
        return [''.join(s.char(x,y) for x in range(x0,x1)) for y in range(y0,y1)]
    def write(s,fn,cut=4):
        with open(fn,'w') as f:
            f.write('FLOOR %s\nGEO %d %d %d %d\nDD %d\n'%(s.name,s.s,s.t,s.m,s.H,D))
            for r in s.rows:f.write('ROW %d %d %d\n'%(r[0],r[1],r[2]))
            for z in s.zr:f.write('ZR %d %d\n'%z)
            for a,e,b in edges(s.name):f.write('EDGE %s %s %s\n'%(a,e or '-',b))
            if s.name=='F_mate':f.write('MATE\nKM %d %d %d %d\n'%(s.mate[1]+s.mate[2]))
            f.write('E\n');p=s.pic()
            for r in p:f.write(r+'\n')
            for l in hints(s.placed):f.write(l+'\n')
            for w in s.ways:
                f.write('WAY %d\n'%len(w['steps']))
                for i,st in enumerate(w['steps']):
                    e='%s %d\n'%(w['labs'][i],w['pc'][i])
                    if isinstance(st[1],tuple):f.write('%d %d N %d %d %d %d '%(st[0]+st[1]+st[2])+e)
                    else:f.write('%d %d %s %s %s '%(st[0]+(st[1],st[2][0],st[2][1]))+e)
                f.write('%d %d %s 0\n'%(w['end']+(w['labs'][-1],)))
            for n,w in enumerate(s.ways):
                if w['in']:f.write('IN %d 0\n'%n)
            for n,w in enumerate(s.ways):
                j=0;S=standard(w['steps'])
                for a,i in enumerate(S):
                    if i-j>=cut or (a+1<len(S) and S[a+1]-j>cut+2 and i>j):
                        if i<len(w['steps']):f.write('CUT %d %d\n'%(n,i));j=i
            for n,w in enumerate(s.ways):
                if w['out']:f.write('OUT %d %d\n'%(n,len(w['steps'])))
def hints(placed):
    # the closed lists of the rooms (NAME.nodes.gz next to the piece, written by code/check/set.cpp with DUMP=1): positions where Black is safe, for floor.cpp
    import gzip,re
    from kit import Q
    o=[]
    for n,d in sorted(set(placed)):
        for p in (os.path.join(Q,'rooms'),os.environ.get('NODES','')):
            fn=os.path.join(p,n.strip("'")+'.nodes.gz')
            if p and os.path.exists(fn):break
        else:continue
        z=-1 if n[-1]=="'" else 1
        for l in gzip.open(fn,'rt'):
            m=re.search(r'K\((-?\d+),(-?\d+)\)',l)
            if not m:continue
            q=[(int(a),int(b),int(c)) for a,b,c in re.findall(r'\((-?\d+),(-?\d+)\)(\d+)',l[l.index(' d:'):l.rindex('->')]) if c!='13']
            o.append('HINT %d %d %d '%(z*int(m[1])+d[0],int(m[2])+d[1],len(q))+' '.join('%d %d %d'%(z*a+d[0],b+d[1],c) for a,b,c in q))
    return o
D=int(os.environ.get('DD','186')) # the distance between the two rows of an operation, the same for all floors. F_xm and F_yp go round twice between the rows, so at least about 155 ; lanes that pass both rows are short for 178, 186, 194
def edges(name):
    if name=='mid':return [('meet','','T0s'),('meet','','F0s'),('T0r','','meet'),('F0r','','meet')]
    u,k=name.split('_');E=[];at=lambda d,p:u+str(d)+p
    if k in ('xm','yp','xz','xp','ym','yz'):E.append((at(0,'s'),k,at(1,'s')))
    if k in ('loopS','loopE','blockS','blockE'):E.append((at(0,'s'),'',at(1,'s')))
    E.append((at(1,'a'),'',at(1,'s')) if k=='loopS' else (at(0,'s'),'',at(0,'a')) if k=='loopE' else (at(1,'a'),'',at(0,'a')))
    E.append((at(0,'s'),'',at(1,'b')) if k=='blockS' else (at(0,'b'),'',at(1,'s')) if k=='blockE' else (at(0,'b'),'',at(1,'b')))
    E.append((at(0,'s'),'',at(0,'r')) if k=='last' else (at(1,'r'),'',at(0,'r')));return E
def after(X,Y,st):
    # the places of the two far queens after the step st ; a place = (name, rows), names as in Kinds.lean
    if isinstance(st[1],tuple):return X,Y
    z=st[1]=='X';q=X if z else Y;a,c=st[2];n=None
    if a==('L' if z else 'R'):n={'home':('l1',c),'dn':('l2',)+q[1:2]+(c,)}.get(q[0])
    elif a==('D' if z else 'U'):n={'l1':('dn',)+q[1:]}.get(q[0])
    elif a==('U' if z else 'D'):n={'l1':('home',),'l2':('home',)}.get(q[0])
    assert n,('no planned step',q,st)
    return (n,Y) if z else (X,n)
def strands(m,inp=0,out=0):
    # the strands of a piece from its way in number inp to its way out number out
    e=m.out[out][2];st=[[m.inp[inp][2]]]
    while st:
        p=st.pop()
        if p[-1]==e:return p
        st+=[p+[i] for i in m.starts.get(m.strands[p[-1]]['end'],[]) if i not in p]
    raise Exception('no way through '+m.name)
class Way:
    def __init__(s,F,k,o,n,who=''):
        # start: corridor kind k with origin o, before step n (multiple of 4)
        s.F=F;s.k=k;s.o=o;s.cut=C[k].step(o,n)[0];s.n=n;s.steps=[];s.who=who;s.c0=s.cut;s.marks={};s.cr=[];s.hist=[]
    def flush(s):
        if s.c0!=s.cut:s.F.corr(s.k,s.o,s.c0,s.cut,s.who)
        s.c0=s.cut
    def straight(s,h):
        for i in range(4*h):s.steps.append(C[s.k].step(s.o,s.n+i))
        s.n+=4*h;s.cut=C[s.k].step(s.o,s.n)[0]
    def fit(s,name,h,inp=0):
        # displacement of the piece if it is put after h more half periods; None if the kinds or phases do not agree
        m=M[name];(sc,k,o,ph),cut,i=m.inp[inp]
        if k!=s.k:return None
        c=C[k].step(s.o,s.n+4*h)[0];d=sub(c,cut)
        return d if C[k].num(add(o,d),s.o) is not None and C[k].num(add(o,d),s.o)%8==0 else None
    def add(s,name,h=None,at=None,inp=0,who=None,out=0):
        # at: condition on the displacement, h: number of half periods before the piece
        m=M[name]
        for hh in ([h] if h is not None else range(0,80)):
            d=s.fit(name,hh,inp)
            if d is not None and (at is None or at(d)):break
        else:raise Exception('%s does not fit after %s %s %s'%(name,s.k,s.o,s.cut))
        s.straight(hh);s.flush()
        s.F.piece(m,d,[(p[0],p[1]) for p in m.inp],[(p[0],p[1]) for p in m.out],s.who+name)
        a=len(s.steps);L=strands(m,inp,out);i=L[-1]
        for z in L[1:-1]:
            for st in m.strands[z]['st']:
                if isinstance(st[1],tuple):s.steps.append(tuple(add(p,d) for p in st))
                else:s.steps.append((add(st[0],d),st[1],(st[2][0],st[2][1]+(d[0] if st[2][0] in 'UD' else d[1]))))
        for (sc,k,o,ph),c,j in m.out:
            if j==i:s.k=k;s.o=add(o,d);s.cut=add(c,d);s.n=C[k].num(s.o,s.cut);s.c0=s.cut
        s.marks[name]=(a,len(s.steps),d);s.hist.append(name);s.cr.append((a,len(s.steps)));return s
    def to(s,q):
        # straight on until the cut is q
        n=C[s.k].num(s.o,q)
        assert n is not None and n>=s.n and (n-s.n)%4==0,('not on the way',s.k,s.o,s.cut,q)
        s.straight((n-s.n)//4);return s
    def done(s):
        s.flush();s.F.squares(s.steps,s.cut);return s
    def way(s,labs,start=None,end=None,inn=True,out=True,a0=None,b0=None):
        # the part of the way that belongs to the floor: from the first cut where start(king) holds to the first cut after it where end(king) holds; labs: number of the step -> label
        K=[st[0] for st in s.steps]+[s.cut];a=0;cu=standard(s.steps)
        if a0 is not None:a=a0
        elif start:a=next(i for i in cu if start(K[i]))
        b=len(K)-1
        if b0 is not None:b=b0
        elif end:b=next(i for i in cu if i>a+3 and end(K[i]))
        assert a in cu and b in cu
        pc=[int(any(u<=i<v for u,v in s.cr)) for i in range(a,b)]
        s.F.ways.append(dict(steps=s.steps[a:b],end=K[b],labs=[labs(i) for i in range(a,b+1)],pc=pc,**{'in':inn,'out':out}));return s
