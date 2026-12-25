# export.py name.. : tables (floor.cpp) and White's ways (white.py) as Lean files
import sys,os,re
from white import Fl,legs,mateView,OFFS
from units import S1,T1,MM,U,Lane,through,lines
from comp import Floor,CODE,D,standard
OUT=os.environ.get('OUT','/tmp/');HERE=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..')
UNITS=['mid','T_ym','T_xp','T_yz','T_loopS','T_loopE','T_last','F_xm','F_yp','F_xz','F_mate','F_loopS','F_loopE','F_blockS','F_blockE','F_last']
def num(r):# a row of the picture (string or codes) as a number
    v=0
    for x in range(len(r)-1,-1,-1):v=v*16+(CODE[r[x]] if isinstance(r[x],str) else r[x])
    return v
def lab(l):return '.broken' if l=='broken' else '.meet' if l=='meet' else '.at %s %s .%s'%('true' if l[0]=='T' else 'false',l[1],l[2])
B=lambda b:'true' if int(b) else 'false'
def lt(t,f,u,c,p):return '.col %s %s'%(B(f),B(u)) if int(t)==0 else '.row %s %s'%(B(f),c) if int(t)==1 else '.blk %s %s %s'%(B(f),c,p)
def qk(s):
    k=s.split(',')
    if k[0]=='ap':return '.ap (%s) %s'%(lt(k[2],k[3],k[4],k[5],0),k[1])
    return '.'+' '.join(k)
def dif(d):return '['+', '.join('(%d, %d, %d)'%tuple(x) for x in d)+']'
def tree(L):return '.lf' if not L else '(.nd %s %s %s)'%(L[0],tree(L[1::2]),tree(L[2::2])) # Tr.get reads the lowest bit first
EDGE=sum(1<<(4*i) for i in {i for j in range(32) for i in (j,992+j,32*j,32*j+31)})
def window(rows,x,y): # the number of the window with the corner (x, y), as Pic.win
    w=sum(((rows[y+j]>>(4*x))&((1<<128)-1))<<(128*j) for j in range(32));return w|(((w|w>>1|w>>2|w>>3)&EDGE)^EDGE)<<3
PART=400 # entries of a table in one file
ROWS=48 # rows of a picture in one theorem
def parted(L,d,out): # the tree of the table and its proof; the subtrees at depth d are parts with their own names
    if not L:return '.lf','trivial'
    if d==0:out.append(tree(L));return 't%d'%(len(out)-1),'(Fast.entF_all Q_ok part%d)'%(len(out)-1)
    l,lp=parted(L[1::2],d-1,out);r,rp=parted(L[2::2],d-1,out);return '(.nd %s %s %s)'%(L[0],l,r),'⟨Fast.entF_sound Q_ok (by decide +kernel), %s, %s⟩'%(lp,rp)
def proofs(L):return 'trivial' if not L else '⟨%s, %s, %s⟩'%(L[0],proofs(L[1::2]),proofs(L[2::2]))
def uk(n):return '.mid' if n=='mid' else '.slab %s .%s'%('true' if n[0]=='T' else 'false',n[2:])
LN={True:'sar',False:'sabr'}
def gate(up,p): # where the king is right after he has crossed the line, rows counted from 32 below it
    F=Floor('x',(S1,T1,MM),64,up,up);w=through(F,up,p,32,None);K=[s[0] for s in w.steps]+[w.cut];l=Lane(up,p,32)
    return next(K[i] for i in standard(w.steps) if (K[i][1]>=32 if l.up else K[i][1]<32))
def wrap(items,ind='  ',w=116):
    o=[];c=ind
    for i,x in enumerate(items):
        x=x+(', ' if i+1<len(items) else '')
        if len(c)+len(x)>w and c.strip():o.append(c.rstrip());c=ind
        c+=x
    o.append(c.rstrip());return '\n'.join(o)
HEAD='''/-!
%s
Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

'''
def base():
    o='import conjectures.infinite_chess_undecidable.Floor\n\n'+HEAD%'# What all floors have in common: the columns, the lines between two floors, the places where the king crosses them\n'
    o+='def g : Geo := ⟨%d, %d, %d, (-20, -20)⟩\n\n'%(S1,T1,MM)
    G={(u,p):gate(u,p) for u in (True,False) for p in LN[u]};up=lambda u,p:Lane(u,p,32).up
    for nm,want in (('ups',True),('dns',False)):
        o+='def %s : Option Bool → List Gate\n  | none => []\n'%nm
        for u in (True,False):o+='  | some %s => [%s]\n'%(B(u),', '.join('⟨(%d, %d), [], some .%s⟩'%(G[u,p]+(p,)) for p in LN[u] if up(u,p)==want))
        o+='\n'
    o+='/-- Without the list of the plans. -/\ndef C0 : Ctx := ⟨g, %d, .lf, ups, dns⟩\n\n'%D
    o+='/-- White\'s ways across the lines. -/\ndef gt : Bool → Port → (ℕ × ℕ) × Dif\n'
    for u in (True,False):
        for p in 'sabr':o+='  | %s, .%s => (%s, [])\n'%(B(u),p,'(%d, %d)'%G[u,p] if (u,p) in G else '(0, 0)')
    e=num('p'*MM);plain=e-(1<<(4*S1))-(1<<(4*T1))
    for nm,k in (('be',0),('ab',1)):
        o+='\ndef %s : Option Bool → List ℕ\n  | none => List.replicate 32 0x%x\n'%(nm,plain)
        for u in (True,False):o+='  | some %s => [\n%s]\n'%(B(u),wrap(['0x%x'%num(r) for r in lines(u)[32*k:32*k+32]],'    '))
    o+='\nend InfiniteChess.Tab\n';return o
def lohi(n):
    if n=='mid':return 'F','T'
    if n[0]=='T':return 'T',None if n=='T_last' else 'T'
    return None if n=='F_last' else 'F','F'
PLANS={} # window, places, list of positions -> number and certificate
def plan(p):return PLANS.setdefault((p[0],p[1],p[2]),(len(PLANS),p[3]))[0]
def floor(n):
    F=Fl(OUT+n+'.fl');T=open(OUT+n+'.tab').read().split('\n');X=re.sub('_','',n);ents=[];plans=[];i=0;views={}
    def view(ox,oy,ls):return views.setdefault('⟨%d, %d, [%s]⟩'%(ox,oy,', '.join('(%d, %s)'%(e,lt(*l)) for e,l in ls)),len(views))
    while i<len(T):
        w=T[i].split();i+=1
        if not w:continue
        if w[0]=='ENT':
            nd=int(w[7]);d=[list(map(int,w[8+3*j:11+3*j])) for j in range(nd)];ents.append(dict(k=(int(w[2]),int(w[3])),lab=w[4],X=w[5],Y=w[6],d=d,v=0,c=0,T=[],mate=True))
        elif w[0]=='PLAN':plans.append(T[i:i+4]);i+=4
        elif w[0]=='VIEW':
            q=list(map(int,w[1:]));ls=[(q[3+6*j],q[4+6*j:9+6*j]) for j in range(q[2])];ents[-1]['v']=view(q[0],q[1],ls);ents[-1]['mate']=False
        elif w[0]=='USE':
            ents[-1]['c']=int(w[1])
            for l in T[i:i+int(w[2])]:
                q=list(map(int,l.split()[1:]));nd=q[2];d=[q[3+3*j:6+3*j] for j in range(nd)];r=q[3+3*nd:];ents[-1]['T'].append((q[0:2],d,r[0:3],r[4:4+r[3]]))
            i+=int(w[2])
    pn=[plan(p) for p in plans]
    # the gates: numbers from 100000 on are places in the list Kit.outs
    lo,hi=lohi(n);outs=[]
    for l,up,off in ((lo,False,0),(hi,True,F.H-64)):
        if l:outs+=[(gate(l=='T',p),off) for p in LN[l=='T'] if Lane(l=='T',p,32).up==up]
    outs=[(k[0],k[1]+o) for k,o in outs];ol=[l.split() for l in open(OUT+n+'.fl') if l.startswith('OUT')]
    om={100000+j:100000+outs.index(F.ways[int(l[1])]['end']) for j,l in enumerate(ol)}
    ins=[]
    for l,up,off in ((lo,True,0),(hi,False,F.H-64)):
        if l:ins+=[(gate(l=='T',p)[0],gate(l=='T',p)[1]+off) for p in LN[l=='T'] if Lane(l=='T',p,32).up==up]
    im=[next(j for j,e in enumerate(ents) if e['k']==k and not e['d'] and e['X']==e['Y']=='home') for k in ins]
    rows=[num(r) for r in F.E];o='import conjectures.infinite_chess_undecidable.FLib\nimport conjectures.infinite_chess_undecidable.FastEnt\nimport conjectures.infinite_chess_undecidable.FastPic\n\n'+HEAD%('# The floor `%s`\n'%n)+'namespace %s\n\n'%X
    o+='def E : Pic := [\n%s]\n\n'%wrap(['0x%x'%r for r in rows]);le=len(rows)-64
    o+='def core : List ℕ := (E.drop %d).take %d\n\n'%(32+(32 if lo else 0),le-(32 if lo else 0)-(32 if hi else 0))
    for j,e in enumerate(ents):
        ts=', '.join('(⟨(%d, %d), %s, %d, %d, %d⟩, %s)'%(k[0],k[1],dif(d),r[0],r[1],r[2],'['+', '.join(str(om.get(x,x)) for x in js)+']') for k,d,r,js in e['T'])
        o+='def e%d : Ent := ⟨⟨(%d, %d), %s, %s, %s, %s⟩, %d, %d, [%s]⟩\n'%(j,e['k'][0],e['k'][1],dif(e['d']),qk(e['X']),qk(e['Y']),lab(e['lab']),e['v'],0 if e['mate'] else pn[e['c']],ts)
    vl=list(views)
    for j,v in enumerate(vl):o+='def v%d : View := %s\n'%(j,v)
    parts=[];dd=0
    while len(ents)>>dd>PART:dd+=1
    tt,tp=parted(['e%d'%j for j in range(len(ents))],dd,parts)
    for j,t in enumerate(parts):o+='\ndef t%d : Tr Ent := %s\n'%(j,t)
    o+='\ndef views : Tr View := %s\n\ndef tab : Tr Ent := %s\n\n'%(tree(['v%d'%j for j in range(len(vl))]),tt)
    zr='['+', '.join('(%s, %d)'%(B(a),b) for a,b in F.zr)+']';rw='['+', '.join('(%s, %d, %d)'%(B(a),b,c) for a,b,c in F.rows)+']'
    o+='def kit : Kit := ⟨%s, %d, E, views, tab, %s⟩\n\ndef rows : List (Bool × ℕ × ℕ) := %s\n\n'%(uk(n),le,zr,rw)
    # for the fast check (FastEnt.lean): the rows as a tree, the windows of the views as numbers
    o+='/-- The rows of the picture as a tree. -/\ndef rowT : Tr ℕ := %s\n\n'%tree(['0x%x'%r for r in rows])
    o+='/-- The windows of the views. -/\ndef wins : Tr ℕ := %s\n\n'%tree(['0x%x'%window(rows,*map(int,re.findall(r'\d+',v)[:2])) for v in vl])
    o+='def Q : Fast.Quick := ⟨%d, rowT, wins, kit.outs C, kit.u.edges⟩\n\n'%len(rows)
    o+='theorem Q_ok : Q.Ok C kit := Fast.Quick.ok (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl\n\n'
    # White
    W=[];wv={};mt='';vs=lambda ox,oy:'⟨%d, %d, [%s]⟩'%(ox,oy,', '.join('(%d, %s)'%(a,lt(*b)) for a,b in F.view(ox,oy)))
    leave={int(l[1]) for l in ol}
    for iw,w in enumerate(F.ways):
        if iw not in leave and n!='F_mate' and w['lab'][0]==w['lab'][-1]:continue # a lane that ends: no way for White
        l,done=legs(F,w)
        assert done==len(w['st']),(n,w['lab'][0],done)
        t=[]
        for (ox,oy),m,p in l:
            v=wv.setdefault(vs(ox,oy),len(wv));nm=lambda q:'(.%s)'%' '.join(map(str,q)) if len(q)>1 else '.home'
            a='.kn %d [%s]'%(v,', '.join('(%d, %d, %d)'%x for x in m[1])) if m[0]=='kn' else '.qu %d %s %d %d'%(v,B(m[1]),m[2],m[3])
            t.append('(%s, ⟨(%d, %d), %s, %s, %s⟩)'%(a,p[0][0],p[0][1],dif(p[1]),nm(p[2]),nm(p[3])))
        ef=next((x[1] for x in F.edges if x[0]==w['lab'][0] and x[2]==w['lab'][-1] and x[1]),None);W.append((lab(w['lab'][0]),'pos (%s)'%lab(w['lab'][-1]),t,'(some .%s)'%ef if ef else 'none'))
        if iw not in leave and n=='F_mate':
            (ox,oy),f,to=mateView(F,w['end']);v=wv.setdefault(vs(ox,oy),len(wv));p='⟨(%d, %d), [], .home, .home⟩'%w['end'];W[-1]=(W[-1][0],p,t,'none')
            mt='def km : WP := %s\n\ntheorem mate_ok : sights.get %d = some u%d ∧ both g E rows u%d km km = true ∧\n    kmate u%d.ls.raw (km.st g E u%d.x u%d.y u%d.ls) %d %d = true := ⟨rfl, by decide +kernel, by decide +kernel⟩\n\n'%(p,v,v,v,v,v,v,v,f,to)
    o+='\n'.join('def u%d : View := %s'%(j,v) for j,v in enumerate(wv))+'\n\ndef sights : Tr View := %s\n\n'%tree(['u%d'%j for j in range(len(wv))])
    o+='def pos (l : Lab) : WP := Path.pos ⟨gt, ⟨(%d, %d), [], .home, .home⟩⟩ kit.u kit.len l\n\n'%(F.ways[0]['end'] if n=='mid' else (0,0))
    off=['[%s]'%', '.join(str(x) for x in range(len(r)) if (CODE[r[x]] if isinstance(r[x],str) else r[x]) in (2,3,4,5)) for r in F.E]
    off=off[32:32+le];pp=[off[j:j+ROWS] for j in range(0,le,ROWS)] # tested in parts of ROWS rows (FastPic.lean), in one piece the kernel needs 12 GB and more
    o+='/-! The columns of the black pieces that are no pawns. -/\n\n'+''.join('def offs%d : List (List ℕ) := [\n%s]\n\n'%(j,wrap(p,'    ')) for j,p in enumerate(pp))
    o+='def offs : List (List ℕ) := %s\n\n'%(' ++ ('.join('offs%d'%j for j in range(len(pp)))+')'*(len(pp)-1))
    # the files: T all definitions, P0.. the parts of the table, W0.. White's ways, V the rest, and one that joins them
    close='end %s\n\nend InfiniteChess.Tab\n'%X;files={'F%sT'%X:o+close};I='import conjectures.infinite_chess_undecidable.F%s'%X
    beg=lambda t:I+'T\n\n'+HEAD%('# The floor `%s`, %s\n'%(n,t))+'namespace %s\n\n'%X
    for j in range(len(parts)):files['F%sP%d'%(X,j)]=beg('part %d of its table'%j)+'theorem part%d : Fast.allF (Fast.entF C kit Q) t%d = true := by decide +kernel\n\n'%(j,j)+close
    for j,(a,b,t,ef) in enumerate(W):
        files['F%sW%d'%(X,j)]=beg("White's way %d"%j)+'theorem way%d : wayOk g E %d kit.zr rows sights (pos (%s)) [\n%s] %s (%s) = true := by decide +kernel\n\n'%(j,D,a,wrap(t,'    '),ef,b)+close
    o=beg('windows and picture')
    VF=['F%sV%d'%(X,j) for j in range((len(vl)+249)//250)] # every window of the table is a theorem of its own, 250 in a file: one term for all of them needs too much memory
    for j,f in enumerate(VF):
        files[f]=beg('windows of its table, part %d'%j)+'\n\n'.join('theorem v%d_ok : Win g E v%d.x v%d.y v%d.ls := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩'%(i,i,i,i) for i in range(250*j,min(len(vl),250*j+250)))+'\n\n'+close
    o=''.join('import conjectures.infinite_chess_undecidable.%s\n'%f for f in VF)+o
    o+='theorem views_ok : views.All fun v => Win g E v.x v.y v.ls := %s\n\n'%proofs(['v%d_ok'%i for i in range(len(vl))])
    o+='theorem ins_ok : ∀ p ∈ kit.ins C, ∃ i e, kit.tab.get i = some e ∧ p.le e.p = true := by\n  intro p hp\n'
    o+='  have h : kit.ins C = [%s] := rfl\n'%', '.join('⟨(%d, %d), [], .home, .home, %s⟩'%(k+(lab(ents[j]['lab']),)) for k,j in zip(ins,im))
    o+='  rw [h] at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp\n  rcases hp with %s\n'%' | '.join(['rfl']*len(ins))
    for j in im:o+='  · exact ⟨%d, e%d, rfl, by decide +kernel⟩\n'%(j,j)
    o+='theorem sights_ok : sights.All fun v => Win g E v.x v.y v.ls := %s\n\n'%proofs(['⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩']*len(wv))
    o+=mt
    for j in range(len(pp)):o+='theorem tame%d : tameP g E rowT rows %d offs%d = true := by decide +kernel\n\n'%(j,32+ROWS*j,j)
    o+='theorem pic_ok : UOk g E %d rows kit.zr := picF_spec (T := rowT) (H := offs) (by decide +kernel)\n  (%stame%d%s)\n\n'%(le,''.join('tameP_app %d rfl tame%d ('%(ROWS,j) for j in range(len(pp)-1)),len(pp)-1,')'*(len(pp)-1))
    ob=lambda l:'none' if l is None else '(some %s)'%B(l=='T')
    o+='theorem E_ok : E = be %s ++ ((%score%s) ++ ab %s) := by decide +kernel\n\n'%(ob(lo),'ab %s ++ '%ob(lo) if lo else '',' ++ be %s'%ob(hi) if hi else '',ob(hi))
    files['F%sV'%X]=o+close
    o='\n'.join([I+'T',I+'V']+[I+'P%d'%j for j in range(len(parts))]+[I+'W%d'%j for j in range(len(W))])+'\n\n'+HEAD%('# The floor `%s`\n'%n)+'namespace %s\n\n'%X
    files['F'+X]=o+'theorem tab_ok : tab.All fun e => entOk C kit e = true := %s\n\n'%tp+close
    print(n,'entries',len(ents),'plans',len(plans),'views',len(vl),'ways',len(W),'parts',len(parts));return files
PER=100 # plans in one file
def library(): # with the fast check (FastCheck.lean); conv puts the certificates in its order
    import conv
    L=sorted((i,k,z) for k,(i,z) in PLANS.items());fs=[]
    for a in range(0,len(L),PER):
        o='import conjectures.infinite_chess_undecidable.FastCheck\n\n'+HEAD%'# Black\'s plans for single windows\n'
        for i,k,z in L[a:a+PER]:o+=conv.text(i,k[0],k[1].strip('⟨⟩'),k[2],z)+'\n\n'
        fs.append(o+'end InfiniteChess.Tab\n')
    o='import conjectures.infinite_chess_undecidable.FBase\n'+''.join('import conjectures.infinite_chess_undecidable.FPlan%d\n'%j for j in range(len(fs)))+'\n'+HEAD%'# The list of all plans\n'
    o+='def lib : Tr Plan := %s\n\ntheorem lib_ok : lib.All Plan.Ok := %s\n\n'%(tree(['p%d'%i for i in range(len(L))]),proofs(['p%d_ok'%i for i in range(len(L))]))
    o+='def C : Ctx := { C0 with lib := lib }\n\ntheorem C_ok : C.Ok := ⟨by decide, fun i P h => Tr.All.get lib_ok h, rfl, rfl⟩\n\nend InfiniteChess.Tab\n'
    return fs,o
if __name__=='__main__':
    out={'FBase':base()}
    for n in sys.argv[1:]:out.update(floor(n))
    fs,o=library();out['FLib']=o
    for j,f in enumerate(fs):out['FPlan%d'%j]=f
    for f in os.listdir(HERE):
        if re.match(r'FPlan\d+\.lean$|F(mid|[TF][a-z]+[A-Z]?)[PWV]\d+\.lean$',f) and f[:-5] not in out:os.remove(os.path.join(HERE,f))
    for f,o in out.items():
        fn=os.path.join(HERE,f+'.lean')
        if not os.path.exists(fn) or open(fn).read()!=o:open(fn,'w').write(o)
    print('plans',len(PLANS),'files',len(fs))
