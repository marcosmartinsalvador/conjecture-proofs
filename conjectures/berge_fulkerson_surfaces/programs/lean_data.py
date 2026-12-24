"""Writes the Lean files Tab*.lean, Run*.lean and Red*.lean from the lists that gencert2 found (see NOTES.md).

One patch: encode(name, certificate) packs the list into numbers (with ./enc), leanfiles2(name) writes the files with the
numbers, redfile(name, info) writes the file that turns them into the theorem red_<name>.
Lean checks everything again, so nothing here has to be trusted.
"""
import inspect, os, re, subprocess, time
import networkx as nx
import mkcheck as mc  # writes Check.lean

SL = 'conjectures.berge_fulkerson_surfaces'
PT = {'W': ((9, [(0, 1), (0, 4), (0, 5), (1, 2), (1, 7), (2, 3), (3, 4), (4, 8), (5, 6), (6, 7), (7, 8)], [2, 3, 5, 6, 8]), [(0, 1)]), 'Z66': ((8, [(0, 1), (0, 5), (0, 7), (1, 2), (1, 6), (2, 3), (3, 4), (3, 7), (4, 5), (4, 6)], [2, 5, 6, 7]), [(0, 1)]), 'Z67': ((9, [(0, 1), (0, 5), (0, 8), (1, 2), (1, 6), (2, 3), (3, 4), (3, 7), (4, 5), (4, 6), (7, 8)], [2, 5, 6, 7, 8]), [(0, 1)]), 'P55': ((8, [(0, 1), (0, 4), (0, 5), (1, 2), (1, 7), (2, 3), (3, 4), (5, 6), (6, 7)], [2, 3, 4, 5, 6, 7]), [(1, 2), (3, 4), (0, 5), (6, 7)]), 'P566': ((12, [(0, 1), (0, 4), (0, 5), (1, 2), (1, 8), (2, 3), (3, 4), (4, 9), (5, 6), (5, 11), (6, 7), (7, 8), (9, 10), (10, 11)], [2, 3, 6, 7, 8, 9, 10, 11]), [(1, 2), (5, 11)]), 'P666': ((13, [(0, 1), (0, 5), (0, 6), (1, 2), (1, 9), (2, 3), (3, 4), (4, 5), (5, 10), (6, 7), (6, 12), (7, 8), (8, 9), (10, 11), (11, 12)], [2, 3, 4, 7, 8, 9, 10, 11, 12]), [(1, 2), (6, 12)]), 'P567': ((13, [(0, 1), (0, 4), (0, 5), (1, 2), (1, 8), (2, 3), (3, 4), (4, 9), (5, 6), (5, 12), (6, 7), (7, 8), (9, 10), (10, 11), (11, 12)], [2, 3, 6, 7, 8, 9, 10, 11, 12]), [(0, 5), (1, 8)]), 'C3': ((3, [(0, 1), (0, 2), (1, 2)], [0, 1, 2]), [(0, 1)]), 'C4': ((4, [(0, 1), (0, 3), (1, 2), (2, 3)], [0, 1, 2, 3]), [(0, 1)])}
NXD = {'C3': 1, 'C4': 1, 'W': 1, 'Z66': 1, 'Z67': 1, 'P55': 1, 'P566': 3, 'P666': 4, 'P567': 4}
WA = {'C3': 0, 'C4': 0, 'W': 0, 'Z66': 0, 'Z67': 0, 'P55': 2, 'P566': 1, 'P666': 3, 'P567': 0}
PAIRS = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]
SPL = [[(9, 14), (10, 13), (11, 12), (12, 11), (13, 10), (14, 9)], [(6, 14), (7, 13), (8, 12), (12, 8), (13, 7), (14, 6)], [(5, 14), (7, 11), (8, 10), (10, 8), (11, 7), (14, 5)], [(5, 13), (6, 11), (8, 9), (9, 8), (11, 6), (13, 5)], [(5, 12), (6, 10), (7, 9), (9, 7), (10, 6), (12, 5)], [(2, 14), (3, 13), (4, 12), (12, 4), (13, 3), (14, 2)], [(1, 14), (3, 11), (4, 10), (10, 4), (11, 3), (14, 1)], [(1, 13), (2, 11), (4, 9), (9, 4), (11, 2), (13, 1)], [(1, 12), (2, 10), (3, 9), (9, 3), (10, 2), (12, 1)], [(0, 14), (3, 8), (4, 7), (7, 4), (8, 3), (14, 0)], [(0, 13), (2, 8), (4, 6), (6, 4), (8, 2), (13, 0)], [(0, 12), (2, 7), (3, 6), (6, 3), (7, 2), (12, 0)], [(0, 11), (1, 8), (4, 5), (5, 4), (8, 1), (11, 0)], [(0, 10), (1, 7), (3, 5), (5, 3), (7, 1), (10, 0)], [(0, 9), (1, 6), (2, 5), (5, 2), (6, 1), (9, 0)]]
INFO = {}

def darts(nm):
    (n,E,ends),S=PT[nm]; inc=[[] for _ in range(n)]
    for i,(a,b) in enumerate(E): inc[a].append((i,b)); inc[b].append((i,a))
    pos={}  # (edge,vertex)->dart
    for v in range(n):
        for i,(e,w) in enumerate(inc[v]): pos[(e,v)]=i
    pm=[[None]*3 for _ in range(n)]; ed=[[None]*3 for _ in range(n)]
    for v in range(n):
        for i,(e,w) in enumerate(inc[v]): pm[v][i]=(w,pos[(e,w)]); ed[v][i]=e
    SP=[None]*n
    for a,b in S:
        e=E.index((min(a,b),max(a,b))); SP[a]=pos[(e,a)]; SP[b]=pos[(e,b)]
    return n,E,ends,pm,ed,SP

def classes(nm):
    n,E,ends,pm,ed,SP=darts(nm); par={(p,i):(p,i) for p in range(n) for i in range(3)}
    def fd(x):
        while par[x]!=x: x=par[x]
        return x
    for p in range(n):
        for i in range(3):
            if SP[p]==i: continue
            if pm[p][i]: a,b=fd((p,i)),fd(pm[p][i]); par[max(a,b)]=min(a,b)
        if SP[p] is not None:
            j,l=[i for i in range(3) if i!=SP[p]]; a,b=fd((p,j)),fd((p,l)); par[max(a,b)]=min(a,b)
    rep={x:fd(x) for x in par if SP[x[0]]!=x[1]}
    return n,ends,pm,SP,rep

def program(nm):
    """ops: ('first',p), ('all',cls), ('sp',p,i), ('la',p,i,j); order of new classes"""
    n,ends,pm,SP,rep=classes(nm); left=[p for p in range(n) if SP[p] is None]; ops=[]; known=[]
    en=[(v,2) for v in ends]
    if left:
        # root: the vertex that gives the most balanced search: take one with most trivalent neighbours
        p=left.pop(0); ops.append(('first',p)); known+= [rep[(p,i)] for i in range(3)]
        assert len(set(known))==3
        while left:
            best=max(left,key=lambda p:len({i for i in range(3) if rep[(p,i)] in known})); ks=[i for i in range(3) if rep[(best,i)] in known]; left.remove(best)
            assert 1<=len(ks)<=2,(nm,best,ks)
            nw=[i for i in range(3) if i not in ks]
            ops.append(('sp',best,ks[0],nw[0],nw[1]) if len(ks)==1 else ('la',best,ks[0],ks[1],nw[0])); known+=[rep[(best,i)] for i in nw]; assert len(set(known))==len(known)
    for v in en:
        if rep[v] not in known: ops.append(('all',rep[v])); known.append(rep[v])
    return ops,known,[rep[v] for v in en],rep

def leaves_of(nm,nxd):
    ops,known,ends,rep=program(nm); out=[]; ch=[0]; env={}
    def go(k,dep):
        if k==nxd: ch[0]+=1
        if k==len(ops):
            T=[0]*6
            for e,x in enumerate(ends):
                for c in PAIRS[env[x]]: T[c]|=1<<e
            out.append((ch[0],T)); return
        o=ops[k]
        if o[0]=='first':
            for i,q in enumerate((0,9,14)): env[rep[(o[1],i)]]=q
            go(k+1,dep)
        elif o[0]=='all':
            for q in range(15): env[o[1]]=q; go(k+1,dep)
        elif o[0]=='sp':
            A=env[rep[(o[1],o[2])]]
            for b,c in SPL[A]: env[rep[(o[1],o[3])]]=b; env[rep[(o[1],o[4])]]=c; go(k+1,dep)
        else:
            d=mc.tc(env[rep[(o[1],o[2])]],env[rep[(o[1],o[3])]])
            if d!=15: env[rep[(o[1],o[4])]]=d; go(k+1,dep)
    go(0,0); return out

def pmlist(nm):
    n,E,ends,pm,ed,SP=darts(nm); inc=[[] for _ in range(n)]
    for i,(a,b) in enumerate(E): inc[a].append(i); inc[b].append(i)
    epos={v:i for i,v in enumerate(ends)}; out=[]
    def go(v,X,cov,col):
        while v<n and cov>>v&1: v+=1
        if v==n: out.append((col,X)); return
        if v in epos: go(v+1,X,cov|1<<v,col|1<<epos[v])
        for i in inc[v]:
            a,b=E[i]; w=b if a==v else a
            if not cov>>w&1 and w>v: go(v+1,X|1<<i,cov|1<<v|1<<w,col)
    go(0,0,0,0); return out

def auts(nm):
    p=PT[nm][0]; H=nx.Graph(p[1]); ends=p[2]; pos={v:i for i,v in enumerate(ends)}; out=[]
    for m in nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter():
        out.append([pos[m[v]] for v in ends])
    return out

def encode(nm,cf,allaut=True):
    t0=time.time(); L=leaves_of(nm,NXD[nm]); open(f'st_{nm}.txt','w').write('\n'.join(f"{a} "+' '.join(map(str,T)) for a,T in L)); 
    A=auts(nm) if allaut else [list(range(len(PT[nm][0][2])))]; A.sort(key=lambda a:a!=sorted(a)); open(f'ax_{nm}.txt','w').write(f'{len(A)}\n'+'\n'.join(' '.join(map(str,a)) for a in A)+'\n')
    M=pmlist(nm); open(f'pm_{nm}.txt','w').write(f'{len(M)}\n'+'\n'.join(f'{a} {b}' for a,b in M)+'\n')
    r=subprocess.run(['./enc',cf,f'ax_{nm}.txt',f'pm_{nm}.txt',f'st_{nm}.txt',f'e_{nm}.txt',str(WA[nm])],capture_output=True,text=True); print(nm,'aut',len(A),r.stdout.strip(),r.stderr,os.path.getsize(f'e_{nm}.txt'),round(time.time()-t0,1))

def readenc(nm):
    T=[];Ex=[];R=[];S=[]
    for l in open(f'e_{nm}.txt'):
        a=l.split()
        if a[0]=='N': N,n0=int(a[1]),int(a[2])
        elif a[0]=='T': T.append(a[1])
        elif a[0]=='E': Ex.append(a[1])
        elif a[0]=='R': R.append((int(a[1]),int(a[2]),int(a[3]),a[4]))
        else: S.append(a[1])
    return N,n0,T,Ex,R,S

def run(ps,t=80):
    t0=time.time(); r=subprocess.run(['./dred'],input=''.join(map(fmt,ps)),capture_output=True,text=True,timeout=t); print(r.stdout,r.stderr[-300:],round(time.time()-t0,1),'s')

def fmt(p): n,E,ends=p; return f"{n} {len(ends)} {len(E)} "+' '.join(f'{a} {b}' for a,b in E)+' '+' '.join(map(str,ends))+'\n'

def trtxt(bl):
    N=len(bl); d=0
    while (1<<d)<N: d+=1
    def go(off,j):
        if j==d: return f'(.lf {bl[off]})' if off<N else '(.lf 0)'
        if off>=N: return '(.lf 0)'
        return f'(.nd {go(off,j+1)} {go(off+(1<<j),j+1)})'
    return go(0,0)

def stprog(nm,N):
    ops,known,ends,rep=program(nm); names={}; cnt=[0]
    def nm_(x):
        if x not in names: names[x]=f'x{len(names)}'
        return names[x]
    s=''; close=''
    for k,o in enumerate(ops+[None]):
        if k==NXD[nm]: s+='nx ('; close+=')'
        if o is None: break
        if o[0]=='first':
            for i,q in enumerate((0,9,14)): names[rep[(o[1],i)]]=str(q)
        elif o[0]=='all': s+=f'al fun {nm_(o[1])} => '
        elif o[0]=='sp': s+=f"sp {names[rep[(o[1],o[2])]]} fun {nm_(rep[(o[1],o[3])])} {nm_(rep[(o[1],o[4])])} => "
        else: s+=f"la {names[rep[(o[1],o[2])]]} {names[rep[(o[1],o[3])]]} fun {nm_(rep[(o[1],o[4])])} => "
    return s+f"lf c{nm} {N} [{', '.join(names[x] for x in ends)}]"+close

def leanfiles(nm,thm_leaves=16000,file_leaves=100000,ext_rows=16000):
    N,n0,T,Ex,R,S=readenc(nm); n,ends,pm,SP,rep=classes(nm); k=len(ends); ne=len(PT[nm][0][1]); M=pmlist(nm); files={}
    am,A=amdef(nm); dm=((1<<k)-1)*(1+(1<<20)+(1<<40)); pmv=sum((a|512|sum(((b>>i)&1)<<(10+3*i) for i in range(ne)))<<(60*j) for j,(a,b) in enumerate(M)); tw=sum(2<<(3*i) for i in range(ne))
    hd=lambda imp: ''.join(f'import {SL}.{x}\n' for x in imp)+'\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option linter.all false\n\nnamespace BFS\n\nnoncomputable section\n\n'
    files[f'Tab{nm}']=hd(['Check'])+am+f'/-- The table of the good types: {N}, of which the first {n0} extend to the patch. -/\ndef t{nm} : Tr := {trtxt(T)}\ndef c{nm} : Prm := ⟨t{nm}, am{nm}, {WA[nm]}, 0x{dm:x}, 0x{pmv:x}, 0x{tw:x}⟩\n\nend\n\nend BFS\n'
    th=[]  # (weight, text)
    for a in range(0,len(Ex),ext_rows//16):
        b=min(len(Ex),a+ext_rows//16); th.append((16*(b-a),f'theorem ex{nm}_{a*16} : exr c{nm} {b*16} [{", ".join(Ex[a:b])}] {a*16} = true := by decide +kernel\n'))
    cuts=[n0]; cur=[];w=0
    for i,(lo,c,lv,h) in enumerate(R):
        cur.append(h); w+=lv
        if w>=thm_leaves or i==len(R)-1:
            hi=lo+c; th.append((w,f'theorem ru{nm}_{cuts[-1]} : run c{nm} {hi} [{", ".join(cur)}] {cuts[-1]} = true := by decide +kernel\n')); cuts.append(hi); cur=[];w=0
    th.append((sum(1 for _ in open(f'st_{nm}.txt')),f'def go{nm} : St := {stprog(nm,N)}\ntheorem go{nm}_ok : go{nm} [{", ".join(S)}] (fun _ => true) = true := by decide +kernel\n'))
    cur='';w=0;fi=0; fl=[]
    for i,(x,t) in enumerate(th):
        cur+=t+'\n'; w+=x
        if w>=file_leaves or i==len(th)-1: fi+=1; files[f'Run{nm}_{fi}']=hd([f'Tab{nm}'])+cur+'end\n\nend BFS\n'; fl.append(f'Run{nm}_{fi}'); cur='';w=0
    return files,dict(N=N,n0=n0,cuts=cuts,exts=[a*16 for a in range(0,len(Ex),ext_rows//16)],runs=fl)

_old = leanfiles

def leanfiles2(nm,**kw):
    f,i=_old(nm,**kw)
    for a in f: f[a]=f[a].replace(f'theorem go{nm}_ok : go{nm} [',f'theorem go{nm}_ok : go{nm} [0, ')
    return f,i

def amdef(nm):
    A=[list(map(int,l.split())) for l in open(f'ax_{nm}.txt').read().split('\n')[1:] if l.strip()]; assert A[0]==sorted(A[0])
    fs=[];mv=[]
    for i,a in enumerate(A[1:],1):
        g={0:1<<9}
        for e,x in enumerate(a): g[x-e]=g.get(x-e,0)|1<<e
        tm=[];ml=[]
        for d,m in sorted(g.items()):
            M=sum(m<<(10*c) for c in range(6)); t=f'(Nat.land x 0x{M:x})'; tm.append(t if d==0 else f'(Nat.shiftLeft {t} {d})' if d>0 else f'(Nat.shiftRight {t} {-d})'); ml.append(f'(0x{M:x}, {max(d,0)}, {max(-d,0)})')
        r=tm[-1]
        for t in tm[-2::-1]: r=f'(Nat.lor {t} {r})'
        fs.append(r); mv.append('['+', '.join(ml)+']')
    s=f'def am{nm}_0 (x : Nat) : Nat := x\n'
    for i,r in enumerate(fs,1): s+=f'/-- The symmetry that takes the ends 0, 1, ... to {", ".join(map(str,A[i]))} -/\ndef am{nm}_{i} (x : Nat) : Nat := {r}\n'
    body=f'am{nm}_{len(fs)} x'
    for i in range(len(fs)-1,-1,-1): body=f'Nat.rec (motive := fun _ => Nat) (am{nm}_{i} x) (fun a _ => {body}) a'
    amdef.mv=mv
    return s+f'def am{nm} (a x : Nat) : Nat := {body}\n', A

def vec(l): return '!['+', '.join(map(str,l))+']'

def redfile(nm,info):
    n,E,ends,pm,ed,SP=darts(nm); k=len(ends); ne=len(E); ops,known,el,rep=program(nm); _,A=amdef(nm); mv=amdef.mv
    o=''.join(f'import {SL}.{x}\n' for x in info['runs'])+f'import {SL}.SoundE\n\nset_option linter.all false\n\nnamespace BFS\n\n'
    o+=f'def fr{nm} : Frame {n} {k} := ⟨pat{nm}, {vec([f"({v}, 2)" for v in ends])}, ok{nm}.symm, by decide +kernel, by decide +kernel⟩\n'
    epos={v:i for i,v in enumerate(ends)}
    o+=f'def pos{nm} : Fin {n} → Fin 3 → ℕ := '+'!['+', '.join(vec([10+3*ed[p][i] if pm[p][i] else epos[p] for i in range(3)]) for p in range(n))+']\n\n'
    # symmetries
    H=nx.Graph(E); isos=list(nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
    for i in range(1,len(A)):
        inv=[0]*k
        for e,x in enumerate(A[i]): inv[x]=e
        phi=next(m for m in isos if [epos[m[v]] for v in ends]==inv); ph=[phi[v] for v in range(n)]; phi1=[ph.index(v) for v in range(n)]
        psi=[[next(j for j in range(3) if pm[ph[p]][j] and pm[ph[p]][j][0]==ph[pm[p][t][0]]) if pm[p][t] else 2 for t in range(3)] for p in range(n)]
        o+=f'theorem sy{nm}_{i} : SymOK fr{nm} am{nm}_{i} :=\n  symOK_tab fr{nm} {mv[i-1]}\n    {vec(ph)} {vec(phi1)}\n    {vec([vec(q) for q in psi])} {vec(inv)}\n    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n'
    if len(A)==1: sy='  sym := fun a => symOK_id _\n'
    else:
        sy='  sym := by\n    intro a\n'
        ind='    '
        for i in range(len(A)-1): sy+=ind+'cases a with\n'+ind+f'| zero => exact '+('symOK_id _' if i==0 else f'sy{nm}_{i}')+'\n'+ind+'| succ a =>\n'; ind+='  '
        sy+=ind+f'exact sy{nm}_{len(A)-1}\n'
    o+=f'theorem fit{nm} : Fit fr{nm} c{nm} where\n  le := by decide\n{sy}  dm := dm_of {k} _ (by decide +kernel) (by decide +kernel) (by decide)\n\n'
    o+=f'theorem lst{nm} : Lst fr{nm} c{nm} pos{nm} {ne} where\n  le := by decide\n  en := by decide +kernel\n  inn := by decide +kernel\n  mate := by decide +kernel\n  mat := by\n    have h : ∀ j < 256, (pmw c{nm} j).testBit 9 = true → (∀ p, ∃ i, ∀ j\', (pmw c{nm} j).testBit (pos{nm} p j\') = true ↔ j\' = i) ∧\n        (pmw c{nm} j) >>> 10 = ∑ t ∈ Finset.range {ne}, (if (pmw c{nm} j).testBit (10 + 3 * t) then 1 else 0) * 8 ^ t := by decide +kernel\n    exact fun j hj h9 => ⟨(h j hj h9).1, (h j hj h9).2⟩\n  tw := by decide +kernel\n\n'
    N,n0=info['N'],info['n0']
    o+=f'theorem all{nm} {{V : Type}} [Finite V] (G : Cubic V) : ∀ j < {N}, Good fr{nm} G (tab c{nm}.t j) := by\n  have h : ∀ j < 0, Good fr{nm} G (tab c{nm}.t j) := fun j hj => absurd hj (Nat.not_lt_zero j)\n'
    for a in info['exts']: o+=f'  replace h := exr_sound lst{nm} _ _ _ ex{nm}_{a} h\n'
    for a in info['cuts'][:-1]: o+=f'  replace h := run_sound fit{nm} _ _ _ ru{nm}_{a} h\n'
    o+='  exact h\n\n'
    # goDn
    names={};
    def nm_(x):
        if x not in names: names[x]=f'x{len(names)}'
        return names[x]
    st='';tm='';close=''; args=[]   # args to feed at the end
    for kk,op in enumerate(ops+[None]):
        if kk==NXD[nm]: tm+='dn_nx ('; close+=')'
        if op is None: break
        if op[0]=='first':
            for i,q in enumerate((0,9,14)): names[rep[(op[1],i)]]=str(q)
        elif op[0]=='all': v=nm_(op[1]); st+=f'∀ {v} < 15, '; tm+=f'dn_al fun {v} => '; args.append(('all',op[1]))
        elif op[0]=='sp':
            a=names[rep[(op[1],op[2])]]; b=nm_(rep[(op[1],op[3])]); c=nm_(rep[(op[1],op[4])]); st+=f'∀ {b} {c}, tri3 {a} {b} {c} = true → '; tm+=f'dn_sp {a} fun {b} {c} => '; args.append(('sp',op[1],(op[2],op[3],op[4])))
        else:
            a=names[rep[(op[1],op[2])]]; b=names[rep[(op[1],op[3])]]; c=nm_(rep[(op[1],op[4])]); st+=f'∀ {c}, tri3 {a} {b} {c} = true → '; tm+=f'dn_la {a} {b} fun {c} => '; args.append(('la',op[1],(op[2],op[3],op[4])))
    st+=f"Win fr{nm} G (Nat.lor mk6 (hor [{', '.join(names[x] for x in el)}]))"; tm+=f'dn_lf fit{nm} {N} (all{nm} G) _'+close
    o+=f'theorem st{nm} {{V : Type}} [Finite V] (G : Cubic V) :\n    {st} :=\n  (show Dn _ go{nm} from {tm}) _ _ go{nm}_ok |>.1\n\n'
    root=next((op[1] for op in ops if op[0]=='first'),None)
    o+=f'theorem red_{nm} : pat{nm}.Red del{nm} := by\n  intro W _ G E S hS hS\' h\n'
    if root is not None: o+=f'  obtain ⟨q, hq, r0, r1, r2⟩ := lab_root (F := fr{nm}) E S del{nm} ok{nm} hS hS\' (by decide) h {root} (by decide)\n'
    else: o+=f'  obtain ⟨q, hq⟩ := lab_free (F := fr{nm}) E S del{nm} ok{nm} hS hS\' (by decide) h\n'
    # value of each dart in terms of representative
    val={}; hyp={}; fixed={rep[(root,i)]:v for i,v in enumerate((0,9,14))} if root is not None else {}
    adj={x:[] for x in rep}
    for x in rep:
        p,i=x
        if pm[p][i]: y=pm[p][i]; adj[x].append((y,f'hq.mate {p} {i} {y[0]} {y[1]} (by decide) (by decide)'))
        if SP[p] is not None:
            j=next(j for j in range(3) if j!=i and j!=SP[p]); adj[x].append(((p,j),f'hq.del {p} {SP[p]} (by decide) {j} {i} (by decide) (by decide)'))
    for r in sorted(set(rep.values())):
        start=r
        if r in fixed:
            start=next((root,i) for i in range(3) if rep[(root,i)]==r); i=start[1]; val[start]=str(fixed[r]); hyp[start]=f'r{i}'
        else: val[start]=f'(q {r[0]} {r[1]})'; hyp[start]=None
        Q=[start]
        while Q:
            x=Q.pop(0)
            for y,pr_ in adj[x]:
                if y in val: continue
                val[y]=val[x]; nmh=f'h{y[0]}_{y[1]}'; o+=f'  have {nmh} : q {y[0]} {y[1]} = {val[x]} := '+(pr_ if hyp[x] is None else f'({pr_}).trans {hyp[x]}')+'\n'; hyp[y]=nmh; Q.append(y)
    app=[]
    for a in args:
        if a[0]=='all': x=a[1]; app.append(f'{val[x]} (hq.lt {x[0]} {x[1]} (by decide))')
        else:
            p=a[1]; i,j,l=a[2]; rw=[hyp[(p,t)] for t in (i,j,l) if hyp[(p,t)]]
            o+=f'  have t{p} : tri3 {val[(p,i)]} {val[(p,j)]} {val[(p,l)]} = true := by\n    have := hq.vt {p} (by decide) {i} {j} {l} (by decide) (by decide) (by decide)\n'+(f'    rw [{", ".join(rw)}] at this\n' if rw else '')+'    exact this\n'
            app.append((f'{val[(p,j)]} {val[(p,l)]}' if a[0]=='sp' else val[(p,l)])+f' t{p}')
    o+=f'  have w := st{nm} G {" ".join(app)}\n'
    rw=[hyp[(v,2)] for v in ends if hyp[(v,2)]]; rw=list(dict.fromkeys(rw))
    o+=f'  have hl : (List.ofFn fun e : Fin {k} => q (fr{nm}.en e).1 (fr{nm}.en e).2) = [{", ".join(val[(v,2)] for v in ends)}] := by\n    change [{", ".join(f"q {v} 2" for v in ends)}] = _\n'+(f'    rw [{", ".join(rw)}]\n' if rw else '')
    o+=f'  exact hq.fin (by rw [hl]; exact w)\n\nend BFS\n'
    return o

if __name__ == '__main__':
    os.makedirs('lean', exist_ok=True)
    for nm, cf in [('C3', 'c2_C3.txt'), ('C4', 'c2_C4.txt'), ('W', 'c2_W.txt'), ('Z66', 'c2_Z66.txt'), ('Z67', 'c2_Z67.txt'),
                   ('P55', 'c2_P55.txt'), ('P566', 'c2_P566.txt'), ('P666', 'c2_P666a.txt'), ('P567', 'c2_P567a.txt')]:
        encode(nm, cf)
        f, INFO[nm] = leanfiles2(nm)
        f[f'Red{nm}'] = redfile(nm, INFO[nm])
        for a, b in f.items():
            open(f'lean/{a}.lean', 'w').write(b)
