"""Write the Lean data files PatData.lean, Base35.lean, Base3.lean, Base5.lean from
patterns.json and bases.json.

The tables are copied as they are, except that the indices of the six patterns for heights
four, seven and nine are renumbered so that the labels come in the order of `regionSpec`
(Defs.lean): x..x+2n-1, then y+1..y+n, x+y+n..x+y+2n-1, v+1..v+n, x+v+n+1..x+v+2n, and for
width five z..z+4n-1. In patterns.json the same labels are listed as the sequences
A_j = x+2j, A'_j = x+1+2j, B_j = y+1+j, C_j = x+y+n+j, B'_j = v+1+j, C'_j = x+v+n+1+j,
Z_j = z+j, in the orders written below; the script checks on random values that the
renumbered tables give the same blocks. The pattern for height seven or nine and width
three is one table used twice (on A, B, C and on A', B', C'), so it becomes two tables.

Run:  python3 lean_data.py   (rewrites the four files; they are committed).
"""
import json, random
import os
D=os.path.dirname(os.path.abspath(__file__))+'/'
BASES=json.load(open(D+'bases.json')); PAT=json.load(open(D+'patterns.json'))
def fill(tab,L): return [[ (L[i-1] if i>0 else -L[-i-1]) for i in row] for row in tab]
def natpos(n):
    pos={}
    for j in range(n):
        pos[('A',j)]=2*j+1; pos[('A2',j)]=2*j+2; pos[('B',j)]=2*n+j+1; pos[('C',j)]=3*n+j+1
        pos[('B2',j)]=4*n+j+1; pos[('C2',j)]=5*n+j+1
    for j in range(4*n): pos[('Z',j)]=6*n+j+1
    return pos
def tags(names,n):
    out=[]
    for nm in names:
        out+=[(nm,j) for j in range(4*n if nm=='Z' else n)]
    return out
def remap(tab,old,n):
    pos=natpos(n)
    return [[ (1 if i>0 else -1)*pos[old[abs(i)-1]] for i in row] for row in tab]
def regionlist(k,n,x,y,v,z):
    L=list(range(x,x+2*n))+list(range(y+1,y+1+n))+list(range(x+y+n,x+y+2*n))+list(range(v+1,v+1+n))+list(range(x+v+n+1,x+v+2*n+1))
    if k==5: L+=list(range(z,z+4*n))
    return L
def oldlist(names,n,x,y0,v0,z):
    d={'A':[x+2*j for j in range(n)],'A2':[x+1+2*j for j in range(n)],'B':[y0+1+j for j in range(n)],'C':[x+y0+n+j for j in range(n)],
       'B2':[v0+1+j for j in range(n)],'C2':[x+v0+n+1+j for j in range(n)],'Z':[z+j for j in range(4*n)]}
    out=[]
    for nm in names: out+=d[nm]
    return out
NEW={}
random.seed(3)
def check(k,n,newtabs,oldtabs_lists):
    for _ in range(50):
        x,y0,v0,z=[random.randrange(0,60) for _ in range(4)]
        nat=regionlist(k,n,x,y0,v0,z)
        for nt,(ot,names) in zip(newtabs,oldtabs_lists):
            assert fill(nt,nat)==fill(ot,oldlist(names,n,x,y0,v0,z))
# 3-4
names=['A','A2','B','C','B2','C2']; t=PAT['3-4'][0]
NEW['3-4']=[remap(t,tags(names,2),2)]; check(3,2,NEW['3-4'],[(t,names)])
names=['A','A2','B2','B','C','C2','Z']; t=PAT['5-4'][0]
NEW['5-4']=[remap(t,tags(names,2),2)]; check(5,2,NEW['5-4'],[(t,names)])
for h in (7,9):
    (t,)=PAT[f'3-{h}']
    n1=['A','B','C']; n2=['A2','B2','C2']
    NEW[f'3-{h}']=[remap(t,tags(n1,h),h),remap(t,tags(n2,h),h)]; check(3,h,NEW[f'3-{h}'],[(t,n1),(t,n2)])
    names=['A','A2','B','C','B2','C2','Z']; ts=PAT[f'5-{h}']
    NEW[f'5-{h}']=[remap(t,tags(names,h),h) for t in ts]; check(5,h,NEW[f'5-{h}'],[(t,names) for t in ts])
NEW['3-5']=PAT['3-5']
def lean_tabs(ts):
    return '[' + ',\n   '.join('['+', '.join('['+', '.join(str(i) for i in r)+']' for r in t)+']' for t in ts) + ']'
def wrap(s,width=98,ind='    '):
    # wrap long literal lines at ', ' boundaries
    out=[]
    for line in s.split('\n'):
        while len(line)>width:
            cut=line.rfind(', ',0,width)
            out.append(line[:cut+1]); line=ind+line[cut+2:]
        out.append(line)
    return '\n'.join(out)
HEAD='''import conjectures.heffter_arrays.Defs

/-!
# %s

Generated from `%s` by `lean_data.py` (in this folder). Each certificate is a finite
check, done by the kernel.
-/

namespace Heffter

'''
def name(key): return key.replace('-','_')
# pattern file
out=HEAD%('Certificates for the seven patterns','patterns.json')
pats=[('3-4',3,'h',2,'four'),('5-4',5,'h',2,'four'),('3-7',3,7,7,'tall'),('3-9',3,9,9,'tall'),('5-7',5,7,7,'tall'),('5-9',5,9,9,'tall')]
for key,k,h,n,kind in pats:
    nm='pat_'+name(key)
    out+=wrap(f'/-- The pattern `{key}` of `patterns.json`, with its indices renumbered to the order of\n`regionSpec {k} {n}`. -/\ndef {nm} : List Block :=\n  {lean_tabs(NEW[key])}')+'\n\n'
    if kind=='four':
        out+=f'theorem {nm}_cert : Cert {k} 4 [] {nm} (regionSpec {k} 2) := by\n  decide +kernel\n\n'
    else:
        out+=f'theorem {nm}_cert : Cert {k} {h} {nm} [] (regionSpec {k} {n}) := by\n  decide +kernel\n\n'
out+=wrap(f'/-- The pattern `3-5` of `patterns.json` (four tables of height five). -/\ndef pat_3_5 : List Block :=\n  {lean_tabs(NEW["3-5"])}')+'\n\n'
out+='theorem pat_3_5_cert : Cert 3 5 pat_3_5 [] (region5Spec 10) := by\n  decide +kernel\n\nend Heffter\n'
open(D+'PatData.lean','w').write(out)
# bases
def basefile(fname,keys,title):
    out=HEAD%(title,'bases.json')
    for key in keys:
        parts=key.split('-'); k=int(parts[0]); hs=list(map(int,parts[1:])); h=hs[0]
        g=BASES[key][0]; tabs=BASES[key][1:]
        tt=[t for t in tabs if len(t)==h]; ft=[t for t in tabs if len(t)==4]
        assert len(tt)+len(ft)==len(tabs)
        nm='base_'+name(key)
        out+=f'/-- The gap counts of the base `{key}` of `bases.json`. -/\ndef {nm}_g : List ℕ := {g}\n\n'
        out+=wrap(f'/-- The tables of height {h} of the base `{key}`. -/\ndef {nm}_t : List Block :=\n  {lean_tabs(tt)}')+'\n\n'
        out+=wrap(f'/-- The tables of height four of the base `{key}`. -/\ndef {nm}_f : List Block :=\n  {lean_tabs(ft)}')+'\n\n'
        out+=f'theorem {nm}_cert :\n    Cert {k} {h} {nm}_t {nm}_f (baseSpec {nm}_g) := by\n  decide +kernel\n\n'
    out+='end Heffter\n'
    open(D+fname,'w').write(out)
k3a=[k for k in BASES if k.startswith('3-5')]
k3b=[k for k in BASES if k.startswith('3-7') or k.startswith('3-9')]
k5=[k for k in BASES if k.startswith('5-')]
basefile('Base35.lean',k3a,'Certificates for the four bases of height five')
basefile('Base3.lean',k3b,'Certificates for the six bases of width three and height seven or nine')
basefile('Base5.lean',k5,'Certificates for the six bases of width five')
