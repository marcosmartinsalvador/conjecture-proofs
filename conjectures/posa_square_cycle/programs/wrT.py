"""wrT.py: like wr.py, for clauses with cycles on more than 16 points (30 points). n ty W clausefile outdir leandir name [itemsperfile] : Lean files from the certificates of gen3.py"""
import sys,os
from collections import Counter
from lpbb import load
sys.setrecursionlimit(100000)
n,ty,W,fn,od,ld,name=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],sys.argv[4],sys.argv[5],sys.argv[6],sys.argv[7];per=int(sys.argv[8]) if len(sys.argv)>8 else 60000
ids,rows,_=load(n,ty,W,fn,99);w=[int(x)%n for x in W.split(',')];m=len(w);sh=(-w[0])%n;k=n//3
assert [(x+sh)%n for x in w]==list(range(m))
s,t=sh,sh+ty;nv=n*m
var={}
for (a,b),i in ids.items():
  a,b=sorted(((a+sh)%n,(b+sh)%n));assert a<m;var[i]=n*a+b
near=lambda a,b:(b-a)%n in(1,2,n-1,n-2) and {a,b}!={s,t}
cy=[]
for l in open(fn):
  e,c=l.split('|');e=frozenset(var[ids[tuple(sorted(map(int,t_.split('-'))))]] for t_ in e.split());c=[(int(x)+sh)%n for x in c.split()]
  f=set();sk=0;L=len(c)
  for i in range(L):
    for d in(1,2):
      a,b=sorted((c[i],c[(i+d)%L]))
      if not near(a,b):
        if d==2 and i==L-1 and n*a+b not in e:sk=1;assert L==n and ty==1;continue
        assert a<m;f.add(n*a+b)
  assert f==e and L>16 and len(set(c))==L,(f,e)
  cy.append((e,c,sk))
def read(fl):
  lines=open(fl).read().split('\n');pos=0
  def parse():
    nonlocal pos
    l=lines[pos];pos+=1
    if l[0]=='X':return('X',l[2:])
    if l[0]=='N':
      v=int(l[2:]);a=parse();b=parse();return('N',var[v],a,b)
    mu,li,nu=l[2:].split('|');mu=[int(x) for x in mu.split()]
    li=[tuple(map(int,x.split(':'))) for x in li.split()];nu={var[int(x.split(':')[1])]:int(x.split(':')[0]) for x in nu.split()}
    return('L',mu,li,nu)
  return parse()
top=read(od+'/top.txt');parts={};paths=[]
def coll(t_,p,P,N):
  if t_[0]=='N':coll(t_[2],p+'0',P+[t_[1]],N);coll(t_[3],p+'1',P,[t_[1]]+N)
  else:parts[p]=(read(od+'/'+p+'.txt') if t_[0]=='X' else t_,P,N);paths.append(p)
coll(top,'',[],[])
cnt=Counter();size={}
def count(t_):
  if t_[0]=='N':return count(t_[2])+count(t_[3])
  for a,j in t_[2]:cnt[j]+=1
  return len(t_[2])+15
for p in paths:size[p]=count(parts[p][0])
order=[j for j,_ in cnt.most_common()];idx={j:i for i,j in enumerate(order)}
ns=lambda l:''.join('(nc %s '%x for x in l)+'nz'+')'*len(l)
def emit(t_,N):
  if t_[0]=='N':return '(tn %d %s\n%s)'%(t_[1],emit(t_[2],N),emit(t_[3],[t_[1]]+N))
  _,mu,li,nu=t_
  assert set(nu)<=set(N)
  z=[nu.get(v,0) for v in N]+[mu[s]+mu[t]]
  while z[-1]==0:z.pop()
  return '(tl %s %s %s)'%(ns(mu),''.join('(c %d %d '%(idx[j],a) for a,j in li)+'z'+')'*len(li),ns(z))
def mt(l,f):
  if len(l)==1:return '(ml %s)'%f(l[0])
  return '(mn %s\n%s)'%(mt(l[0::2],f),mt(l[1::2],f))
def M(j):
  x=0
  for v in sorted(cy[j][0]):x=x*256+v+1
  return hex(x)
def D(j):
  c=cy[j][1];x=0
  for a in reversed(c):x=x*32+a
  return hex(x*64+len(c)+32*cy[j][2])
def rowm(r):
  x=0
  for y in range(n):
    if y!=r and not near(r,y):a,b=sorted((r,y));x+=1<<(24*(n*a+b))
  return hex(x)
hd=lambda im:'%s\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\nnamespace Posa.Cert.%s\n\nopen Ns It T MT\n\n'%('\n'.join('import conjectures.posa_square_cycle.'+x for x in im),name)
NN='%d * %d * %d'%(3,k,m)  # n*m written as in noRound
o=open(ld+'/'+name+'.lean','w')
o.write(hd(['Thresh']))
o.write('/-- the clauses, packed -/\ndef mt : MT := %s\n\n/-- a cycle for each clause -/\ndef ct : MT := %s\n\n'%(mt(order,M),mt(order,D)))
o.write('def Rm : Ns := %s\n\ndef Cp : Ns := %s\n\n'%(ns([rowm(r) for r in range(m)]),ns([k-1]*m)))
al=['false','true'][ty==1]
o.write('theorem ck : ckT %s (3 * %d) %d %d %d (%d) (rep (%s) 1) (rep (%s) 8388608) mt ct = true := by\n  decide +kernel\n\n'%(al,k,m,s,t,16,NN,NN))
o.write('theorem hR : Rm = rws (3 * %d) %d %d %d 0 := by decide +kernel\n\ntheorem hC : Cp = cps (%d - 1) %d := by decide +kernel\n\n'%(k,s,t,m,k,m))
o.write('end Posa.Cert.%s\n'%name);o.close()
def st(P,N):
  sp='nc (dig (3 * %d * %d + %d) + 2 ^ (24 * (%s))) nz'%(k,s,t,NN)
  a='0'
  for v in P:a+=' + dig %d'%v
  for v in reversed(N):sp='nc (dig %d + 2 ^ (24 * (%s))) (%s)'%(v,NN,sp)
  return '(%s) (%s) (%s)'%(a,'0'+' + 1'*len(P),sp)
files=[];cur=[];z=0
for p in paths:
  if cur and z+size[p]>per:files.append(cur);cur=[];z=0
  cur.append(p);z+=size[p]
files.append(cur)
for i,ps in enumerate(files):
  o=open(ld+'/%s_%02d.lean'%(name,i+1),'w');o.write(hd([name]))
  for p in ps:
    tr,P,N=parts[p]
    o.write('def t%s : T := %s\n\ntheorem p%s : Ref mt Rm Cp (%s) %s :=\n  Ref.of_run (rep_eq _ _) t%s (by decide +kernel)\n\n'%(p,emit(tr,N),p,NN,st(P,N),p))
  o.write('end Posa.Cert.%s\n'%name);o.close()
def tt(t_,p):
  if t_[0]=='N':return 'Ref.node %d (by norm_num) (%s)\n  (%s)'%(t_[1],tt(t_[2],p+'0'),tt(t_[3],p+'1'))
  return 'p'+p
o=open(ld+'/%s_top.lean'%name,'w');o.write(hd(['%s_%02d'%(name,i+1) for i in range(len(files))]))
o.write('theorem top : Ref mt Rm Cp (%s) %s :=\n  %s\n\n'%(NN,st([],[]),tt(top,'')))
if ty==2:o.write('theorem noRound%d : NoRoundL 16 %d %d %d :=\n  noRoundL (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR hC ck top (by norm_num) (by norm_num)\n    (fun h => absurd h (by simp))\n\n'%(k,k,s,t))
else:o.write('theorem noRound%d (h : NoRoundL 16 %d 1 3) : NoRoundL 16 %d %d %d :=\n  noRoundL (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR hC ck top (by norm_num) (by norm_num) (fun _ => h)\n\n'%(k,k,k,s,t))
o.write('end Posa.Cert.%s\n'%name);o.close()
print(name,'clauses',len(order),'items',sum(size.values()),'files',len(files),'bytes',sum(os.path.getsize(ld+'/%s_%02d.lean'%(name,i+1)) for i in range(len(files))))
