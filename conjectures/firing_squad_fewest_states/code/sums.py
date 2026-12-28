# exact number of full tables (45 entries, two fixed) that are good for the lines 2..g, summed over the finished parts; the part above the split is counted once
import re,sys,subprocess
from collections import Counter
def rd(l): return Counter({(int(g),int(h)):int(c) for g,h,c in re.findall(r'(\d+),(\d+):(\d+)',l.split('| good')[1])})
for f in sys.argv[1:]:
    tot=Counter(); n=0; nod=0; mx=0; bad=0; sec=0; good=Counter(); od=None; seen=set()
    for l in open(f):
        if l.startswith('fin'):
            q=l.split(); od=q[4]; p=q[8]
            if p in seen: continue
            seen.add(p); n+=1; nod+=int(q[12]); tot+=rd(l); sec+=float(l.split('|')[-1].split()[0])
        elif l.startswith('GOOD'): g=int(l.split()[0].split('..')[1]); good[g]+=1
        elif l.startswith('BAD'): bad+=1
    b=rd(subprocess.run(['./chk4','40','999999','20000','14',od],capture_output=True,text=True).stdout)
    M=Counter()
    for (g,h),c in tot.items(): M[g]+=(c-(n-1)*b.get((g,h),0))*4**h
    print(f,'order',od,'parts',n,'bad',bad,'nodes %.4g'%nod,'mean s %.2f'%(sec/max(n,1)),'tables good for 2..g (partial tables)',dict(good)); print('   ',{g:M[g] for g in sorted(M)})
