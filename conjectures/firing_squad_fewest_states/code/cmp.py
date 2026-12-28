# python3 cmp.py K SEED: K random parts of o0.out and o1.out (made by runall.py) again with ./plain, every number must be the same
import subprocess,sys,random,re
from concurrent.futures import ThreadPoolExecutor
k=int(sys.argv[1]); seed=int(sys.argv[2]); random.seed(seed)
ref={}
for od in (0,1):
    for l in open('o%d.out'%od):
        if l.startswith('fin'):
            p=int(l.split()[8].split('/')[0]); a=l.split('nodes')[1].split('|'); ref[od,p]=' '.join((a[0]+'|'+a[1]+'|'+a[2]).split())
def job(q):
    od,p=q; o=subprocess.run(['./plain','40',str(p),'20000','14',str(od)],capture_output=True,text=True).stdout
    mine=' '.join(o.replace('nodes','',1).split()); return od,p,mine==ref[od,p]
js=[(random.randrange(2),random.randrange(20000)) for _ in range(k)]; ok=0; n=0; tot=0
with ThreadPoolExecutor(4) as ex:
    for od,p,e in ex.map(job,js):
        n+=1; ok+=e; tot+=int(ref[od,p].split()[0]); print(n,'order',od,'part',p,'SAME' if e else 'DIFFERENT',flush=True)
print('compared',n,'same',ok,'cases %.3g'%tot)
