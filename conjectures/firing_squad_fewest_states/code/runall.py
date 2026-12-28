# python3 runall.py program outfile order procs : all 20000 parts at split depth 14 in random order, restartable
import sys,subprocess,re,os,random,time
from concurrent.futures import ThreadPoolExecutor
pg,of,od,pr=sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4]); P=20000; done=set()
if os.path.exists(of):
    for l in open(of):
        m=re.match(r'fin G 40 order (\d) split 14 part (\d+)/20000 ',l)
        if m and m.group(1)==od and l.endswith(' s\n'): done.add(int(m.group(2)))
o=[p for p in range(P) if p not in done]; random.Random(7).shuffle(o); out=open(of,'a',buffering=1)
def run(p):
    t=time.time(); r=subprocess.run([pg,'40',str(p),str(P),'14',od],capture_output=True,text=True)
    if r.returncode or 'fin' not in r.stdout: out.write('BAD %d %d %s\n'%(p,r.returncode,r.stdout[-200:].replace('\n',' '))); return
    out.write(''.join(l+(' | %.1f s\n'%(time.time()-t) if l.startswith('fin') else ' @%d\n'%p) for l in r.stdout.splitlines()))
with ThreadPoolExecutor(pr) as ex: list(ex.map(run,o))
out.write('ALL DONE\n')
