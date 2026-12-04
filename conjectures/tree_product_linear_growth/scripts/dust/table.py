import re,sys
rows=[]
for fn in sys.argv[1:]:
    cur=None
    for line in open(fn):
        if line.startswith('==='):
            p=line.split(); cur={'n':p[1],'M':p[2],'D':p[3],'s0':p[4],'mode':p[5]}
        elif line.startswith('|V|='): cur['V']=line.split()[0][4:]; cur['deg']=line.split('maxdeg=')[1].strip(); cur['ok']=line.split()[2]
        elif line.startswith('check(b)'): cur['chk']=line.split('=')[-1].strip()
        elif line.startswith("RESULT c="):
            m=re.match(r"RESULT c=(\S+) r=(\d+) f=(\d+) v=\[(.*)\]",line); cur['c']=m.group(1); cur['cr']=m.group(2)
        elif line.startswith("RESULT c'="):
            m=re.match(r"RESULT c'=(\S+) r=(\d+) f=(\d+) v=\[(.*)\]",line); cur.update(cp=m.group(1),r=m.group(2),f=m.group(3),v=m.group(4)); rows.append(cur)
for c in rows:
    v=re.sub(r'base pos \d+, ','base, ',c['v']).replace(' end of ',' end ')
    print(f"| {c['n']} | {c['M']} | 1/{c['D']} | {c['s0']} | {c['V']} | {'all' if c['mode']!='sample' else 'sampled'} | {c['c']} (r={c['cr']}) | {c['cp']} | {c['r']} | {v} |")
