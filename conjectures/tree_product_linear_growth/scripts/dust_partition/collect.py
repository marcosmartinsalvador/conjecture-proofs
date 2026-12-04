"""Aggregate out/*.txt from run_all.sh into totals."""
import glob, re, collections
tot = collections.defaultdict(lambda: [0, 0])
inst = []
viol = []
for fn in sorted(glob.glob("out/n*.txt")):
    txt = open(fn).read().splitlines()
    head = [l for l in txt if l.startswith(("instance", "G1", "G2", "G3", "Lemma1"))]
    tps = [l for l in txt if l.startswith("TP ")]
    Ks = [float(l.split("K=")[1]) for l in tps]
    gs = [int(re.search(r"g=\s*(\d+)", l).group(1)) for l in tps]
    hs = [float(re.search(r"h=\s*([\d.]+)", l).group(1)) for l in tps]
    inst.append((fn, head, len(tps), min(gs) if gs else None, max(gs) if gs else None,
                 max(hs) if hs else None, min(Ks) if Ks else None, max(Ks) if Ks else None))
    for l in txt:
        m = re.match(r"CHECK (\S+)\s+tested=\s*(\d+) violations=(\d+)", l)
        if m:
            tot[m.group(1)][0] += int(m.group(2)); tot[m.group(1)][1] += int(m.group(3))
        for k in ("G1", "G2", "G3"):
            m = re.match(k + r" tested=(\d+) viol=(\d+)", l)
            if m:
                tot[k][0] += int(m.group(1)); tot[k][1] += int(m.group(2))
        if "VIOLATION" in l or "INVALID" in l: viol.append((fn, l))
for x in inst:
    print(x[0], "| partitions", x[2], "| g", x[3], "-", x[4], "| h max", x[5], "| K", x[6], "-", x[7])
    for h in x[1]: print("    ", h)
for k, (a, b) in tot.items(): print("TOTAL %-8s tested=%d violations=%d" % (k, a, b))
print("violation lines:", len(viol))
for v in viol[:50]: print(v)
