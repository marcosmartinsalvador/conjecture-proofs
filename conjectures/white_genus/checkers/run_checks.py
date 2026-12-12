#!/usr/bin/env python3
"""Check embeddings printed by the generator with two independent programs.

For each triple l >= m >= n >= 1 in the chosen range this script

  1. runs  ../generator/rotations.py l m n  as a separate process and takes the
     rotation system it prints (one cyclic list of neighbours per vertex);
  2. gives that list to check_py.py (Python) and to check_c.c (C, compiled here),
     which share no code with each other or with the generator;
  3. accepts the triple only if both say: the graph is exactly K_{l,m,n}, the faces
     close up, and V - E + F = 2 - 2W with W = ceil((l-2)(m+n-2)/4); and if the two
     agree on V, E, F and on the number of faces of each length.

Usage:
    python3 run_checks.py                 every n <= m <= 12, l = m .. m+n+3, and 100 random larger triples
    python3 run_checks.py --max-m 20      a larger grid
    python3 run_checks.py --random 0      no random triples
    python3 run_checks.py --selftest      only test the checkers themselves

Without a C compiler (cc or gcc) only the Python checker runs, and the output says so.
The script exits with status 1 if anything fails.
"""
import argparse
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
GEN = os.path.join(os.path.dirname(HERE), 'generator')
sys.path.insert(0, HERE)
import check_py  # noqa: E402

WORK = tempfile.mkdtemp(prefix='white_genus_checks_')
CBIN = os.path.join(WORK, 'check_c')
HAVE_C = False


def build_c():
    """Compile check_c.c if a C compiler is present."""
    global HAVE_C
    for cc in ('cc', 'gcc', 'clang'):
        if shutil.which(cc):
            p = subprocess.run([cc, '-O2', '-o', CBIN, os.path.join(HERE, 'check_c.c')],
                               capture_output=True, text=True)
            if p.returncode == 0:
                HAVE_C = True
                return cc
    return None


def parse_c(out):
    head, hist, errs = out.split('|')
    t = head.split()
    h = {}
    for tok in hist.split():
        k, v = tok.split(':')
        h[int(k)] = int(v)
    return dict(status=t[0], V=int(t[1]), E=int(t[2]), F=int(t[3]), Fb=int(t[4]),
                genus=int(t[6]), hist=h, errs=errs.strip())


def check_both(path, l, m, n):
    """Return (accepted, message, face-length histogram)."""
    rot = json.load(open(path))
    V, adj = check_py.tripartite(l, m, n)
    rp = check_py.check(rot, V, adj, check_py.g_target(l, m, n))
    if rp.get('E') is not None and rp['E'] != l * (m + n) + m * n:
        rp['ok'] = False
        rp['errors'].append('wrong number of edges')
    if not HAVE_C:
        return rp['ok'], '; '.join(rp['errors']), rp.get('hist', {})
    p = subprocess.run([CBIN, path, 'tri', str(l), str(m), str(n)], capture_output=True, text=True)
    out = p.stdout.strip()
    if '|' not in out:
        return False, 'C checker: ' + out, {}
    rc = parse_c(out)
    c_ok = rc['status'] == 'OK'
    if c_ok != rp['ok']:
        return False, 'the two checkers disagree: python %s, C %s' % (rp['ok'], rc['status']), {}
    if rp['ok']:
        same = (rc['V'] == rp['V'] and rc['E'] == rp['E'] and rc['F'] == rp['F']
                and rc['Fb'] == rp['F_before'] and rc['hist'] == {int(k): v for k, v in rp['hist'].items()})
        if not same:
            return False, 'the two checkers disagree on the counts', {}
    return rp['ok'], '; '.join(rp['errors']) + ' ' + rc['errs'], rp.get('hist', {})


def job(t):
    l, m, n = t
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
    p = subprocess.run([sys.executable, 'rotations.py', str(l), str(m), str(n)], cwd=GEN,
                       capture_output=True, text=True, env=env)
    if p.returncode != 0:
        tail = p.stderr.strip().splitlines()[-1] if p.stderr.strip() else 'no output'
        return t, False, 'generator failed: ' + tail, {}
    path = os.path.join(WORK, 'k_%d_%d_%d.json' % t)
    with open(path, 'w') as f:
        f.write(p.stdout)
    try:
        ok, msg, hist = check_both(path, l, m, n)
    finally:
        os.remove(path)
    return t, ok, msg.strip(), hist


def family(m, n):
    if m % 2 == 1 and n % 2 == 1:
        return 'm and n odd'
    if m % 2 == 0 and n % 2 == 1:
        return 'm even, n odd'
    if m % 2 == 0:
        return 'm and n even'
    return 'm odd, n even'


def selftest():
    """The checkers must accept a planar K_{2,1,1}, agree on random rotation systems,
    and reject three kinds of damaged input."""
    rng = random.Random(1)
    path = os.path.join(WORK, 'selftest.json')
    json.dump([[3, 1, 2], [2, 0, 3], [0, 1], [1, 0]], open(path, 'w'))
    ok, msg, _ = check_both(path, 2, 1, 1)
    assert ok, msg
    for _ in range(200):
        m = rng.randint(1, 7)
        n = rng.randint(1, m)
        l = rng.randint(m, m + 3)
        V, adj = check_py.tripartite(l, m, n)
        rot = []
        for v in range(V):
            s = sorted(adj[v])
            rng.shuffle(s)
            rot.append(s)
        json.dump(rot, open(path, 'w'))
        ok, msg, _ = check_both(path, l, m, n)
        assert 'disagree' not in msg, (l, m, n, msg)
        for kind in range(3):
            bad = [list(r) for r in rot]
            v = rng.randrange(V)
            if kind == 0 and len(bad[v]) > 1:
                bad[v][0] = bad[v][1]          # a repeated neighbour
            elif kind == 1:
                bad[v].pop()                   # a missing neighbour
            else:
                bad[v].append(v)               # a neighbour that is not one
            json.dump(bad, open(path, 'w'))
            ok2, msg2, _ = check_both(path, l, m, n)
            assert not ok2, (kind, l, m, n)
    os.remove(path)
    print('Self-test passed: planar K_{2,1,1} accepted, 200 random rotation systems treated alike, '
          '600 damaged ones rejected.')


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--max-m', type=int, default=12)
    ap.add_argument('--random', type=int, default=100)
    ap.add_argument('--jobs', type=int, default=os.cpu_count() or 1)
    ap.add_argument('--selftest', action='store_true')
    a = ap.parse_args()

    cc = build_c()
    print('Checkers: check_py.py' + (' and check_c.c (compiled with %s)' % cc if cc else
                                    ' only (no C compiler found)'))
    selftest()
    if a.selftest:
        return 0

    triples = [(l, m, n) for m in range(1, a.max_m + 1) for n in range(1, m + 1)
               for l in range(m, m + n + 4)]
    grid = len(triples)
    rng = random.Random(20261212)
    seen = set(triples)
    while len(triples) < grid + a.random:
        m = rng.randint(a.max_m + 1, 60)
        n = rng.randint(1, m)
        l = rng.randint(m, m + n + 4)
        if (l, m, n) not in seen:
            seen.add((l, m, n))
            triples.append((l, m, n))

    t0 = time.time()
    with Pool(a.jobs) as pool:
        results = pool.map(job, triples, chunksize=8)
    bad = [(t, msg) for t, ok, msg, _ in results if not ok]
    by = {}
    longest = {}
    for (l, m, n), ok, msg, hist in results:
        f = family(m, n)
        by.setdefault(f, [0, 0])
        by[f][0] += 1
        by[f][1] += ok
        if ok:
            longest[f] = max(longest.get(f, 0), max(int(k) for k in hist))
    print('Grid: every 1 <= n <= m <= %d with l = m .. m+n+3 (%d triples); random: %d triples with m <= 60.'
          % (a.max_m, grid, len(triples) - grid))
    for f in sorted(by):
        print('  %-14s %5d checked, %5d accepted, longest face %d' % (f, by[f][0], by[f][1], longest.get(f, 0)))
    for t, msg in bad[:20]:
        print('  FAILED K_{%d,%d,%d}: %s' % (t + (msg,)))
    print('%d embeddings checked, %d accepted, %d failed (%.0f s).'
          % (len(results), len(results) - len(bad), len(bad), time.time() - t0))
    return 1 if bad else 0


if __name__ == '__main__':
    try:
        code = main()
    finally:
        shutil.rmtree(WORK, ignore_errors=True)
    sys.exit(code)
