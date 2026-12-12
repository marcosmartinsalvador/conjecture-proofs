#!/usr/bin/env python3
"""Arithmetic check (no graphs) of the internal claims of ../PROOF.md, Sections 1, 3, 4, 5,
for all k in [KMIN, KMAX] and all a with 2 <= a <= 2k-2.
Written from the text of PROOF.md only.

Notation: d = 2k-2, T = 2kd, b = T // a, s = T - a b, N = 2k + b.
Blocks [jd, (j+1)d), parts [xb, (x+1)b) (last part [(a-1)b, T)).
Usage: python3 lemma_check.py [KMIN KMAX] [--procs P]
"""
import sys
import time
from collections import defaultdict
from multiprocessing import Pool


def circ_inter(s1, l1, s2, l2, N):
    """Columns common to circular intervals [s1, s1+l1) and [s2, s2+l2) mod N (l1, l2 < N)."""
    out = []
    for t in range(l2):
        c = (s2 + t) % N
        if (c - s1) % N < l1:
            out.append(c)
    return out


def check_k(k):
    R = defaultdict(lambda: [0, 0])   # claim -> [tested, failed]
    fails = []

    def rec(name, ok, a, extra=''):
        R[name][0] += 1
        if not ok:
            R[name][1] += 1
            if len(fails) < 50:
                fails.append((k, a, name, extra))

    d = 2 * k - 2
    T = 2 * k * d
    for a in range(2, 2 * k - 1):
        b = T // a
        s = T - a * b
        N = 2 * k + b
        odd = b % 2 == 1
        # ---- Section 1
        rec('S1: b >= 2k', b >= 2 * k, a)
        rec('S1: 0 <= s < a', 0 <= s < a, a)
        # ---- layer table
        if odd:
            blayer = [None] * (2 * k)
            blayer[0] = blayer[2 * k - 1] = 0
            for i in range(1, k):
                blayer[i] = i
                blayer[i + k - 1] = i
        else:
            blayer = [j if j < k else j - k for j in range(2 * k)]
        rec('S3: table pairs blocks', sorted(blayer) == sorted(list(range(k)) * 2), a)
        # changed order of layer zero: position of column c
        def cpos(c):
            if 1 <= c <= N - 2:
                return c - 1
            return N - 2 if c == 0 else N - 1

        def consec_changed(u, v):
            return (cpos(u) - cpos(v)) % N in (1, N - 1)

        def nlost(p, h):
            """number of usual pairs (p+2t, p+2t+1), 0<=t<h/2, NOT consecutive in changed order"""
            cnt = 0
            for target in (0, N - 2):     # the pairs (0,1) and (N-2,N-1) are the usual gaps lost
                o = (target - p) % N
                if o % 2 == 0 and o < h:
                    cnt += 1
            return cnt

        if odd:
            rec('S3 odd: a >= 5', a >= 5, a)
            rec('S3 odd: k >= 4', k >= 4, a)
            # lost-gap note
            lost3 = [not consec_changed(u, v) for (u, v) in ((N - 1, 0), (0, 1), (N - 2, N - 1))]
            rec('S5 note: (N-1,0) still consecutive in changed order', lost3 == [False, True, True], a,
                str(lost3))
        rows = []
        for x in range(a):
            lo = x * b
            hi = (x + 1) * b if x < a - 1 else T
            jlo, jhi = lo // d, (hi - 1) // d
            nt = jhi - jlo + 1
            hs = (jlo + 1) * d - lo if lo % d else 0
            he = hi - jhi * d if hi % d else 0
            nwhole = nt - (hs > 0) - (he > 0)
            lays = [blayer[j] for j in range(jlo, jhi + 1)]
            rec('S3: blocks of a part in distinct layers', len(set(lays)) == nt, a, f"x={x}")
            M = k - nt
            c = 1 if (odd and x % 2 == 0) else 0
            consumed = (hs + 2 if hs else 0) + nwhole * (d + 2) + 2 * M + (he + 2 if he else 0)
            want = N + s if x == a - 1 else N
            rec('S4: walk consumes N (N+s last)', consumed == want, a, f"x={x}")
            if x == a - 1:
                rec('S4: last part has no ending piece', he == 0, a)
            if odd:
                rec('S3 odd: part touches <= k-2 blocks', nt <= k - 2, a, f"x={x} nt={nt}")
                rec('S3 odd: part misses >= 2 layers', M >= 2, a, f"x={x}")
            wstart = c + (hs + 2 if hs else 0)
            q = wstart + nwhole * (d + 2)           # first pair column
            endstart = q + 2 * M                    # ending piece interval start
            wholes = list(range(jlo + (hs > 0), jhi + 1 - (he > 0)))
            if x == a - 1:
                wholes = wholes[::-1]
            rows.append(dict(c=c, hs=hs, he=he, M=M, q=q % N, endstart=endstart % N,
                             wholes=[(j, (wstart + t * (d + 2)) % N) for t, j in enumerate(wholes)],
                             jlo=jlo, jhi=jhi, lays=lays))
        if odd:
            r0, rl = rows[0], rows[a - 1]
            rec('S3 odd: block 0 whole block of X_0', r0['hs'] == 0 and r0['jlo'] == 0
                and (len(r0['wholes']) > 0 and r0['wholes'][0][0] == 0), a)
            rec('S3 odd: block 2k-1 whole block of X_{a-1}', rl['he'] == 0 and rl['jhi'] == 2 * k - 1, a)
            # intervals of layer zero inside columns 1..N-2 (no wrap)
            ok = True
            for r, j in ((r0, 0), (rl, 2 * k - 1)):
                st = [p for jj, p in r['wholes'] if jj == j][0]
                ok &= (1 <= st and st + d + 1 <= N - 2)
            rec('S4 odd: layer-zero intervals inside 1..N-2', ok, a)
            # extra rows needing a pair in layer zero
            for x in range(a):
                misses0 = 0 not in rows[x]['lays']
                rec('S5 odd: rows missing layer 0 are exactly X_1..X_{a-2}',
                    misses0 == (0 < x < a - 1), a, f"x={x}")
                if 0 < x < a - 1:
                    r = rows[x]
                    rec('S5 odd: middle row has >= 2 pairs', r['M'] >= 2, a, f"x={x}")
                    rec('S5 odd: middle row pairs avoid column 0', (0 - r['q']) % N >= 2 * r['M'], a,
                        f"x={x}")
                    rec('S5 odd: middle row has pair consecutive in changed order',
                        r['M'] - nlost(r['q'], 2 * r['M']) >= 1, a, f"x={x}")
        # ---- hubs: intervals per block
        hub_ivs = defaultdict(list)   # j -> list of (start, length, kind, x)
        for x, r in enumerate(rows):
            if r['hs']:
                hub_ivs[r['jlo']].append((r['c'] % N, r['hs'] + 2, 'start', x))
            for j, p in r['wholes']:
                hub_ivs[j].append((p, d + 2, 'whole', x))
            if r['he']:
                hub_ivs[r['jhi']].append((r['endstart'], r['he'] + 2, 'end', x))
        for j in range(2 * k):
            ivs = hub_ivs[j]
            rec('S3: block has 1 or 2 intervals, interiors sum d',
                len(ivs) in (1, 2) and sum(l - 2 for _, l, _, _ in ivs) == d, a, f"j={j}")
            need0 = odd and blayer[j] != 0
            if len(ivs) == 1:
                p, l, kind, x = ivs[0]
                rec('S5: hub has k-1 pairs covering missed columns', (l - 2) % 2 == 0 and (l - 2) // 2 == k - 1, a)
                if need0:
                    rec('S5 odd: hub needing layer-0 pair has one (changed order)',
                        (k - 1) - nlost((p + 1) % N, d) >= 1, a, f"j={j}")
                continue
            (e,) = [iv for iv in ivs if iv[2] == 'end']
            (st,) = [iv for iv in ivs if iv[2] == 'start']
            x = st[3]
            rec('S4: split block pieces from X_{x-1}, X_x', e[3] == x - 1, a, f"j={j}")
            s1, l1 = e[0], e[1]
            s2, l2 = st[0], st[1]
            h, h2 = l1 - 2, l2 - 2
            first_last = (s1 + l1 - 1) % N
            second_first = s2
            if not odd:
                want = (N - 1, 0, 0)
            elif x % 2 == 0:
                want = (N - 1, 1, 0)
            else:
                want = (0, 0, 1)
            rec('S4: split table last/first columns', (first_last, second_first) == want[:2], a,
                f"j={j} x={x} got {(first_last, second_first)} want {want[:2]}")
            rec('S4: split table parities', h % 2 == want[2] and h2 % 2 == want[2], a, f"j={j}")
            rec('S4: h == xb mod d', h % d == (x * b) % d, a, f"j={j}")
            inter = circ_inter(s1, l1, s2, l2, N)
            rec('S4: split intervals overlap only in stated column',
                inter == ([0] if want[2] else []), a, f"j={j} inter={inter}")
            # pairs
            if h % 2 == 1:
                rem = ((s1 + l1 - 2) % N, (s2 + 1) % N)
                rec('S5: odd split removes N-1 and 1', rem == (N - 1, 1), a, f"j={j} rem={rem}")
                rec('S5: special pair consecutive in changed order', consec_changed(*rem), a)
                rec('S5: special pair goes to a layer the hub misses (layer 0 not its own)',
                    blayer[j] != 0, a)
                npairs = 1 + (h - 1) // 2 + (h2 - 1) // 2
            else:
                npairs = h // 2 + h2 // 2
                if need0:
                    nl = nlost((s1 + 1) % N, h) + nlost((s2 + 1) % N, h2)
                    rec('S5 odd: hub needing layer-0 pair has one (changed order)',
                        npairs - nl >= 1, a, f"j={j}")
            rec('S5: hub has k-1 pairs covering missed columns', npairs == k - 1 and h + h2 == d, a)
    return dict(R), fails


def main():
    argv = sys.argv[1:]
    procs = 4
    if '--procs' in argv:
        i = argv.index('--procs')
        procs = int(argv[i + 1])
        argv = argv[:i] + argv[i + 2:]
    kmin, kmax = (int(argv[0]), int(argv[1])) if len(argv) >= 2 else (2, 400)
    t0 = time.time()
    tot = defaultdict(lambda: [0, 0])
    allfails = []
    ks = list(range(kmax, kmin - 1, -1))
    with Pool(procs) as pool:
        for R, fails in pool.imap_unordered(check_k, ks):
            for name, (t, f) in R.items():
                tot[name][0] += t
                tot[name][1] += f
            allfails += fails
    print(f"lemma_check k={kmin}..{kmax}, all 2<=a<=2k-2; time {time.time()-t0:.1f}s")
    print(f"{'tested':>10} {'failed':>7}  claim")
    for name in sorted(tot):
        t, f = tot[name]
        print(f"{t:>10} {f:>7}  {name}")
    print(f"TOTAL failures: {sum(f for _, f in tot.values())}")
    for f in sorted(allfails)[:50]:
        print("FAIL", f)


if __name__ == '__main__':
    main()
