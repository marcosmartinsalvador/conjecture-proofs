"""Generate and independently check each instance of the written bounds through 150."""
from collections import Counter
import random
from construct import schedule
from check import check


def partitions(n, count, lo, hi):
    if count == 0:
        if n == 0:
            yield []
        return
    for k in range(max(lo,n-(count-1)*hi), min(hi, n//count)+1):
        for rest in partitions(n-k,count-1,k,hi):
            yield [k]+rest


def cases(n):
    yield [n]
    for count in range(2,n//23+1):
        yield from partitions(n,count,23,n)
    for k in range(1,n//32+1):
        for s in range((n-32*k)//3+1):
            if s==0:
                continue
            split = n>=44*(k+s)-8
            bound = 57+29*s
            if not split and n < bound+32*(k-1)+3*s:
                continue
            for m in range(3*s, min(n-32*k,31*s)+1):
                for a in partitions(m,s,3,31):
                    if a[0]>=23:
                        continue
                    for b in partitions(n-m,k,32,n):
                        if split or b[-1] >= bound:
                            yield a+b


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    counts = Counter()
    for n in range(3,151):
        for a in cases(n):
            check(a,schedule(a))
            counts[len(a)] += 1
    print('Through 150 by number of tables', sorted(counts.items()))
    rng = random.Random(788)
    for t in range(1,17):
        for j in range(3):
            a = [rng.randrange(32,48) for _ in range(t-1)]+[49+j]
            rng.shuffle(a)
            check(a,schedule(a))
        a = [rng.randrange(3,80) for _ in range(t)]
        a.append(max(44*(t+1)-sum(a),32))
        check(a,schedule(a))
        # Exact boundary, numerous charges and both types of end graph.
        for hosts in ([45,46,49,49], []):
            jobs = [rng.randrange(3,32) for _ in range(7)]
            total = 44*(len(hosts)+1+len(jobs))-8+t-1
            a = hosts+jobs+[total-sum(hosts)-sum(jobs)]
            check(a,schedule(a))
        for jobs in ([31]*9, [3,3]):
            # 86 accommodates both triangles. The larger host fixes the residue.
            a = jobs+[86,350+(t-sum(jobs)-86-350)%16]
            check(a,schedule(a))
        for d in (23,24,25):
            a = [d]*33+[d+(t-34*d)%16]
            check(a,schedule(a))
    print('Checked 176 more, up to 34 tables.')
