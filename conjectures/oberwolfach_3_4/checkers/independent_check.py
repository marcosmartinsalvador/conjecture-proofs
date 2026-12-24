"""Reviewer's test of the 1,598 plans in plans.jsonl.

    python3 independent_check.py

`bad` is the definition of the source (Traetta, arXiv:2306.12713, page 1) with one bit for each
unordered pair, and `lean_op` is a line-by-line copy of Statement.lean. Both are those of
the file of the same name for `oberwolfach_full`, written by another session for another program.
Every plan must pass the first test. On 200 plans and 1,000 damaged ones both tests must agree.
"""
import multiprocessing as mp
import random
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE.parent))
import plans  # noqa: E402

code = (ROOT/'oberwolfach_full'/HERE.name/'independent_check.py').read_text()
ns = {}
exec("import random\n" + code[code.index('def bad('):code.index('def cut(')] +
     code[code.index('def path('):code.index('def mirror(')], ns)
bad, lean_op, in_order, partner = (ns[k] for k in ('bad', 'lean_op', 'in_order', 'partner'))
table = {(r[0], r[1]): r for r in plans.read()}


def one(key):
    n, a = key
    return bad([3]*a+[4]*((n-3*a)//4), plans.expand(table[key], table))


def mirror():
    rng, hurt = random.Random(34), 0
    for n, a in rng.sample(sorted(k for k in table if 7 <= k[0] <= 100), 200):
        sizes = [3]*a+[4]*((n-3*a)//4)
        days = [in_order(sizes, t) for t in plans.expand(table[n, a], table)]
        assert bad(sizes, days) is None and lean_op(sizes, days, partner(n, days))
        x, y = rng.sample(range(n), 2)
        swap = [[c[:] for c in t] for t in days]
        swap[0] = [[y if v == x else x if v == y else v for v in c] for c in swap[0]]
        twice = [[c[:] for c in t] for t in days]
        twice[0][0][0] = twice[0][0][1]
        for other in (swap, twice, days[1:], days+days[:1], days[1:2]+days[1:]):
            assert (bad(sizes, other) is None) == lean_op(sizes, other, partner(n, other)), sizes
            hurt += 1
    print('200 correct plans accepted by both tests;', hurt, 'damaged ones judged the same by both')


if __name__ == '__main__':
    mirror()
    keys = sorted(table)
    with mp.Pool(2) as pool:
        wrong = [k for k, w in zip(keys, pool.map(one, keys, 20)) if w]
    print(len(keys), 'plans, 3 to', max(k[0] for k in keys), 'people; wrong:', wrong)
