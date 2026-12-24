"""Seating plans for at most 192 people, one line of plans.jsonl for each.

A line is [n, a, M, type, ...], where a is the number of tables of 3.
  A, C, F  rows of length M, every row turned M times: one night with two rows
           (A: one fixed diner, C: two), or two nights with four rows (F)
  O, E     one row of length 2M, turned M times; one or two fixed diners
  K        two rows of length M and three fixed diners, plus one night that
           stays the same under the turn
  X        three groups of M diners: M nights that only mix the groups, then
           a plan for M people in each group (b1, b2, b3 tables of 4)
  Y        M groups of 24 diners and h extra diners, built from blocks.json: the
           groups follow a Kirkman frame, group i takes its nights from the
           block with c_i tables of 4, and the last group with the extras has a
           whole plan with e tables of 4
  S        every night written out
Run this file to check all plans by brute force. `python3 plans.py 3 5` prints the plan for
3 tables of 3 and 5 tables of 4, one night per line.
"""
from collections import Counter
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent


def read(name='plans'):
    with (HERE/(name+'.jsonl')).open() as f:
        return [json.loads(line) for line in f]


def turn(night, moving, M, t):
    return [[x//M*M+(x % M+t) % M if x < moving else x for x in c] for c in night]


def frame_plan(u, h, b, kinds, e, table):
    """A plan for 24*u+h diners; x < 24*u is seat x%24 of group x//24."""
    blocks = json.loads((HERE/'blocks.json').read_text())
    last = expand(table[24+h, (24+h-4*e)//3], table)
    local = {c: (q, whole, alone) for k, q, c, whole, alone in blocks['groups'] if k == h}
    fill = [local[c] for c in kinds]+[(e, last[:12], last[12:])]

    def seat(i, x):
        return 24*i+x if x < 24 else 24*u+x-24
    nights = []
    for i in range(u):
        q, whole, _ = fill[i]
        units = (b-q)//3
        for k, triples in enumerate(blocks['frames'][str(u)][i]):
            assert 0 <= units <= len(triples) and 3*units+q == b
            for t in range(4):
                night = [[seat(i, x) for x in c] for c in whole[4*k+t]]
                for j, block in enumerate(triples):
                    for c in blocks['cells'][j < units][t]:
                        night.append([24*block[p][0]+4*block[p][1]+x for p, x in c])
                nights.append(night)
    for k in range((h-1)//2):
        nights.append([[seat(i, x) for x in c] for i in range(u) for c in fill[i][2][k]])
    return nights


def expand(r, table):
    """All nights of a plan."""
    n, a, M, kind, *data = r
    if kind == 'S':
        return data[0]
    if kind == 'Y':
        return frame_plan(M, n-24*M, (n-3*a)//4, *data, table)
    if kind == 'K':
        local = [[2*M, 2*M+1, 2*M+2]]
        local += [[s*M+x+i*M//3 for i in range(3)] for s in (0, 1) for x in range(M//3)]
        return [local]+[turn(data[0], 2*M, M, t) for t in range(M)]
    if kind == 'X':
        parts = [expand(table[M, (M-4*b)//3], table) for b in data[1]]
        inside = []
        for k in range((M-1)//2):
            inside.append([[i*M+x for x in c] for i in range(3) for c in parts[i][k]])
        return [turn(data[0], n, M, t) for t in range(M)]+inside
    moving, row = {'A': (2*M, M), 'C': (2*M, M), 'F': (4*M, M), 'O': (2*M, 2*M), 'E': (2*M, 2*M)}[kind]
    return [turn(night, moving, row, t) for night in data for t in range(M)]


def pairs(night):
    for c in night:
        for i in range(len(c)):
            yield tuple(sorted((c[i-1], c[i])))


def check(n, a, nights):
    """Return the pairs that never meet."""
    b = (n-3*a)//4
    assert 3*a+4*b == n and len(nights) == (n-1)//2
    met = Counter()
    for night in nights:
        assert sorted(map(len, night)) == [3]*a+[4]*b
        assert sorted(sum(night, [])) == list(range(n))
        met.update(pairs(night))
    assert max(met.values()) == 1
    missing = [(x, y) for x in range(n) for y in range(x+1, n) if (x, y) not in met]
    ends = sorted(x for p in missing for x in p)
    assert ends == ([] if n % 2 else list(range(n)))
    return missing


if __name__ == '__main__':
    table = {(r[0], r[1]): r for r in read()}
    if len(sys.argv) == 3:
        a, b = map(int, sys.argv[1:])
        for night in expand(table[3*a+4*b, a], table):
            print(*sorted(night, key=len))
        sys.exit()
    for (n, a), r in sorted(table.items()):
        check(n, a, expand(r, table))
    want = {(n, a) for n in range(3, 193) for a in range(n//3+1) if (n-3*a) % 4 == 0}
    print('checked', len(table), 'plans; without a plan here:', sorted(want-set(table)))
