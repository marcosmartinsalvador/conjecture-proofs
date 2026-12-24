"""Nights for a group of 48 diners who share h extra diners, 1 <= h <= 24.

A line of fills.jsonl is [h, q, c, whole, alone]: 24 nights for the 48+h
diners with q tables of 4 each, then (h-1)//2 nights for the 48 diners alone
with c tables of 4 each. Two extras never meet; 48, 49, ... are the extras.
Run this file to check them and to write the Lean files Fills0.lean, ...
"""
from pathlib import Path
from collections import Counter
from lean_plans import number
import plans

HERE = Path(__file__).resolve().parent


def check(h, q, c, whole, alone):
    """Return the pairs of the group that never meet."""
    n = 48+h
    assert len(whole) == 24 and len(alone) == (h-1)//2
    met = Counter()
    for nights, size, fours in ((whole, n, q), (alone, 48, c)):
        for night in nights:
            assert sorted(map(len, night)) == [3]*((size-4*fours)//3)+[4]*fours
            assert sorted(sum(night, [])) == list(range(size))
            met.update(plans.pairs(night))
    assert max(met.values()) == 1 and all(x < 48 for x, _ in met)
    missing = [(x, y) for x in range(48) for y in range(x+1, n) if (x, y) not in met]
    assert sorted(x for p in missing for x in p) == ([] if h % 2 else list(range(48)))
    return missing


def main():
    todo = {(h, q, c) for h in range(1, 25) for r in [h % 3]
            for q, c in ((r, 0), (r+6, 6), (r+3*((48+h-4*r)//12), 12))}
    texts = {}
    for h, q, c, whole, alone in plans.read('fills'):
        missing = check(h, q, c, whole, alone)
        name = {x: i for i, x in enumerate(x for p in missing for x in p)} if h % 2 == 0 else {}
        A, B = ([hex(number([[[name.get(x, x) for x in t] for t in night]])) for night in nights]
                for nights in (whole, alone))
        todo.remove((h, q, c))
        texts[h, q, c] = (f'\ntheorem fill{h}_{c} : Fills {h} {q} {c} := fills_of [\n  ' + ',\n  '.join(A) +
                          '] [\n  '*bool(B) + ',\n  '.join(B) + ('' if B else '] [') + '] (by decide +kernel)\n')
    assert not todo
    files = 4
    for k in range(files):
        hs = range(6*k+1, 6*k+7)
        body = ''.join(t for key, t in sorted(texts.items()) if key[0] in hs)
        body += ''.join(f'\ntheorem kinds{h} : Kinds {h} := ⟨fill{h}_0,fill{h}_6,fill{h}_12⟩\n' for h in hs)
        (HERE/f'Fills{k}.lean').write_text(
            'import conjectures.oberwolfach_3_4.Large\n\n-- Written by fills.py.\nnamespace Ober\n' +
            body+'\nend Ober\n')
    print('checked', len(texts), 'groups')


if __name__ == '__main__':
    main()
