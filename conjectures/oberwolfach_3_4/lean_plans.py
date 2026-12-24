"""Write the plans for at most 192 people as Lean files (see Rows.lean)."""
from pathlib import Path
import sys
import plans

HERE = Path(__file__).resolve().parent
FILES = 9
LAST = int(sys.argv[1]) if len(sys.argv) > 1 else 192
HEAD = 'import conjectures.oberwolfach_3_4.Rows\n\n-- Written by lean_plans.py.\nnamespace Ober\n'


def number(nights):
    """Eight bits for each diner, tables of 3 first."""
    seats = [x for night in nights for c in sorted(night, key=len) for x in c]
    return int.from_bytes(bytes(seats), 'little')


def entry(r, table):
    n, a, M, kind, *data = r
    code = {'A': 0, 'C': 0, 'O': 1, 'E': 1, 'F': 2}.get(kind, 3)
    if code < 3:
        return 4*number(data)+code
    nights = plans.expand(r, table)
    if n % 2 == 0:
        name = {x: i for i, x in enumerate(x for p in plans.check(n, a, nights) for x in p)}
        nights = [[[name[x] for x in c] for c in night] for night in nights]
    return 4*number(nights)+code


def main():
    table = {(r[0], r[1]): r for r in plans.read()}
    texts = []
    for n in range(7, LAST+1):
        if n == 12:
            continue
        row = [entry(table[n, (n-4*b)//3], table) for b in range(n % 3, n//4+1, 3)]
        body = ',\n  '.join(hex(e) for e in row)
        texts.append((n, f'\ntheorem solved{n} : Solved {n} := solved_of [\n  {body}] (by decide +kernel)\n'))
    share = sum(len(t) for _, t in texts)/FILES
    parts, size = [[]], 0
    for n, t in texts:
        if size > share:
            parts.append([])
            size = 0
        parts[-1].append((n, t))
        size += len(t)
    for k, part in enumerate(parts):
        lo, hi = part[0][0], part[-1][0]
        cases = ',\n    '.join('absurd rfl h' if n == 12 else f'solved{n}' for n in range(lo, hi+1))
        (HERE/f'Plans{k}.lean').write_text(
            HEAD+''.join(t for _, t in part) +
            f'\ntheorem plans{k} (n : ℕ) (lo : {lo} ≤ n) (hi : n ≤ {hi}) (h : n ≠ 12) : Solved n := by\n'
            f'  interval_cases n\n  exacts [{cases}]\n\nend Ober\n')
        print(k, lo, hi)
    single = ''.join(
        f'\ntheorem plan{n} : OP (tables {a} {b}) :=\n'
        f'  entry_sound (n:={n}) (e:={hex(entry(table[n, a], table))}) rfl (by decide +kernel)\n'
        for n, a, b in ((3, 1, 0), (4, 0, 1), (12, 0, 3)))
    split = ''.join(f'  by_cases h{k} : n ≤ {p[-1][0]}\n  · exact plans{k} n (by omega) h{k} h\n'
                    for k, p in enumerate(parts[:-1]))
    last = len(parts)-1
    (HERE/'AllPlans.lean').write_text(
        ''.join(f'import conjectures.oberwolfach_3_4.Plans{k}\n' for k in range(len(parts))) +
        '\n-- Written by lean_plans.py.\nnamespace Ober\n' + single +
        '\ntheorem all_plans (n : ℕ) (lo : 7 ≤ n) (hi : n ≤ 192) (h : n ≠ 12) : Solved n := by\n' +
        split + f'  exact plans{last} n (by omega) hi h\n\nend Ober\n')


if __name__ == '__main__':
    main()
