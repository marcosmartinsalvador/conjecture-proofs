"""Review check (written by the reviewing session, not by the author).

Runs the author's generator on every admissible triple of an interval of orders and
tests each schedule with `textbook_op` of statement_mirror.py: a test written from
the definition in the source paper, which shares no code with the author's check.py.

    python3 review/independent_sweep.py LO HI [PROCESSES]
"""
import sys
from multiprocessing import Pool
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from statement_mirror import schedule, textbook_op, triples


def one(t):
    a, b, c = t
    return textbook_op(a, b, c, schedule(t))


def main():
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    procs = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    with Pool(procs) as pool:
        for n in range(lo, hi + 1):
            cases = list(triples(n))
            ok = pool.map(one, cases, chunksize=16)
            bad = [t for t, good in zip(cases, ok) if not good]
            print(f"order {n}: {len(cases)} triples, {len(bad)} failures {bad[:5]}", flush=True)


if __name__ == "__main__":
    main()
