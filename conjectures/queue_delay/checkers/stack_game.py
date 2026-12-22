#!/usr/bin/env python3
"""Small runs of the stack of blocks of PROOF.md, sections 4 and 5 (review program).

A "writer" keeps a family F of histories (sets of rows). In each move one new row arrives,
and the writer adds up to m new histories, each an old history with the new row added; one
of them contains every live row. Then the blocks are updated as in section 4, with a sample
found by tossing coins until the total weight does not grow. After every move the program
checks, for every history of the family,

  * the accounting inequality (*) of section 5, with the tests chosen as in its proof,
  * at most three blocks per level, fewer than 32*D^3 live rows, total weight at most the
    sum of the sizes of F so far,

and at the end that every history containing all live rows has at least 2^D/2 rows. For
such small D a sample of 8*D^2 rows loses nothing, so the same checks (but the last) are
also run with much shorter packets, where many rows are lost: (*) holds for every length.
Integers and floating point (only the scores are floating point). Standard library only.
"""
from math import exp
from random import Random


def hits(packet, history):
    return sum(1 for x in packet if history >> x & 1)


def rows(blocks):
    s = 0
    for b in blocks:
        for x in b["p"]:
            s |= 1 << x
    return s


def weight(tests):
    return sum(exp(z) for _, z in tests)


def run(D, m, seed, N=None):
    rng = Random(seed)
    full = N is None
    L, N = 2**D, N or 8 * D * D
    F = {0}
    stack = []                       # newest block first
    choice = {0: []}                 # history -> one test (B, z) for every block
    total_added = tries = 0
    for s in range(L):
        live = rows(stack)
        covering = min((A for A in F if A & live == live), key=lambda A: A.bit_count())
        base = {covering, *rng.sample(sorted(F), min(len(F), m - 1))}
        new = {}
        for A in F:                  # an old history misses the new row
            new[A] = [(A, 0.0), *choice[A]]
        for B in base:               # a new one agrees with its parent on the old rows
            A = B | 1 << s
            new[A] = [(A, 0.0), *choice[B]]
        F, choice = set(new), new
        stack.insert(0, {"h": 0, "p": [s] * N, "tests": [(A, 0.0) for A in sorted(F)]})
        total_added += len(F)
        i = 0
        while len(stack) >= i + 4 and stack[i]["h"] == stack[i + 3]["h"]:
            a, b, c, d = stack[i:i + 4]
            old = weight(a["tests"]) + weight(b["tests"])
            while True:
                tries += 1
                q = [x if rng.getrandbits(1) else y for x, y in zip(c["p"], d["p"])]
                def delta(A):
                    return (2 * hits(q, A) - hits(c["p"], A) - hits(d["p"], A)) / (2 * D) - 1
                ta = [(A, z + delta(A)) for A, z in a["tests"]]
                tb = [(A, z + delta(A)) for A, z in b["tests"]]
                if weight(ta) + weight(tb) <= old:
                    break
            for A in F:
                t = choice[A]
                (Ba, za), (Bb, zb), tc, td = t[i:i + 4]
                assert abs(delta(Ba) - delta(A)) < 1e-9 and abs(delta(Bb) - delta(A)) < 1e-9
                best = max(tc, td, key=lambda e: e[1])
                choice[A] = t[:i] + [(Ba, za + delta(Ba)), (Bb, zb + delta(Bb)), best] + t[i + 4:]
            stack[i:i + 4] = [{**a, "tests": ta}, {**b, "tests": tb},
                              {"h": c["h"] + 1, "p": q, "tests": c["tests"] + d["tests"]}]
            i += 2
        # checks after the move
        levels = [b["h"] for b in stack]
        assert levels == sorted(levels) and all(levels.count(h) <= 3 for h in levels)
        assert sum(2**h for h in levels) == s + 1
        assert rows(stack).bit_count() < 32 * D**3
        assert sum(weight(b["tests"]) for b in stack) <= total_added + 1e-6
        for A in F:
            left = 0.0
            for j, (b, (B, z)) in enumerate(zip(stack, choice[A], strict=True)):
                older = rows(stack[j + 1:])
                assert A & older == B & older
                assert any(B == B2 and abs(z - z2) < 1e-9 for B2, z2 in b["tests"])
                left += 2**b["h"] * (hits(b["p"], A) - D * (b["h"] + z))
            assert left <= N * A.bit_count() + 1e-6
    live = rows(stack)
    cover = min(A.bit_count() for A in F if A & live == live)
    if full:
        assert total_added <= 8**D
        assert 2 * cover >= L
    return cover, live.bit_count(), len(F), tries


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    for D, m, seeds, N in ((1, 2, 20, None), (2, 3, 20, None), (3, 4, 12, None),
                           (4, 4, 6, None), (5, 3, 2, None),
                           (4, 4, 20, 2), (5, 4, 20, 2), (6, 4, 10, 1), (6, 4, 10, 3)):
        out = [run(D, m, 1000 * D + s, N) for s in range(seeds)]
        print(f"D = {D}, packets of {N or 8 * D * D}: {seeds} runs, all checks passed; of "
              f"{2**D} rows {min(o[1] for o in out)} to {max(o[1] for o in out)} live at the "
              f"end; shortest history containing them: {min(o[0] for o in out)}"
              + ("" if N else f" (at least {2**D // 2} proved)"))
