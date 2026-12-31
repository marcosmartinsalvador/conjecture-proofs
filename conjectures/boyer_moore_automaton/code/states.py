"""Build the Boyer-Moore automaton of a pattern, straight from its definition, and count the states.

A state is a set of known places of the window, kept as a bit mask. Place 0 is the left end.
Usage: python3 states.py        (about a minute; needs nothing but Python)
"""
from itertools import product


def automaton(p, letters, limit=10**7):
    """All states that can be reached from "nothing is known"."""
    m = len(p)
    full = (1 << m) - 1
    where = {c: sum(1 << i for i in range(m) if p[i] == c) for c in letters}

    def move(known, i, x):
        """The pattern moves by the least s >= 1 that agrees with the known letters."""
        for s in range(1, m + 1):
            ok = i < s or p[i - s] == x
            if ok:
                for c in letters:                       # known c at place a needs p[a - s] == c
                    if ((known & where[c]) >> s) & ~where[c]:
                        ok = False
                        break
            if ok:
                return (known | 1 << i) >> s

    seen, todo = {0}, [0]
    while todo:
        known = todo.pop()
        i = (full & ~known).bit_length() - 1             # rightmost unknown place
        for x in letters:
            if x == p[i] and known | 1 << i != full:
                new = known | 1 << i
            else:
                new = move(known, i, x)
            if new not in seen:
                seen.add(new)
                todo.append(new)
                if len(seen) > limit:
                    raise MemoryError
    return seen


def family(k, T):
    """The pattern of the proof: T >= 16 k + 17, length T + 8."""
    b = {0, 1, 3, 4, 5, 6, 12 + 8 * k, 13 + 8 * k, T, T + 1, T + 3}
    for j in range(k):
        b |= {11 + 8 * j, 12 + 8 * j, 13 + 8 * j}
    return "".join("b" if T + 7 - i in b else "a" for i in range(T + 8))


if __name__ == "__main__":
    n = len(automaton("abacbaba", "abc"))
    print("abacbaba:", n, "states (Knuth, Morris and Pratt say 41)")
    assert n == 41
    for m in range(1, 9):
        p = "abcdefgh"[:m]
        assert len(automaton(p, p + "z")) == m * (m + 1) // 2
    print("m different letters: m(m+1)/2 states for m <= 8, as they say")

    print("largest automaton for two letters:")
    for m in range(2, 13):
        n, p = max((len(automaton(p, "ab")), "".join(p)) for p in product("ab", repeat=m))
        print(f"  m = {m:2}: {n:4} states, for example {p}")

    print("the family of the proof:")
    for k, T in ((0, 17), (1, 33)):
        p = family(k, T)
        states = automaton(p, "ab")
        words = {tuple(s >> 10 + 8 * j & 1 for j in range(k + 1)) for s in states}
        print(f"  k = {k}, m = {T + 8}: {len(states)} states, all {2 ** (k + 1)} words in the slots:",
              len(words) == 2 ** (k + 1))
