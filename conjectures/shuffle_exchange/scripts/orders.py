"""The two orders of the proof (input place v goes to output place p[v]); the same as in
OrderTwo.lean and BigSwitches.lean."""

def order_two(n, swap=True):
    """Two-way switches, n >= 4: write v = 8u + t with t < 8; p(v) = 2^(n-3) r(t) + u, where r swaps
    2 and 4, and 5 and 6. Then the outputs of inputs 1 and 3 are exchanged."""
    r = [0, 1, 4, 3, 2, 6, 5, 7]
    K = 1 << (n - 3)
    p = [r[v & 7] * K + (v >> 3) for v in range(1 << n)]
    if swap:
        p[1], p[3] = p[3], p[1]
    return p

def order_k(k, n, swap=True):
    """k-way switches, k >= 3, n >= 3: the word u b c goes to c b u if b != 0, and to pi(c) b u if
    b = 0, where pi is the cycle 0 -> 1 -> 2 -> 0. Then the outputs of 0...000 and 0...012 are exchanged."""
    Q = k ** (n - 2)
    pi = list(range(k)); pi[0], pi[1], pi[2] = 1, 2, 0
    p = []
    for v in range(k ** n):
        u, b, c = v // k // k, v // k % k, v % k
        p.append(((pi[c] if b == 0 else c) * k + b) * Q + u)
    if swap:
        p[0], p[k + 2] = p[k + 2], p[0]
    return p
