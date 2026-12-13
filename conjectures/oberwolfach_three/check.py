"""Check only the seating plans. No assumptions about the construction."""


def check(sizes, nights):
    n = sum(sizes)
    want = sorted(sizes)
    diners = set(range(n))
    met = [set() for _ in range(n)]
    count = 0
    for tables in nights:
        count += 1
        assert sorted(map(len, tables)) == want
        assert set().union(*tables) == diners
        for t in tables:
            for i, x in enumerate(t):
                y = t[i - 1]
                assert y not in met[x], (sizes, count, x, y)
                met[x].add(y)
                met[y].add(x)
    assert count == (n - 1) // 2
    assert all(len(s) == 2 * count for s in met)
