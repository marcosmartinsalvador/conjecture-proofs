"""Uniformity of an affine inventory in Z/(scale*T+c), for all T > excluded."""
from collections import Counter
from math import gcd


def complete(group, scale, c, excluded, shift):
    """(s,b,v) contributes s*T+b+v*j, with 0 <= j < T-excluded.

    A zero speed represents one singleton instead. Test invariance under
    adding shift by cancelling the common interior of each progression.
    """
    assert shift > 0 and scale > 0
    assert min(c,excluded) >= 0
    boundary = Counter()

    def add(s,b,value):
        q,s = divmod(s,scale)
        boundary[s,b-q*c] += value

    for s,b,v in group:
        if v == 0:
            add(s,b,1)
            add(s,b+shift,-1)
            continue
        if v < 0:
            s,b,v = s+v,b-v*(excluded+1),-v
        assert shift % v == 0
        for j in range(shift//v):
            add(s,b+j*v,1)
            add(s+v,b+(j-excluded)*v,-1)
    assert not any(boundary.values())

    # Orbits of the shift are exactly residue classes modulo d.
    # Each count is affine on every T residue modulo shift.
    for T in range(excluded+1,excluded+1+2*shift):
        d = gcd(shift,scale*T+c)
        cnt = Counter((s*T+b+v*j)%d for s,b,v in group
                      for j in range(T-excluded if v else 1))
        assert all(cnt[r] == (scale*T+c)//d for r in range(d))
