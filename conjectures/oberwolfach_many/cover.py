"""Finite cover of the unbounded region by translated growth cones."""
from collections import Counter
from functools import lru_cache
from itertools import product

from four import PERMS, STEPS, allocate, permute, select
from verify import GROWTH

# Each row gives the primitive rays and their strides. All coefficients
# range independently over the nonnegative integers before subdivision.
SECTORS = (
    (((1,1,2,2), (0,1,1,1), (0,0,1,1), (0,0,0,1)), (8,16,16,16)),
    (((1,1,2,2), (0,1,1,1), (1,2,2,2), (0,0,0,1)), (8,16,16,16)),
    (((1,1,1,1), (1,2,2,2), (1,1,2,2), (0,0,0,1)), (8,16,8,16)),
)


def combine(rows, coeffs):
    assert len(rows) == len(coeffs)
    return tuple(sum(a*b for a, b in zip(col, coeffs)) for col in zip(*rows))


@lru_cache(None)
def options(directions):
    """Allow only permutations for which all remaining rays can grow."""
    out = []
    for p in PERMS:
        for form in STEPS:
            for d in directions:
                target = permute(d, p)
                counts = allocate(form, target)
                if counts is None:
                    break
                assert min(counts) >= 0 and combine(GROWTH[form], counts) == target
            else:
                out.append((form, p))
    return out


def check_sector(rays, strides):
    jumps = tuple(tuple(a*k for a in ray) for ray, k in zip(rays, strides))
    totals = Counter()

    def visit(q, active, depth):
        x = combine(rays, q)
        assert depth < 24, (x, active)
        if x[0] < 3:
            # Unless a free direction can increase a, the cell is empty.
            i = next((i for i in active if rays[i][0]), None)
            if i is None:
                return
        elif not active and sum(x) <= 76:
            assert sum(x) >= 12
            totals["exception" if sum(x) == 12 else "small"] += 1
            return
        else:
            valid = options(tuple(jumps[i] for i in active))
            ans = select(x, valid)
            if ans is not None:
                rule, p, counts = ans
                assert (rule.form, p) in valid and min(counts) >= 0
                growth = combine(GROWTH[rule.form], counts)
                assert tuple(a+b for a, b in zip(rule.sizes, growth)) == permute(x, p)
                totals["cells"] += 1
                return
            assert active, x
            # Split the direction currently contributing the fewest seats.
            i = min(active, key=lambda j: q[j]*sum(rays[j]))
        visit(q, tuple(j for j in active if j != i), depth+1)
        larger = list(q)
        larger[i] += strides[i]
        visit(larger, active, depth+1)

    for q in product(*(range(k) for k in strides)):
        visit(q, (0, 1, 2, 3), 0)
    return totals


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    for j, sector in enumerate(SECTORS):
        print(j, dict(check_sector(*sector)), flush=True)
