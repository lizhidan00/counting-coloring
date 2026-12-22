"""Exact shell examples for the edge vp in v-u-{x_i}-w-p with X_p=1."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod


def check(k, q):
    m = 2*k
    assert q >= m+2
    # Average the signed tensor over all site permutations and all colours fixing 1.
    # With k+j distinct colours there are k-j doubletons and 2j singletons.
    nu = {}
    mass, root = {}, {}
    for x in product(range(1, q+1), repeat=m):
        d = len(set(x))
        z = q-len(set(x) | {1})
        N = (q-1)*(q-d)
        mass[x] = z*N
        root[x] = Q(q-d-int(1 not in x), N)
        if 1 not in x and max(Counter(x).values()) <= 2:
            j = d-k
            size = comb(q-1, d)*comb(d, k-j)*factorial(m)//2**(k-j)
            nu[x] = Q((-1)**j*2**k*comb(k, j), size)
    # Each codimension-one projection vanishes, hence every strict marginal agrees.
    for i in range(m):
        projection = Counter()
        for x, weight in nu.items():
            projection[x[:i]+x[i+1:]] += weight
        assert not any(projection.values())
    contrast = sum(weight*root[x] for x, weight in nu.items())
    assert contrast == Q((-1)**(k+1)*2**k*factorial(k),
                         (q-1)*prod(q-k-j for j in range(k+1)))
    Z = sum(mass.values())
    # Perturb unnormalised masses by +/-nu, i.e. by +/-nu/Z after normalisation.
    assert all(mass[x] > abs(weight) for x, weight in nu.items())
    true = sum(mass[x]*root[x] for x in mass)/Z
    lo, hi = sorted(true+sign*contrast/Z for sign in (-1, 1))
    assert 0 < lo < true < hi < 1
    print(f"m={m} q={q} Z={Z} contrast={contrast}  {lo} < {true} < {hi}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for args in [(1, 4), (2, 6), (2, 7)]:
        check(*args)
