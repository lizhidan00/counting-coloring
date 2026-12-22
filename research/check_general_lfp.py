"""Compare the rational sphere recursion with independent full enumeration."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
import json

if __package__:
    from .general_lfp import estimate, count_interval, _search
else:
    from general_lfp import estimate, count_interval, _search


def brute(n, edges, q):
    return sum(all(x[u] != x[v] for u, v in edges) for x in product(range(q), repeat=n))


def checks():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    stats = Counter()
    for n in range(5):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [e for j, e in enumerate(pairs) if mask >> j & 1]
            deg = max(Counter(v for e in edges for v in e).values(), default=0)
            q = max(deg+1, 3)
            exact = brute(n, edges, q)
            stats['graphs'] += 1
            last = None
            for depth in range(3):
                ans = count_interval(n, edges, q, 2, depth)
                assert ans['lower'] <= exact <= ans['upper']
                if last:
                    assert ans['lower'] >= last['lower'] and ans['upper'] <= last['upper']
                last = ans
                stats['intervals'] += 1
                stats['lp_extrema'] += ans.get('lp_extrema', 0)
    examples = []
    for n, edges, q in [(0, [], 1), (4, [(0,1),(1,2),(2,3)], 3),
                        (5, [(i,(i+1)%5) for i in range(5)], 3),
                        (5, [(0,1),(0,2),(1,2),(1,3),(2,4),(3,4)], 4),
                        (6, [(i,(i+1)%6) for i in range(6)], 3)]:
        eps = Q(1, 10)
        exact = brute(n, edges, q)
        ans = estimate(n, edges, q, eps)
        assert ans['lower'] <= exact <= ans['upper'] == ans['estimate']
        assert ans['upper'] <= (1+eps)*ans['lower']
        examples.append(dict(n=n, edges=edges, q=q, epsilon=eps, exact=exact, **ans))
    # Check every row of the five-cycle table in Appendix B.
    cycle = [(i, (i+1) % 5) for i in range(5)]
    for depth, (lo, hi, gap) in enumerate([
        (Q(3), Q(62208), Q(20735)),
        (Q(3456, 175), Q(1152, 25), Q(4, 3)),
        (Q(972000, 35263), Q(486000, 15041), Q(5181, 30082)),
        (Q(39424320, 1331911), Q(19712160, 649757), Q(32397, 1299514)),
    ]):
        result = count_interval(5, cycle, 3, radius=2, depth=depth)
        assert (result['lower'], result['upper']) == (lo, hi)
        assert lo <= 30 <= hi and hi / lo - 1 == gap
    # Force a short depth cap to exercise repeated increases of the radius.
    ring = [(i, (i+1) % 6) for i in range(6)]
    fallback = _search(6, ring, 3, Q(1, 10), 1)
    assert fallback['radius'] > 2 and fallback['lower'] <= 66 <= fallback['upper']
    return dict(status="passed", forced_short_depth=fallback,
                all_labelled_graphs_through_four_vertices=dict(stats),
                adaptive_examples=examples)


if __name__ == '__main__':
    print(json.dumps(checks(), default=str, indent=2))
