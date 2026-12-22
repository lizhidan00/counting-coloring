"""Sphere linear-fractional recursion from counting-coloring.tex.

Small instances only. The solver uses exact rational simplex with primal
and dual checks. Vertices are 0,...,n-1. The public functions return a
certified interval for the count. No input marginal oracle is required.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
import json

if __package__:
    from .lfp_count import neighbourhood, ratio_bounds
else:
    from lfp_count import neighbourhood, ratio_bounds


def count_interval(n, edges, q, radius=2, depth=1):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    if n < 0 or q < 1 or radius < 2 or depth < 0:
        raise ValueError("Require n >= 0, q >= 1, radius >= 2, depth >= 0.")
    vertices = set(range(n))
    graph = {i: set() for i in vertices}
    for i, j in edges:
        if i not in vertices or j not in vertices or i == j:
            raise ValueError("Expected a loopless graph on 0,...,n-1.")
        graph[i].add(j)
        graph[j].add(i)
    degree = max(map(len, graph.values()), default=0)
    s = q-degree
    if s <= 0:
        raise ValueError("This algorithm requires q > maximum degree.")
    lower, upper = Q(s, s+1)**degree/q, Q(1, s)
    colours = range(q)
    stats = Counter()
    distance = {i: neighbourhood(graph, vertices, i, radius) for i in range(n)}

    def allowed(v, fixed):
        excluded = {fixed[j] for j in graph[v] if j in fixed}
        return tuple(c for c in colours if c not in excluded)

    def legal(block, fixed):
        def rec(j):
            if j == len(block):
                yield tuple(fixed[v] for v in block)
                return
            v = block[j]
            for c in allowed(v, fixed):
                fixed[v] = c
                yield from rec(j+1)
            fixed.pop(v, None)
        yield from rec(0)

    @lru_cache(None)
    def query(root, pins, level):
        fixed = dict(pins)
        live = allowed(root, fixed)
        if not pins:  # Permutation symmetry of the q colours.
            return ((Q(1, q), Q(1, q)),)*q
        result = [(lower, upper) if c in live else (Q(0), Q(0)) for c in colours]
        if not level:
            stats['leaves'] += 1
            return tuple(result)
        dist = distance[root]
        inside = (root,) + tuple(v for v in sorted(dist)
                                 if v != root and v not in fixed and dist[v] < radius)
        shell = tuple(v for v in sorted(dist) if v not in fixed and dist[v] == radius)
        stats['largest_shell'] = max(stats['largest_shell'], len(shell))
        states = list(legal(shell, fixed.copy()))
        table = []
        for eta in states:
            counts = [0]*q
            for values in legal(inside, fixed | dict(zip(shell, eta))):
                counts[values[0]] += 1
            assert sum(counts)
            table.append(counts)
        den = list(map(sum, table))
        rows = set()
        for k in range(len(shell)):
            for idx in combinations(range(len(shell)), k):
                groups = {}
                for h, eta in enumerate(states):
                    groups.setdefault(tuple(eta[i] for i in idx), []).append(h)
                for values, support in groups.items():
                    prefix = fixed | {shell[i]: c for i, c in zip(idx, values)}
                    for j, v in enumerate(shell):
                        if j in idx:
                            continue
                        child = query(v, tuple(sorted(prefix.items())), level-1)
                        for c, (lo, hi) in enumerate(child):
                            for sign, bound in [(-1, lo), (1, hi)]:
                                row = [0]*len(states)
                                for h in support:
                                    row[h] = sign*den[h]*(int(states[h][j] == c)-bound)
                                if max(row) > 0:
                                    rows.add(tuple(row))
        rows = sorted(rows)
        # Permutations fixing every pinned colour act transitively on the rest.
        seen = set(fixed.values())
        unused_interval = None
        for c in live:
            if c not in seen and unused_interval is not None:
                result[c] = unused_interval
                continue
            obj = [counts[c] for counts in table]
            ratios = {Q(a, b) for a, b in zip(obj, den)}
            if len(ratios) == 1:
                lo = hi = ratios.pop()
            else:
                stats['lp_extrema'] += 2
                lo, hi = ratio_bounds(rows, obj, den)
            result[c] = (max(lower, lo), min(upper, hi))
            assert result[c][0] <= result[c][1]
            if c not in seen:
                unused_interval = result[c]
        return tuple(result)

    fixed = {}
    lo = hi = Q(1)
    for v in range(n):
        colour = min(allowed(v, fixed))
        l, h = query(v, tuple(sorted(fixed.items())), depth)[colour]
        lo /= h
        hi /= l
        fixed[v] = colour
    stats['queries'] = query.cache_info().misses
    query.cache_clear()
    return dict(lower=lo, upper=hi, depth=depth, radius=radius, **stats)


def estimate(n, edges, q, epsilon):
    """Return a certified interval and its upper endpoint as the estimate."""
    edges = tuple(edges)
    eps = Q(epsilon)
    if not 0 < eps < 1:
        raise ValueError("Require 0 < epsilon < 1.")
    degree = max(Counter(v for e in {tuple(sorted(e)) for e in edges} for v in e).values(),
                 default=0)
    s = q-degree
    if s < 1:
        raise ValueError("Require q > maximum degree.")
    B = Q(q, s)*Q(s+1, s)**degree
    depth = 1
    while 2**depth < 4*B*n/eps:
        depth += 1
    return _search(n, edges, q, eps, depth)


def _search(n, edges, q, eps, depth):
    # A smaller depth cap is also useful to test the fallback to larger radii.
    for radius in range(2, max(2, n)+1):
        for level in range(1, depth+1):
            trial = count_interval(n, edges, q, radius, level)
            if trial['upper'] <= (1+eps)*trial['lower']:
                return dict(estimate=trial['upper'], depth_cap=depth, **trial)
    raise AssertionError("At radius n all spheres are empty.")


if __name__ == '__main__':
    cycle = [(i, (i+1) % 5) for i in range(5)]
    print(json.dumps(estimate(5, cycle, 3, Q(1, 10)), default=str, indent=2))
