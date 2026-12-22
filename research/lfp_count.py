"""Exact primal-dual simplex and graph distances for the sphere recursion."""
from fractions import Fraction as Q


def scalar(a, x):
    return sum((t*y for t, y in zip(a, x) if t and y), Q(0))


def maximum(rows, objective, denom):
    """Max f*x for x>=0, rows*x<=0, denom*x<=1. Feasible start x=0.

    Operate on a dictionary of nonbasic variables (including pivoted slacks).
    At optimality verify both the primal and dual in original coordinates.
    """
    n = len(objective)
    mat = rows + [denom]
    tab = [list(map(Q, row)) + [Q(i == len(rows))] for i, row in enumerate(mat)]
    red = list(map(Q, objective)) + [Q(0)]  # last entry is minus objective value
    basic, nonbasic = list(range(n, n+len(mat))), list(range(n))
    while True:
        candidates = [(j, k) for k, j in enumerate(nonbasic) if red[k] > 0]
        if not candidates:
            break
        _, k = min(candidates)
        _, _, i = min((r[-1]/r[k], basic[j], j)
                      for j, r in enumerate(tab) if r[k] > 0)
        a = tab[i][k]
        tab[i][k] = Q(1)
        piv = [v/a for v in tab[i]]
        tab[i] = piv
        for j, row in enumerate(tab+[red]):
            if j != i and row[k]:
                mul, row[k] = row[k], Q(0)
                for l, value in enumerate(piv):
                    if value:
                        row[l] -= mul*value
        basic[i], nonbasic[k] = nonbasic[k], basic[i]
    x, dual = [Q(0)]*n, [Q(0)]*len(mat)
    for i, j in enumerate(basic):
        if j < n:
            x[j] = tab[i][-1]
    for k, j in enumerate(nonbasic):
        if j >= n:
            dual[j-n] = -red[k]
    assert min(x) >= 0 and all(scalar(row, x) <= 0 for row in rows)
    assert scalar(denom, x) <= 1 and min(dual) >= 0
    assert all(scalar(col, dual) >= v for col, v in zip(zip(*mat), objective))
    assert scalar(objective, x) == dual[-1] == -red[-1]
    return dual[-1]


def ratio_bounds(rows, f, g):
    # Homogeneous constraints. Since 0 < f/g <= 1, both objectives
    # are nonnegative. Scaling up to g*x=1 does not reduce either one.
    hi = maximum(rows, f, g)
    lo = 2 - maximum(rows, [2*b-a for a, b in zip(f, g)], g)
    assert 0 < lo <= hi <= 1
    return lo, hi


def neighbourhood(graph, vertices, x, radius=None):
    dist = {x: 0}
    todo = [x]
    for i in todo:
        if radius is None or dist[i] < radius:
            for j in sorted(vertices & graph[i]):
                if j not in dist:
                    dist[j] = 1 + dist[i]
                    todo.append(j)
    return dist
