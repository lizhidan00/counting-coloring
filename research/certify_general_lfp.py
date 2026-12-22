#!/usr/bin/env python3
"""Exact rational check of the star estimate in counting-coloring.tex."""

from functools import lru_cache
from math import isqrt
import json

# The domain grid is used for dyadic endpoints and rounding up function
# arguments. Values of transcendental functions use the finer scale V.
N = 1 << 17
V = 1 << 40
TARGET = 999  # in thousandths
R = 44


def ceildiv(n, d):
    return (n + d - 1) // d


@lru_cache(maxsize=None)
def exp_up(j):
    """Return an integer upper bound for V exp(j/N), 0 <= j/N <= 3."""
    assert 0 <= j <= 3*N
    term = total = V
    for i in range(1, 17):
        term = ceildiv(term*j, i*N)
        total += term
    # The tail from term 17 is at most twice term 17 since j/N <= 3.
    return total + 2*ceildiv(term*j, 17*N)


@lru_cache(maxsize=None)
def f_up(j):
    """Upper bound for V f(j/N), f(w)=(1+w)log(1+w)/w, f(0)=1."""
    assert 0 <= j <= 3*N
    # f(w) = 2(1+w)/(2+w) sum_{i>=0} (w/(2+w))^(2i)/(2i+1).
    num, den = j*j, (2*N+j)**2
    term = total = V
    for i in range(1, 16):
        term = ceildiv(term*num, den)
        total += ceildiv(term, 2*i+1)
    # Squared ratio at most 9/25, so use twice the first omitted term.
    total += 2*ceildiv(term*num, 33*den)
    return ceildiv(total*2*(N+j), 2*N+j)


@lru_cache(maxsize=1 << 17)
def palette_lower(a, y, z):
    """Lower bound for V (a+r) exp(-a f(ayz/r)/(a+r)), arguments in units 1/N."""
    w = ceildiv(100*a*y*z, R*N*N)
    h = R*N + 100*a
    exponent = ceildiv(100*a*f_up(w)*N, h*V)
    return max(R*V//100, h*V*V//(100*N*exp_up(exponent)))


@lru_cache(maxsize=1 << 17)
def avoidance_upper(a, y, p, z):
    """Return an upper bound for V times the improved P, using only integers."""
    radicand = max(0, p*p-y*max(0, 2*z-N))
    root = isqrt(radicand)
    root += int(root*root < radicand)
    j = ceildiv(100*a*root, R*N)
    t = ceildiv(100*a*p, R*N)
    if t == 0:
        return 0
    # m/V bounds exp(x)-1-x.
    m = exp_up(j)-V-j*(V//N)
    u = t*(V//N)
    # The loss f/(1+2f) is m/(u+3m).
    d = u+3*m
    return ceildiv(V*t*d, t*d+N*(d-m))


def certify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    stack = [(0,N,0,N,0,N,0,N,0)]
    splits = [0]*4
    accepted = depth = discard = 0
    peak_num, peak_den, worst = 0, 1, None
    while stack:
        a,A,y,Y,p,P,z,Z,level = stack.pop()
        P = min(P, (N*N-y*(N-Z))//N+1)
        if y*z > P*N or P<p:
            discard += 1
            continue
        p = max(p, y*z//N)
        # B = 1-p/3 - ay/2 (1-z/3) - 11y/4 (1-a/2)(z-.77)_+^2.
        b0 = 2*(3*N-p)*N*N-a*y*(3*N-Z)
        btop = b0*40000*N-33*y*(2*N-A)*max(0,100*z-77*N)**2
        bden = 240000*N**4
        ell = palette_lower(a,Y,Z)
        # L phi(r/L) = L-r/3-11(100r-77L)_+^2/(40000 L).
        lbot = 400*(300*ell-R*V)*ell-33*max(0,R*V-77*ell)**2
        lden = 120000*ell*V
        assert lbot > 0
        ptop = avoidance_upper(A,y,P,z)
        num = 4*A*N*ptop*max(btop,0)*lden
        den = (N+A)**2*V*bden*lbot
        if 1000*num <= TARGET*den:
            accepted += 1
            depth = max(level,depth)
            if num*peak_den > den*peak_num:
                peak_num,peak_den,worst = num,den,[a,A,y,Y,p,P,z,Z]
            continue
        box = [a,A,y,Y,p,P,z,Z]
        scores = ((A-a)*N*4,(Y-y)*A*3,(P-p)*N*4,(Z-z)*A*Y*6//N)
        axis = scores.index(max(scores))
        lo,hi = 2*axis,2*axis+1
        assert box[hi]-box[lo] >= 2, (box,num/den)
        mid = (box[lo]+box[hi])//2
        other = box.copy()
        box[hi] = other[lo] = mid
        stack.append((*box,level+1))
        stack.append((*other,level+1))
        splits[axis] += 1
    assert accepted+discard == sum(splits)+1
    return dict(status="passed", r="44/100", k="1/3", slope="1/2",
                phi_penalty="11/4", hinge="77/100", certified_upper=f"{TARGET}/1000",
                coordinates=["a","y","p","z"], domain="Unit cube, yz <= p <= 1-y+yz",
                argument_scale=N, value_scale=V, accepted=accepted,
                discarded=discard, subdivisions_by_coordinate=splits,
                maximum_depth=depth, largest_box_bound=f"{peak_num}/{peak_den}",
                largest_box_endpoints_over_argument_scale=worst,
                scope="Scalar inequality only")


if __name__ == "__main__":
    print(json.dumps(certify(),indent=2))
