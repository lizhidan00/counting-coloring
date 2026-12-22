#!/usr/bin/env python3
"""Exact certificate for a weighted hard-core deletion-flow estimate.

Check p_0+p_1+energy/(1/2+21u/100) <= 3/2 for u in [0,5/2].
The finite check uses pairs of Poisson laws truncated at any of 1,...,15.
"""
from fractions import Fraction as Q
from math import comb, factorial, lcm
from itertools import combinations_with_replacement

cap = Q(5, 2)
N = 15
degree = 2*N+1
bound = Q(3, 2)
main = bound - Q(1, 10000)
alpha = Q(21, 50)

def kernel(n,m):
    c = sum(Q(1,k*comb(k+m,k)) for k in range(1,n+1))
    return c+(n == 0)*(m>0)-Q(n == 1,m+1)

def polynomials():
    # The coefficient for ordered pair (n,m) is the linear polynomial
    # (1_{n<=1}-main)*(1+alpha*u) + 2*kernel(n,m). Symmetrize and
    # include the factorials from the two Poisson weights.
    def entry(n,m):
        d = Q(int(n<=1)+int(m<=1),2)-main
        den = factorial(m)*factorial(n)
        return (d+kernel(n,m)+kernel(m,n))/den, d*alpha/den
    a = [[entry(n,m) for n in range(N+1)] for m in range(N+1)]
    scale = lcm(*(v.denominator for row in a for pair in row for v in pair))
    for h,j in combinations_with_replacement(range(1,N+1),2):
        p = [0]*(degree+1)
        for n in range(h+1):
            for m in range(j+1):
                for k in (0,1):
                    p[m+n+k]+=int(a[m][n][k]*scale)
        yield h,j,p

def certify(p,left,right):
    # q(x)=(1+x)^degree p((left+right*x)/(1+x))
    # First translate and rescale to [0,1], then use x/(1+x).
    den=lcm(left.denominator,right.denominator)
    a=int(left*den)
    b=int((right-left)*den)
    y=[sum(p[i]*comb(i,j)*a**(i-j)*b**j*den**(degree-i) for i in range(j,degree+1)) for j in range(degree+1)]
    return all(sum(y[i]*comb(degree-i,j-i) for i in range(j+1))<0 for j in range(degree+1))

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    # For independent N1,N2 with law p, the discarded positive contribution
    # is at most twice sum_{n>N} (n+3+cap) cap^n / n!.
    # The ratio between consecutive terms is below cap/(N+1).
    first = cap**(N+1)*(N+1+3+cap)/factorial(N+1)
    tail = 2*first/(1-cap/(N+1))
    assert main+tail<bound
    print("tail bound", tail, "target", bound)
    parts=4
    step=cap/parts
    for h,j,p in polynomials():
        for k in range(parts):
            assert certify(p,k*step,(k+1)*step), (h,j,k)
    print("success", parts, "intervals,", N*(N+1)//2, "pairs")
