"""Regenerate the tangent schedule used for the 2.4028988 bound.

All output numbers are integers in units of 10^(-18).  Decimal arithmetic
is used only for certificate search.  certificate.py checks the saved rows with rational arithmetic.
"""
from bisect import bisect_right
from decimal import Decimal as D, localcontext

S = 10**18
BASE = 2402898800000000000
Z = 189247820000000000
V = S//2


def knots(prices=1024):
    """Interpolate log-rank and slope on a mesh adapted to curvature."""
    p = 1/D("1.2804046619528")
    step = (p - 1/D("1.6420383016758"))/prices
    ps, masses, times = [p], [D(0)], [D(0)]
    for i in range(prices):
        q = p-step/2
        m = ((2-q)/(2-2*q)).ln()/q
        H = m*(1-q) - (q/(2-q)).ln()/2 + q.ln()
        density = ((q/(2-q)/(1-q)-m)/H**2)**(D(1)/3)/q
        masses.append(masses[-1] + density*step)
        times.append(times[-1] + m/(q*H)*step)
        p -= step
        ps.append(p)

    def read(t):
        x = t*masses[-1]
        j = min(bisect_right(masses,x),prices)
        y = (x-masses[j-1])/(masses[j]-masses[j-1])
        a = (1-y)*ps[j-1]+y*ps[j]
        b = (1-y)*times[j-1]+y*times[j]
        return a, b/times[-1]
    return read


def generate(n, read):
    logrange = (D(V)/Z).ln()
    W = int((4*D(S)/BASE).ln()*S/2)-2_000_000
    v = V
    for i in range(n):
        p = int(read(D(2*i+1)/(2*n))[0]*S)
        u = Z if i+1 == n else int(V*(-logrange*read(D(i+1)/n)[1]).exp())
        q = D(p)/S
        m0 = ((2-q)/(2-2*q)).ln()/q
        m = int(S*m0)+100
        if abs(m-S) < 10**13:
            m = S+10**13
        a = int(S*(m0*(1+q.ln()-q) - (q/(2-q)).ln()/2))+100
        k = D(m-S)
        ratio = ((D(u)/v).ln()*S/m).exp()
        Y = int(ratio*(W+a*v/k)-a*u/k)+201+int(1/abs(k)*S)
        yield u,v,W,Y,a,p,m
        v,W = u,Y


def schedule():
    with localcontext() as ctx:
        ctx.prec = 50
        return list(generate(296, knots()))


if __name__ == "__main__":
    for row in schedule():
        print(*row)
