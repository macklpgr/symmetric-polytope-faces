#!/usr/bin/env python3
"""Rational certificate for the comparison with base 2.403. Standard library."""
from fractions import Fraction as F
from math import isqrt, factorial
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run without -O or -OO")

D = 10**20


def floor20(x):
    return F((x * D) // 1, D)


def ceil20(x):
    return -floor20(-x)


class I:
    """Outward-rounded closed intervals. No floating point in calculations."""
    def __init__(self, a, b=None):
        if isinstance(a, I):
            assert b is None
            self.lo, self.hi = a.lo, a.hi
        else:
            self.lo = floor20(F(a))
            self.hi = ceil20(F(b if b is not None else a))
        assert self.lo <= self.hi

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, x):
        x = I(x)
        return I(self.lo + x.lo, self.hi + x.hi)

    __radd__ = __add__

    def __sub__(self, x):
        return self + (-I(x))

    def __rsub__(self, x):
        return -self + x

    def __mul__(self, x):
        x = I(x)
        values = [a*b for a in (self.lo, self.hi) for b in (x.lo, x.hi)]
        return I(min(values), max(values))

    __rmul__ = __mul__

    def __truediv__(self, x):
        x = I(x)
        assert x.lo * x.hi > 0
        return self * I(1/x.hi, 1/x.lo)

    def __rtruediv__(self, x):
        return I(x) / self


def log_core(x):
    assert 1 <= x <= 2
    s = (x-1)/(x+1)
    y = sum(2*s**i/i for i in range(1, 51, 2))
    return I(y, y + 2*s**51/(51*(1-s*s)))


LOG2 = log_core(F(2))


@lru_cache(None)
def log_at(x):
    assert x > 0
    k = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / F(2)**k
    if y < 1:
        k -= 1
        y *= 2
    return log_core(y) + k*LOG2


def log(x):
    x = I(x)
    return I(log_at(x.lo).lo, log_at(x.hi).hi)


def sqrt(x):
    x = I(x)
    assert x.lo >= 0
    return I(F(isqrt((x.lo*D*D)//1), D), F(1+isqrt((x.hi*D*D)//1), D))


def exp_neg(x):
    # e^{-x} by the alternating series, for 0 <= x <= 1.
    x = I(x)
    assert 0 <= x.lo <= x.hi <= 1

    def partial(t, n):
        return sum((-t)**i/factorial(i) for i in range(n+1))
    return I(partial(x.hi, 17), partial(x.lo, 16))


c, zmax, R = I(".01"), I(".86"), I(".022")
p0 = 1-R
base = I("2.403")


def phi(z):
    v = 1/z
    return (v-F(1, 2))*log(v-F(1, 2)) - (v-1)*log(v-1) + LOG2/2


def slope(z):
    return log((1-z/2)/(1-z))/z


def s(z):
    return sqrt(z*(2-z))


def J(z, q):
    # c <= z <= zmax
    a = (1-z)*s(q)/((1-q)*s(z))
    return a-1-log(a)


def check_shape():
    n = 0
    for i in range(1, 86):
        z = I(F(i, 100), F(i+1, 100))
        for j in range(69, 79):
            q = I(F(j, 100), F(j+1, 100))
            top = (2-z-q)*(1-3*z/4)*(1-3*q/4)
            bottom = (1-q)*s(z)*((1-q)*s(z)+(1-z)*s(q))*(1-z)*(2-z)*3/8
            assert (bottom - R*top).lo > 0
            n += 1
    assert (log(50000)-11).hi < 0
    print(f"Checked {n} derivative rectangles.")


def strong_line(b1, b2, q, mu, a):
    assert F(".69") <= q.lo <= q.hi <= F(".79")
    # Upper clipping endpoint. The lower endpoint uses the derivative test.
    clipped = -log(zmax/(2-zmax))/2
    assert (a-clipped - R*J(zmax, q)).lo > 0
    K = a-mu*log(c)-phi(c)-R*J(c, q)
    assert K.lo > 1
    V = I("1.04")/q
    assert (a+mu*log(V)-phi(1/V)).lo > F(".001")
    T = I("1.9")+b1/2
    k = T/(1-1/(2+2*T))
    tmin, tmax = T-k*b2, T-k*b1
    assert tmin.lo >= 1 and tmax.lo > tmin.hi
    lam = log(2+2*T)/LOG2

    def omega(b):
        y = b/(1-b)
        return ((1+y)*(LOG2-lam*log(base))+y*log(2*k)+LOG2
                +log((T-(k-T)*y)*(1+T+(1+T-k)*y))/2)

    chi = I(min(omega(b1).lo, omega(b2).lo))
    f = log(1+1/tmin)/2
    delta = 1/(2+2*tmin)
    M = V-p0*(1-delta)*(1-c*V/1000)
    B = 1-p0+p0*delta+p0/1000
    H = R/2*(log(tmax*(1+tmax))/2+log(2*sqrt(M*B)/p0))
    P = f/(R*LOG2)
    beta = mu-slope(c)
    assert (P*beta).lo > 1
    cost = f-log(c)+1-log(p0)+log(tmax)+2*(LOG2+1)+log(1+1/(p0*c))+20
    assert (P*K-cost).lo > 0
    value = (chi-H-I(".00004"))/P
    units = max(0, min(1000, (value.lo*10**6)//1))
    return I(F(units, 10**6))


def main():
    check_shape()
    t = I(".5")
    w = log(4/base)/2
    count = 0
    for i in range(62):
        b1, b2 = I(F(i, 100)), I(F(i+1, 100))
        x = (b1+b2)/2
        q = (78095-x*(15386+x*(13690-x*(2480-19657*x))))/100000
        assert 0 < q.lo <= q.hi < 1
        mu = slope(q)
        a = phi(q)+mu*log(q)
        sigma = strong_line(b1, b2, q, mu, a) if i < 40 else I(0)
        if sigma.lo > 0:
            count += 1
        assert mu.lo > 0 and (a-sigma).lo > 0
        u = (1-b2)/2
        ratio = exp_neg(log(t/u)/mu)
        w = ratio*w + (a-sigma)/(mu-1)*(ratio*t-u)
        t = u
    x = 2*t
    h = -x*log(x)-(1-x)*log(1-x)
    gap = h+log(4/base)-2*w-log(base)
    print(f"Checked 62 steps, {count} improved lines.")
    print(f"Final gap at least {(gap.lo*10**12)//1} / 10^12.")
    assert gap.lo > F(5, 10**6)
    print("PASS")


if __name__ == "__main__":
    main()
