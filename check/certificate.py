"""Exact check of the numbers in the paper. Rational arithmetic only.

Check the coarse bounds, the 296-step schedule and the integer circulation.
Logarithms are enclosed in rational intervals; every comparison is exact.
"""
from fractions import Fraction as Q
from pathlib import Path
import re

TERMS = 30
GRID = 10**24


class I:
    """A closed interval with rational endpoints."""
    def __init__(self, lo, hi=None):
        self.lo = Q(lo)
        self.hi = Q(lo if hi is None else hi)
        assert self.lo <= self.hi

    def __add__(self, o):
        o = o if isinstance(o, I) else I(o)
        return I(self.lo + o.lo, self.hi + o.hi)
    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, o):
        return self + (-(o if isinstance(o, I) else I(o)))

    def __rsub__(self, o):
        return -self + o

    def __mul__(self, c):
        c = Q(c)                                   # only by exact numbers
        return I(*sorted((self.lo * c, self.hi * c)))
    __rmul__ = __mul__


def atanh2(s):
    """2 artanh(s) for 0 <= s <= 1/3: partial sum, and a geometric tail."""
    lo = 2 * sum(s**(2*i + 1) / (2*i + 1) for i in range(TERMS))
    return I(lo, lo + 2 * s**(2*TERMS + 1) / ((2*TERMS + 1) * (1 - s*s)))


LOG2 = atanh2(Q(1, 3))


def log(x):
    x, k = Q(x), 0
    assert x > 0
    while x < 1:
        x, k = 2*x, k - 1
    while x > 2:
        x, k = x/2, k + 1
    y = atanh2((x - 1) / (x + 1)) + LOG2 * k
    return I(Q(y.lo * GRID // 1, GRID), Q(-(-y.hi * GRID // 1), GRID))


def eta(t):
    """Binary entropy, natural logarithm."""
    return -(t * log(t)) - (1 - t) * log(1 - t)


def line(p, m, a):
    """Phi(g) <= m g + a for all g >= 0, from the tangent at g0 = -log p."""
    v, h = 1/p, Q(1, 2)
    slope = v * (log(v - h) - log(v - 1))
    value = (v - h) * log(v - h) - (v - 1) * log(v - 1) + h * LOG2
    # intercept = value - slope * log v; slope and log v are both positive
    lv = log(v)
    intercept = value - I(slope.lo * lv.lo, slope.hi * lv.hi)
    assert 0 < slope.lo and slope.hi <= m and intercept.hi <= a


def steps(name, w, target, z, rows, eps=Q(1, 10**8)):
    w, target, z = Q(w), Q(target), Q(z)
    t, R, V = z, Q(1), Q(0)
    for p, m, a, u, hi in rows:
        p, m, a, u, hi = map(Q, (p, m, a, u, hi))
        lo = hi - eps
        assert 0 < p < 1 and m != 1 and a > 0 and 0 < t < u and 0 < lo < hi < 1
        line(p, m, a)
        nu = 1/m                                   # lo <= (t/u)^nu <= hi
        x = (t/u)**nu.numerator
        assert lo**nu.denominator <= x <= hi**nu.denominator
        V += R * a/(m - 1) * ((hi if m > 1 else lo) * u - t)
        R *= hi
        t = u
    assert t == Q(1, 2) and R < 1
    gap = (1 - R)*(log(w) + LOG2) + eta(2*z) - 2*V - (2 - R)*log(target)
    assert gap.lo > 0
    print(f"{name}: {len(rows)} steps, R = {float(R):.8f}, V = {float(V):.8f}, "
          f"N > {float(target)}^d with room {float(gap.lo):.3e}")


def one_step_power():
    """5.57^d W <= N^2.755, from the single step without a flag bound."""
    z, R = Q("0.191"), Q("0.42992126")
    V = Q("0.234696")/Q("0.14") * (R/2 - z)
    assert (2 - R)/(1 - R) < Q("2.755")
    gain = (eta(2*z) - 2*V) * (1/(1 - R)) + LOG2 - log("5.57")
    assert gain.lo > 0 and V < Q("0.040168") and eta(2*z).lo > Q("0.665034")
    print("one step: 5.57^d W <= N^2.755")


def arctan_inv(k, n):
    return sum(Q((-1)**i, (2*i + 1) * k**(2*i + 1)) for i in range(n))


SHARP = [  # p, slope m, intercept a, right end u, upper bound for (t/u)^(1/m)
    ("0.61859904", "0.96", "0.306758", "0.217", "0.86596863"),
    ("0.64974711", "1.01", "0.284005", "0.254", "0.85566347"),
    ("0.67759426", "1.06", "0.263522", "0.294", "0.87112705"),
    ("0.70259572", "1.11", "0.244989", "0.335", "0.88903978"),
    ("0.72512806", "1.16", "0.228147", "0.379", "0.89907916"),
    ("0.74550553", "1.21", "0.212784", "0.425", "0.90967138"),
    ("0.76399230", "1.26", "0.198724", "0.474", "0.91704228"),
    ("0.78081214", "1.31", "0.185819", "0.5", "0.96005573")]
WEAK = [
    ("0.76920403", "1.275", "0.194738", "0.257", "0.86940048"),
    ("0.79319690", "1.35", "0.176242", "0.298", "0.89615444"),
    ("0.81416146", "1.425", "0.159870", "0.342", "0.90787944"),
    ("0.83257206", "1.5", "0.145309", "0.390", "0.91616635"),
    ("0.84881209", "1.575", "0.132308", "0.442", "0.92360697"),
    ("0.86319467", "1.65", "0.120659", "0.498", "0.93025449"),
    ("0.87597791", "1.725", "0.110189", "0.5", "0.99767921")]


def power():
    """The two evaluations of W (2^p - 2)^d <= N^p with p = m/q."""
    for m, q, w, a, b in ((103, 29, "2", "11.7266915", "2.3063274"),
                          (158, 37, "1.57079632", "19.2965395", "2.166849")):
        w, a, b = Q(w), Q(a), Q(b)
        assert a**q <= 2**m and b**m <= (w*(a - 2))**q
        print(f"p = {m}/{q}: N >= {float(b)}^d from W >= {float(w)}^d")


def fine():
    """Verify the stored Lean schedule independently of the Decimal search."""
    from fine import schedule
    grid = Path(__file__).resolve().parents[1] / "lean/Kalai/FineGrid.lean"
    rows = [tuple(map(int, s.split())) for s in
            re.findall(r"show check ([0-9 ]+) = true", grid.read_text())]
    assert len(rows) == 296
    scale = 10**18
    w0 = Q("0.254809259636257833")
    target = log("2.4028988")
    start = 2*LOG2 - target - I(2*w0)
    assert start.lo > 0
    prev = Q(1, 2), w0
    for row in rows:
        u, v, w, z, a, p, m = [Q(j, scale) for j in row]
        assert (v, w) == prev and 0 < u < v and 0 < z < w
        assert 0 < p < 1 and 0 < m != 1 and 0 < a
        line(p, m, a)
        x, y = (m-1)*w + a*v, (m-1)*z + a*u
        assert 0 < y <= x
        diff = log(v/u) - m*log(x/y)
        assert (diff * (m-1)).lo >= 0
        prev = u, z
    assert prev == (Q("0.18924782"), Q("0.148132770927746838"))
    gap = eta(2*u) + 2*(w0-z) - target
    assert gap.lo > Q(6, 10**11)
    assert rows == schedule(), "Decimal generator differs from verified schedule"
    print(f"fine: all 296 rows regenerated and checked, N > 2.4028988^d, "
          f"endpoint margins {float(start.lo):.3e}, {float(gap.lo):.3e}")


def circuits():
    """Full edge counts in table order. Reserve four specified last exits."""
    counts = [11098, 167783, 38736, 11120, 167813, 53578, 53579, 38415,
              12468, 38404, 134586, 38684, 12531, 134575, 43315, 43315]
    edges = []
    for p in (0, 1):
        for j in (0, 1):
            for q in (0, 1):
                for w in ((0, 2) if p == q == 0 else (p+q,)):
                    for b in range(min(w, j)+1):
                        for _ in range(w if b else 1):
                            edges.append((2*p+j, 2*q+1-j+b, w, b))
    assert len(edges) == len(counts) == 16
    reserved = [1, 5, 9, 12]
    residual = counts.copy()
    outgoing = [0]*4
    incoming = [0]*4
    r = J = 0
    for n, (s, t, w, b) in zip(counts, edges):
        outgoing[s] += n
        incoming[t] += n
        r += n*w
        J += n*b
    assert incoming == outgoing
    for s, e in enumerate(reserved):
        assert edges[e][:2] == (s, 1)
        residual[e] -= 1
    m = [n-1 for n in outgoing]
    M, k = sum(counts), r-J
    assert (M, r, J, k) == (1000000, 1776326, 218786, 1557540)
    assert 2 <= J < r < 2*M and M <= k and min(residual) > 0
    assert m == [217616, 336972, 172989, 272419]
    lower = sum(n*log(n) - n for n in m)
    upper = sum((n+1)*log(n) - n + 1 for n in residual)
    flags = lower - upper - k*LOG2
    faces = k*log("2.4353") - 2*M*LOG2
    assert flags.lo > 100 and faces.lo > 25
    print(f"circulation: M={M}, r={r}, J={J}, k={k}, "
          f"log margins > 100 and > 25")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    steps("W >= 2^d", 2, "2.40286", "0.189", SHARP)
    steps("W >= 2^d, one step", 2, "2.40067", "0.191",
          [("0.71639007", "1.14", "0.234696", "0.5", "0.42992126")])
    one_step_power()
    # Machin: pi/4 = 4 arctan(1/5) - arctan(1/239); truncations with safe signs
    assert 8*arctan_inv(5, 8) - 2*arctan_inv(239, 3) > Q("1.57079632")
    steps("W >= (pi/2)^d", "1.57079632", "2.213056", "0.215", WEAK)
    power()
    fine()
    circuits()
    print("all exact checks passed")
