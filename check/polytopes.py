"""Tests of the lemmas of the paper on small polytopes.

Faces, flags, bases and signs are computed exactly from integer coordinates.
Logarithms are floating point, compared with tolerance 1e-9.  These are tests,
not proofs.  Python 3.9 or later, no packages, about a minute.
"""
import math
import random
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product

TOL = 1e-9
rng = random.Random(20261228)
log = math.log


# ---------- linear algebra over the rationals ----------
def echelon(rows):
    rows, r = [list(map(Q, x)) for x in rows], 0
    if not rows:
        return rows, []
    piv = []
    for c in range(len(rows[0])):
        k = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if k is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        p = rows[r][c]
        rows[r] = [x/p for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [x - f*y for x, y in zip(rows[i], rows[r])]
        piv.append(c)
        r += 1
    return rows[:r], piv


def rank(rows):
    return len(echelon(rows)[1])


def coordinates(basis, c):
    """Coefficients of c in a basis."""
    n = len(basis)
    m, piv = echelon([[basis[j][i] for j in range(n)] + [c[i]] for i in range(n)])
    assert piv == list(range(n))
    return [m[i][n] for i in range(n)]


def kernel(rows, n):
    m, piv = echelon(rows)
    out = []
    for f in (c for c in range(n) if c not in piv):
        v = [Q(0)]*n
        v[f] = Q(1)
        for i, c in enumerate(piv):
            v[c] = -m[i][f]
        out.append(v)
    return out


# ---------- face lattices ----------
class Polytope:
    """Convex hull of the given points, all of them vertices."""
    def __init__(self, name, pts):
        self.name, self.lift = name, [tuple(p) + (1,) for p in pts]
        n = self.n = len(pts[0]) + 1                 # rank = dimension + 1
        assert rank(self.lift) == n
        V = range(len(pts))
        facets = set()
        for c in combinations(V, n - 1):
            ker = kernel([self.lift[i] for i in c], n)
            if len(ker) != 1:
                continue
            val = [sum(a*b for a, b in zip(ker[0], v)) for v in self.lift]
            if all(x >= 0 for x in val) or all(x <= 0 for x in val):
                facets.add(frozenset(i for i in V if val[i] == 0))
        faces, new = {frozenset(V)}, {frozenset(V)}
        while new:
            new = {a & f for a in new for f in facets} - faces
            faces |= new
        faces.add(frozenset())
        self.rk = {f: rank([self.lift[i] for i in f]) for f in faces}
        self.by = defaultdict(list)
        for f, r in self.rk.items():
            self.by[r].append(f)
        assert len(self.by[1]) == len(pts)
        self.up = {f: [g for g in self.by[r+1] if f < g] if r < n else []
                   for f, r in self.rk.items()}
        self.top, self.bot = frozenset(V), frozenset()
        for r in range(n - 1):                       # the diamond property
            for f in self.by[r]:
                for h in self.by[r+2]:
                    assert not f < h or sum(f < g < h for g in self.by[r+1]) == 2
        self.N = len(faces) - 1
        self.count = {}
        for f in faces:                              # flags of [f, g]
            t = {f: 1}
            for r in range(self.rk[f], n):
                for g in [g for g in t if self.rk[g] == r]:
                    for h in self.up[g]:
                        t[h] = t.get(h, 0) + t[g]
            self.count[f] = t
        self.F = self.count[self.bot][self.top]
        self.W = Q(self.F, math.factorial(n - 1))

    def join(self, a, b):
        return min((f for f in self.rk if a <= f and b <= f), key=len)

    def u(self, a, b):
        return Q(self.count[a][b], math.factorial(self.rk[b] - self.rk[a]))

    def A(self, i, j):
        """Mean of log u(C_i, C_j) over all flags."""
        c0 = self.count[self.bot]
        return sum(c0[x]*k*self.count[y][self.top]/self.F*log(self.u(x, y))
                   for x in self.by[i] for y, k in self.count[x].items()
                   if self.rk[y] == j)

    def flags(self):
        def go(c):
            if len(c) == self.n + 1:
                yield tuple(c)
            else:
                for g in self.up[c[-1]]:
                    yield from go(c + [g])
        return list(go([self.bot]))


def simplex(d):
    return [tuple(int(i == j) for i in range(d)) for j in range(d + 1)]


def cube(d):
    return list(product((-1, 1), repeat=d))


def cross(d):
    return [tuple(s*(i == j) for i in range(d)) for j in range(d) for s in (1, -1)]


def cyclic(n, d):
    return [tuple(i**k for k in range(1, d + 1)) for i in range(n)]


def times(a, b):
    return [x + y for x in a for y in b]


def hull(points):
    """Vertices of the hull of a few points: drop those inside, exactly."""
    d = len(points[0])
    lift = [tuple(p) + (1,) for p in points]
    keep = set()
    for c in combinations(range(len(points)), d):
        ker = kernel([lift[i] for i in c], d + 1)
        if len(ker) != 1:
            continue
        val = [sum(a*b for a, b in zip(ker[0], v)) for v in lift]
        if all(x >= 0 for x in val) or all(x <= 0 for x in val):
            keep.add(frozenset(i for i, x in enumerate(val) if x == 0))
    on = [[f for f in keep if i in f] for i in range(len(points))]
    return [p for p, fs in zip(points, on)
            if fs and len(frozenset.intersection(*fs)) == 1]


def rand(d, k, symmetric, box):
    while True:
        s = {tuple(rng.randint(-box, box) for _ in range(d)) for _ in range(k)}
        if symmetric:
            s |= {tuple(-x for x in p) for p in s}
        s = sorted(s)
        if rank([p + (1,) for p in s]) == d + 1:
            return hull(s)


CELL24 = [p for p in product((-1, 0, 1), repeat=4) if sum(map(abs, p)) == 2]


# ---------- the lemmas ----------
def Phi(g):
    v = math.exp(g)
    s = (v - .5)*log(v - .5) + .5*log(2)
    return s - (v - 1)*log(v - 1) if v > 1 + 1e-15 else s


def switch(P, C, i):
    other = [g for g in P.up[C[i-1]] if g < C[i+1] and g != C[i]]
    assert len(other) == 1
    return C[:i] + (other[0],) + C[i+1:]


def promoted(P, C, j):
    for i in range(j - 1, 0, -1):
        C = switch(P, C, i)
    return C[1]


def test_promotion(P, flags):
    law = Counter(C[1] for C in flags)
    V = {C: [promoted(P, C, j) for j in range(1, P.n + 1)] for C in flags}
    for C in flags:
        assert all(v <= C[j+1] and not v <= C[j] for j, v in enumerate(V[C]))
    for j in range(P.n):
        assert Counter(V[C][j] for C in flags) == law
    return V


def test_step(P, flags):
    """The weighted step on the whole lattice, with random weights."""
    n, F = P.n, P.F
    w = {v: 10**rng.uniform(-2, 2) for v in P.by[1]}
    left = right = 0
    for C in flags:
        left += log(sum(x for v, x in w.items() if not v <= C[n-1]))
        right += log(w[C[1]]) + log(P.u(P.bot, P.top)/P.u(C[1], P.top))
    assert left/F >= right/F - TOL


def test_bases(P, flags, V, ties):
    """Labels, scores and the two sign separations, for random scores."""
    n = P.n
    w = {v: rng.randint(1, 3 if ties else 10**6) for v in P.by[1]}
    chosen = {}
    for f in P.rk:
        out = []
        for v in sorted((frozenset([i]) for i in f), key=lambda v: -w[v]):
            if rank([P.lift[min(x)] for x in out + [v]]) > len(out):
                out.append(v)
        assert len(out) == P.rk[f]
        chosen[f] = out
    c = [rng.randint(-10**9, 10**9) for _ in range(n)]
    classes = defaultdict(list)
    for C in flags:
        label, S = [], []
        for j in range(1, n + 1):
            k = next(k for k, v in enumerate(chosen[C[j]]) if not v <= C[j-1])
            label.append(k)
            S.append(chosen[C[j]][k])
            assert w[S[-1]] >= w[V[C][j-1]]
        x = coordinates([P.lift[min(v)] for v in S], c)
        classes[tuple(label)].append(
            (set(S), {v for v, t in zip(S, x) if t > 0}))
    assert len(classes) <= math.factorial(n)
    for cl in classes.values():
        for (S, A), (T, B) in combinations(cl, 2):
            assert not A <= T or not B <= S
            assert not S - A <= T or not T - B <= S


def test_entropy(P):
    """log(F/m!) <= m Phi(H - log m) on every interval [a, b] of rank m,
    for the law of the first element and for the law of the last one."""
    for a, below in P.count.items():
        for b, total in below.items():
            m = P.rk[b] - P.rk[a]
            if m == 0:
                continue
            first = [P.count[x][b] for x in P.up[a] if x <= b]
            last = [k for x, k in below.items() if P.rk[x] == P.rk[b] - 1 and x < b]
            for law in (first, last):
                assert sum(law) == total
                g = -sum(k/total*log(k/total) for k in law) - log(m)
                assert g >= -TOL
                assert log(total) - log(math.factorial(m)) <= m*Phi(max(g, 0)) + TOL


def test_cuts(P):
    """Recurrence, joint cut inequality and its consequence on [0, b]."""
    n = P.n
    A = {(i, j): P.A(i, j) for i in range(n + 1) for j in range(i, n + 1)}
    L = lambda a, b: log(math.comb(a, b))
    for (i, j), a in A.items():
        assert a >= -TOL
        assert i == j or (A[i+1, j] <= a + TOL and A[i, j-1] <= a + TOL)
    for j in range(1, n + 1):
        assert A[0, j] <= j*Phi(max(A[0, j] - A[0, j-1], 0)) + TOL
    for b in range(n + 1):
        for x in range(b + 1):
            H = L(b, x) + A[0, b] - A[0, x] - A[x, b]
            for t in range(min(x, b - x) + 1):
                f, y = x - t, x + t
                H1 = L(x, f) + A[0, x] - A[0, f] - A[f, x]
                H2 = L(b - x, t) + A[x, b] - A[x, y] - A[y, b]
                assert H >= H1 + H2 + A[f, x] + A[x, y] - TOL
    for x in range(n + 1):
        t = Counter({X: P.count[P.bot][X]*P.count[X][P.top] for X in P.by[x]})
        H = -sum(k/P.F*log(k/P.F) for k in t.values())
        assert abs(H - (L(n, x) + A[0, n] - A[0, x] - A[x, n])) < 1e-8
        assert H <= log(P.N + 1) + TOL


def test_moves(P, flags):
    """The masses Z(f,x,y) and one move, by brute force."""
    n, F = P.n, P.F
    pi = {Y: P.count[P.bot][Y]*P.count[Y][P.top]/F for Y in P.rk}
    join = {(a, b): P.join(a, b) for a in P.rk for b in P.rk}
    mean = {}
    for f in range(n + 1):
        for x in range(f, n + 1):
            for y in range(x, n + 1):
                k = f + y - x
                memo, tot = {}, 0
                for C in flags:
                    key = C[f], C[x], C[y]
                    if key not in memo:
                        memo[key] = sum(pi[Y] for Y in P.by[k]
                                        if Y & C[x] == C[f] and join[Y, C[x]] == C[y])
                        assert memo[key] > 0
                    tot += log(memo[key])
                mean[f, x, y] = tot/F
    for (f, x, y), v in mean.items():
        if x < y:
            gain = P.A(f, x+1) - P.A(f+1, x+1)
            assert v >= mean[f+1, x+1, y] + gain - TOL
        if f < x:
            gain = P.A(x-1, y) - P.A(x-1, y-1)
            assert v >= mean[f, x-1, y-1] + gain - TOL


def test_faces(P, symmetric):
    d = P.n - 1
    for p in (2, 2.25, 2.5, 3, 3.5, 4, 5, 7):
        assert log(P.W) + d*log(2**p - 2) <= p*log(P.N) + TOL
    if symmetric:
        assert P.F >= 2**d*math.factorial(d) and P.N > 2.40286**d


# ---------- the sections of Section 9, small cases ----------
def pairs(n, r, J):
    """Sets S (disjoint adjacent pairs) and T (alternating signs)."""
    sign = [(-1)**(i//2) for i in range(n)]
    for S in combinations(range(n), r):
        left, ok = list(S), True
        while left and ok:
            ok = len(left) > 1 and left[1] == left[0] + 1
            left = left[2:]
        if ok:
            for T in combinations(S, J):
                if all(sign[a] != sign[b] for a, b in zip(T, T[1:])):
                    yield S, T


def by_states(n, r, J):
    """The same number from the transfer rule of the paper."""
    now = {((0, 1), 0, 0): 1}
    for _ in range(n//2):
        new = Counter()
        for ((p, j), s, t), c in now.items():
            for q in (0, 1):
                for w in ((0, 2) if p == q == 0 else (p + q,)):
                    for b in range(min(w, j) + 1):
                        new[(q, 1 - j + b), s + w, t + b] += c*(w if b else 1)
        now = new
    return sum(c for ((p, _), s, t), c in now.items() if (p, s, t) == (0, r, J))


def test_section(n, r, J):
    d = r - J + 1
    assert n//2 - 1 + J - 2 <= r
    g = lambda i: math.prod(4*k - 1 - 2*i for k in range(1, n//2))   # sign changes
    B = [[g(i)*i**e for e in range(J - 1)] for i in range(n)]
    listed = list(pairs(n, r, J))
    # the rule starts as if a mark had been made with the sign opposite to block 1
    assert sum((T[0]//2) % 2 == 0 for S, T in listed) == by_states(n, r, J) > 0
    Q0 = Polytope(f"cyclic({n},{r})", cyclic(n, r))
    verts = {}
    for f, k in Q0.rk.items():                       # vertices of the section
        if 0 < k <= J:
            f = sorted(f)
            ker = kernel([[B[i][e] for i in f] for e in range(J - 1)] , len(f))
            if len(ker) == 1 and (all(x > 0 for x in ker[0]) or all(x < 0 for x in ker[0])):
                s = sum(ker[0])
                verts[frozenset(f)] = tuple(sum(x/s*i**e for x, i in zip(ker[0], f))
                                            for e in range(1, r + 1))
    for S, T in listed:
        assert frozenset(T) in verts
    pts = list(verts.values())
    base = pts[0]
    dirs, _ = echelon([[a - b for a, b in zip(p, base)] for p in pts[1:]])
    assert len(dirs) == d
    piv = [next(i for i, x in enumerate(v) if x) for v in dirs]
    P = Polytope(f"section({n},{r},{J})", [tuple(p[i] for i in piv) for p in pts])
    assert P.F >= math.factorial(d - 1)*len(listed) and P.N <= Q0.N < 2**n
    return P, len(listed)


def main():
    zoo = [(f"simplex {d}", simplex(d), 0) for d in range(1, 6)]
    zoo += [(f"cube {d}", cube(d), 1) for d in range(1, 5)]
    zoo += [(f"cross {d}", cross(d), 1) for d in range(2, 6)]
    zoo += [("cyclic(7,4)", cyclic(7, 4), 0), ("cyclic(8,5)", cyclic(8, 5), 0),
            ("24-cell", CELL24, 1),
            ("simplex 2 x simplex 2", times(simplex(2), simplex(2)), 0),
            ("octahedron x segment", times(cross(3), [(0,), (1,)]), 1),
            ("pyramid over the cube", [p + (0,) for p in cube(3)] + [(0, 0, 0, 1)], 0),
            ("simplex 3 x segment x segment",
             times(times(simplex(3), [(0,), (1,)]), [(0,), (1,)]), 0)]
    for i in range(6):
        zoo.append((f"random 3-{i}", rand(3, 9, 0, 1 + i % 2), 0))
        zoo.append((f"random symmetric 3-{i}", rand(3, 5, 1, 1 + i % 2), 1))
        zoo.append((f"random 4-{i}", rand(4, 9, 0, 1), 0))
        zoo.append((f"random symmetric 4-{i}", rand(4, 6, 1, 1), 1))
    moves = 0
    for name, pts, sym in zoo:
        P = Polytope(name, pts)
        flags = P.flags()
        assert len(flags) == P.F
        V = test_promotion(P, flags)
        for _ in range(5):
            test_step(P, flags)
        for t in range(4):
            test_bases(P, flags, V, t % 2)
        test_entropy(P)
        test_cuts(P)
        if P.N <= 130:
            test_moves(P, flags)
            moves += 1
        test_faces(P, sym)
        print(f"{name}: d = {P.n-1}, N = {P.N}, F = {P.F}")
    print(f"{len(zoo)} polytopes passed, {moves} of them also the single moves")
    for a, b in ((cube(2), simplex(3)), (cyclic(6, 3), simplex(1)), (cross(3), cross(2))):
        X, Y, Z = Polytope("", a), Polytope("", b), Polytope("", times(a, b))
        assert Z.N == X.N*Y.N and Z.W == X.W*Y.W
    print("N and W are multiplicative on three products")
    for n, r, J in ((6, 4, 2), (8, 4, 2), (8, 4, 3), (8, 6, 2), (8, 6, 3), (10, 6, 4)):
        P, k = test_section(n, r, J)
        test_cuts(P)
        test_faces(P, 0)
        print(f"{P.name}: d = {P.n-1}, pairs = {k}, N = {P.N}, F = {P.F}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    main()
