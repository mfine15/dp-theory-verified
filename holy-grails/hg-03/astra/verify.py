#!/usr/bin/env python3
"""Finite checks for SOLUTION.md. Python 3.10+, standard library only."""
import itertools as it
import math
import operator
import random
from fractions import Fraction as Q
from functools import reduce

if not __debug__:
    raise RuntimeError("Run without -O. These checks use assertions.")


def xor(xs):
    return reduce(operator.xor, xs, 0)


def chi(row, subset):
    return (-1) ** ((row & subset).bit_count())


def layer(d, size):
    return [sum(1 << i for i in t) for t in it.combinations(range(d), size)]


def short_products(scopes, labels, limit, ell):
    moments = {}
    for r in range(2 * limit + 1):
        for inds in it.combinations(range(len(scopes)), r):
            u = xor(scopes[i] for i in inds)
            if r and u == 0:
                raise ValueError("short even cover")
            if r > limit and u.bit_count() <= 2 * ell:
                raise ValueError("medium boundary too small")
            if r <= limit:
                if u in moments:
                    raise ValueError("short even cover via ambiguous representation")
                moments[u] = math.prod(labels[i] for i in inds)
    return moments


def matrix(d, ell, moments):
    indices = sum((layer(d, s) for s in range(ell + 1)), [])
    return [[Q(moments.get(i ^ j, 0)) for j in indices] for i in indices]


def psd(mat):
    """Exact Schur complements, including singular zero diagonal pivots."""
    a = [row[:] for row in mat]
    for i, row in enumerate(a):
        if row[i] < 0:
            return False
        rest = [j for j in range(i + 1, len(a)) if row[j]]
        if row[i] == 0 and rest:
            return False
        for j in rest:
            ratio = row[j] / row[i]
            for k in rest:
                a[j][k] -= ratio * row[k]
    return True


def petersen():
    edges = [(i, (i + 1) % 5) for i in range(5)]
    edges += [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    edges += [(i, 5 + i) for i in range(5)]
    return [sum(1 << j for j, edge in enumerate(edges) if i in edge)
            for i in range(10)]


def check_sos():
    scopes = petersen()
    assert xor(scopes) == 0 and all(x.bit_count() == 3 for x in scopes)
    # Product -1 contradicts the actual relation, but degree four is feasible.
    signs = [-1] + [1] * 9
    assert math.prod(signs) == -1
    moments = short_products(scopes, signs, 2, 2)
    assert psd(matrix(15, 2, moments))
    assert sum(0 < u.bit_count() <= 3 for u in moments) == 10
    assert all(math.prod(chi(x, u) for u in scopes) == 1 for x in range(1 << 15))
    obs = [Q(i - 6, 3) for i in range(10)]
    clip = [max(-1, min(1, x)) for x in obs]
    m = short_products(scopes, clip, 2, 2)
    assert psd(matrix(15, 2, m)) and [m[e] for e in scopes] == clip
    for b, z in zip(obs, clip):
        for x in (Q(j, 10) for j in range(-10, 11)):
            assert (b - x)**2 >= (b - z)**2 + (x - z)**2
    # Omitting the forced pair products destroys PSD.
    assert not psd(matrix(15, 2, {0: 1, **dict(zip(scopes, signs))}))
    # Negative controls for both hypotheses.
    for family, L, reason in [(scopes, 1, "medium"), ([3, 5, 6], 2, "short")]:
        try:
            short_products(family, [1] * len(family), L, 2)
        except ValueError as exc:
            assert reason in str(exc)
        else:
            raise AssertionError(reason)
    # Two distinct exact minimizers in the noiseless all-positive case.
    sparse = short_products(scopes, [1] * len(scopes), 2, 2)
    assert sparse.get(1, 0) == 0 and chi(0, 1) == 1
    assert all(sparse[u] == chi(0, u) for u in scopes)


def check_kikuchi():
    # Rectangular odd-arity XOR lift, and same-layer even-arity lift.
    for d, k, ell in [(8, 3, 3), (9, 4, 3), (10, 5, 4)]:
        rows, cols = layer(d, ell), layer(d, ell + k % 2)
        edges = layer(d, k)
        row = 57
        signs = {u: chi(row, u) for u in edges}
        K = [[signs.get(i ^ j, 0) for j in cols] for i in rows]
        deg = math.comb(ell, k // 2) * math.comb(d - ell, (k + 1) // 2)
        mult = math.comb(k, k // 2) * math.comb(d - k, ell - k // 2)
        assert len(rows) * deg == len(edges) * mult
        assert all(sum(x*x for x in r) == deg for r in K)
        assert all(sum(v * chi(row, j) for v, j in zip(r, cols)) == deg * chi(row, i)
                   for i, r in zip(rows, K))
        if k % 2:
            assert not any((i ^ j).bit_count() == k for i in rows for j in rows)
        # One flipped edge strictly reduces the planted bilinear form.
        assert (len(edges) - 2) * mult < deg * len(rows)


def check_fourier_and_sampling():
    for k in range(1, 6):
        rows = [0, 0, 1, 5, 7, 9]
        m = 1 << k
        par = [Q(sum(chi(x, u) for x in rows), len(rows)) for u in range(m)]
        cells = [sum(chi(b, u)*par[u] for u in range(m)) / m for b in range(m)]
        assert cells == [Q(sum((x % m) == b for x in rows), len(rows)) for b in range(m)]
        assert [sum(chi(b, u)*cells[b] for b in range(m)) for u in range(m)] == par
    alpha = Q(1, 16)
    ramp = lambda err: max(0, min(1, (err - alpha/2)/(alpha/4)))
    assert ramp(Q(1, 2)) == 1 and ramp(alpha/2) == 0
    scores = [2, 1, 3, 3, 3, 3, 3, 3, 3]
    acc = [math.exp((s - 3)/2) for s in scores]
    raw = [math.exp(s/2) for s in scores]
    assert all(math.isclose(a/sum(acc), b/sum(raw)) for a, b in zip(acc, raw))
    # Verify a finite enumeration under mixed arities, including deduplication.
    d = 5
    support = sum((layer(d, j) for j in [1, 2, 3]), [])
    hist = [0] * (d+1)
    for tup in it.product(support, repeat=3):
        hist[xor(tup).bit_count()] += 1
    assert sum(hist) == len(support)**3 and hist[0] > 0
    for r in range(4):
        assert sum(hist[:r+1]) <= 4**9 * 9**4.5 * d**((9+r)/2)
    assert xor([7, 7]) == 0 and len(set([7, 7])) == 1


def check_product_privacy():
    p, q = [.18, .44, .68, .21], [.19, .40, .65, .25]

    def product_law(params):
        return [math.prod(t if bit else 1-t for t, bit in zip(params, bits))
                for bits in it.product([0, 1], repeat=len(params))]
    P, R = product_law(p), product_law(q)
    eps = max(abs(math.log(a/b)) for a, b in zip(P, R))
    aff = sum(math.sqrt(a*b) for a, b in zip(P, R))
    direct = math.prod(math.sqrt(a*b)+math.sqrt((1-a)*(1-b)) for a, b in zip(p, q))
    assert math.isclose(aff, direct) and eps < 1
    assert sum((a-b)**2 for a, b in zip(p, q)) <= 16*eps**2
    # Repeating a shared bit breaks affinity tensorization.
    shared = math.sqrt(.3*.7)*2
    assert shared**8 < shared
    assert math.sqrt(.99/5)-math.sqrt(.02) > 1/math.sqrt(32)


def check_walsh_envelope():
    rng = random.Random(391)
    for A in [0.1, 1.5, 40.0]:
        for _ in range(50):
            size = 16
            h = [1.] + [0.] * (size-1)
            D = [2.] + [0.] * (size-1)
            density = [1.] * size
            R, var = [0.] * size, [0.] * size
            history = []
            y = 0.
            for t in range(8):
                # Query choice depends on prior observation, including repeated scopes.
                u = (3*t + int(abs(9*y))) % size
                a = .24 if y > 0 else -.12
                c = a*a*(1+a*a)
                w = rng.gauss(0, 1) + rng.choice([-a, a])
                y = w + a*(chi(1, u) + chi(3, u))
                xi = math.tanh(a*w)
                for x in range(size):
                    ratio = 2/(1 + math.exp(-2*chi(x, u)*a*w))
                    assert math.isclose(ratio, 1 + chi(x, u)*xi)
                    density[x] *= ratio
                var = [var[v] + c*h[v ^ u]**2 for v in range(size)]
                h = [h[v] + xi*h[v ^ u] for v in range(size)]
                R = [max(R[v], (h[v]-int(v == 0))**2 - A*var[v]) for v in range(size)]
                D = [D[v] + 2*A*c*D[v ^ u] for v in range(size)]
                history.append((u, c, h, D))
                for v in range(size):
                    f = sum(chi(x, v)*density[x] for x in range(size))/size
                    assert abs(f - h[v]) < 1e-12
                    if v:
                        conditional = sum(density[x] for x in range(size) if chi(x, v) == -1)*2/size
                        assert abs(conditional - h[0] + h[v]) < 1e-12
            E = [2*r for r in R]
            b = sum(c for u, c, h, D in history)
            for u, c, h, D in history:
                E = [E[v]+2*A*c*E[v ^ u] for v in range(size)]
                assert all(h[v]**2 <= D[v] + E[v] + 1e-12 for v in range(size))
                assert sum(D[1:]) <= 2*math.expm1(2*A*b) + 1e-12
                assert sum(E) <= 2*math.exp(2*A*b)*sum(R) + 1e-12
    # Two distinct observed parities leak their XOR through a second-order term.
    assert sum(chi(x, 3)*(1+.5*chi(x, 1))*(1+.5*chi(x, 2)) for x in range(4))/4 == .25


def check_martingale():
    # Exact finite branching with path-dependent spending.
    for A in [0.5, 2, 6, 100]:
        lhs = ev = 0.
        for path in it.product([-1, 1], repeat=10):
            val = var = peak = 0.
            for sign in path:
                scale = .4 if val < 0 else .7
                val += sign*scale
                var += scale**2
                peak = max(peak, val*val-A*var)
            lhs += peak / 1024
            ev += var / 1024
        assert lhs <= 108*math.exp(-A/18)*ev
    # A final variance cannot replace each prefix in the recurrence.
    assert max(1-.5, 0-5) > max(0, 1-5)


def check_conditional_sampler_and_channels():
    gap = (2/9)*(1-math.exp(-.5))
    for j in range(1001):
        u = 1/3+j/3000
        w = math.exp(.5)
        assert w*u/(w*u+1-u)-u >= gap
        assert u-u/(u+w*(1-u)) >= gap
    for n in range(1, 200):
        for a in [Q(1, 16), Q(1, 32), Q(1, 128)]:
            j0 = n//2 if n > 1 else 1
            j1 = j0 - math.ceil(a*n/2)
            assert 0 <= j1 < j0 <= n and j0-j1 <= a*n/2+1
            assert Q(2*(j0-j1), n) >= a
            if n*a >= 4:
                assert 0 <= 1-Q(2*j0,n) <= a/4
                assert 1-Q(2*j1,n) >= a
            r = math.floor(n*a)+1
            assert n >= r and Q(r, n) > a and r <= n*a+1
    # General asymmetric channel and common reference.
    p, q = [.18, .32, .50], [.25, .48, .27]
    eta = max(abs(math.log(x/y)) for x, y in zip(p, q))
    ref = [(x+y)/2 for x, y in zip(p, q)]
    xi = [(x-y)/(x+y) for x, y in zip(p, q)]
    assert abs(sum(x*r for x, r in zip(xi, ref))) < 1e-14
    assert max(map(abs, xi)) <= math.tanh(eta/2)+1e-14
    for t in [-8, -1, 0, 1, 8]:
        assert sum(r*math.exp(t*x) for x,r in zip(xi, ref)) <= math.exp(
            0.5*(t*math.tanh(eta/2))**2) + 1e-14
    # A degenerate channel revealing the hidden sign violates finite pure privacy.
    assert 1 > math.tanh(eta/2)


def check_parameters():
    for k in [3, 4, 5, 7]:
        p = Q(k, 2)-1
        assert (Q(k, 2)-p)/2 == Q(1, 2)
        assert (Q(k, 2)-0*p)/2 == Q(k, 4)
        assert (3*p > 1) and (k != 3 or Q(3, 2)-p/2 == Q(5, 4))
        for d in [32, 96, 512]:
            ell = (k+1)//2
            assert sum(math.comb(d, j) for j in range(ell+1)) >= (d/ell)**ell
            assert math.comb(d, k) >= (d/k)**k
            assert math.comb(d, k) <= d**k
    assert Q(3, 4) + 2*Q(1, 10) == Q(19, 20)
    for eps, delta in [(1, .49), (.3, 1e-8), (.01, 1e-60)]:
        T, S, alpha = 73, 3217, .03
        l = math.log(2/delta)
        n = math.ceil(32*math.sqrt(S)*T**1.5*math.sqrt(l)/(eps*alpha))
        sig = 8*math.sqrt(T*l)/(eps*n)
        rho = 32*S*T**3/(alpha*n)**2 + 2*T/(sig*n)**2
        assert rho <= eps**2/(16*l)*(1+1e-12)
        assert rho + 2*math.sqrt(rho*l) < eps
        assert math.isclose(T/(n*sig)**2, eps**2/(64*l))
        B = eps**2/(32*math.log(1/delta))
        assert 2*B + math.sqrt(8*B*math.log(1/delta)) < eps
        assert 2*100*B + math.sqrt(800*B*math.log(1/delta)) > eps


if __name__ == "__main__":
    tests = [check_sos, check_kikuchi, check_fourier_and_sampling, check_product_privacy,
             check_walsh_envelope, check_martingale, check_conditional_sampler_and_channels, check_parameters]
    for test in tests:
        test()
        print("PASS", test.__name__)
    print("All finite checks passed. No claim about unrestricted DP follows from tests.")
