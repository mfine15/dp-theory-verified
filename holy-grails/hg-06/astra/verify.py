#!/usr/bin/env python3
"""Deterministic regression checks for SOLUTION.md, using only the stdlib.
Compressed identical rows allow tests at the actual conservative sample sizes.
This is a proof audit, not a DP software package. Run without -O.
"""
from fractions import Fraction as F
from decimal import Decimal as D, localcontext
from itertools import product, combinations
import math
import random

if not __debug__:
    raise RuntimeError("Run without -O so assertions are active")
rng = random.Random(20261216)


def params(n, d, eps=1, delta=2.0**-20, beta=1/16, K=1, gamma=.1,
           mu=.1, M=1):
    ld = math.ceil(math.log2(16/delta))
    H = math.ceil(math.log2(64/beta))
    J = math.ceil(math.log2(64*n/beta))
    V, U = 3*d+H, 3*d+J
    k = math.ceil(2+4*(ld+H)/eps)
    ell = F(128*K*K*U, n)
    a = 4*math.sqrt(V/n)+2*gamma/n
    r = 1/(1280*K*K)
    tau = 6400*M*math.sqrt(ell*ld)/(mu*eps)
    valid = (n >= 16384*K**4*V and a <= mu*r/8 and
             k*M*ell/mu <= 1/4096)
    return valid, k, ell, ld, tau, 3*a/mu+3/n**2+8*tau*math.sqrt(V/n)


def leverage_sets(groups, k, ell):
    """Exact 1D leverage filter. groups = (multiplicity, x^2) pairs."""
    sets = []
    for j in range(2*k+1):
        keep = set(range(len(groups)))
        inv_t = 8/ell-j
        while True:
            gram = sum(groups[i][0]*groups[i][1] for i in keep)
            if gram == 0:
                keep = set()
                break
            bad = {i for i in keep if groups[i][1]*inv_t > gram}
            if not bad:
                break
            keep -= bad
        sets.append(keep)
    q = min([k]+[j+sum(c for i, (c, x2) in enumerate(groups)
                         if i not in sets[j]) for j in range(k+1)])
    w = [F(sum(i in a for a in sets[k:2*k]), k) for i in range(len(groups))]
    return sets, q, w


def exhaustive():
    # Small-screen parameters probe the combinatorial lemma alone, not (1).
    # Common atoms have multiplicities. Last group is the replaced row.
    k, ell, n = 3, F(1, 4), 56
    alphabet = (0, 1, 2, 4, 17, 10**12)
    total = stable = 0
    for b in range(0, n, 2):
        for c in range(0, n-b, 3):
            common = [(b, 1), (c, 2), (n-1-b-c, 0)]
            common = [a for a in common if a[0]]
            cases = []
            for v in alphabet:
                groups = common+[(1, v)]
                S, q, w = leverage_sets(groups, k, ell)
                assert all(a <= b0 for a, b0 in zip(S, S[1:]))
                cases.append((S, q, w, sum(t*m*x for t, (m, x) in zip(w, groups))))
            p = len(common)
            for (S, q, w, g), (T, r, v, h) in combinations(cases, 2):
                total += 1
                assert abs(q-r) <= 2
                for j in range(2*k):
                    assert S[j]-{p} <= T[j+1] and T[j]-{p} <= S[j+1]
                if max(q, r) == k:
                    continue
                stable += 1
                change = sum(m*abs(w[i]-v[i]) for i, (m, _) in enumerate(common))
                assert change+w[p]+v[p] <= 4
                assert g > 0 and h > 0 and abs(h-g) <= 4*ell*min(g, h)
    assert stable > 100
    print("Exact leverage enumeration:", total, "pairs,", stable, "jointly safe")


def threshold_cascade():
    n = 10**14
    valid, k, ell, *_ = params(n, 1)
    assert valid
    r = k-1
    m = n-r
    # r identical marked rows sit barely inside t_k. One other row becomes 0.
    x2 = (m-F(1, 2))/(8/ell-k-r)
    common = [(m-1, 1), (r, x2)]
    a, q, w = leverage_sets(common+[(1, 1)], k, ell)
    b, qp, wp = leverage_sets(common+[(1, 0)], k, ell)
    assert q == qp == r
    assert 1 in a[k] and 1 not in b[k] and 1 in b[k+1]
    hard_change = r
    smoothed = r*(w[1]-wp[1])
    assert hard_change > 4 and smoothed == F(r, k) < 1
    assert all(s-{2} <= t for s, t in zip(a, b[1:]))
    # Negative control: direct, unfiltered maximum-leverage gate.
    good, new = [(n-1, 1), (1, 1)], [(n-1, 1), (1, 10**50)]
    _, qc, wc = leverage_sets(good, k, ell)
    _, qn, wn = leverage_sets(new, k, ell)
    assert (qc, qn, wc[-1], wn[-1]) == (0, 1, 1, 0)
    assert F(1, n) < ell/8 < F(10**50, 10**50+n-1)
    assert k/2 > 1   # jumping to zero here would violate sensitivity one
    assert leverage_sets([(n, 0)], k, ell)[1] == k
    print("Hard filter changed", r, "common rows, averaged mass", smoothed)


def mask(t, B):
    return min(1, max(0, 4*(B+F(1, 2)-abs(t))))


def exact_window():
    # All features 1. Identity link, M=2. All candidate solutions are < M.
    # Place the exact fitted predictor on both sides of the safety boundary.
    n = 10**14
    ok, k, ell, *_ = params(n, 1, mu=1, M=2, gamma=0)
    assert ok
    B = F(1, 2)
    width = 1024*2*ell
    def score(b):
        return min(F(k, 2), max(0, (mask(b, B)-F(1, 6))/width))
    for target in (F(0), F(1, 6), F(1, 6)+width/2,
                   F(1, 6)+width*k/2, F(1, 2), F(1)):
        b = 1-target/4
        y = b*F(n+1, n)
        assert abs(y) <= 2
        for yp in (-10**30, -1, 0, 1, 10**30):
            bp = ((n-1)*y+min(2, max(-2, yp)))/(n+1)
            assert abs(bp) < 2 and n*(bp-b)**2 <= 400**2*ell
            assert abs(score(b)-score(bp)) <= 1
            if target == F(1, 6) and yp < 0:
                assert score(b) == 0 < score(bp)
    # A too-small cap can flatten the link inside the certified region.
    assert mask(F(1, 2), B) == 1
    assert min(F(1, 4), F(1, 2)) == min(F(1, 4), F(3, 5))
    print("Exact fitted-window transitions and clipping negative control passed")


def root(n, count, positives):
    # Scalar axis of an orthogonal design. Return its fitted logit, not beta.
    # Normalized sigmoid response y = +/- 1/2.
    with localcontext() as ctx:
        ctx.prec = 84
        lo, hi = D(-100), D(100)
        p = D(positives)/D(count)
        for _ in range(245):
            mid = (lo+hi)/2
            g = 1/(1+(-mid).exp()) - p + mid/n
            if g > 0:
                hi = mid
            else:
                lo = mid
        assert hi-lo < D("1e-68")
        return (lo+hi)/2


def gate(s, ld, eps=1):
    if s <= 0:
        return 0.
    t = (1+2*ld/eps-s)*eps/2
    return .5*math.exp(-t) if t >= 0 else 1-.5*math.exp(t)


def logistic_mechanism():
    n = 10**14
    valid, k, ell, ld, tau, bound = params(n, 2)
    assert valid and bound < .001
    assert not params(1000, 2)[0]
    B, mu = .5, .1
    assert mu < math.exp(-1.5)/(1+math.exp(-1.5))**2
    # A two-axis design with one feature rescaled by 10^-12. Population
    # second moment diag(scale^2)/2, whitened feature norms sqrt(2).
    count = n//2
    assert F(1, count) < ell/8
    pos = (52*count//100, 49*count//100)
    logits = [root(n, count, j) for j in pos]
    truth = [math.log(j/(count-j)) for j in pos]
    assert math.hypot(*truth)/math.sqrt(2) < .1 and max(map(abs, truth)) < B
    assert all(mask(float(t), B) == 1 for t in logits)
    s = min(k/2, (1-1/6)*mu/(1024*float(ell)))
    assert s == k/2 and gate(s, ld) > .999
    for i, j in enumerate(pos):
        movement = float(abs(root(n, count, j-1)-logits[i]))*math.sqrt(count)
        assert 0 < movement <= 200*math.sqrt(ell)/mu
    success = 0
    for _ in range(500):
        if rng.random() >= gate(s, ld):
            continue
        z = [rng.gauss(0, 1) for i in range(2)]
        base = [float(t)+tau*w/math.sqrt(count) for t, w in zip(logits, z)]
        scale = (1., 1e-12)
        out = [float(t)/a+tau*w/(math.sqrt(count)*a)
               for t, w, a in zip(logits, z, scale)]
        pred = [b*a for b, a in zip(out, scale)]
        assert math.dist(base, pred) < 1e-15
        success += math.dist(pred, truth)/math.sqrt(2) <= bound
    assert success >= 490
    # Saturation: identical unit features and almost perfectly separated
    # labels. Ridge is present but alone gives a wildly unstable center.
    a, b = root(n, n, n), root(n, n, n-1)
    sensitivity = float(abs(a-b))*math.sqrt(n)
    nominal = 200*math.sqrt(ell)/mu
    assert mask(float(a), B) == mask(float(b), B) == 0
    assert sensitivity > 1000*nominal and sensitivity/tau > 100
    print("Compressed logistic release:", success, "/500 within", f"{bound:.4g}",
          "at condition 1e24. Ungated sensitivity / safe bound =", f"{sensitivity/nominal:.3g}")


def gaussian_privacy():
    # Deliberately test the analytical envelope, not just tiny actual changes.
    for eps, ld, beta in product((1., .25, .01), (8, 24, 80), (.25, .01)):
        delta = 16*2.**(-ld)
        H = math.ceil(math.log2(64/beta))
        k = math.ceil(2+4*(ld+H)/eps)
        ell = 1/(4096*k)
        upper = 4*ell+8*ld*ell+eps/8+eps**2/(1024*ld)
        assert upper < eps/2
        assert math.sqrt(2)*math.exp(-ld)+2*math.exp(-2*ld) < delta/4
        assert gate(1, ld, eps) <= delta/32 and gate(0, ld, eps) == 0
        assert 1-gate(k/2, ld, eps) < beta/16
        for j in range(200):
            s = (1+2*ld/eps)+rng.uniform(-5, 5)/eps
            p, q = gate(s, ld, eps), gate(s+rng.uniform(-1, 1), ld, eps)
            assert max(abs(math.log(p/q)), abs(math.log((1-p)/(1-q)))) <= eps/2+1e-12
            e = rng.uniform(-4*ell, 4*ell)
            u = eps/(32*math.sqrt(ld))
            z = rng.uniform(-2, 2)*math.sqrt(ld)
            lr = -.5*math.log1p(e)+.5*e*z*z+z*(1+e)*u+.5*(1+e)*u*u
            direct = -.5*math.log(1+e)+.5*((1+e)*(z+u)**2-z*z)
            assert abs(direct-lr) < 2e-13 and lr <= upper
    # Raw Gram inverse noise collapses under one unbounded replacement.
    # E = [-0.001,0.001] has probability near 1 under sd 1e-6.
    assert math.erf(1000/math.sqrt(2)) > math.e*math.erf(.001/math.sqrt(2))+.9
    print("Gate and Gaussian privacy envelopes, plus raw-Gram counterexample passed")


def transpose(a):
    return [list(u) for u in zip(*a)]


def mul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def sub(a, b):
    return [[x-y for x, y in zip(u, v)] for u, v in zip(a, b)]


def comm(a, b):
    return sub(mul(a, b), mul(b, a))


def dot(a, b):
    return sum(x*y for u, v in zip(a, b) for x, y in zip(u, v))


def rotation_identities():
    # Exact rational projectors, general coordinate systems.
    for d, r in [(2, 1), (4, 2), (5, 1), (6, 3)]:
        I = [[int(i == j) for j in range(d)] for i in range(d)]
        P = [row[:] if i < r else [0]*d for i, row in enumerate(I)]
        v = [[i+1] for i in range(d)]
        reflection = sub(I, [[F(2*a[0]*b[0], dot(v, v)) for b in v] for a in v])
        Q = mul(mul(reflection, P), reflection)
        assert mul(Q, Q) == Q
        z = [[i-2] for i in range(d)]
        x = [[(2 if i < r else 1)*u[0]] for i, u in enumerate(z)]
        xx = mul(x, transpose(x))
        cross = sum(Q[j][i]*z[j][0]*z[i][0] for i in range(r) for j in range(r, d))
        energy = sum(Q[j][i]**2 for i in range(r) for j in range(r, d))
        lap, sq, attack = 0, 0, 0
        sphere, lap_v = [[0]*d for _ in range(d)], [[0] for _ in range(d)]
        for i, j in combinations(range(d), 2):
            A = [[0]*d for _ in range(d)]
            A[i][j], A[j][i] = 1, -1
            L = comm(A, P)
            da = dot(Q, L)
            lap += dot(Q, comm(A, L))
            sq += da**2
            attack += da*F(3, 8)*dot(L, xx)
            av = mul(A, v)
            sphere = sub(sphere, mul(av, transpose(av)))
            lap_v = sub(lap_v, mul(A, av))
        assert lap == -2*d*dot(P, Q)+2*r*r
        assert sq == 4*energy <= 4*r
        assert attack == 3*cross  # s=4, g=3/2
        assert lap_v == [[(d-1)*a[0]] for a in v]
        assert sphere == sub(mul(v, transpose(v)), [[dot(v, v)*t for t in a] for a in I])
    # Negative control: independent guesses have mean overlap r^2/d.
    d, r = 6, 3
    overlaps = [len(set(a) & set(range(r))) for a in combinations(range(d), r)]
    assert sum(overlaps)/len(overlaps) == r*r/d < 15*r/16
    print("Exact projector and sphere derivatives, overlap and cross-score factors passed")


def test_nonorthogonal():
    # Two-feature compressed design, common rows and one replaced row.
    # Stress-test a fit with a predictor in the sloping part of the window.
    n = 10**14
    valid, k, ell, *_ = params(n, 2, M=2, mu=1, gamma=0)
    assert valid
    B = F(1, 2)
    def outer(x, y):
        return [x*x, x*y, y*y]
    def bilinear(G, a, b):
        return G[0]*a[0]*b[0]+G[1]*(a[0]*b[1]+a[1]*b[0])+G[2]*a[1]*b[1]
    def solve(rows):
        G = [0]*3
        rhs = [0, 0]
        for c, x, y, response in rows:
            G = [a+c*b for a, b in zip(G, outer(x, y))]
            rhs = [a+c*b*max(-2, min(2, response)) for a, b in zip(rhs, (x, y))]
        det = G[0]*G[2]-G[1]**2
        inv = [F(G[2], det), F(-G[1], det), F(G[0], det)]
        b = tuple(F(n, n+1)*bilinear(inv, rhs, u) for u in [(1, 0), (0, 1)])
        W = [0]*3
        for c, x, y, _ in rows:
            assert bilinear(inv, (x, y), (x, y)) <= ell/8
            t = x*b[0]+y*b[1]
            assert abs(t) < 2    # validates the linear closed-form optimizer
            W = [a+c*mask(t, B)*z for a, z in zip(W, outer(x, y))]
        l, h = F(0), F(1)
        for _ in range(90):
            t = (l+h)/2
            a, z, c = [u-t*v for u, v in zip(W, G)]
            if a >= 0 and c >= 0 and a*c >= z*z:
                l = t
            else:
                h = t
        return G, b, l
    m = n//4
    rows = [(m, 1, 0, F(4, 5)), (m, 0, 1, F(1, 20)),
            (m, 1, 1, F(17, 20)), (m-1, 1, -1, F(3, 4))]
    G, b, h = solve(rows+[(1, 1, -1, F(3, 4))])
    assert F(1, 4) < h < 1
    for x, y in product((-1, 0, 1), repeat=2):
        for label in (-10**30, 0, 10**30):
            Gp, bp, hp = solve(rows+[(1, x, y, label)])
            diff = [u-v for u, v in zip(b, bp)]
            assert bilinear(G, diff, diff) <= 400**2*ell
            assert abs(h-hp) <= 2048*ell
    print("Exact non-orthogonal ridge updates and generalized eigenvalue bisection passed")


def check_constants():
    for K in (1, 1.25, 2, 10, 100):
        q = 1/(65536*K**4)
        assert q*math.log(3*math.e/q) <= 1/(128*K**2)
        assert 20*(math.sqrt(q)/5)**2 <= q
    for alpha in (1/16, 1/100, 1e-8):
        s = 1+16*alpha
        assert s <= 2 and (alpha*s/(16*alpha-alpha*s))**2 < 1/16
    assert F(3, 4)*F(15, 16)-F(1, 2) > F(1, 5)
    assert F(3, 10)-F(5, 4096) >= F(7, 24)
    assert F(7, 24)-F(1, 6) == F(1, 8)
    assert 192/4096 < 1/4 and 18+4*192 <= 1024
    print("Sample, window, privacy and reduction constants passed")


if __name__ == "__main__":
    check_constants()
    exhaustive()
    threshold_cascade()
    exact_window()
    test_nonorthogonal()
    logistic_mechanism()
    gaussian_privacy()
    rotation_identities()
    print("All checks passed.")

