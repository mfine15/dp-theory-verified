#!/usr/bin/env python3
"""Finite checks for SOLUTION.md. No network, external libraries, or files."""
from itertools import product, combinations, permutations
from collections import Counter
from math import sqrt, sin, pi, log, exp, ceil, isclose
from random import Random

rng = Random(12941)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def had(n):
    return [[(-1)**(bin(i & j).count("1")) for j in range(n)] for i in range(n)]


def cover(start, end):
    """Disjoint maximal dyadic intervals covering [start,end)."""
    while start < end:
        length = 1 << ((end-start).bit_length()-1)
        if start:
            length = min(length, start & -start)
        yield start, length
        start += length


def ancestors(i, h):
    return [(i >> j << j, 1 << j) for j in range(h+1)]


def sparse_dot(a, b):
    return sum(v*b.get(k, 0.) for k, v in a.items())


def norm(d):
    return sqrt(sparse_dot(d, d))


def herdisc(A):
    n = len(A[0])
    return max(min(max(abs(sum(row[j]*s for j, s in zip(J, z))) for row in A)
                   for z in product((-1, 1), repeat=len(J)))
               for r in range(n+1) for J in combinations(range(n), r))


def linear():
    for n in (1, 3, 8, 17, 64):
        h = (n-1).bit_length()
        R = [set(ancestors(j, h)) for j in range(n)]
        for width in sorted({1, min(n, 3), n}):
            L = [set(cover(max(0, i-width+1), i+1)) for i in range(n)]
            A = [[len(l & r) for r in R] for l in L]
            assert A == [[int(0 <= i-j < width) for j in range(n)] for i in range(n)]
            # Every used strategy interval is complete by the time of its release.
            assert all(a+b <= i+1 for i, l in enumerate(L) for a, b in l)
            upper = sqrt(max(map(len, L))*(h+1))
            lower = sum(0.5/sin((2*k-1)*pi/(4*width+2))
                        for k in range(1, width+1))/width
            assert lower <= upper+1e-10
            if n <= 8:
                assert herdisc(A) == 1
            if n == 64:
                print("window", width, "G* nuclear lower / dyadic upper", round(lower, 4), round(upper, 4))
    # Weighted direct sum of a Hadamard matrix and a zero block.
    H = had(8)
    block = [row+[0]*8 for row in H]+[[0]*16 for _ in H]
    assert sum(dot(r, r) for r in block)/16 == 4 and max(dot(r, r) for r in block) == 8
    assert all(dot(a, b) == 8*(i == j) for i, a in enumerate(H) for j, b in enumerate(H))
    assert herdisc(H) >= sqrt(8)
    # Sparse vs full cube: zero is accurate on the first, fails on the second.
    assert max(abs(z) for r in H for z in r) == 1
    assert max(abs(sum(r)) for r in H) == 8
    # Superposing all columns at a common prior works on the cube, not the star.
    cube = list(product((0, 1), repeat=5))
    for j in range(5):
        pairs = [(x, x[:j]+(1,)+x[j+1:]) for x in cube if x[j] == 0]
        assert Counter(z for pair in pairs for z in pair) == Counter(cube)
    assert len({tuple(int(i == j) for i in range(5)) for j in range(5)}) == 5
    # Adaptive pathwise energy: whitened identity noise on the right of prefixes.
    for i in range(8):
        for sign in (-1, 1):
            d = [sign*int(j >= i) for j in range(8)]
            assert sum((v-(d[j-1] if j else 0))**2 for j, v in enumerate(d)) == 1
    print("prefix, block, sparse, binary-pair and adaptive energy checks passed")


def causal_gap():
    # Integer certificates from Section 3, with u and v scaled by 10.
    for M, u, v, cutoff in [
        ([[1, -1], [1, 1]], [5, 5], [10, 10], 72),
        ([[1, -1, 0, 0], [1, 1, -2, 0], [1, 1, 1, -1], [1, 1, 1, 1]],
         [2, 5, 6, 7], [10, 10, 10, 4], 110),
    ]:
        n = len(M)
        assert all(row[:i+1] == [1]*(i+1) for i, row in enumerate(M))
        d = max(sum(abs(dot(a, b)) for b in M) for a in M)
        # (n+1)/(2*(1+sqrt(d/n))) > cutoff/100.
        gap = 100*(n+1)-2*cutoff
        assert gap > 0 and n*gap**2 > d*(2*cutoff)**2
        assert max(map(abs, v)) <= 10 and 100*dot(u, u) < cutoff**2
        E = [[100*(i >= j)-a*b for j, b in enumerate(v)] for i, a in enumerate(u)]
        cols = list(zip(*E))
        assert sum(abs(dot(a, b)) for a in cols for b in cols) < n*cutoff**2
    print("strict causal/offline J gaps certified on P2 and P4")


def gaussian_martingale():
    # Two nonlinear presence releases, L = [[2,0],[.5,1]], sigma = 1.
    # Shared second update depends on the first noisy observation.
    def means(b, y1):
        first = 1-b
        update = -int(y1 < 1)
        return first, int(first+update > 0)

    def whiten(b, y):
        a, c = means(b, y[0])
        z1 = (y[0]-a)/2
        return z1, y[1]-c-.5*z1

    grid = [(i+.5)/16 for i in range(-144, 144)]
    weights = [(z, exp(-z*z/2)/(16*sqrt(2*pi))) for z in grid]
    moment = 0.
    energies = set()
    lam = .7
    for z1, p1 in weights:
        y1 = 1+2*z1
        a, c = means(0, y1)
        d = ((a-means(1, y1)[0])/2, c-means(1, y1)[1]-.25)
        energy = dot(d, d)
        energies.add(energy)
        for z2, p2 in weights:
            y = y1, c+.5*z1+z2
            u, v = whiten(0, y), whiten(1, y)
            shift = dot(d, (z1, z2))
            assert abs((dot(v, v)-dot(u, u))/2-shift-energy/2) < 1e-12
            moment += p1*p2*exp(lam*shift-lam**2*energy/2)
    assert energies == {5/16, 13/16} and abs(moment-1) < 1e-11
    print("adaptive nonlinear Gaussian density ratio and martingale passed")


def phase_one(A, b):
    """Check A x <= b, x>=0 by a one-artificial-variable phase I simplex.
    Dictionary: basic_i = rhs_i - row_i * nonbasic. Maximize -artificial.
    """
    tol = 1e-9
    n, m = len(A[0]), len(A)
    rows = [list(map(float, r))+[-1., float(v)] for r, v in zip(A, b)]
    rows.append([0.]*n+[1., 0.])
    B = list(range(n, n+m))
    N = list(range(n))+[n+m]

    def pivot(i, j):
        r = rows[i]
        p = r[j]
        r[:] = [v/p for v in r]
        r[j] = 1./p
        for k, s in enumerate(rows):
            if k == i:
                continue
            q = s[j]
            if q:
                s[:] = [a-q*t for a, t in zip(s, r)]
                s[j] = -q/p
        B[i], N[j] = N[j], B[i]

    start = min(range(m), key=lambda i: b[i])
    if b[start] >= -tol:
        return True
    pivot(start, n)
    for _ in range(10000):
        js = [j for j in range(n+1) if rows[m][j] < -tol]
        if not js:
            if rows[m][-1] < -tol:
                return False
            sol = [0.]*n
            for i, k in enumerate(B):
                if k < n:
                    sol[k] = rows[i][-1]
            assert min(sol) >= -1e-7
            assert all(dot(r, sol) <= v+1e-7 for r, v in zip(A, b))
            return True
        j = min(js, key=N.__getitem__)
        ratios = [(rows[i][-1]/rows[i][j], i) for i in range(m) if rows[i][j] > tol]
        best = min(ratios)[0]
        i = min((i for q, i in ratios if q <= best+1e-11), key=B.__getitem__)
        pivot(i, j)
    raise AssertionError("simplex iteration limit")


def reconstruct(X, answers, edges, dates, radius, beta, a=2., delta=0., causal=True, adaptive=False):
    """Unroll clique cones into leaf masses, checking all prefix subspaces.
    Maximal cliques suffice: enlargement only adds successful inputs.
    """
    n = len(X)
    labels = []
    for t in range(len(dates)):
        v = [row[t] for row in answers]
        cand = {frozenset(i for i, z in enumerate(v) if y <= z <= y+2*radius) for y in v}
        labels.append([c for c in cand if not any(c < d for d in cand)])
    leaves = list(product(*labels))
    L = len(leaves)
    strategies = [(i,)*L for i in range(n)]
    if adaptive:
        assert causal and dates == [1, 2]
        # One first input, one legal continuation for each first output.
        strategies = []
        for first in {x[0] for x in X}:
            choices = [i for i, x in enumerate(X) if x[0] == first]
            for branch in product(choices, repeat=len(labels[0])):
                responses = dict(zip(labels[0], branch))
                strategies.append(tuple(responses[y[0]] for y in leaves))
    pairs = [(u, v) for u in strategies for v in strategies if u != v
             and all(i == k or (i, k) in edges for i, k in zip(u, v))]
    m = n*L + (len(pairs)*L if delta else 0)
    A, b = [], []

    def add(terms, rhs, eq=False):
        row = [0.]*m
        for j, c in terms:
            row[j] += c
        A.append(row)
        b.append(rhs)
        if eq:
            A.append([-x for x in row])
            b.append(-rhs)

    for i in range(n):
        add([(i*L+j, 1) for j in range(L)], 1, True)
    for strategy in strategies:
        add([(i*L+j, -1) for j, (i, leaf) in enumerate(zip(strategy, leaves))
             if all(i in C for C in leaf)], beta-1)
    if causal:
        for t, date in enumerate(dates):
            for i, k in combinations(range(n), 2):
                if X[i][:date] != X[k][:date]:
                    continue
                for prefix in {z[:t+1] for z in leaves}:
                    add([(u*L+j, sign) for j, z in enumerate(leaves) if z[:t+1] == prefix
                         for u, sign in ((i, 1), (k, -1))], 0, True)
    for e, (u, v) in enumerate(pairs):
        for j, (i, k) in enumerate(zip(u, v)):
            terms = [(i*L+j, 1), (k*L+j, -a)]
            if delta:
                terms.append(((n+e)*L+j, -1))
            add(terms, 0)
        if delta:
            add([((n+e)*L+j, 1) for j in range(L)], delta)
    return phase_one(A, b)


def cone_checks():
    assert not phase_one([[1], [-1]], [1, -2])
    assert phase_one([[1], [-1]], [2, -2])
    X = [(0,), (1,)]
    edges = [(0, 1), (1, 0)]
    for delta in (0., .1, .4):
        # Optimal success for binary testing via symmetric randomized response.
        cutoff = (1-delta)/3
        for diff in (-.001, .001):
            assert reconstruct(X, X, edges, [1], 0, cutoff+diff, delta=delta) == (diff > 0)
        assert reconstruct(X, X, edges, [1], .5, 0, delta=delta)
    X = list(product((0, 1), repeat=2))
    E = [(i, j) for i, x in enumerate(X) for j, y in enumerate(X)
         if sum(u != v for u, v in zip(x, y)) == 1]
    # Prefix release at radius zero is exact reconstruction. Success = (2/3)^2.
    for Y in ([(i, i+j) for i, j in X], X):
        assert reconstruct(X, Y, E, [1, 2], 0, .56)
        assert not reconstruct(X, Y, E, [1, 2], 0, .55)
        assert reconstruct(X, Y, E, [1, 2], 1, 0)
    # Valid causal target under a promise. Early answers are 0,1,2.
    # A future public bit selects which adjacent pair is legal.
    Z = [(0, 0), (1, 0), (1, 1), (2, 1)]
    graph = [(0, 1), (1, 0), (2, 3), (3, 2)]
    early = [(v,) for v, _ in Z]
    assert reconstruct(Z, early, graph, [1], .5, 0, causal=False)
    assert not reconstruct(Z, early, graph, [1], .5, 0)
    assert reconstruct(Z, early, graph, [1], 1, 0)
    # Deliberately noncausal target as a second control.
    Y = [(j,) for i, j in X]
    assert reconstruct(X, Y, E, [1], 0, .34, causal=False)
    assert not reconstruct(X, Y, E, [1], 0, .34)
    # Distinct with two insertions of the same item vs no-ops.
    Y = [(i, int(i+j > 0)) for i, j in X]
    assert reconstruct(X, Y, E, [1, 2], .5, 0)
    assert not reconstruct(X, Y, E, [1, 2], 0, .2)
    print("clique-cone LP: binary DP thresholds, prefix, window, distinct and causality passed")


def adaptive_games():
    # Forced-correlation example from the referee's two-step game.
    X = [(0, 0), (1, 0), (1, 1), (2, 0)]
    Y = [(0, 2), (1, 0), (1, 2), (2, 0)]
    E = [(i, j) for i in range(4) for j in range(4) if i != j and {i, j} != {0, 3}]
    assert reconstruct(X, Y, E, [1, 2], .5, .4)
    assert not reconstruct(X, Y, E, [1, 2], .5, .49, adaptive=True)
    assert reconstruct(X, Y, E, [1, 2], .5, .5, adaptive=True)
    # Approximate privacy, including pairs that coincide on one branch.
    E = [(1, 2), (2, 1)]
    for beta in (.29, .31):
        assert reconstruct(X, Y, E, [1, 2], .5, beta, delta=.1, adaptive=True) == (beta > .3)
    # Exact stateful rounding. The second answer uses the hidden low bit
    # of the unrounded first draw. Compare every deterministic response.
    def law(response):
        hist = Counter()
        for draw, coin in product(range(4), range(2)):
            y = draw/4
            label = int(y >= .5)
            second = (response[label]+int(4*y) % 2+coin >= 2)
            hist[label, second] += 1
        return hist

    fixed = [law((i, i)) for i in range(2)]
    for response in product(range(2), repeat=2):
        actual = law(response)
        masses = [fixed[response[a]][a, b] for a, b in product(range(2), repeat=2)]
        assert sum(masses) == 8
        assert masses == [actual[a, b] for a, b in product(range(2), repeat=2)]
    print("adaptive LP, path normalization and stateful rounding passed")


def nonlinear():
    # Finite noisy choice kernel, one selected row, and exact likelihood ratios.
    n = 8
    H = had(n)
    eta = .45
    probs = {}
    for x in product((0, 1), repeat=n):
        z = [dot(row, [v-.5 for v in x]) for row in H]
        assert sum(t*t for t in z) == n*n/4
        weights = [exp(eta*abs(v)/2) for v in z]
        probs[x] = [v/sum(weights) for v in weights]
        for k in range(1, n):
            assert sorted(map(abs, z), reverse=True)[k] <= n/(2*sqrt(k))
    for x, p in probs.items():
        for j in range(n):
            y = x[:j]+(1-x[j],)+x[j+1:]
            assert max(u/v for u, v in zip(p, probs[y])) <= exp(eta)+1e-12
    # Expectation before clipping, with zero-mean Laplace value noise, is nonlinear.
    def mean0(k):
        x = (1,)*k+(0,)*(n-k)
        return (k-n/2)*probs[x][0]
    assert abs(mean0(2)-2*mean0(1)+mean0(0)) > 1e-4
    for n in (4, 16, 64, 256, 1024):
        eps = 1/sqrt(n)
        k = ceil(n*eps)
        # Compare the algebraic scales without hidden constants or logarithms.
        assert isclose(n*sqrt(k)/(n*eps+k), .5*sqrt(n/eps))
        assert isclose((n/sqrt(k)+sqrt(k)/eps), 2*sqrt(n/eps))
        assert isclose(min(n, sqrt(n)/eps)/sqrt(n/eps), n**.25)
    # Correlated Gaussian integration by parts on a non-affine Bernoulli mean.
    # Independent quadrature for both sides using correlated v_1=1, v_2=-1.
    left = right = 0.
    for i in range(-4500, 4501):
        g = i/500
        p = 1/(1+exp(-g))
        q = 1-p
        den = exp(-g*g/2)/(500*sqrt(2*pi))
        # Conditional mean p + 2q + 3pq.
        left += den*g*(p+2*q+3*p*q)
        right += den*p*q*(1-2+3*(q-p))
    assert abs(left-right) < 1e-11 and abs(left) > .1
    print("nonlinear selection, Hadamard tradeoff and logistic integration checks passed")


def counts(x, U):
    a = [0]*U
    result = []
    for e in x:
        if e:
            a[abs(e)-1] += 1 if e > 0 else -1
        result.append(tuple(a))
    return list(zip(*result))


def runs(bits):
    i = None
    for j, bit in enumerate(bits+[False]):
        if bit and i is None:
            i = j
        if not bit and i is not None:
            yield i, j
            i = None


def left_rows(x, U, L, orientations):
    C = counts(x, U)
    T = len(x)
    h = (T-1).bit_length()
    promote = [T]*U
    rank = {}
    seen = Counter()
    left = []
    for t, event in enumerate(x):
        if event:
            u = abs(event)-1
            seen[u] += 1
            if seen[u] == L+1:
                promote[u] = t
                rank[u] = len(rank)+1
        row = {}
        for o in orientations:
            for node in ancestors(t, h):
                row[o, "light", node] = sqrt(4*len(orientations)*(L+1)*(h+1))
                for u, p in rank.items():
                    c = o*C[u][t]
                    sign, r = (1, 1-c) if c <= 0 else (-1, c)
                    assert 1 <= r <= T+1 and p <= T//L
                    row[o, p, sign, r, node] = sqrt(4*len(orientations)*(h+1)/r)
        B = 2*(h+1)*sqrt(L+1+T//L)
        assert norm(row) <= len(orientations)*B+1e-9
        left.append(row)
    return left, promote, rank


def secants(x, targets, U, L):
    C = counts(x, U)
    T = len(x)
    h = (T-1).bit_length()
    modes = [(1,), (-1,), (1, -1)]
    rows = {}
    for mode in modes:
        rows[mode], promote, rank = left_rows(x, U, L, mode)
    checks = 0
    for y in targets:
        k = sum(int(bool(a))+int(bool(b)) for a, b in zip(x, y) if a != b)
        if not k:
            continue
        D = counts(y, U)
        coeff = Counter()
        for o in (1, -1):
            nrun = 0
            for u in range(U):
                c = [o*v for v in C[u]]
                d = [o*(b-a) for a, b in zip(C[u], D[u])]
                for sign in (-1, 1):
                    for r in range(1, max(sign*v for v in d)+1):
                        for i, j in runs([sign*v >= r for v in d]):
                            nrun += 1
                            if j > promote[u] and r <= T+1:
                                for node in cover(max(i, promote[u]), j):
                                    key = (o, rank[u], sign, r, node)
                                    assert key not in coeff
                                    coeff[key] = sign*sqrt(r)/k
                            if i < promote[u]:
                                end = min(j, promote[u])
                                level = 1-r if sign > 0 else r
                                mask = [i <= t < end and v == level for t, v in enumerate(c)]
                                for a, b in runs(mask):
                                    for node in cover(a, b):
                                        coeff[o, "light", node] += sign/k
            assert nrun <= k
            for light, bound in ((True, L+1), (False, 1)):
                energy = sum(v*v for key, v in coeff.items()
                             if key[0] == o and (key[1] == "light") == light)
                assert energy <= 2*(h+1)*bound+1e-8
        for mode in modes:
            right = {key: v/sqrt(4*len(mode)*(h+1)*(L+1 if key[1] == "light" else 1))
                     for key, v in coeff.items() if key[0] in mode}
            assert norm(right) <= 1+1e-9
            def present(c):
                return c != 0 if len(mode) == 2 else mode[0]*c > 0
            for t, row in enumerate(rows[mode]):
                exact = sum(present(b[t])-present(a[t]) for a, b in zip(C, D))/k
                assert abs(sparse_dot(row, right)-exact) < 1e-9
            checks += 1
    return checks


def distinct_checks():
    streams = list(product((0, 1, -1, 2, -2), repeat=3))
    total = sum(secants(x, streams, 2, 1) for x in streams)
    for _ in range(10):
        x = rng.choices([0, 1, -1, 2, -2, 3], k=31)
        ys = [rng.choices(range(-4, 5), k=31) for _ in range(20)]
        total += secants(x, ys, 4, 5)
    total += secants([-1]*12, [[1]*12], 1, 2)
    prefix = [-4, -4, 2, -4, 2, -2, 1]
    x = prefix+[1, 1, 1, -4]
    y = prefix+[3, 3, 3, 2]
    for mode in [(1,), (-1,), (1, -1)]:
        a, _, ra = left_rows(x, 4, 2, mode)
        b, _, rb = left_rows(y, 4, 2, mode)
        assert ra == {3: 1, 1: 2, 0: 3} and rb == {3: 1, 1: 2, 2: 3}
        assert a[:len(prefix)] == b[:len(prefix)]
        for i, j in product(range(len(prefix)), repeat=2):
            assert sparse_dot(a[i], a[j]) == sparse_dot(b[i], b[j])

    # Check capped-trajectory sensitivity and bias on every small stream.
    for b in (1, 2, 3):
        hats = {}
        for x in streams:
            paths = counts(x, 2)
            cap = [0]*3
            for path in paths:
                prev = flips = 0
                for t, v in enumerate(path):
                    cur = int(v > 0)
                    if prev != cur and flips < b:
                        flips += 1
                        prev = cur
                    cap[t] += prev
            assert all(abs(cap[t]-sum(p[t] > 0 for p in paths)) <= 3/b for t in range(3))
            hats[x] = cap
        for x, cap in hats.items():
            for j in range(3):
                other = hats[x[:j]+(0,)+x[j+1:]]
                diff = [u-v for u, v in zip(cap, other)]
                inc = [v-(diff[t-1] if t else 0) for t, v in enumerate(diff)]
                assert sum(map(abs, inc)) <= 2*b
                for size in (1, 2, 4):
                    assert sum(sum(inc[t:t+size])**2 for t in range(0, 3, size)) <= 4*b
    for n in (1, 2, 4, 8):
        H = had(n)
        for x in product((0, 1), repeat=n):
            y = [v*(j+1) for j, v in enumerate(x)]
            for row in H:
                temp = [(j+1)*int(v == -1) for j, v in enumerate(row)]
                y += temp+[-v for v in temp]
            paths = counts(y, n)
            assert all(min(p) >= 0 for p in paths)
            for i, row in enumerate(H):
                actual = sum(p[n+2*n*i+n-1] > 0 for p in paths)
                assert actual == row.count(-1)+sum(v for v, sign in zip(x, row) if sign == 1)
    print("turnstile signed threshold factorizations:", total, "plus cap and checkpoint checks passed")


def barrier_checks():
    # A full-cube trajectory. Compare first-level projections and a deliberately
    # perturbed affine approximation at each time, including a partial last block.
    n, T = 6, 19
    X = list(product((0, 1), repeat=n))
    path = [[sum(x[max(0, t-2):t+1]) if t < n else
             sum(x[max(0, n-3):]) + (t-n+1)*x[0]*x[1]/20
             for t in range(T)] for x in X]
    A = [[int(max(0, min(t, n-1)-2) <= j <= min(t, n-1)) + .01*(-1)**(t+j)
          for j in range(n)] for t in range(T)]
    eta = max(abs(dot(a, x)-g) for x, row in zip(X, path) for a, g in zip(A, row))
    speed = max(abs(a-b) for row in path for a, b in zip(row, row[1:]))
    sens = max(abs(a-b) for x, row in zip(X, path) for j in range(n)
               for a, b in zip(row, path[X.index(x[:j]+(1-x[j],)+x[j+1:])]))
    B = [[2*sum(row[t]*(2*x[j]-1) for row, x in zip(path, X))/len(X)
          for j in range(n)] for t in range(T)]
    assert max(map(abs, sum(B, []))) <= sens+1e-10
    for t, row in enumerate(B):
        assert sum((a-b)**2 for a, b in zip(row, A[t])) <= 4*eta**2+1e-10
        for L in (1, 3, 5, T):
            anchor = B[t//L*L]
            d = sqrt(sum((a-b)**2 for a, b in zip(row, anchor)))
            assert d*d <= 4*sens*(speed*L+2*eta)+4*eta*d+1e-9
    # On a single bit, the convex objective is max(|b|/s, |1-b|).
    # At shrinking privacy this saturates. Exact unbiased factorization does not.
    for s in (1, .2, .01):
        lo, hi = 0., 1.
        for _ in range(60):
            b = (lo+hi)/2
            if b/s < 1-b:
                lo = b
            else:
                hi = b
        assert isclose(max(b/s, 1-b), 1/(1+s))
    # Uniform injection on joint names has both requisite marginals.
    assignments = list(permutations(range(6), 4))
    for ids in ((0, 2, 1), (2, 3), (3, 2, 0)):
        hist = Counter(tuple(a[i] for i in ids) for a in assignments)
        assert set(hist) == set(permutations(range(6), len(ids)))
        assert len(set(hist.values())) == 1
    print("approximate affine barrier, scalar bias program and anonymous names passed")


if __name__ == "__main__":
    linear()
    causal_gap()
    gaussian_martingale()
    cone_checks()
    adaptive_games()
    nonlinear()
    distinct_checks()
    barrier_checks()
    print("PASS")
