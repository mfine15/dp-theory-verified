#!/usr/bin/env python3
"""Deterministic finite checks of the HG-09 construction. No external packages."""
from math import dist, ceil, exp, expm1, log, log1p, sqrt, inf, isclose
from itertools import product, combinations, combinations_with_replacement
from random import Random


R = Random(90535)
W = 100000
LAM = .002
P = 10**6


def rate(d, T, H):
    z = T / 2
    L = min(T, H) - z
    F = z - L
    assert min(L, F) >= -1e-10
    return -z + log1p(L)/2 if d == 1 else -F-2*L/(d+1)


def core(data, r, eps):
    n = len(data)
    vector = isinstance(data[0], tuple)
    nb = [{j for j, y in enumerate(data) if (dist(x,y) if vector else abs(x-y)) <= 2*r}
          for x in data]
    left = set(range(n))
    a = 0
    while left:
        k, i = min((len(nb[i] & left), i) for i in left)
        a = max(a, k)
        left.remove(i)
    w = [min(1, max(0, eps*(len(s)-n/2))) for s in nb]
    total = sum(w)
    if not total:
        return a, None
    def average(values):
        return sum(x*y for x, y in zip(values, w))/total
    return a, tuple(map(average, zip(*data))) if vector else average(data)


def check_graph():
    # r=.5 on an integer grid includes equality at graph distance 2r.
    grid = (-100, 0, 1, 2, 3, 100)
    n = 7
    r = .5
    scores = {}
    for xs in combinations_with_replacement(grid, n):
        a, c = scores[xs] = core(xs, r, 1)
        brute = max(min(sum(abs(x-y) <= 1 for y in sub) for x in sub)
                    for i in range(1, n+1) for sub in combinations(xs, i))
        assert a == brute
    edges = live = 0
    for xs, (a, c) in scores.items():
        for i, t in product(range(n), grid):
            ys = tuple(sorted(xs[:i]+(t,)+xs[i+1:]))
            b, q = scores[ys]
            assert abs(a-b) <= 1
            edges += 1
            if min(a, b) >= n/2+1:
                live += 1
                assert abs(c-q) <= 100*r
    # Max degree can collapse on replacing a central bridge.
    assert max(sum(abs(x-y) <= 1 for y in [0,0,1,2,2])
               for x in [0,0,1,2,2]) == 5
    assert core([0,0,1,2,2], r, 1)[0] == 3
    assert core([0,0,8,2,2], r, 1)[0] == 2
    assert live
    print("graph: %d adversarial edges, %d active" % (edges, live))


def check_vector_centers():
    rng = Random(90536)
    r = .05
    for d, eps in product((2, 3, 5), (.25, .5, 1.)):
        live = 0
        for _ in range(100):
            def point(scale):
                return tuple(rng.uniform(-scale, scale)/sqrt(d) for _ in range(d))
            xs = [point(r) for _ in range(15)] + [point(3*r) for _ in range(5)]
            ys = xs[1:] + [point(1)]
            a, c = core(xs, r, eps)
            b, q = core(ys, r, eps)
            assert abs(a-b) <= 1
            if eps*(min(a,b)-len(xs)/2) >= 1:
                assert dist(c,q) <= 100*eps*r
                live += 1
        assert live
    print("vector center sensitivity: d=2,3,5 OK")


def t(q):
    return min(1., max(0., (q-2)/W))


def g(q, speed=1):
    return .5*exp(-.8*min(2, max(0, q-W-2))-speed*max(0, q-W-4))


def weights(x, Z, L, F, fine_only=False, truncate=0.):
    gg = max(0, (1+truncate/2)*g(x)-truncate/4)
    u = (1-t(x))*(1-Z)+t(x)*gg
    m = 1-Z-u
    if fine_only:
        return u, 0., m
    if F == 0:
        return u, m, 0.
    q = x-L-W-6
    w = (1-t(q))*m+t(q)*g(q, 1-.1/(1+F))
    return u, w, m-w


def seed1(count, a, eps, H):
    # Stable for an exactly zero count and for counts near H/eps.
    return LAM*min(exp(min(0, eps*count-H))-exp(-H), exp(min(0, eps*a-H)))


def seed0(count, a, eps, z):
    return LAM*exp(-max(0., z-eps*count, eps*a-z-W-5))


def fast_weights(x, Z, H):
    ramp = min(1., .01*expm1(min(log(101), max(0.,x-2)/2)))
    if x >= 2+2*log(101):
        ramp = 1.
    h = max(0., x-2-2*log(101))
    tail = .5*exp(-.6*min(2,h)-max(0.,h-2))
    atom = max(0., (1+exp(-H)/2)*tail-exp(-H)/4)
    u = (1-ramp)*(1-Z)+ramp*atom
    return u, 1-Z-u


def fine_discrete(hist, eps, H, fast=False):
    """Actual law on equality classes for the fine-only algorithm, with fallback."""
    n, a = sum(hist), max(hist)
    p = [(4 if fast else 1)*seed1(j, a, eps, H) for j in hist]
    if fast:
        u, f = fast_weights(eps*(a-n/2), sum(p), H)
    else:
        u, _, f = weights(eps*a-H, sum(p), 0, 0, True)
    if f > 0:
        assert a > n/2
        p[hist.index(a)] += f
    assert min([u]+p) >= -1e-14 and abs(u+sum(p)-1) < 1e-12
    return [u]+p


def hockey(p, q, eps):
    return sum(max(0, i-exp(eps)*j) for i, j in zip(p, q))


def check_fine():
    num = 0
    for n, eps, H, fast in [(19, 1., 10., False), (40, .5, 10., False),
                             (50, 1., 10., True), (100, .5, 10., True),
                             (ceil(70/.125), .125, 20., True)]:
        cuts = range(n+1)
        for a in cuts:
            for b in sorted(set([0, (n-a)//2, n-a])):
                h = [a, b, n-a-b, 0]
                p = fine_discrete(h, eps, H, fast)
                if a == n and fast:
                    assert p[0] == 0 and abs(p[1]-1)<1e-14
                for i, j in product(range(4), repeat=2):
                    if h[i] and i != j:
                        r = h[:]
                        r[i] -= 1
                        r[j] += 1
                        q = fine_discrete(r, eps, H, fast)
                        assert max(hockey(p, q, eps), hockey(q, p, eps)) <= (
                            expm1(eps)*exp(-H)+1e-14)
                        num += 1
    print("fine-only full distributions:", num, "replacement pairs")


def layers(data, a, eps, H, s, y, fine, cells=None):
    # Exact vertical integration in d=1. k_{s,p}(0)=(p-1)/(2s).
    p = 3 if fine else 2
    def k(r):
        return (p-1)/(2*s)*(1+abs(r)/s)**(-p)
    tops = [k(y-x) for x in data]
    cap = max(tops) if fine else k(max(0, abs(y)-1))
    cuts = sorted(set([0]+tops+[cap]))
    result = prop = 0.
    z = eps*len(data)/2
    for l, h in zip(cuts, cuts[1:]):
        j = sum(v >= h for v in tops)
        value = seed1(j, a, eps, H) if fine else seed0(j, a, eps, z)
        upper = LAM*(eps*j/H if fine else exp(-z)+2*j/len(data))
        assert value <= upper+1e-15
        if cells is not None:
            cells.append(((h-l)*value, (h-l)*upper))
        result += (h-l)*value
        prop += (h-l)*upper
    assert result <= prop+1e-15
    return result


def check_layers():
    eps, H, n = .8, 11., 25
    r = 2.e-7
    for _ in range(300):
        data = R.choices([-1, -.5, 0, r, 1], k=n)
        if _ % 3 == 0:
            data[:20] = [0]*20
        nxt = data[:-1] + [R.uniform(-1, 1)]
        a, b = [core(xs, r, eps)[0] for xs in [data, nxt]]
        for y in [0, data[-1], nxt[-1], R.uniform(-2, 2)]:
            for fine, s in [(True, P*r), (False, 1.5)]:
                u, v = [layers(xs, score, eps, H, s, y, fine)
                        for xs, score in [(data, a), (nxt, b)]]
                for i, j, x in [(u, v, data[-1]), (v, u, nxt[-1])]:
                    extra = LAM*expm1(eps)*exp(-H)/s/(1+abs(y-x)/s)**3 if fine else 0.
                    assert i <= exp(eps)*j+extra+1e-15
    print("continuous layers: proposal and both directional bounds OK")


def quadrature(knots):
    # Eight-point Gauss-Legendre on each smooth interval. Map both infinite
    # tails to (0,1) by distance u/(1-u) from the outermost knot.
    nodes = ((.18343464249565, .36268378337836), (.52553240991633, .31370664587789),
             (.79666647741363, .22238103445337), (.96028985649754, .10122853629038))
    cuts = sorted(set(knots))
    for node, weight in nodes:
        for sign in (-1, 1):
            u, w = (1+sign*node)/2, weight/2
            for l, h in zip(cuts, cuts[1:]):
                yield l+(h-l)*u, w*(h-l)
            for x, direction in ((cuts[0], -1), (cuts[-1], 1)):
                for i in range(16):
                    t = (i+u)/16
                    yield x+direction*t/(1-t), w/16/(1-t)**2


def check_sampler():
    # Integrate the tagged proposal, retaining the two half-lines separately
    # to check the law of accepted y as well as the scalar expectation.
    eps, H, r = 1., 30., 2e-7
    xs = [-.5]*24 + [.5]*16
    a, _ = core(xs, r, eps)
    z, L, F = 20., 10., 10.
    scales = (16/sqrt(1+L)+P*r*(1+F), P*r)
    Qm = (LAM*(exp(-z)*(1+1/scales[0])+2), LAM*len(xs)*eps/H)
    Q = sum(Qm)
    target, accepted = [0., 0.], [0., 0.]
    residual = [0.]*3
    for m, scale in enumerate(scales):
        mass = 0.
        for y, dy in quadrature([i/10 for i in range(-20,21)]):
            cells = []
            target[y>0] += dy*layers(xs, a, eps, H, scale, y, m, cells)
            for p, q in cells:
                prob = (Qm[m]/Q)*(dy*q/Qm[m])
                estimate = Q*(p/q)
                assert 0 <= estimate <= Q
                mass += prob
                accepted[y>0] += prob*estimate
                for i, value in enumerate(weights(a-z, estimate, L, F)):
                    residual[i] += prob*value
        assert abs(mass-Qm[m]/Q) < 1e-9, mass-Qm[m]/Q
    assert max(abs(p-q) for p,q in zip(target, accepted)) < 1e-12
    expected = weights(a-z, sum(target), L, F)
    assert max(abs(p-q) for p,q in zip(expected, residual)) < 1e-9
    print("disjoint sampler: accepted law and affine residual weights OK")


def check_continuous_edges():
    eps, r = 1., 2e-7
    # At K=20 the broad branch has L=10 and H=T when H is set to 20.
    # At K'=50 the fast branch crosses activation, decay and atom extinction.
    for fast, counts in ((False, [12]), (True, [27, 36, 38, 47, 48, 49])):
        n, H = (50, 10.) if fast else (20, 20.)
        s = P*r if fast else 16/sqrt(11)+P*r
        for count in counts:
            # One report moves from the distant cluster to the core.
            data = [[0.]*count + [r]*i + [.7]*(n-count-i) for i in (0,1)]
            centers = [core(xs, r, eps) for xs in data]
            points = [0., r, .7]
            knots = [i/10 for i in range(-20,21)] + [c for _,c in centers]
            knots += [(x+y)/2 for x,y in product(points, repeat=2)]
            grid = list(quadrature(knots))
            laws, masses = [], []
            for xs, (a,c) in zip(data, centers):
                base = [(4 if fast else 1)*dy*layers(xs,a,eps,H,s,y,fast)
                        for y,dy in grid]
                Z = sum(base)
                x = eps*(a-n/2)
                if fast:
                    u, mass = fast_weights(x, Z, H)
                else:
                    u, mass, _ = weights(x, Z, 10, 0)
                p = 3 if fast else 2
                kernel = [dy*(p-1)/(2*s)*(1+abs(y-c)/s)**(-p) for y,dy in grid]
                assert abs(sum(kernel)-1) < 1e-9, sum(kernel)-1
                law = [u]+[b+mass*k for b,k in zip(base,kernel)]
                assert min(law) >= -1e-14 and abs(sum(law)-1) < 1e-9
                laws.append(law)
                masses.append(mass)
            bound = expm1(eps)*exp(-H) if fast else 0.
            for left,right in (laws, laws[::-1]):
                assert hockey(left,right,eps) <= bound+1e-12
            if count == n//2+2:
                assert centers[0][0] == count and centers[1][0] == count+1
                assert masses[0] == 0 < masses[1]
            if fast and count == 47:
                assert laws[0][0] > 0 == laws[1][0]
            if fast and count == 49:
                assert laws[1][0] == 0
    print("continuous 1D activation and exact-release quadrature OK")


def check_ramps():
    # Test interval endpoints and the exact printed constants, without building
    # the hundreds of thousands of users that would realize these scores.
    cases = 0
    L = 3*W+125
    F = 3*W
    for eps, fine in product([1., .75, .125, 2**-13], [True, False]):
        for offset in ([0] if fine else [0, L+W+6]):
            for edge in [2, 3, W/2, W+1, W+2, W+3, W+4, W+9, W+100]:
                for sign, dz, shift in product([-1,1], [-1,1], [-.5, 0, .5]):
                    x = offset+edge+shift*eps
                    y = x+sign*eps
                    z0 = .005
                    z1 = z0+dz*min(.0049, .021*eps)
                    a = weights(x, z0, L, F, fine)
                    b = weights(y, z1, L, F, fine)
                    for vals, z in [(a,z0), (b,z1)]:
                        assert min(vals) >= -1e-14 and abs(sum(vals)+z-1)<1e-12
                    assert a[0] <= exp(eps)*b[0]+1e-14
                    for i in (1, 2):
                        v = a[i]
                        q = x if i == 1 or fine else x-offset if offset else -inf
                        extra = (expm1(eps)*LAM/3
                                 if 2-eps <= q <= W+2+eps else 0.)
                        cost = .001*eps/(1+F if i == 1 else 1)
                        assert v*exp(cost) <= exp(eps)*b[i]+extra+2e-14
                    # Affine plug-in probability identity.
                    left, right = weights(x, 0, L, F, fine), weights(x, .01, L, F, fine)
                    assert all(abs((i+j)/2-k)<1e-14 for i,j,k in zip(left,right,a))
                    cases += 1
    print("mass, affine sampler and ramp envelopes:", cases)


def check_scale():
    for eps in [1., .5, .01]:
        L = W+230.
        x = W+6
        b = 0.
        while x+eps <= L:
            v = x-W-5
            D = .25*(exp(-v/2)+exp(x+eps-L))
            dZ = .012*exp(-v/2)+.009*exp(x+eps-L)
            assert (.04*exp(-v)+dZ)/.49 < D < .5
            assert LAM*(2+2*L/(L-v-eps))*exp(-v) <= .012*exp(-v/2)
            step = eps*(1-D)
            for d in (1, 2, 32, 500):
                for add in (.0001, .2, 1, 1000):
                    # normalize current exponential scale term to one
                    size = d*log((1+add)/(exp(-step/d)+add))
                    motion = .001*eps*add/(1+add)
                    assert size+motion+D*eps <= eps+1e-10
            b += step
            x += eps
        assert L-W-20 <= b <= L
    print("lattice scale and center budgets OK")


def check_lower():
    # Exact extremal binary event along a replacement path.
    for eps, H in product([1., .2, .07], [10., 21., 45., inf]):
        E = exp(eps)
        delta = expm1(eps)*exp(-H)
        for p0 in [0, 1e-25, 1e-12, .0003, .04, .25]:
            p = p0
            for i in range(500):
                denom = p0+exp(-H)
                bound = min(1, exp(-eps*i)/denom) if denom else 1
                assert 1-p+exp(-H)+1e-15 >= bound/(4*exp(1))
                p = min(1., E*p+delta, 1-(1-p-delta)/E)
    for d, H in product([1, 2, 4, 100, 10000], [15, 50, 220, inf]):
        for T in (0, 5, 14, 25, 40, 100, 300):
            if T > 2*H-10:
                continue
            z, L = T/2, min(T,H)-T/2
            F = z-L
            la = rate(d,T,H)
            log_s = (-z-la-L)/d
            assert isclose(-F+log_s+(log1p(L) if d==1 else 0), la, abs_tol=1e-11)
            if L >= 10*d:
                assert -z+d*log1p(.25*exp((z+la)/d)) <= la+1e-10
            if d > 1 or L <= 20:
                rho = exp(-2*L/(d+1))/16
                a = 1e-7*exp(la)
                denom = 20*a*rho**d+2*exp(-H)
                lo = (min(1,exp(-T)/denom) if denom else 1)/(4*exp(1))-exp(-H)
                assert lo > 2*a/rho
            else:
                integral = exp(-z)*(L/2-log(8))/(88*exp(1)*sqrt(1+L))
                assert integral > 2e-7*exp(la)+exp(-H)/8
    print("binary paths, multiradius lower bound and matching exponents OK")


def check_transfer():
    def compress(x):
        return (1-(1+abs(x))**-2)*(1 if x >= 0 else -1)

    def decode(y, A, r):
        if abs(y) >= 1:
            return 0
        return min(1/A, 4/sqrt(r), (1-abs(y))**(-.5)-1)*(1 if y >= 0 else -1)

    for _ in range(5000):
        U = R.uniform(0,100)
        A = 10**R.uniform(-6,0)
        r = 10**R.uniform(-7,-1)
        eta = (1+U)**-2
        y = compress(U)
        q = y+R.uniform(-1,1)*r
        if r <= eta/4:
            assert abs(decode(y,A,r)-U) <= A*U**2+1e-8
            assert abs(decode(y,A,r)-decode(q,A,r)) <= 2*r*eta**(-1.5)+1e-8
        else:
            assert U+4/sqrt(r) <= 40*r*(1+U)**3
    # Conditional output change under reweighting a single tail user.
    for eps in [.125, 1.]:
        E, delta = exp(eps), expm1(eps)*exp(-10)
        for _ in range(1000):
            a = R.random()
            b = min(E*a+delta,1-(1-a-delta)/E,1)
            p, q = R.random(), R.random()
            src, dst = a+(b-a)*p, a+(b-a)*q
            assert dst <= src+abs(q-p)*((E-1)*src+delta)+1e-14
    print("statistical transfer and tail replacement OK")


def check_negatives():
    # Normalizing raw votes at full privacy budget fails.
    p, q = [exp(3)/(exp(3)+1), 1/(exp(3)+1)], [exp(1)/(exp(1)+1),1/(exp(1)+1)]
    assert hockey(q,p,1) > .1
    # A naive 1-sensitive claim for max degree is false.
    def maxdeg(xs):
        return max(sum(abs(x-y)<=1 for y in xs) for x in xs)
    assert maxdeg([0,0,1,2,2])-maxdeg([0,0,8,2,2]) == 3
    # Paying for shrinkage alone overruns DP at a rising coefficient.
    assert .7*exp(1)/.69 > exp(1)
    # A hard switch from fallback to a new label fails even approximate DP.
    assert hockey([1,0],[0,1],1) == 1
    # Missing sqrt(log) in dimension one and both naive two-tier rates.
    assert rate(1, 10000, inf)+5000 > 4
    assert rate(2,150,100) < min(rate(2,150,inf),-50)-16
    print("negative controls detected")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to keep assertions enabled")
    check_graph()
    check_vector_centers()
    check_fine()
    check_layers()
    check_sampler()
    check_continuous_edges()
    check_ramps()
    check_scale()
    check_lower()
    check_transfer()
    check_negatives()
    print("PASS")

