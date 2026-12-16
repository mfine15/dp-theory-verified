#!/usr/bin/env python3
"""Deterministic finite checks for SOLUTION.md. Only uses Python's stdlib."""
from collections import Counter
from itertools import product, permutations
from math import exp, fsum, isclose, log, prod, sqrt
from random import Random

rng = Random(99931)


def check(test, why):
    if not test:
        raise AssertionError(why)


def near(x, y, tol=2e-10):
    check(isclose(x, y, abs_tol=tol, rel_tol=tol), (x, y))


def normalize(a):
    s = fsum(a)
    return [x / s for x in a]


def law(m):
    return normalize([rng.random() ** 2 + 0.001 for _ in range(m)])


def dot(a, b):
    return fsum(x*y for x, y in zip(a, b))


def chi(p, q):
    return fsum((x-y)**2/y for x, y in zip(p, q))


def kl(p, q):
    return fsum(x*log(x/y) for x, y in zip(p, q) if x)


def excess(p, q, a):
    return fsum(max(0, x-a*y) for x, y in zip(p, q))


def hist(rows):
    states = {(0,)*len(rows[0]): 1.0}
    for row in rows:
        nxt = Counter()
        for h, w in states.items():
            for j, p in enumerate(row):
                nxt[h[:j]+(h[j]+1,)+h[j+1:]] += w*p
        states = nxt
    near(fsum(states.values()), 1)
    return states


def common():
    # Finite shuffle laws, including extreme and singular input kernels.
    for n in (2, 5, 9):
        for eps in (0.0001, .03, .4, 1.):
            for _ in range(12):
                q, p = law(3), law(3)
                if _ == 0:
                    q, p = [0., .4, .6], [.15, .55, .30]
                a = exp(eps)
                null = hist([q]*n)
                alt = hist([p]+[q]*(n-1))
                xs, ys = [alt[h] for h in null], list(null.values())
                s = excess(xs, ys, a)+excess(ys, xs, a)
                B = 1+32*n*max(eps, s)
                clipped = [min(x, B*y) for x, y in zip(p, q)]
                rho = 1-sum(clipped)
                check(rho <= 2*s+1e-12, "thinned event clipping")
                new = [x+rho*y for x, y in zip(clipped, q)]
                near(sum(new), 1)
                r = [x/y if y else 0 for x, y in zip(new, q)]
                changed = hist([new]+[q]*(n-1))
                z = {h: dot(h, r)/n-1 for h in null}
                for h in null:
                    near(changed[h], (1+z[h])*null[h])
                near(sum(null[h]*z[h]**2 for h in null),
                     dot(q, [(x-1)**2 for x in r])/n)
                for sign in (-1, 1):
                    score = [max(0, sign*(v-1)) for v in r]
                    D = dot(q, [x*x for x in score])
                    if D < 1e-16:
                        continue
                    u = sqrt(.01/D)
                    den = 1+u*dot(q, score)
                    F = {h: prod(((1+u*x)/den)**j
                                 for x, j in zip(score, h)) for h in null}
                    near(sum(null[h]*F[h] for h in null), 1)
                    near(sum(null[h]*F[h]*sign*z[h] for h in null), u*D/den)
                    check(sum(null[h]*F[h]**2 for h in null)
                          <= exp(.01*n)+1e-10, "product second moment")


def heterogeneous():
    for _ in range(50):
        n = 5
        rows = [law(4) for _ in range(n)]
        p = law(4)
        q = [sum(col)/n for col in zip(*rows)]
        a, t = exp(.2), .1
        pc = [min(x, n*a*y) for x, y in zip(p, q)]
        rho = 1-sum(pc)
        h = [max(0, x-a*y)/z for x, y, z in zip(pc, rows[0], q)]
        v = sqrt(dot(q, [x*x for x in h]))
        g = [x/v if v else 0 for x in h]
        H0 = hist(rows)
        H1 = hist([p]+rows[1:])
        H2 = hist([normalize(pc)]+rows[1:])
        den = prod(1+t*dot(row, g) for row in rows[1:])
        delta = sum(max(0, H1[k]-a*H0[k]) for k in H0)
        check(rho <= delta+1e-11, "pooled clipping")
        F = {k: prod((1+t*x)**j for x, j in zip(g, k))/den for k in H0}
        lhs = sum(F[k]*((1-rho)*H2[k]-a*H0[k]) for k in H0)
        near(lhs, 1-rho-a+t*v)
        second = sum((1-rho)*H2[k]*F[k]**2 for k in H0)
        check(second <= exp(t*t*n)*2*(1+a*n*t*t), "heterogeneous moment")
        check(lhs <= sqrt(delta*second)+1e-10, "excess Cauchy")


def information():
    for d in (1, 2, 4):
        cube = list(product((-1, 1), repeat=d))
        for alpha in (.03, .27, .5):
            kernel = [law(5) for x in cube]
            laws = {}
            priors = {}
            for theta in cube:
                pi = [prod((1+alpha*t*u)/2 for t, u in zip(theta, x))
                      for x in cube]
                priors[theta] = pi
                laws[theta] = [dot(pi, col) for col in zip(*kernel)]
            for theta, pi in priors.items():
                m = laws[theta]
                mi = sum(w*kl(row, m) for w, row in zip(pi, kernel))
                ref = law(5)
                near(sum(w*kl(row, ref) for w, row in zip(pi, kernel)),
                     mi+kl(m, ref))
                contraction = 0.
                for j in range(d):
                    flip = theta[:j]+(-theta[j],)+theta[j+1:]
                    contraction += chi(laws[flip], m)
                    for y in range(len(m)):
                        v = sum(w*row[y]*x[j] for x, w, row in
                                zip(cube, pi, kernel))/m[y]
                        near(laws[flip][y]/m[y]-1, -2*alpha*theta[j] *
                             (v-alpha*theta[j])/(1-alpha**2))
                check(contraction <= 16*alpha**2*mi+1e-11, "level one")
    # Negative control. For perfectly correlated signs the sum of
    # marginal KLs can be d times the entire input's one bit of entropy.
    correlated_prior = [.5, .5]  # 0000, 1111
    posterior = [0., 1.]       # observe first bit equal to one
    correlated_cube = [(0,)*4, (1,)*4]
    marginals = 0.
    for j in range(4):
        col = [x[j] for x in correlated_cube]
        u, v = dot(posterior, col), dot(correlated_prior, col)
        marginals += kl([u, 1-u], [v, 1-v])
    check(marginals > kl(posterior, correlated_prior), "product-prior assumption")


def protocols():
    # A binary direction report. Enumerate every adjacent pair of
    # counts, rather than only neighboring constant data sets.
    n, lam, eps = 60, .4, .6
    plus = [(1-lam)/2, (1+lam)/2]
    minus = plus[::-1]
    near(dot(plus, [-1/lam, 1/lam]), 1)
    laws = []
    for i in range(n+1):
        H = hist([plus]*i+[minus]*(n-i))
        laws.append([H[(n-j, j)] for j in range(n+1)])
    slack = max(excess(laws[i], laws[j], exp(eps))
                for i in range(n+1) for j in (i-1, i+1) if 0 <= j <= n)
    check(0 < slack < n**-2, ("binary privacy", slack))
    check(excess(plus, minus, exp(eps)) > .1, "labeled-report leak")
    # Public-coin leak satisfies joint approximate DP, fails per seed.
    prob = 1e-6
    joint_a, joint_b = [1-prob, prob, 0], [1-prob, 0, prob]
    near(excess(joint_a, joint_b, exp(eps)), prob)
    near(excess([1, 0], [0, 1], exp(eps)), 1)
    # Exact tuple mechanism in dimension 1, plus total variance.
    for k in (1, 2, 4):
        for x in (-1, -.4, 0., .8, 1):
            outcomes = list(product((-1, 1), repeat=k))
            probabilities = [.5*(2**(-k)+prod((1+x*v)/2 for v in y))
                             for y in outcomes]
            decoded = [2*sum(y)/k for y in outcomes]
            near(dot(probabilities, decoded), x)
            near(dot(probabilities, [(a-x)**2 for a in decoded]),
                 x*x+2*(2-x*x)/k)
    # Scalar two-scale uniform mixture, by exact interval integration.
    for x in (-1, -.2, 0., .4, 1):
        beta, gamma, s, r = .04, .16, .5, .2
        intervals = [(beta, 0, 2), (gamma, x, s), (1-beta-gamma, x, r)]
        mean = sum(p*c for p, c, _ in intervals)/(1-beta)
        raw2 = sum(p*(c*c+a*a/3) for p, c, a in intervals)
        near(mean, x)
        check(raw2/(1-beta)**2-x*x < 5*beta, "switch variance")
        if x == 1:
            check(abs(mean*(1-beta)-x) > .01, "missing debiasing")
    print("  binary exact worst shuffle excess %.6g" % slack)


def second_scale():
    for e in (1.01, 3., 20., 80., 200.):
        for d in (1, 2, 3, 5, 20, 120):
            logT = e+2
            lz = -d*(e+log(1+e))/(d+2)
            lr, lg = (lz-logT)/(d+2), 2*lz/d
            ls = -(logT+2*lr)/d
            near(2*lr-2*ls, lg)
            near(log(1+e)+e+lg+lz, 0)
            check(logT+2*lr >= logT/9-log(1+logT)-1e-10, "broad mass")
    # Fractional-moment product identity and tangent cancellation.
    for e in (1.01, 3., 10., 40.):
        eta = 16/(1+e)
        power = 1+eta
        u = 100*exp(e/2)
        qA, qB = .005/u, .02
        q = [qA, qB, 1-qA-qB]
        h = [1+u, 0, 1]
        qh = dot(q, h)
        qhp = dot(q, [x**power for x in h])
        rhs = eta*qB+qA*((1+u)**power-1-power*u)
        near(qhp-1-power*(qh-1), rhs)
        check(qhp-qh**power <= rhs+1e-8*max(1, rhs), "tangent")
        n = 4
        H = hist([q]*n)
        near(sum(w*prod((a/qh)**(power*b) for a, b in zip(h, k))
                 for k, w in H.items()), (qhp/qh**power)**n)


def shares():
    # Enumerate labeled array views after independent column permutations.
    def enumerate_views(xs, q, k):
        n = len(xs)
        perms = list(permutations(range(n)))
        tot = Counter()
        for free in product(range(q), repeat=n*(k-1)):
            cols = [free[j*n:(j+1)*n] for j in range(k-1)]
            cols.append(tuple((x-sum(col[i] for col in cols)) % q
                              for i, x in enumerate(xs)))
            for ps in product(perms, repeat=k):
                out = tuple(col[i] for col, perm in zip(cols, ps) for i in perm)
                check(sum(out) % q == sum(xs) % q, "group reconstruction")
                tot[out] += 1
        size = sum(tot.values())
        return {key: v/size for key, v in tot.items()}

    for n, q, k in [(2, 2, 2), (2, 4, 3), (3, 2, 3)]:
        ps = list(permutations(range(n)))
        terms = []
        for choices in product(ps, repeat=k-1):
            labels = list(range(n))
            for perm in choices:
                for i, j in enumerate(perm):
                    left, right = labels[i], labels[j]
                    labels = [right if a == left else a for a in labels]
            terms.append(q**(len(set(labels))-1))
        bound = sum(terms)/len(terms)
        zero = enumerate_views([0]*n, q, k)
        alt = enumerate_views([1, q-1]+[0]*(n-2), q, k)
        for instance in (zero, alt):
            moment = q**(n*k-1)*sum(y*y for y in instance.values())
            check(moment <= bound+1e-10, "graph bound")
            if instance is zero:
                near(moment, bound)
        check(any(y > 0 and alt.get(a, 0) == 0 for a, y in zero.items()),
              "finite sharing need not simulate exactly")


def fingerprint():
    # Integrate the uniform prior exactly via elementary beta integrals
    # for V = square of empirical mean plus a linear term.
    for m in range(1, 16):
        score = 0.
        corr = 0.
        for j in range(m+1):
            # The positive sign count is uniform and E[p|j]=(2j-m)/(m+2).
            p = (2*j-m)/(m+2)
            a = (2*j-m)/m
            v = .6*a+.4*a*a
            score += (m*a-m*p)*v/(m+1)
            corr += 2*p*v/(m+1)
        near(score, corr)


if __name__ == "__main__":
    for test in (common, heterogeneous, information, protocols,
                 second_scale, shares, fingerprint):
        test()
        print("PASS", test.__name__)
    print("All checks passed.")

