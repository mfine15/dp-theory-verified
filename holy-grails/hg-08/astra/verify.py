#!/usr/bin/env python3
"""Deterministic proof diagnostics. Run with python3 verify.py, no dependencies."""
from math import ceil, floor, sqrt, exp, isclose, comb, log, fsum
from itertools import product
from random import Random
from fractions import Fraction as Q
import unittest

rng = Random(818027)


def close(x, y):
    assert isclose(x, y, rel_tol=2e-10, abs_tol=1e-14), (x, y)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def norm(x, p):
    return sum(abs(t)**p for t in x)**(1/p)


def unit(x, p):
    z = max(norm(x, p), 1e-100)
    return [v/z for v in x]


def clip(x, a):
    return min(a, max(-a, x))


def rate(m, b, p, E, H):
    D = m*b
    return min(1., (D*H/E**2)**(1/p), m**(1-1/p)*sqrt(b*H)/E,
               D**(1-1/p)*H**(1/p)/E)


def levels(m, h, p):
    out = [h]
    while out[-1] < m:
        out.append(min(m, out[-1]*2**p))
    return out


class Diagnostics(unittest.TestCase):
    def test_branches_and_floors(self):
        for m, b in [(1, 1), (1, 99), (5, 1), (6, 9), (100003, 1), (112, 145)]:
            D = m*b
            for H, p in product([1, sqrt(D), b, D], [2, 2.001, 3.5, 8, 100]):
                start = sqrt(D*H)
                end = D*min(1, sqrt(H/b))
                assert start <= end*(1+1e-13)
                for E in [0.1, start, sqrt(start*end), end, 2*end, D**2]:
                    mid = (D*H/E**2)**(1/p)
                    close(rate(m, b, p, E, H), min(1, mid) if E <= end else
                          (D*H/end**2)**(1/p)*end/E)
                    s = min(m, max(1, H/b, m*m*b*H/E**2))
                    gamma = min(1, D/E*sqrt(H/(s*b)))
                    close(rate(m, b, p, E, H), gamma*(s/m)**(1/p))
                    if p == 2 or m == 1:
                        close(rate(m, b, p, E, H), min(1, sqrt(D*H)/E))
                for n in [1, max(1, m-1), m, m+1, 10*m]:
                    k = min(m, n)
                    close(min(n**(-1/p), m**(.5-1/p)/sqrt(n)),
                          k**(.5-1/p)/sqrt(n))
        # General SCO exponents before and after the lift.
        d, E, p = 1e24, 1e18, 4
        a = rate(d, 1, p, E, 1)
        assert a < min((d/E**2)**(1/(3*p)), d**(1-1/p)/E)/50

    def test_lift_bias_and_failure_without_box(self):
        m = 513
        for p in (2, 2.4, 3, 5):
            q, v = p/(p-1), 2*ceil(p)
            r = v/(v-1)
            h = 25.3
            a = (m/h**2)**(1/p)
            ks = levels(m, h, p)
            for _ in range(35):
                def lift():
                    x = unit([rng.gauss(0, 1) for _ in range(m)], p)
                    order = sorted(range(m), key=lambda i: -abs(x[i]))
                    blocks = []
                    left = 0
                    for k in ks:
                        chosen = set(order[left:floor(k)])
                        blocks.append([z if j in chosen else 0 for j, z in enumerate(x)])
                        left = floor(k)
                    assert [sum(t) for t in zip(*blocks)] == x
                    return blocks
                x, y = lift(), lift()
                g = unit([rng.gauss(0, 1) if rng.random() < .05 else 0
                          for _ in range(m)], q)
                val = 0.
                tail = [0.]*m
                bias = 0.
                for i, k in enumerate(ks):
                    R = k**(1/r-1/p)
                    w = (k/m)**(1/(4*p))
                    assert norm(x[i], r) <= R+1e-10
                    u = [s-t for s, t in zip(x[i], y[i])]
                    val += w*(norm(u, r)/R)**2
                    if i:
                        assert max(map(abs, u)) <= 4*k**(-1/p)
                        tail = [s+t for s, t in zip(tail, u)]
                    else:
                        val += norm(u, 2)**2/h**(1-2/p)
                    t = min(1, (h/k)**(2/q))
                    z = [clip(s, t) for s in g]
                    assert dot(z, z) <= t**(2-q)+1e-12
                    err = abs(dot(u, g)-dot(u, z))
                    if t < 1:
                        assert err <= 4*k**(-1/p)*t**(1-q)+1e-12
                    bias += err
                assert bias <= 32*a
                assert norm(tail, p)**p <= 32**p*(m/h)*val**(r/2)
        # A spiky decision on the last block destroys the bias estimate.
        k, p, h = 1e32, 4, 1e25
        q = p/(p-1)
        t = (h/k)**(2/q)
        assert 1-t > 100*4*k**(-1/p)*t**(1-q)

    def test_privacy_and_phase_scaling(self):
        for m, b, p in product([10**5, 10**17, 10**50], [1, 10**50], [2, 3.3, 8, 16]):
            H, eps = 400, .75
            h = m**.62
            n = ceil(h*p*sqrt(b*H)/eps)
            ks = levels(m, h, p)
            q, v = p/(p-1), 2*ceil(p)
            r = v/(v-1)
            a = (m/h**2)**(1/p)
            T = ceil(p*m**2/a**2)
            W = sum((k/m)**(1/(4*p)) for k in ks)
            assert W <= 8
            J = n.bit_length()-2
            assert sum(n//2**(j+1) for j in range(J+1)) <= n
            for j in [0, 1, 4, min(J, 30)]:
                N = n//2**(j+1)
                sens = signal = variance = bias = 0.
                for k in ks:
                    w, R = (k/m)**(1/(4*p)), k**(1/r-1/p)
                    t = min(1, (2**j*h/k)**(2/q))
                    sig = 4*t**(1-q/2)*sqrt(T*H*W/w)/(N*eps)
                    sens += (2*t**(1-q/2)/(N*sig))**2
                    signal += R**2/w
                    variance += R**2/w*sig**2*p*m**(2/v)*b
                    if t < 1:
                        bias += 4*k**(-1/p)*t**(1-q)
                close(sens*T, eps**2/(4*H))
                assert signal <= 8*m**2
                assert variance <= 20000*T*a**2*16**j/p
                assert bias <= 32*a*2**(-2*j/p)
                assert sens*T/2+sqrt(2*sens*T*H) <= eps
                # Negative control: omitting composition over T releases.
                assert sens*T*T > eps**2/(4*H)
                A = a*256**j/h**(1-2/p)
                C = a*4**j*h/m/32**p
                stat = 8/(N*A)+2*(2**p/(N*C))**(1/(p-1))
                assert stat <= 40000*a*(128**(-j)+2**(-j/(p-1)))
        for p in [2, 3.2, 11, 64]:
            assert sum(2**(-2*j/p) for j in range(5000)) <= 1+p/(2*log(2))
            assert 5000 > 1+p/(2*log(2))  # dropping decay cannot work

    def test_scalar_weighted_private_solver(self):
        # Exact minimization of scalar quadratic Q plus linearized loss.
        rng2 = Random(424)
        n, eps, H, T = 6000, .8, 16, 200
        batch = [.72]*4200+[-.23]*1800
        sig = 4*sqrt(T*H)/(n*eps)
        center, lam = -.2, .45
        f = lambda x: sum(abs(x-z) for z in batch)/n + lam*(x-center)**2/2
        optimum = min([.72, -.23, clip(center+.4/lam, 1)], key=f)
        grad_sum = avg = regret = 0.
        for t in range(1, T+1):
            old = grad_sum/max(1, (t-1)*t/2)
            x = clip(center-old/lam, 1)
            grad = sum((x>z)-(x<z) for z in batch)/n+rng2.gauss(0, sig)
            grad_sum += t*grad
            new = clip(center-grad_sum/(t*(t+1)/2)/lam, 1)
            assert abs(new-x) <= 2*abs(grad-old)/((t+1)*lam)+1e-12
            regret += t*(grad*(x-optimum)+lam*((x-center)**2-(optimum-center)**2)/2)
            avg += t*x
        avg /= T*(T+1)/2
        assert regret < 50 and f(avg)-f(optimum) < .02
        assert f(-avg)-f(optimum) > .3

    def test_exact_fingerprint_and_multiplicity(self):
        # Integrate a polynomial response over z uniform on [-1,1]
        # via t=(1+z)/2. Two prototypes, random repeated draws.
        def integral(a, b):
            return Q(1, (a+b+1)*comb(a+b, a))
        lhs = rhs = incorrect = Q(0)
        for z1, z2 in product([-1, 1], repeat=2):
            a = (z1+z2+2)//2
            mass = integral(a, 2-a)
            moment = 2*integral(a+1, 2-a)-mass
            for k in range(6):
                prob = Q(comb(5, k), 32)
                out = clip(k*z1+(5-k)*z2, 2)
                lhs += prob*out*((z1+z2)*mass-2*moment)
                rhs += prob*out*2*moment
                incorrect += prob*out*((k*z1+(5-k)*z2)*mass-5*moment)
        assert lhs == rhs and lhs > 0 and incorrect != rhs
        for n in [2, 11, 60]:
            for e in [.001, .5, 1]:
                z = .17
                expectation = sum(comb(n,k)*z**k*(1-z)**(n-k)*k*exp((k-1)*e)
                                  for k in range(1,n+1))
                close(expectation, n*z*(1-z+z*exp(e))**(n-1))
                assert expectation <= n*z*exp(2*n*z*e)

    def test_sparse_parameters(self):
        cases = set()
        for (m, b), n, eps, Hminus in product(
                [(10**60, 1), (10**100, 1), (1, 10**60), (10**30, 10**40)],
                [10**8, 10**25, 10**44, 10**57, 10**87, 10**106],
                [1., 1e-9, 1e-40], [6., 1e5, 1e30, 1e95]):
            D, E = m*b, n*eps
            Hminus = min(D, Hminus)
            H = min(Hminus, D/1e48)
            s = min(m, ceil(min(m, max(1, 1e48*H/b, (D/E)**2*H/b))))
            M = ceil(1e-14*D/sqrt(s*b*H))
            if M > n:
                cases.add("reset")
                assert s == m
                M = n
            u = s*b
            assert M >= 1e8*D/u*(1-1e-12)
            assert M <= 2e-14*D/sqrt(u*H)*(1+1e-12)
            gamma = 1e-22*min(1, D/E*sqrt(H/u))
            t = max(1, floor(n*gamma/M))
            cases.add("one" if t == 1 else "repeat")
            assert M*t <= n and M*t/n >= gamma/2
            if t > 1:
                assert t*eps <= 1.00001e-8*H
            for prob in [gamma, M*t/n]:
                assert 1e4*sqrt(u*M*E*prob) < 1e-8*D
                for p in [2, 3, 6, 70]:
                    assert prob*(s/m)**(1/p) >= 1e-72*rate(m, b, p, E, Hminus)
        assert cases == {"reset", "one", "repeat"}

    def test_huber_transfer(self):
        for _ in range(500):
            w = [rng.uniform(-1, 1)*rng.choice([.001, 1, 100]) for _ in range(5)]
            mu = [rng.uniform(-.3, .3) for _ in w]
            proj = [x/max(1, norm(w, 2)) for x in w]
            z = unit(proj, 2)
            grad = [(x-y)/2 for x, y in zip(proj, mu)]
            assert norm(mu, 2)-dot(mu, z) <= 4*norm(grad, 2)+1e-14
            assert norm(grad, 2) <= 1
        # The radial second derivative jumps from 1/2 to zero.
        step = 1e-5
        close((min(1, 1+step)-1)/step, 0)
        close((1-min(1, 1-step))/step, 1)

    def test_rectangular_geometry(self):
        # Two rows, three columns. Diagonalize XX^T analytically.
        def sv(x):
            u, v = x[:3], x[3:]
            a, b, c = dot(u, u), dot(u, v), dot(v, v)
            gap = sqrt((a-c)**2+4*b*b)
            return (sqrt((a+c+gap)/2), sqrt(max(0, (a+c-gap)/2)))

        for p in (2, 2.01, 3.5, 6, 9):
            v = 2*ceil(p)
            r = v/(v-1)
            for _ in range(120):
                x, y = [[rng.gauss(0, 1) for _ in range(6)] for i in range(2)]
                plus = [(a+b)/2 for a, b in zip(x, y)]
                minus = [(a-b)/2 for a, b in zip(x, y)]
                sx, sy, sm, sd = map(sv, [x, y, plus, minus])
                close(norm(sx, 2)**2, dot(x, x))
                assert abs(dot(x, y)) <= norm(sx, p)*norm(sy, p/(p-1))+1e-10
                assert norm(sm, p)**p+norm(sd, p)**p <= (
                    norm(sx, p)**p+norm(sy, p)**p)/2+1e-9
                assert norm(sm, r)**2+norm(sd, r)**2/(v-1) <= (
                    norm(sx, r)**2+norm(sy, r)**2)/2+1e-10
                # Normalize the spectrum as for a gradient, then clip.
                q, threshold = p/(p-1), .19
                g = unit(sx, q)
                keep = [min(z, threshold) for z in g]
                assert sum(g)-sum(keep) <= threshold**(1-q)+1e-10
                assert dot(keep, keep) <= threshold**(2-q)+1e-10

    def test_gibbs_tilts(self):
        for m, b, p in [(10**5, 1, 3), (123, 357, 7.5), (1, 123, 2)]:
            eps, H, n = .25, 30, 10**6
            D = m*b
            for s in [2, p]:
                q = s/(s-1)
                R = m**(1/s-1/p)
                B = D**(1-1/s)*H**(1/s)*R/(n*eps)
                k = D/(1000*B)
                alpha = 1+2*H/eps
                bound = 8*alpha**q*k*R**q/(n**q*B**(q-1))
                close(bound, 8*alpha**q*eps**q/(1000*H**(q-1)))
                assert bound <= H
                assert bound-(alpha-1)*eps <= -H
        # Quadrature sanity check for (8) on a scalar interval.
        for s in [2, 3.5, 8]:
            xs = [(2*i+1)/4000-1 for i in range(4000)]
            weights = [exp(-5*abs(x)**s+.8*x) for x in xs]
            avg = dot(xs, weights)/fsum(weights)
            for t in [-3., -.1, .7, 4.]:
                mgf = fsum(w*exp(t*(x-avg)) for x, w in zip(xs, weights))/fsum(weights)
                q, kappa = s/(s-1), 5/2**s
                assert log(mgf) <= abs(t)**q/(q*(2*s*kappa)**(q-1))+1e-12


if __name__ == "__main__":
    unittest.main(verbosity=2)

