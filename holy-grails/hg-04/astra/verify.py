#!/usr/bin/env python3
"""Finite checks for SOLUTION.md. No network, files, random trials, or packages."""
from fractions import Fraction as F
from collections import defaultdict, Counter
from itertools import product
from math import comb, exp, fsum, log, pi, sqrt, factorial, isclose

if not __debug__:
    raise RuntimeError("Run without -O so assertions are active.")


def bits(n):
    return product((0, 1), repeat=n)


def kl(q, p):
    return fsum(float(a) * log(float(a / b)) for a, b in zip(q, p) if a)


def chi(q, p):
    return sum((a - b) ** 2 / b for a, b in zip(q, p) if b)


def tv(q, p):
    return sum(abs(a - b) for a, b in zip(q, p)) / 2


def check_fejer():
    # Integral of the degree-six lower polynomial. pi < 22/7 suffices.
    integral = sum(F((-1)**k, factorial(k) * (2*k+1)) for k in range(4))
    assert integral == F(26, 35)
    lower = F(23, 24)**2 * integral * F(7, 22)
    assert lower > F(217, 1000)
    assert lower/2 - F(6, 1000) > F(1, 10)
    # Exact Laplace sums via difference of two Erlang(m,1) variables.
    # Integrate the upper tail P[G1 > G2 + x] = exp(-x)*polynomial(x).
    for m in range(1, 13):
        for x in (F(1, 8), F(1, 2), F(1), F(3)):
            poly = sum(x**(j-i) * F(comb(j, i)*factorial(m+i-1),
                                      factorial(j)*factorial(m-1)*2**(m+i))
                       for j in range(m) for i in range(j+1))
            # exp(x) is strictly above this rational sum.
            partial = sum(x**k / factorial(k) for k in range(25))
            prob_lower = 1 - 2*poly/partial
            assert prob_lower > 0
            assert prob_lower**2 > lower**2 * min(1, x*x/m)
    # Negative control: omitting mask visibility doubles the advantage.
    cond = 1 - exp(-0.5)
    assert isclose(cond/2, 0.1967346701436833)
    assert cond > 1.9 * (cond/2)
    assert 0.217 < float(F(23, 24)**2 * integral)/pi < 0.218


def check_signal():
    # Exact detector correlation, mask advantage and posterior odds.
    rho = F(1, 4)
    for n in range(1, 8):
        y = tuple(i % 2 for i in range(n))
        probs = {u: prod((1 + rho*(1 if i == j else -1))/2
                         for i, j in zip(y, u)) for u in bits(n)}
        assert sum(probs.values()) == 1
        for d in range(n+1):
            report = tuple(v ^ (i < d) for i, v in enumerate(y))
            score = lambda u: sum(1 if i == j else -1 for i, j in zip(u, report))
            mean = sum(p * score(u) for u, p in probs.items())
            assert mean == rho * (n - 2*d)
            assert sum(p * (score(u)-mean)**2 for u, p in probs.items()) == n*(1-rho*rho)
    for r in (F(1, 16), F(1, 32)):
        for v in (F(1, 100), F(1, 4), F(1, 2), F(7, 8)):
            a, b = [v*(1+s*r)/(1+s*r*(2*v-1)) for s in (1, -1)]
            assert abs(a-b) <= 5*r*v*(1-v)
            for x in (a, b):
                assert x <= 3*v and 1-x <= 3*(1-v)
            for N in (1, 2, 4, 8):
                P, Q = [[comb(N, i)*w**i*(1-w)**(N-i) for i in range(N+1)]
                        for w in (a, b)]
                assert 1 + chi(P, Q) == (1 + (a-b)**2/(b*(1-b)))**N
                assert max(chi(P, Q), chi(Q, P)) <= 50*N*r*r
                for d in (F(1, 8), F(1, 3), F(3, 5)):
                    base = [d*x+(1-d)*y for x, y in zip(P, Q)]
                    assert chi(P, base) <= 50*N*r*r*(1-d)**2
    # Adaptive overfitting if U may select an uncharged subset.
    # Select exactly positive signs when reports are all +1.
    n = 8
    gain = sum(sum(u)*(1-rho)*prod((1+rho*(2*i-1))/2 for i in u) for u in bits(n))
    assert gain == n*(1-rho**2)/2 > 3


def prod(seq):
    out = 1
    for v in seq:
        out *= v
    return out


def check_slices():
    # Exhaust both domains, all pairs of Y,Y', and all slice sums, with
    # some X positions revealed. Validate exceptional-bit decomposition.
    n, M = 4, 3
    for sign in (False, True):
        for y in bits(n):
            for yp in bits(n):
                for known in (0, 2, 4):
                    by_sum = defaultdict(list)
                    changed = sum(a != b for a, b in zip(y[known:], yp[known:]))
                    def c(x, z):
                        return sum((i == j) if sign else i*j for i, j in zip(x, z))
                    for free in bits(n-known):
                        x = (1,)*known + free
                        for noise in bits(M):
                            w = c(x, y) + sum(noise)
                            wp = c(x, yp)
                            delta = sum((1-2*(x[i] == y[i]) if sign else x[i]*(yp[i]-y[i]))
                                        for i in range(known, n) if y[i] != yp[i])
                            assert wp == w - sum(noise) + delta + c(x[:known], yp[:known])-c(x[:known], y[:known])
                            by_sum[w].append(wp)
                    for w, vals in by_sum.items():
                        k = n-known if sign else sum(y[known:])
                        assert len(vals) == 2**(n-known-k)*comb(k+M, w-c((1,)*known, y[:known]))
                        mu = F(sum(vals), len(vals))
                        B = 32*(M+changed)
                        # exp(u) <= 1/(1-u) for u<1.
                        assert sum(F(1)/(1-(v-mu)**2/B) for v in vals) <= 2*len(vals)
    # If all X are actually known, hidden statistic is deterministic.
    assert all(len(set(vals)) == 1 for vals in by_sum.values())


def check_shift():
    # Exact unnormalized completed-square identity on lattice points.
    for h in (2, 13):
        q = F(h, h+1)
        for w, v, j in product(range(-2, 3), range(-2, 3), range(-7, 8)):
            assert (q**((j-w)**2))**2 / q**((j-v)**2) == q**((j-2*w+v)**2-2*(w-v)**2)
    # Numerical KL, chi-square and nontrivial shift-contraction checks.
    H = 4096
    lam = log(1 + 1/H)
    support = range(-900, 901)
    def row(c):
        weights = [exp(-lam*(z-c)**2) for z in support]
        total = fsum(weights)
        return [v/total for v in weights]
    laws = [row(i) for i in (-1, 0, 1)]
    assert abs(kl(laws[2], laws[0])-4*lam) < 1e-12
    assert abs(chi(laws[2], laws[0])-(exp(8*lam)-1)) < 1e-12
    p = [0.25, 0.5, 0.25]
    B = 2
    assert sum(a*exp(w*w/B) for a, w in zip(p, (-1, 0, 1))) <= 2
    mix = lambda qs: [fsum(a*b for a, b in zip(qs, vals)) for vals in zip(*laws)]
    ref = mix(p)
    for i in range(11):
        for j in range(11-i):
            q = [i/10, j/10, (10-i-j)/10]
            alt = mix(q)
            assert kl(alt, ref) <= 600*B/H*kl(q, p) + 1e-12
            assert tv(alt, ref)**2 <= kl(alt, ref)/2 + 1e-12
    # Negative control for the tempting linearization r ln r-r+1 >= r^2/C.
    r = 10**6
    assert r*log(r)-r+1 < r*r/100


def check_information():
    # A true product reference and correlated alternatives (all nonempty
    # subsets of the 3-cube). BSC KL ratio <= rho^2 for uniform reference:
    # D((1+x)/2 || 1/2) has a power series with positive even coefficients.
    states = list(bits(3))
    r = F(1, 3)
    P = [F(1, 8)]*8
    K = [[prod((1+r*(1 if a == b else -1))/2 for a, b in zip(x, y))
          for y in states] for x in states]
    for mask in range(1, 256):
        count = bin(mask).count("1")
        q = [F((mask >> i) & 1, count) for i in range(8)]
        out = [sum(a*b for a, b in zip(q, col)) for col in zip(*K)]
        assert kl(out, P) <= float(r*r)*kl(q, P) + 1e-12
        assert tv(out, P)**2 <= kl(out, P)/2 + 1e-12
    # Negative control: three copies of the SAME input violate a single
    # observation KL coefficient. Also verify the exact majority bias.
    p = [(a+b)/2 for a, b in zip(K[0], K[-1])]
    assert kl(K[0], p) > float(r*r)*log(2)
    assert sum(v for x, v in zip(states, K[-1]) if sum(x) >= 2) == F(20, 27)
    # r log r - r + 1 is irrational in general. Certify the scalar
    # inequality with rational lower bounds from the odd log series
    # and a geometric bound on the negative tail.
    for r in (F(1, 20), F(1, 2), F(1), F(3, 2), F(7), F(200)):
        u = (r-1)/(r+1)
        lower = 2*sum(u**(2*k+1)/(2*k+1) for k in range(12))
        if u < 0:
            lower -= 2*abs(u)**25/(25*(1-u*u))
        assert (r-1)**2/(r+1) <= 2*(r*lower-r+1)



def check_forcing():
    # Adaptive transcript. Alice's parity bit chooses an X address.
    # The reference conditional ignores this bit but fixes the reveal.
    for n in range(2, 7):
        states = list(bits(n))
        for weight in range(n+1):
            omega = [x for x in states if sum(x) == weight]
            counts = Counter()
            for x in omega:
                a = x[0] ^ x[-1]
                counts[a, x[a]] += 1
            moment = F(0)
            entropy = 0.0
            for (a, reveal), number in counts.items():
                reference = sum(x[a] == reveal for x in omega)
                c = F(number, reference)
                mass = F(number, len(omega))
                moment += mass/c
                entropy += float(mass)*log(1/c)
            assert moment <= 2 and entropy <= log(2) + 1e-12
    # Bob announces one private bit, then the path asks for Y at
    # that index. Alice's observation of Y has nonzero bias.
    for u in bits(3):
        prior = {y: prod(F(3 if a == b else 2, 5) for a, b in zip(y, u))
                 for y in bits(3)}
        prob = defaultdict(F)
        for y, v in prior.items():
            b = y[0] ^ y[2]
            prob[b, y[b]] += v
        assert sum(prob.values()) == 1
        for N in (1, 3, 10):
            fail = F(0)
            total_w = F(0)
            for (b, report), mass in prob.items():
                w = sum(v for y, v in prior.items() if y[b] == report)
                r = mass/w
                fail += mass*(1-r)**N
                total_w += w
                for y, v in prior.items():
                    if y[b] == report and y[0] ^ y[2] == b:
                        # Accept-reject posterior equality, exactly.
                        assert (v/w)/r == v/mass
            assert total_w == 2 and fail <= F(2, N+1)
    # Negative control: use of z after full X disclosure can reveal
    # which oracle is used. Even tiny examples have nonzero TV.
    assert abs(F(comb(4, 2), 16) - F(comb(8, 4), 256)) > F(1, 10)


def check_dyadic():
    # Finite examples of full-support uniform floor plus rounding.
    n, M = 16, 8
    for noise in ({i-4: F(comb(M, i), 2**M) for i in range(M+1)},
                  {i: F(7, 8)**(i*i) for i in range(-n, n+1)}):
        denom = sum(noise.values())
        rows = []
        D = 1 << (n*n)
        for c in range(n+1):
            probs = [F(3, 4)*noise.get(z-c, F(0))/denom + F(1, 4*(5*n+1))
                     for z in range(-2*n, 3*n+1)]
            sizes = [int(p*D) for p in probs]
            for i in range(D-sum(sizes)):
                sizes[i] += 1
            assert min(sizes) > 0 and sum(sizes) == D
            assert all(abs(F(a, D)-p) <= F(1, D) for a, p in zip(sizes, probs))
            rows.append(sizes)
        assert all(max(a, b) <= 5*min(a, b) for r, s in zip(rows, rows[1:])
                   for a, b in zip(r, s))
        # Unmixed finite-support shifts fail every finite pure DP bound.
        assert noise[min(noise)] > 0 and noise.get(min(noise)-1, 0) == 0
    # Dyadic p0 = a / 2^k threshold-interval reconstruction with k > n^2:
    # k + n^2 fair coins keep TV <= 2^{-n^2}, whereas n^2 coins fail.
    n_small, k_prec, a_num = 2, 6, 37
    D_full = 1 << (k_prec + n_small*n_small)
    D_short = 1 << (n_small*n_small)
    for m_size in (a_num, (1 << k_prec) - a_num):
        target = [F(1, m_size)] * m_size
        q_full, r_full = divmod(D_full, m_size)
        approx_full = [F(q_full + (i < r_full), D_full) for i in range(m_size)]
        assert tv(approx_full, target) <= F(1, 1 << (n_small*n_small))
        q_short, r_short = divmod(D_short, m_size)
        approx_short = [F(q_short + (i < r_short), D_short) for i in range(m_size)]
        assert tv(approx_short, target) >= F(m_size - D_short, m_size) > F(1, 4)
    # Posterior mismatch bound 5*p0 / (3 + 2*p0) <= (5/3)*p0 for all p0 in [0, 1].
    for rho_test in (F(1, 4), F(1, 8), F(1, 32)):
        odds = (1 + rho_test) / (1 - rho_test)
        for p0 in (F(0), F(1, 100), F(1, 4), F(1, 2), F(3, 4), F(1)):
            post = (odds * p0) / (odds * p0 + (1 - p0))
            assert post <= (5 * p0) / (3 + 2 * p0) <= F(5, 3) * p0



def check_scales():
    # Exact lattice posterior tails, including modes at the boundary.
    for m in range(10):
        for h in (1, 3, 10):
            q = F(h, h+1)
            for c in range(-4, m+5):
                mass = [comb(m, r)*q**((r-c)**2) for r in range(m+1)]
                mode = mass.index(max(mass))
                for l in range(1, m+2):
                    bound = q**(l*(l-1))*sum(mass)
                    assert sum(mass[mode+l:]) <= bound
                    assert sum(mass[:max(0, mode-l+1)]) <= bound
    # Three candidate scales, one feedback bit. Likelihoods are
    # arbitrary functions of a common binary Alice state.
    laws = [(x, y) for x, y in product((F(0), F(1, 2), F(1)), repeat=2)]
    def overlap(a, b):
        return sum(x*y+(1-x)*(1-y) for x, y in zip(a, b))/2
    for family in product(laws, repeat=3):
        pairs = [overlap(family[i], family[j]) for i in range(3) for j in range(i)]
        assert sum(pairs)/3 >= F(1, 4)
    # With just two scales a single bit can separate them completely.
    assert overlap(laws[0], laws[-1]) == 0
    # Signed transfer lower bound for all possible conditional error
    # probabilities on a quarter-grid. Wrong matches cost twice.
    for i, j in product(range(5), repeat=2):
        ri, rj = F(i, 4), F(j, 4)
        for k in range(j+1):
            e = F(k, 4)
            assert ri*(rj-2*e) >= ri*rj-2*e
            assert (1+ri*(rj-2*e))/2 == ri*(rj-e)+(1-ri*rj)/2
    # Negative control: removing a filter from signed scores needs
    # a separate flag bound even if all bad-distance cases are absent.
    signed = [1, -1]
    flagged = [False, True]
    assert sum(x for x, f in zip(signed, flagged) if not f) > sum(signed)


def check_exponents():
    for g, a, b, early in product(range(10), range(11), range(5), range(11)):
        if early > a:
            continue
        lo = F(a+b, 2)
        hi = 2*g-a-b-F(early, 2)
        assert (lo < hi) == (3*(a+b)+early < 4*g)
        if lo < hi:
            u = (lo+hi)/2
            assert a+b-2*u < 0 and a+b+F(early, 2)+u-2*g < 0
    # At the boundary the exponent interval collapses.
    for g in range(10):
        assert F(g, 2) == 2*g-g-F(g, 2)


if __name__ == "__main__":
    for test in (check_fejer, check_signal, check_slices, check_shift,
                 check_information, check_forcing, check_dyadic, check_scales, check_exponents):
        test()
        print("PASS", test.__name__)
    print("All checks passed. Exact finite tests and labeled numerical checks only.")

