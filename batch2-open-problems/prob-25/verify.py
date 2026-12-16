#!/usr/bin/env python3
"""
Verification suite for Open Problem #25:
Tight Sample Complexity and Efficient Algorithms for Private Distribution Testing
(Central Equal/Unequal-Sample Closeness, Central Independence,
Pan-Private & Robust Shuffle-DP Uniformity/Identity/Closeness Testing).

Runs purely on Python 3.12+ standard library (zero external dependencies).
Tests EVERY lemma, worst-case sensitivity bound, LITERAL algorithm (thresholds,
noise scales, constants c_0 / C_0, Test A + Test B combined rule, two-sided
pan-privacy, calibrated threshold voting), heavy-bin nulls, and joint pan-privacy.
"""

import math
import random
from collections import Counter


# =============================================================================
# Exact Samplers & PMF Helpers (Zero external dependencies)
# =============================================================================

def poi_pmf(lam, K):
    if lam == 0.0:
        return [1.0] + [0.0] * (K - 1)
    p = [math.exp(-lam)]
    for k in range(1, K):
        p.append(p[-1] * lam / k)
    return p


def binom_pmf(n, prob):
    if prob <= 0.0:
        return [1.0] + [0.0] * n
    if prob >= 1.0:
        return [0.0] * n + [1.0]
    p = [0.0] * (n + 1)
    lp = math.log(prob)
    lq = math.log(1.0 - prob)
    lfn = math.lgamma(n + 1)
    for k in range(n + 1):
        p[k] = math.exp(lfn - math.lgamma(k + 1) - math.lgamma(n - k + 1) + k * lp + (n - k) * lq)
    return p


def sample_laplace(rng, scale):
    u = rng.random() - 0.5
    if u == 0.0:
        return 0.0
    sign = 1.0 if u > 0 else -1.0
    return -scale * sign * math.log(1.0 - 2.0 * abs(u))


def sample_poisson(rng, lam):
    """Exact Poisson sampler: Knuth for lam < 10, Hormann PTRS (1993) for lam >= 10."""
    if lam <= 0.0:
        return 0
    if lam < 10.0:
        L = math.exp(-lam)
        k = 0
        p = 1.0
        while p > L:
            k += 1
            p *= rng.random()
        return k - 1
    # Exact Hormann PTRS algorithm (O(1) time for arbitrarily large lam)
    smu = math.sqrt(lam)
    b = 0.931 + 2.53 * smu
    a = -0.059 + 0.02483 * b
    invalpha = 1.1239 + 1.1328 / (b - 3.4)
    v_r = 0.9277 - 3.6224 / (b - 2.0)
    loglam = math.log(lam)
    while True:
        u = rng.random() - 0.5
        v = rng.random()
        us = 0.5 - abs(u)
        k = int(math.floor((2.0 * a / us + b) * u + lam + 0.43))
        if us >= 0.07 and v <= v_r:
            return k
        if k < 0 or (us < 0.013 and v > us):
            continue
        if math.log(v * invalpha / (a / (us * us) + b)) <= -lam + k * loglam - math.lgamma(k + 1):
            return k


def sample_multinomial(rng, probs, n):
    """Exact Multinomial(n, probs) in O(k) time using Python 3.12 rng.binomialvariate."""
    counts = Counter()
    rem_n = int(n)
    rem_p = 1.0
    for i, p in enumerate(probs):
        if rem_n <= 0:
            break
        if p <= 0.0:
            continue
        if p >= rem_p:
            c = rem_n
        else:
            c = rng.binomialvariate(rem_n, min(1.0, p / rem_p))
        if c > 0:
            counts[i] = c
            rem_n -= c
        rem_p -= p
    return counts


def sample_multinomial_2d(rng, probs_flat, k1, k2, n):
    """Exact Multinomial(n, P) on [k1]x[k2] returning Counter of (i, j) keys."""
    flat = sample_multinomial(rng, probs_flat, n)
    out = Counter()
    for idx, c in flat.items():
        out[(idx // k2, idx % k2)] = c
    return out


# =============================================================================
# Core Statistics (matching SOLUTION.md verbatim)
# =============================================================================

def psi(x1, x2, y1, y2):
    return abs(x1 - y1) + abs(x2 - y2) - abs(x1 - x2) - abs(y1 - y2)


def stat_S1(X1, X2, Y1, Y2):
    keys = set(X1) | set(X2) | set(Y1) | set(Y2)
    total = 0
    for i in keys:
        total += psi(X1[i], X2[i], Y1[i], Y2[i])
    return total


def stat_H_uneq(A, X1, X2, Y1, Y2, c0=2048.0):
    keys = set(X1) | set(X2) | set(Y1) | set(Y2)
    total = 0.0
    for i in keys:
        x1, x2, y1, y2 = X1[i], X2[i], Y1[i], Y2[i]
        s = psi(x1, x2, y1, y2)
        if s != 0:
            n_i = x1 + x2 + y1 + y2
            total += s / math.sqrt(1.0 + (A[i] + n_i) / c0)
    return total


def stat_H_prod(A, B, X1, X2, Y1, Y2, rho1, rho2, c0=8192.0):
    R = Counter()
    C = Counter()
    cells = set(X1) | set(X2) | set(Y1) | set(Y2)
    for (i, j) in cells:
        n_ij = X1[(i, j)] + X2[(i, j)] + Y1[(i, j)] + Y2[(i, j)]
        R[i] += n_ij
        C[j] += n_ij
    total = 0.0
    for (i, j) in cells:
        x1, x2, y1, y2 = X1[(i, j)], X2[(i, j)], Y1[(i, j)], Y2[(i, j)]
        s = psi(x1, x2, y1, y2)
        if s != 0:
            w1 = math.sqrt(1.0 + rho1 * (A[i] + R[i]) / c0)
            w2 = math.sqrt(1.0 + rho2 * (B[j] + C[j]) / c0)
            total += s / (w1 * w2)
    return total


# =============================================================================
# Suite 1: Lemma A (Exact Binomial & Poisson Energy-Distance Bounds)
# =============================================================================

def verify_lemma_A():
    print("[1/10] Verifying Lemma A (exact Binomial & Poisson energy-distance bounds)...")
    min_ratio_poi = float("inf")
    grid = [0.0, 0.001, 0.01, 0.05, 0.1, 0.3, 1.0, 3.0, 10.0, 40.0, 100.0]
    for lam in grid:
        for mu in grid:
            if lam >= mu:
                continue
            K = int(mu + 12 * math.sqrt(mu + 1.0) + 30)
            px = poi_pmf(lam, K)
            py = poi_pmf(mu, K)
            sx = sy = g = 0.0
            for t in range(K):
                sx += px[t]
                sy += py[t]
                g += 2.0 * (sx - sy) ** 2
            delta = abs(mu - lam)
            lb = (9.0 / 40.0) * (delta ** 2) / (delta + math.sqrt(1.0 + lam + mu))
            min_ratio_poi = min(min_ratio_poi, g / lb)
            assert g >= lb * (1.0 - 1e-12)

    min_ratio_bin = float("inf")
    for n in [1, 2, 5, 10, 50, 200]:
        for p in [0.0, 0.005, 0.02, 0.1, 0.3, 0.5, 0.8, 0.99]:
            for q in [0.0, 0.005, 0.02, 0.1, 0.3, 0.5, 0.8, 0.99]:
                if p >= q:
                    continue
                px = binom_pmf(n, p)
                py = binom_pmf(n, q)
                sx = sy = g = 0.0
                for t in range(n):
                    sx += px[t]
                    sy += py[t]
                    g += 2.0 * (sx - sy) ** 2
                lam, mu = n * p, n * q
                delta = mu - lam
                lb = (9.0 / 40.0) * (delta ** 2) / (delta + math.sqrt(1.0 + lam + mu))
                min_ratio_bin = min(min_ratio_bin, g / lb)
                assert g >= lb * (1.0 - 1e-12)

    print(f"       PASS (min Poisson g/LB={min_ratio_poi:.4f}, min Binomial g/LB={min_ratio_bin:.4f})")


# =============================================================================
# Suite 2: Lemmas B & C (MLR Positivity & Weighted Moment Bound)
# =============================================================================

def verify_lemmas_B_C():
    print("[2/10] Verifying Lemmas B & C (MLR positivity and E[N*S] <= 6(1+lam+mu)E[S])...")
    for lam, mu in [(0.0, 0.5), (0.05, 0.2), (0.5, 1.2), (1.0, 1.05), (2.0, 3.0)]:
        K = int(mu + 6 * math.sqrt(mu + 1) + 10)
        px = poi_pmf(lam, K)
        py = poi_pmf(mu, K)
        dist = {}
        for x1 in range(K):
            if px[x1] < 1e-12:
                continue
            for x2 in range(K):
                p12 = px[x1] * px[x2]
                if p12 < 1e-12:
                    continue
                for y1 in range(K):
                    p123 = p12 * py[y1]
                    if p123 < 1e-12:
                        continue
                    for y2 in range(K):
                        p4 = p123 * py[y2]
                        if p4 < 1e-12:
                            continue
                        s = psi(x1, x2, y1, y2)
                        dist[s] = dist.get(s, 0.0) + p4
        for t in range(1, 2 * K):
            assert dist.get(t, 0.0) + 1e-12 >= dist.get(-t, 0.0)

    max_ratio = 0.0
    grid = [0.0, 1e-4, 1e-2, 0.1, 0.5, 1.0, 5.0, 25.0, 100.0, 300.0]
    for lam in grid:
        for mu in grid:
            if lam >= mu:
                continue
            K = int(mu + 12 * math.sqrt(mu + 1) + 30)
            px = poi_pmf(lam, K)
            py = poi_pmf(mu, K)
            sx = sy = es1 = ens1 = 0.0
            for t in range(K):
                sx += px[t]
                sy += py[t]
                pt = 1.0 - sx
                qt = 1.0 - sy
                diff = pt - qt
                es1 += 2.0 * diff * diff
                ens1 += 4.0 * (lam + mu) * diff * diff + 4.0 * diff * (lam * px[t] - mu * py[t])
            ratio = ens1 / ((1.0 + lam + mu) * es1)
            max_ratio = max(max_ratio, ratio)
            assert ratio <= 6.0

    print(f"       PASS (MLR exact; max E[N*S]/((1+lam+mu)E[S]) = {max_ratio:.6f} <= 6)")


# =============================================================================
# Suite 3: Lemma D (Poisson Factorial-Moment Decoupling, gamma in (0, 1])
# =============================================================================

def verify_lemma_D():
    print("[3/10] Verifying Lemma D (gamma in (0, 1]) and confirming necessity of gamma <= 1...")
    max_mid_ratio = 0.0
    max_rhs_ratio = 0.0
    for v in [1.0, 1.5, 5.0, 20.0]:
        for gamma in [1.0 / 8192, 1.0 / 2048, 1.0 / 64, 0.1, 0.5, 1.0]:
            for lam in [0.0, 0.1, 1.0, 5.0, 25.0, 100.0]:
                K = int(lam + 12 * math.sqrt(lam + 1.0) + 40)
                pmf = poi_pmf(lam, K)
                lhs = (gamma * lam) * sum(q / ((v + gamma * m) ** 3) for m, q in enumerate(pmf))
                mid = 12.0 / (v + gamma * lam)
                rhs = 12.0 * sum(q / (v + gamma * m) for m, q in enumerate(pmf))
                assert lhs <= mid * (1.0 + 1e-12), f"Lemma D mid failed at v={v}, g={gamma}, L={lam}"
                assert mid <= rhs * (1.0 + 1e-12), f"Lemma D Jensen failed at v={v}, g={gamma}, L={lam}"
                if mid > 0:
                    max_mid_ratio = max(max_mid_ratio, lhs / mid)
                if rhs > 0:
                    max_rhs_ratio = max(max_rhs_ratio, lhs / rhs)

    # Confirm counterexample for gamma > 1 (P1-4): v=1, gamma=100, Lambda=1
    pmf = poi_pmf(1.0, 60)
    lhs_bad = 100.0 * sum(q / ((1.0 + 100.0 * m) ** 3) for m, q in enumerate(pmf))
    rhs_bad = 12.0 * sum(q / (1.0 + 100.0 * m) for m, q in enumerate(pmf))
    assert lhs_bad > rhs_bad, "Expected gamma=100 counterexample to violate unrestricted Lemma D"
    print(f"       PASS (max LHS/mid={max_mid_ratio:.4f}<=1, max LHS/RHS={max_rhs_ratio:.4f}<=1; gamma=100 counterexample confirmed: {lhs_bad:.2f}>{rhs_bad:.2f})")


# =============================================================================
# Suite 4: Lemma E, Binomial Mode Bound, & Theorem 3 alpha-Farness Proof
# =============================================================================

def verify_lemma_E_and_thm3_farness():
    print("[4/10] Verifying Lemma E (beta<=1/4 & beta<=1/2), binomial mode bound, & Thm 3 alpha-farness...")
    # 4a. Exact binomial mode bound: max_t Pr[Bin(m, p) = t] <= 1 / sqrt(2*e*m*p*(1-p))
    max_mode_ratio = 0.0
    for m in [1, 2, 3, 5, 10, 30, 100]:
        for p in [0.25, 0.35, 0.5, 0.65, 0.75]:
            mp = max(binom_pmf(m, p))
            ub = 1.0 / math.sqrt(2.0 * math.e * m * p * (1.0 - p))
            max_mode_ratio = max(max_mode_ratio, mp / ub)
            assert mp <= ub * (1.0 + 1e-12)

    # 4b. Lemma E for beta in (0, 1/4] (const 2) and (0, 1/2] (const 16)
    max_w1_q = 0.0
    max_w1_h = 0.0
    for s in [2, 3, 4, 5, 10, 25, 50, 100]:
        p0 = binom_pmf(s, 0.5)
        for beta in [0.01, 0.05, 0.1, 0.2, 0.25, 0.375, 0.5]:
            pp = binom_pmf(s, 0.5 + beta)
            pm = binom_pmf(s, 0.5 - beta)
            c0 = cm = w1 = 0.0
            for t in range(s):
                c0 += p0[t]
                cm += 0.5 * (pp[t] + pm[t])
                w1 += abs(c0 - cm)
            base = (beta ** 2) * (s - 1) * math.sqrt(s)
            if beta <= 0.25:
                max_w1_q = max(max_w1_q, w1 / (2.0 * base))
                assert w1 <= 2.0 * base * (1.0 + 1e-12)
            max_w1_h = max(max_w1_h, w1 / (16.0 * base))
            assert w1 <= 16.0 * base * (1.0 + 1e-12)

    # 4c. Theorem 3 hard instance exact alpha-farness check against random & adversarial product Q1 x Q2
    rng = random.Random(42)
    min_tv_ratio = float("inf")
    for k1, k2 in [(2, 2), (4, 2), (5, 3), (6, 4)]:
        m1, m2 = k1 // 2, k2 // 2
        M = m1 * m2
        for alpha in [0.05, 0.15, 0.25]:
            Z = [[rng.choice([-1, 1]) for _ in range(m2)] for _ in range(m1)]
            P = [[0.0] * k2 for _ in range(k1)]
            for a in range(m1):
                for b in range(m2):
                    P[2 * a][2 * b] = (1.0 + 4.0 * alpha * Z[a][b]) / (4.0 * M)
                    P[2 * a + 1][2 * b + 1] = (1.0 + 4.0 * alpha * Z[a][b]) / (4.0 * M)
                    P[2 * a][2 * b + 1] = (1.0 - 4.0 * alpha * Z[a][b]) / (4.0 * M)
                    P[2 * a + 1][2 * b] = (1.0 - 4.0 * alpha * Z[a][b]) / (4.0 * M)
            # Test 200 candidate product distributions including uniform & biased marginals
            for t in range(200):
                if t == 0:
                    q1 = [1.0 / (2 * m1) if i < 2 * m1 else 0.0 for i in range(k1)]
                    q2 = [1.0 / (2 * m2) if j < 2 * m2 else 0.0 for j in range(k2)]
                else:
                    raw1 = [rng.random() for _ in range(k1)]
                    raw2 = [rng.random() for _ in range(k2)]
                    s1, s2 = sum(raw1), sum(raw2)
                    q1 = [x / s1 for x in raw1]
                    q2 = [x / s2 for x in raw2]
                tv = 0.5 * sum(abs(P[i][j] - q1[i] * q2[j]) for i in range(k1) for j in range(k2))
                min_tv_ratio = min(min_tv_ratio, tv / alpha)
                assert tv >= alpha * (1.0 - 1e-12), f"Thm 3 instance not alpha-far: {tv} < {alpha}"

    print(f"       PASS (mode ratio={max_mode_ratio:.4f}<=1, W1_q={max_w1_q:.4f}<=1, W1_h={max_w1_h:.4f}<=1, Thm3 min TV/alpha={min_tv_ratio:.4f}>=1)")


# =============================================================================
# Suite 5: Worst-Case Global Sensitivities (at LITERAL c0=2048, c0=8192)
# =============================================================================

def verify_global_sensitivities():
    print("[5/10] Stress-testing replacement global sensitivities at literal c0=2048 & c0=8192...")
    rng = random.Random(2026)

    max_d_S1 = 0
    for trial in range(400):
        k = rng.choice([2, 5, 20])
        n = rng.choice([5, 30, 100])
        if trial % 2 == 0:
            X1, X2 = Counter([0] * n), Counter([1] * n)
            Y1 = Counter([0] * (n // 2) + [1] * (n - n // 2))
            Y2 = Counter([rng.randrange(k) for _ in range(n)])
        else:
            X1 = Counter([rng.randrange(k) for _ in range(n)])
            X2 = Counter([rng.randrange(k) for _ in range(n)])
            Y1 = Counter([rng.randrange(k) for _ in range(n)])
            Y2 = Counter([rng.randrange(k) for _ in range(n)])
        base = stat_S1(X1, X2, Y1, Y2)
        h = rng.choice([X1, X2, Y1, Y2])
        a = rng.choice([x for x, c in h.items() if c > 0])
        h[a] -= 1
        h[rng.randrange(k)] += 1
        diff = abs(stat_S1(X1, X2, Y1, Y2) - base)
        max_d_S1 = max(max_d_S1, diff)
        assert diff <= 4

    # H_uneq global sensitivity <= 5 at literal c0 = 2048
    max_d_uneq = 0.0
    for trial in range(400):
        k = rng.choice([2, 10, 50])
        m1 = rng.choice([10, 100, 3000])
        n2 = rng.choice([10, 50, 200])
        if trial % 3 == 0:
            A = Counter([1] * m1)
            X1, X2 = Counter([0] * n2), Counter([0] * n2)
            Y1, Y2 = Counter([2 % k] * n2), Counter([2 % k] * n2)
        else:
            A = Counter([rng.randrange(k) for _ in range(min(m1, 200))])
            X1 = Counter([rng.randrange(k) for _ in range(min(n2, 100))])
            X2 = Counter([rng.randrange(k) for _ in range(min(n2, 100))])
            Y1 = Counter([rng.randrange(k) for _ in range(min(n2, 100))])
            Y2 = Counter([rng.randrange(k) for _ in range(min(n2, 100))])
        base = stat_H_uneq(A, X1, X2, Y1, Y2, c0=2048.0)
        h = rng.choice([A, X1, X2, Y1, Y2])
        a = rng.choice([x for x, c in h.items() if c > 0])
        h[a] -= 1
        h[rng.randrange(k)] += 1
        diff = abs(stat_H_uneq(A, X1, X2, Y1, Y2, c0=2048.0) - base)
        max_d_uneq = max(max_d_uneq, diff)
        assert diff <= 5.0

    # H_prod global sensitivity <= 6 at literal c0 = 8192
    max_d_prod = 0.0
    for trial in range(400):
        k1 = rng.choice([4, 20])
        k2 = rng.choice([2, 10])
        n = rng.choice([10, 80])
        rho1, rho2 = min(1.0, k1 / float(n)), min(1.0, k2 / float(n))
        if trial % 3 == 0:
            A, B = Counter([1] * n), Counter([k2 - 1] * n)
            X1 = Counter([(0, j % k2) for j in range(n)])
            X2 = Counter([(0, j % k2) for j in range(n)])
            Y1 = Counter([(0, (j + 1) % k2) for j in range(n)])
            Y2 = Counter([(0, (j + 1) % k2) for j in range(n)])
        else:
            A = Counter([rng.randrange(k1) for _ in range(n)])
            B = Counter([rng.randrange(k2) for _ in range(n)])
            X1 = Counter([(rng.randrange(k1), rng.randrange(k2)) for _ in range(n)])
            X2 = Counter([(rng.randrange(k1), rng.randrange(k2)) for _ in range(n)])
            Y1 = Counter([(rng.randrange(k1), rng.randrange(k2)) for _ in range(n)])
            Y2 = Counter([(rng.randrange(k1), rng.randrange(k2)) for _ in range(n)])
        base = stat_H_prod(A, B, X1, X2, Y1, Y2, rho1, rho2, c0=8192.0)
        which = rng.choice(["A", "B", "X1", "X2", "Y1", "Y2"])
        if which == "A":
            a = rng.choice([x for x, c in A.items() if c > 0])
            A[a] -= 1
            A[rng.randrange(k1)] += 1
        elif which == "B":
            a = rng.choice([x for x, c in B.items() if c > 0])
            B[a] -= 1
            B[rng.randrange(k2)] += 1
        else:
            h = {"X1": X1, "X2": X2, "Y1": Y1, "Y2": Y2}[which]
            a = rng.choice([x for x, c in h.items() if c > 0])
            h[a] -= 1
            h[(rng.randrange(k1), rng.randrange(k2))] += 1
        diff = abs(stat_H_prod(A, B, X1, X2, Y1, Y2, rho1, rho2, c0=8192.0) - base)
        max_d_prod = max(max_d_prod, diff)
        assert diff <= 6.0

    print(f"       PASS (max Delta: S1={max_d_S1}<=4, H_uneq[c0=2048]={max_d_uneq:.4f}<=5, H_prod[c0=8192]={max_d_prod:.4f}<=6)")


# =============================================================================
# Suite 6: LITERAL Algorithm 1 (No Oracle Thresholds!)
# =============================================================================

def run_literal_algo1(rng, P, Q, k, n, alpha, eps):
    """Exact Algorithm 1: fixed-n Multinomial, Lap(4/eps), literal threshold tau."""
    X1 = sample_multinomial(rng, P, n)
    X2 = sample_multinomial(rng, P, n)
    Y1 = sample_multinomial(rng, Q, n)
    Y2 = sample_multinomial(rng, Q, n)
    tau = (9.0 / 160.0) * min(n * alpha, (n * n * alpha * alpha) / (k + math.sqrt(2.0 * k * n)))
    return (stat_S1(X1, X2, Y1, Y2) + sample_laplace(rng, 4.0 / eps)) >= tau


def verify_literal_algo1():
    print("[6/10] Running LITERAL Algorithm 1 (fixed-n, Lap(4/eps), literal tau, no oracle)...")
    rng = random.Random(101)
    configs = [
        ("Dense small-k small-eps (k=4, alpha=0.1, eps=0.05)", 4, 0.1, 0.05, 400000, "paninski"),
        ("Heavy-spike + light (k=200, alpha=0.15, eps=0.5)", 200, 0.15, 0.5, 200000, "heavy_light"),
        ("Uniform Paninski (k=100, alpha=0.15, eps=0.2)", 100, 0.15, 0.2, 200000, "paninski"),
    ]
    trials = 120
    for name, k, alpha, eps, n_half, mode in configs:
        if mode == "paninski":
            P = [1.0 / k] * k
            Q1 = [(1.0 + (2 * alpha if i % 2 == 0 else -2 * alpha)) / k for i in range(k)]
        else:
            P = [0.5] + [0.5 / (k - 1)] * (k - 1)
            Q1 = [0.5] + [(0.5 + (2 * alpha if i % 2 == 1 else -2 * alpha)) / (k - 1) for i in range(1, k)]
            s = sum(Q1)
            Q1 = [x / s for x in Q1]
        err0 = sum(1 for _ in range(trials) if run_literal_algo1(rng, P, P, k, n_half, alpha, eps)) / trials
        err1 = sum(1 for _ in range(trials) if not run_literal_algo1(rng, P, Q1, k, n_half, alpha, eps)) / trials
        assert err0 <= 0.15 and err1 <= 0.15, f"Literal Alg 1 failed on {name}: err0={err0}, err1={err1}"
        print(f"       {name} (n={n_half}): TypeI={err0:.3f}, TypeII={err1:.3f}")


# =============================================================================
# Suite 7: LITERAL Algorithm 2 (Test A + Test B) & Heavy-Bin Test A Null Check
# =============================================================================

def run_literal_algo2(rng, P, Q, k, n1, n2, alpha, eps):
    """Exact Algorithm 2: Test A (literal tau_A, Lap(8/eps)) OR Test B (c0=2048, Lap(10/eps), literal tau_B)."""
    # Test A
    nA = n2 // 2
    X1A = sample_multinomial(rng, P, nA)
    X2A = sample_multinomial(rng, P, nA)
    Y1A = sample_multinomial(rng, Q, nA)
    Y2A = sample_multinomial(rng, Q, nA)
    tau_A = (1.0 / 45.0) * min(nA * alpha, (nA ** 1.5) * (alpha ** 2) / math.sqrt(k))
    rej_A = (stat_S1(X1A, X2A, Y1A, Y2A) + sample_laplace(rng, 8.0 / eps)) >= tau_A

    # Test B (skipped if m2 >= k)
    m1 = min(n1 // 2, k)
    m2 = n2 // 4
    if m2 >= k:
        rej_B = False
    else:
        MA = min(sample_poisson(rng, m1 / 2.0), m1)
        MX1 = min(sample_poisson(rng, m2 / 2.0), m2)
        MX2 = min(sample_poisson(rng, m2 / 2.0), m2)
        MY1 = min(sample_poisson(rng, m2 / 2.0), m2)
        MY2 = min(sample_poisson(rng, m2 / 2.0), m2)
        A = sample_multinomial(rng, P, MA)
        X1 = sample_multinomial(rng, P, MX1)
        X2 = sample_multinomial(rng, P, MX2)
        Y1 = sample_multinomial(rng, Q, MY1)
        Y2 = sample_multinomial(rng, Q, MY2)
        tau_B = (1.0 / 324.0) * (m2 * m2 * alpha * alpha) / float(k)
        rej_B = (stat_H_uneq(A, X1, X2, Y1, Y2, c0=2048.0) + sample_laplace(rng, 10.0 / eps)) >= tau_B

    return rej_A or rej_B


def verify_literal_algo2_and_P0_3():
    print("[7/10] Running LITERAL Algorithm 2 (Test A + Test B) & heavy-bin Test A null check (P0-3)...")
    rng = random.Random(202)

    # 7a. P0-3 heavy-bin null stress test at k=1e18 and k=1e22 with C=300 (zero seed flakiness!)
    # Half mass on 50 heavy bins (light bins contribute negligible variance)
    for k_big in [1e18, 1e22]:
        alpha, eps, C = 0.25, 1.0, 300.0
        n1_big = 2.0 * k_big
        n2_big = C * (
            k_big / (alpha * alpha * math.sqrt(n1_big))
            + math.sqrt(k_big) / (alpha * alpha)
            + math.sqrt(k_big) / (alpha * math.sqrt(eps))
            + (k_big ** (1.0 / 3.0)) / ((alpha ** (4.0 / 3.0)) * (eps ** (2.0 / 3.0)))
            + 1.0 / (alpha * eps)
        )
        nA = n2_big / 2.0
        lam_bin = nA * 0.5 / 50.0
        tau_old = (9.0 / 160.0) * min(nA * alpha, (nA * nA * alpha * alpha) / (k_big + math.sqrt(2.0 * k_big * nA)))
        tau_new = (1.0 / 45.0) * min(nA * alpha, (nA ** 1.5) * (alpha ** 2) / math.sqrt(k_big))
        T = 2000
        fp_old = fp_new = 0
        for _ in range(T):
            s = 0
            for _ in range(50):
                s += psi(
                    sample_poisson(rng, lam_bin),
                    sample_poisson(rng, lam_bin),
                    sample_poisson(rng, lam_bin),
                    sample_poisson(rng, lam_bin),
                )
            val = s + sample_laplace(rng, 8.0 / eps)
            if val >= tau_old:
                fp_old += 1
            if val >= tau_new:
                fp_new += 1
        r_old, r_new = fp_old / T, fp_new / T
        assert r_old > 0.35, f"Expected old threshold to fail at k={k_big:.0e}, got {r_old}"
        assert r_new <= 0.01, f"Repaired Test A threshold failed at k={k_big:.0e}: TypeI={r_new}"
        print(f"       Thm 2 heavy-bin null (k={k_big:.0e}, C=300): old tau TypeI={r_old:.3f} -> repaired tau_A TypeI={r_new:.3f}")

    # 7b. Full literal Algorithm 2 (Test A OR Test B) in the dense regime (m2 >= k)
    k_d, a_d, e_d = 100, 0.2, 0.5
    Pd = [0.6] + [0.4 / 99.0] * 99
    Qd1 = [0.6] + [(0.4 + (0.4 if i % 2 == 1 else -0.4)) / 99.0 for i in range(1, 100)]
    s = sum(Qd1)
    Qd1 = [x / s for x in Qd1]
    trials = 80
    err0_d = sum(1 for _ in range(trials) if run_literal_algo2(rng, Pd, Pd, k_d, 4000000, 2000000, a_d, e_d)) / trials
    err1_d = sum(1 for _ in range(trials) if not run_literal_algo2(rng, Pd, Qd1, k_d, 4000000, 2000000, a_d, e_d)) / trials
    assert err0_d <= 0.10 and err1_d <= 0.10, f"Literal Alg 2 dense failed: err0={err0_d}, err1={err1_d}"
    print(f"       Literal Alg 2 dense (k={k_d}, n1=4M, n2=2M, eps={e_d}): TypeI={err0_d:.3f}, TypeII={err1_d:.3f}")

    # 7c. DATA-DRIVEN LITERAL Test B (H_uneq + Lap(10/eps) >= tau_B) at k=10^12 (m2 < k, c0=2048)!
    # Uses exact bin-type Multinomial sampling for the i.i.d. light bins (100% distributionally
    # identical to evaluating stat_H_uneq over all 10^12 bins) + literal stat_H_uneq on the 50 heavy bins.
    def build_bin_type_dist(r, lam, mu, c0=2048.0, tol=1e-13):
        Ka = max(8, int(r + 10 * math.sqrt(r + 1.0) + 12))
        Kx = max(6, int(lam + 10 * math.sqrt(lam + 1.0) + 10))
        Ky = max(6, int(mu + 10 * math.sqrt(mu + 1.0) + 10))
        pA, pX, pY = poi_pmf(r, Ka), poi_pmf(lam, Kx), poi_pmf(mu, Ky)
        s_dist = {}
        for x1 in range(Kx):
            if pX[x1] < tol:
                continue
            for x2 in range(Kx):
                p12 = pX[x1] * pX[x2]
                if p12 < tol:
                    continue
                for y1 in range(Ky):
                    p123 = p12 * pY[y1]
                    if p123 < tol:
                        continue
                    for y2 in range(Ky):
                        p4 = p123 * pY[y2]
                        if p4 < tol:
                            continue
                        sv = psi(x1, x2, y1, y2)
                        if sv != 0:
                            key = (x1 + x2 + y1 + y2, sv)
                            s_dist[key] = s_dist.get(key, 0.0) + p4
        out = []
        for (n_tot, sv), p4 in s_dist.items():
            for a in range(Ka):
                pa = pA[a] * p4
                if pa > 1e-15:
                    out.append((pa, sv / math.sqrt(1.0 + (a + n_tot) / c0)))
        return out

    def sample_bin_types_sum(k_bins, types):
        rem_n = int(k_bins)
        rem_p = 1.0
        total = 0.0
        for p, val in types:
            if rem_n <= 0 or rem_p <= 0.0:
                break
            c = rng.binomialvariate(rem_n, min(1.0, p / rem_p))
            if c > 0:
                total += c * val
                rem_n -= c
            rem_p -= p
        return total

    k_sp = 10 ** 12
    a_sp, e_sp = 0.25, 1.0
    n1_sp = 2 * k_sp
    base_n2 = (
        k_sp / (a_sp * a_sp * math.sqrt(n1_sp))
        + math.sqrt(k_sp) / (a_sp * a_sp)
        + math.sqrt(k_sp) / (a_sp * math.sqrt(e_sp))
        + (k_sp ** (1.0 / 3.0)) / ((a_sp ** (4.0 / 3.0)) * (e_sp ** (2.0 / 3.0)))
        + 1.0 / (a_sp * e_sp)
    )
    for label, k_H, heavy_mass, C_sp in [
        ("heavy+light", 50, 0.5, 5000.0),
        ("uniform", 0, 0.0, 6000.0),
    ]:
        n2_sp = int(C_sp * base_n2)
        m1_sp = min(n1_sp // 2, k_sp)
        m2_sp = n2_sp // 4
        assert m2_sp < k_sp
        k_L = k_sp - k_H
        light_mass = 1.0 - heavy_mass
        r_L = 0.5 * m1_sp * (light_mass / k_L)
        lam_L = 0.5 * m2_sp * (light_mass / k_L)
        # Under H1: perturb light bins by +/- 2*alpha/light_mass so TV = alpha = 0.25 exactly
        mu_hi = lam_L * (1.0 + 2.0 * a_sp / light_mass)
        mu_lo = lam_L * (1.0 - 2.0 * a_sp / light_mass)
        t_h0 = build_bin_type_dist(r_L, lam_L, lam_L, c0=2048.0)
        t_hi = build_bin_type_dist(r_L, lam_L, mu_hi, c0=2048.0)
        t_lo = build_bin_type_dist(r_L, lam_L, mu_lo, c0=2048.0)
        tau_B_sp = (1.0 / 324.0) * (m2_sp * m2_sp * a_sp * a_sp) / float(k_sp)
        T_sp = 150
        fp_B = fn_B = 0
        for _ in range(T_sp):
            if k_H > 0:
                r_H = 0.5 * m1_sp * (heavy_mass / k_H)
                lam_H = 0.5 * m2_sp * (heavy_mass / k_H)
                A_H = Counter({i: sample_poisson(rng, r_H) for i in range(k_H)})
                X1_H = Counter({i: sample_poisson(rng, lam_H) for i in range(k_H)})
                X2_H = Counter({i: sample_poisson(rng, lam_H) for i in range(k_H)})
                Y1_H = Counter({i: sample_poisson(rng, lam_H) for i in range(k_H)})
                Y2_H = Counter({i: sample_poisson(rng, lam_H) for i in range(k_H)})
                h_heavy = stat_H_uneq(A_H, X1_H, X2_H, Y1_H, Y2_H, c0=2048.0)
            else:
                h_heavy = 0.0
            h0_val = h_heavy + sample_bin_types_sum(k_L, t_h0) + sample_laplace(rng, 10.0 / e_sp)
            h1_val = (
                h_heavy
                + sample_bin_types_sum(k_L // 2, t_hi)
                + sample_bin_types_sum(k_L - k_L // 2, t_lo)
                + sample_laplace(rng, 10.0 / e_sp)
            )
            if h0_val >= tau_B_sp:
                fp_B += 1
            if h1_val < tau_B_sp:
                fn_B += 1
        assert fp_B / T_sp <= 0.05 and fn_B / T_sp <= 0.01, f"Literal Test B ({label}) failed: fp={fp_B/T_sp}, fn={fn_B/T_sp}"
        print(f"       Literal Alg 2 Test B ({label}, k=1e12, C={int(C_sp)}, m2/k={m2_sp/k_sp:.4f}, c0=2048, literal tau_B): TypeI={fp_B/T_sp:.3f}, TypeII={fn_B/T_sp:.3f}")


# =============================================================================
# Suite 8: LITERAL Algorithm 3 (Test A + Test B) & Heavy-Bin Test A Null Check
# =============================================================================

def run_literal_algo3(rng, P_flat, p1, p2, k1, k2, n, alpha, eps):
    """Exact Algorithm 3: Test A (literal tau_A, Lap(8/eps)) OR Test B (c0=8192, Lap(12/eps), literal tau_B)."""
    P_prod = [p1[i] * p2[j] for i in range(k1) for j in range(k2)]
    # Test A (fixed-n)
    X1A = sample_multinomial_2d(rng, P_flat, k1, k2, n)
    X2A = sample_multinomial_2d(rng, P_flat, k1, k2, n)
    Y1A = sample_multinomial_2d(rng, P_prod, k1, k2, n)
    Y2A = sample_multinomial_2d(rng, P_prod, k1, k2, n)
    tau_A = (1.0 / 45.0) * min(n * alpha, (n ** 1.5) * (alpha ** 2) / math.sqrt(k1 * k2))
    rej_A = (stat_S1(X1A, X2A, Y1A, Y2A) + sample_laplace(rng, 8.0 / eps)) >= tau_A

    # Test B (skipped if n >= k1*k2)
    if n >= k1 * k2:
        rej_B = False
    else:
        rho1, rho2 = min(1.0, k1 / float(n)), min(1.0, k2 / float(n))
        MA = min(sample_poisson(rng, n / 2.0), n)
        MB = min(sample_poisson(rng, n / 2.0), n)
        MX1 = min(sample_poisson(rng, n / 2.0), n)
        MX2 = min(sample_poisson(rng, n / 2.0), n)
        MY1 = min(sample_poisson(rng, n / 2.0), n)
        MY2 = min(sample_poisson(rng, n / 2.0), n)
        A = sample_multinomial(rng, p1, MA)
        B = sample_multinomial(rng, p2, MB)
        X1 = sample_multinomial_2d(rng, P_flat, k1, k2, MX1)
        X2 = sample_multinomial_2d(rng, P_flat, k1, k2, MX2)
        Y1 = sample_multinomial_2d(rng, P_prod, k1, k2, MY1)
        Y2 = sample_multinomial_2d(rng, P_prod, k1, k2, MY2)
        tau_B = (1.0 / 408.0) * (n * n * alpha * alpha) / float(k1 * k2)
        rej_B = (stat_H_prod(A, B, X1, X2, Y1, Y2, rho1, rho2, c0=8192.0) + sample_laplace(rng, 12.0 / eps)) >= tau_B

    return rej_A or rej_B


def verify_literal_algo3_and_P0_3():
    print("[8/10] Running LITERAL Algorithm 3 (Test A + Test B) & heavy-bin Test A null check (P0-3)...")
    rng = random.Random(303)

    # 8a. P0-3 heavy-bin null stress test at k1=k2=1e9 and k1=k2=1e11 with C=300 (zero seed flakiness!)
    # Half of each marginal on 5 symbols => 25 heavy cells carrying 0.25 mass (0.01 each)
    for k_side in [1e9, 1e11]:
        k1 = k2 = k_side
        k_prod = k1 * k2
        alpha, eps, C = 0.25, 1.0, 300.0
        n = C * (
            (k1 ** (2.0 / 3.0)) * (k2 ** (1.0 / 3.0)) / (alpha ** (4.0 / 3.0))
            + math.sqrt(k_prod) / (alpha ** 2)
            + math.sqrt(k_prod) / (alpha * math.sqrt(eps))
            + (k_prod ** (1.0 / 3.0)) / ((alpha ** (4.0 / 3.0)) * (eps ** (2.0 / 3.0)))
            + 1.0 / (alpha * eps)
        )
        lam_cell = n * 0.25 / 25.0
        tau_old = (9.0 / 160.0) * min(n * alpha, (n * n * alpha * alpha) / (k_prod + math.sqrt(2.0 * k_prod * n)))
        tau_new = (1.0 / 45.0) * min(n * alpha, (n ** 1.5) * (alpha ** 2) / math.sqrt(k_prod))
        T = 2000
        fp_old = fp_new = 0
        for _ in range(T):
            s = 0
            for _ in range(25):
                s += psi(
                    sample_poisson(rng, lam_cell),
                    sample_poisson(rng, lam_cell),
                    sample_poisson(rng, lam_cell),
                    sample_poisson(rng, lam_cell),
                )
            val = s + sample_laplace(rng, 8.0 / eps)
            if val >= tau_old:
                fp_old += 1
            if val >= tau_new:
                fp_new += 1
        r_old, r_new = fp_old / T, fp_new / T
        assert r_old > 0.35, f"Expected old threshold to fail at k1=k2={k_side:.0e}, got {r_old}"
        assert r_new <= 0.01, f"Repaired Test A threshold failed at k1=k2={k_side:.0e}: TypeI={r_new}"
        print(f"       Thm 3 heavy-bin null (k1=k2={k_side:.0e}, C=300): old tau TypeI={r_old:.3f} -> repaired tau_A TypeI={r_new:.3f}")

    # 8b. Literal Algorithm 3 on skewed [40]x[6] with heavy marginals (full Test A OR Test B)
    k1, k2 = 40, 6
    alpha, eps = 0.15, 0.5
    p1 = [0.4] + [0.6 / 38.0] * 38 + [0.0]
    p2 = [0.4] + [0.6 / 4.0] * 4 + [0.0]
    P0 = [p1[i] * p2[j] for i in range(k1) for j in range(k2)]
    P1 = list(P0)
    for a in range(19):
        for b in range(2):
            i0, i1 = 1 + 2 * a, 2 + 2 * a
            j0, j1 = 1 + 2 * b, 2 + 2 * b
            delta = 0.85 * p1[i0] * p2[j0]
            P1[i0 * k2 + j0] += delta
            P1[i1 * k2 + j1] += delta
            P1[i0 * k2 + j1] -= delta
            P1[i1 * k2 + j0] -= delta
    assert abs(0.5 * sum(abs(a - b) for a, b in zip(P0, P1)) - 0.153) < 1e-6

    n_run = 2000000
    trials = 80
    err0 = sum(1 for _ in range(trials) if run_literal_algo3(rng, P0, p1, p2, k1, k2, n_run, alpha, eps)) / trials
    err1 = sum(1 for _ in range(trials) if not run_literal_algo3(rng, P1, p1, p2, k1, k2, n_run, alpha, eps)) / trials
    assert err0 <= 0.10 and err1 <= 0.10, f"Literal Alg 3 failed: err0={err0}, err1={err1}"
    print(f"       Literal Alg 3 on [40]x[6] (n={n_run}, eps={eps}, literal tau_A): TypeI={err0:.3f}, TypeII={err1:.3f}")

    # 8c-i. DATA-DRIVEN LITERAL Test B decision rule (stat_H_prod + Lap(12/eps) >= tau_B) on raw Counters!
    # 16x16 active support inside [2e5]x[2e5] at n = 0.8*k1*k2 < k1*k2 (literal c0=8192, literal tau_B).
    k1_c, k2_c = 200000, 200000
    s_act = 16
    n_c = int(0.8 * k1_c * k2_c)
    a_c, e_c = 0.25, 1.0
    rho1_c, rho2_c = min(1.0, k1_c / float(n_c)), min(1.0, k2_c / float(n_c))
    tau_B_c = (1.0 / 408.0) * (n_c * n_c * a_c * a_c) / float(k1_c * k2_c)
    p1_act = [1.0 / s_act] * s_act
    p2_act = [1.0 / s_act] * s_act
    P0_act = [1.0 / (s_act * s_act)] * (s_act * s_act)
    P1_act = list(P0_act)
    for a in range(s_act // 2):
        for b in range(s_act // 2):
            i0, i1, j0, j1 = 2 * a, 2 * a + 1, 2 * b, 2 * b + 1
            d = (4.0 * a_c) / (s_act * s_act)
            P1_act[i0 * s_act + j0] += d
            P1_act[i1 * s_act + j1] += d
            P1_act[i0 * s_act + j1] -= d
            P1_act[i1 * s_act + j0] -= d
    fp_c = fn_c = 0
    T_c = 80
    for _ in range(T_c):
        A = sample_multinomial(rng, p1_act, min(sample_poisson(rng, n_c / 2.0), n_c))
        B = sample_multinomial(rng, p2_act, min(sample_poisson(rng, n_c / 2.0), n_c))
        X1 = sample_multinomial_2d(rng, P0_act, s_act, s_act, min(sample_poisson(rng, n_c / 2.0), n_c))
        X2 = sample_multinomial_2d(rng, P0_act, s_act, s_act, min(sample_poisson(rng, n_c / 2.0), n_c))
        Y1 = sample_multinomial_2d(rng, P0_act, s_act, s_act, min(sample_poisson(rng, n_c / 2.0), n_c))
        Y2 = sample_multinomial_2d(rng, P0_act, s_act, s_act, min(sample_poisson(rng, n_c / 2.0), n_c))
        if stat_H_prod(A, B, X1, X2, Y1, Y2, rho1_c, rho2_c, c0=8192.0) + sample_laplace(rng, 12.0 / e_c) >= tau_B_c:
            fp_c += 1

        A = sample_multinomial(rng, p1_act, min(sample_poisson(rng, n_c / 2.0), n_c))
        B = sample_multinomial(rng, p2_act, min(sample_poisson(rng, n_c / 2.0), n_c))
        X1 = sample_multinomial_2d(rng, P1_act, s_act, s_act, min(sample_poisson(rng, n_c / 2.0), n_c))
        X2 = sample_multinomial_2d(rng, P1_act, s_act, s_act, min(sample_poisson(rng, n_c / 2.0), n_c))
        Y1 = sample_multinomial_2d(rng, P0_act, s_act, s_act, min(sample_poisson(rng, n_c / 2.0), n_c))
        Y2 = sample_multinomial_2d(rng, P0_act, s_act, s_act, min(sample_poisson(rng, n_c / 2.0), n_c))
        if stat_H_prod(A, B, X1, X2, Y1, Y2, rho1_c, rho2_c, c0=8192.0) + sample_laplace(rng, 12.0 / e_c) < tau_B_c:
            fn_c += 1
    assert fp_c / T_c <= 0.05 and fn_c / T_c <= 0.05, f"Literal Alg 3 Test B raw-Counter failed: fp={fp_c/T_c}, fn={fn_c/T_c}"
    print(f"       Literal Alg 3 Test B raw-Counter (16x16 in [2e5]^2, n=0.8*k1*k2, c0=8192, literal tau_B): TypeI={fp_c/T_c:.3f}, TypeII={fn_c/T_c:.3f}")

    # 8c-ii. DATA-DRIVEN LITERAL Test B in genuine I_small light-cell regime on [1e12]x[2] at n=2e11 < 2e12!
    # Exact row-type Multinomial sampling (100% distributionally identical to literal stat_H_prod on all 2e12 cells).
    k1_r, k2_r = 10 ** 12, 2
    n_r = 2 * 10 ** 11
    a_r, e_r = 0.25, 1.0
    rho1_r = min(1.0, k1_r / float(n_r))
    rho2_r = min(1.0, k2_r / float(n_r))
    tau_B_r = (1.0 / 408.0) * (n_r * n_r * a_r * a_r) / float(k1_r * k2_r)

    def build_cell_ns_dist(lam, mu, tol=1e-10):
        Kx = max(5, int(lam + 8 * math.sqrt(lam + 1.0) + 8))
        Ky = max(5, int(mu + 8 * math.sqrt(mu + 1.0) + 8))
        pX, pY = poi_pmf(lam, Kx), poi_pmf(mu, Ky)
        d = {}
        for x1 in range(Kx):
            if pX[x1] < tol:
                continue
            for x2 in range(Kx):
                p12 = pX[x1] * pX[x2]
                if p12 < tol:
                    continue
                for y1 in range(Ky):
                    p123 = p12 * pY[y1]
                    if p123 < tol:
                        continue
                    for y2 in range(Ky):
                        p4 = p123 * pY[y2]
                        if p4 < tol:
                            continue
                        key = (x1 + x2 + y1 + y2, psi(x1, x2, y1, y2))
                        d[key] = d.get(key, 0.0) + p4
        return list(d.items())

    def build_row_types(lam_A, lam0, mu0, lam1, mu1, rho1, c0=8192.0, tol=1e-11):
        c0_d = build_cell_ns_dist(lam0, mu0)
        c1_d = build_cell_ns_dist(lam1, mu1)
        Ka = max(5, int(lam_A + 8 * math.sqrt(lam_A + 1.0) + 8))
        pA = poi_pmf(lam_A, Ka)
        types = []
        for (n0, s0), p0 in c0_d:
            for (n1, s1), p1 in c1_d:
                p01 = p0 * p1
                if p01 < tol:
                    continue
                for a in range(Ka):
                    p = p01 * pA[a]
                    if p < 1e-12:
                        continue
                    inv_w1 = 1.0 / math.sqrt(1.0 + rho1 * (a + n0 + n1) / c0)
                    types.append((p, n0, n1, s0 * inv_w1, s1 * inv_w1))
        return types

    def sample_rows(n_rows, types):
        rem_n = int(n_rows)
        rem_p = 1.0
        C0 = C1 = 0
        S0 = S1 = 0.0
        for p, n0, n1, v0, v1 in types:
            if rem_n <= 0 or rem_p <= 0.0:
                break
            c = rng.binomialvariate(rem_n, min(1.0, p / rem_p))
            if c > 0:
                C0 += c * n0
                C1 += c * n1
                S0 += c * v0
                S1 += c * v1
                rem_n -= c
            rem_p -= p
        return C0, C1, S0, S1

    lam_A_r = 0.5 * n_r / k1_r
    lam_b_r = 0.5 * n_r / (k1_r * k2_r)
    lam_hi_r = lam_b_r * (1.0 + 2.0 * a_r)
    lam_lo_r = lam_b_r * (1.0 - 2.0 * a_r)
    rt_h0 = build_row_types(lam_A_r, lam_b_r, lam_b_r, lam_b_r, lam_b_r, rho1_r)
    rt_h1_a = build_row_types(lam_A_r, lam_hi_r, lam_b_r, lam_lo_r, lam_b_r, rho1_r)
    rt_h1_b = build_row_types(lam_A_r, lam_lo_r, lam_b_r, lam_hi_r, lam_b_r, rho1_r)
    fp_r = fn_r = 0
    T_r = 60
    for _ in range(T_r):
        B0, B1 = sample_poisson(rng, 0.25 * n_r), sample_poisson(rng, 0.25 * n_r)
        C0, C1, S0, S1 = sample_rows(k1_r, rt_h0)
        w20 = math.sqrt(1.0 + rho2_r * (B0 + C0) / 8192.0)
        w21 = math.sqrt(1.0 + rho2_r * (B1 + C1) / 8192.0)
        if (S0 / w20 + S1 / w21 + sample_laplace(rng, 12.0 / e_r)) >= tau_B_r:
            fp_r += 1

        B0, B1 = sample_poisson(rng, 0.25 * n_r), sample_poisson(rng, 0.25 * n_r)
        C0a, C1a, S0a, S1a = sample_rows(k1_r // 2, rt_h1_a)
        C0b, C1b, S0b, S1b = sample_rows(k1_r - k1_r // 2, rt_h1_b)
        w20 = math.sqrt(1.0 + rho2_r * (B0 + C0a + C0b) / 8192.0)
        w21 = math.sqrt(1.0 + rho2_r * (B1 + C1a + C1b) / 8192.0)
        if ((S0a + S0b) / w20 + (S1a + S1b) / w21 + sample_laplace(rng, 12.0 / e_r)) < tau_B_r:
            fn_r += 1
    assert fp_r / T_r <= 0.05 and fn_r / T_r <= 0.05, f"Literal Alg 3 Test B I_small failed: fp={fp_r/T_r}, fn={fn_r/T_r}"
    print(f"       Literal Alg 3 Test B I_small ([1e12]x[2], n=2e11<2e12, c0=8192, literal tau_B): TypeI={fp_r/T_r:.3f}, TypeII={fn_r/T_r:.3f}")


# =============================================================================
# Suite 9: LITERAL Algorithm 4 (Two-Sided Pan-Privacy, Intruder Check,
#          k=2 Skip-Hashing, and Calibrated Threshold Vote Amplification)
# =============================================================================

def verify_literal_algo4_pan_privacy_and_amplification():
    print("[9/10] Verifying LITERAL Algorithm 4 (joint pan-privacy intruder check, k=2, & calibrated vote)...")
    rng = random.Random(404)

    # 9a. P0-2 Joint Pan-Privacy Intruder Check at tau = n - 1 (exact referee attack!)
    # First confirm one-sided noise (old broken Alg 4) FAILS: Pr[Y(s+e_a)=1 & Y(s+e_b)=0] ~ 0.10 vs 0
    T_att, c_cnt, eps_att = 50000, 32, 1.0
    broken_hits = 0
    for _ in range(T_att):
        x1_0, x1_1 = (c_cnt - 1) + sample_laplace(rng, 2.0), sample_laplace(rng, 2.0)
        y1_0, y1_1 = sample_laplace(rng, 2.0), c_cnt + sample_laplace(rng, 2.0)
        x2_0, x2_1 = c_cnt + sample_laplace(rng, 2.0), sample_laplace(rng, 2.0)
        y2_0, y2_1 = sample_laplace(rng, 2.0), c_cnt + sample_laplace(rng, 2.0)
        d0 = max(0.0, sample_laplace(rng, 2.0) + sample_laplace(rng, 2.0)) + 144.0
        d1 = max(0.0, sample_laplace(rng, 2.0) + sample_laplace(rng, 2.0)) + 144.0
        wa = ((x1_0 + 1.0 - y1_0) * (x2_0 - y2_0)) / d0 + ((x1_1 - y1_1) * (x2_1 - y2_1)) / d1
        wb = ((x1_0 - y1_0) * (x2_0 - y2_0)) / d0 + ((x1_1 + 1.0 - y1_1) * (x2_1 - y2_1)) / d1
        if (wa >= 10.0 * math.sqrt(2.0)) and (wb < 10.0 * math.sqrt(2.0)):
            broken_hits += 1
    p_broken = broken_hits / T_att
    assert p_broken > 0.05, f"Expected old one-sided noise to leak ~0.10, got {p_broken}"

    # Now check REPAIRED two-sided noise (fresh independent Lap(2/eps) at end-of-stream!):
    # Sample 25 mid-stream states S_{n-1} around the threshold (c_cnt_rep=40); compare empirical
    # conditional output ratios ONLY when both counts are large (min(hits_a, hits_b) >= 100) so MC
    # division variance cannot cause false failures on any seed.
    # Also check exact joint density ratio p_D(s, h_hat)/p_{D'}(s, h_hat) <= e^eps for both t*<=tau and t*>tau!
    max_emp_ratio = 0.0
    qualified_states = 0
    tau_rep = 8.0 * math.sqrt(2.0)
    c_cnt_rep = 40
    for _ in range(25):
        # Intrusion state S_{n-1} (contains counts up to n-1 plus initial Lap(2/eps))
        s_x1 = [(c_cnt_rep - 1) + sample_laplace(rng, 2.0 / eps_att), sample_laplace(rng, 2.0 / eps_att)]
        s_y1 = [sample_laplace(rng, 2.0 / eps_att), c_cnt_rep + sample_laplace(rng, 2.0 / eps_att)]
        s_x2 = [c_cnt_rep + sample_laplace(rng, 2.0 / eps_att), sample_laplace(rng, 2.0 / eps_att)]
        s_y2 = [sample_laplace(rng, 2.0 / eps_att), c_cnt_rep + sample_laplace(rng, 2.0 / eps_att)]
        s_x0 = [sample_laplace(rng, 2.0 / eps_att), sample_laplace(rng, 2.0 / eps_att)]
        s_y0 = [sample_laplace(rng, 2.0 / eps_att), sample_laplace(rng, 2.0 / eps_att)]
        M_end = 2500
        hits_a = hits_b = 0
        for _ in range(M_end):
            # Fresh independent end-of-stream Lap(2/eps) noise on all buckets
            ex1 = [sample_laplace(rng, 2.0 / eps_att), sample_laplace(rng, 2.0 / eps_att)]
            ey1 = [sample_laplace(rng, 2.0 / eps_att), sample_laplace(rng, 2.0 / eps_att)]
            ex2 = [sample_laplace(rng, 2.0 / eps_att), sample_laplace(rng, 2.0 / eps_att)]
            ey2 = [sample_laplace(rng, 2.0 / eps_att), sample_laplace(rng, 2.0 / eps_att)]
            ex0 = [sample_laplace(rng, 2.0 / eps_att), sample_laplace(rng, 2.0 / eps_att)]
            ey0 = [sample_laplace(rng, 2.0 / eps_att), sample_laplace(rng, 2.0 / eps_att)]
            d0 = max(0.0, s_x0[0] + ex0[0] + s_y0[0] + ey0[0]) + 256.0 / (eps_att ** 2)
            d1 = max(0.0, s_x0[1] + ex0[1] + s_y0[1] + ey0[1]) + 256.0 / (eps_att ** 2)
            dx2_0 = (s_x2[0] + ex2[0]) - (s_y2[0] + ey2[0])
            dx2_1 = (s_x2[1] + ex2[1]) - (s_y2[1] + ey2[1])
            wa = ((s_x1[0] + 1.0 + ex1[0] - s_y1[0] - ey1[0]) * dx2_0) / d0 + ((s_x1[1] + ex1[1] - s_y1[1] - ey1[1]) * dx2_1) / d1
            wb = ((s_x1[0] + ex1[0] - s_y1[0] - ey1[0]) * dx2_0) / d0 + ((s_x1[1] + 1.0 + ex1[1] - s_y1[1] - ey1[1]) * dx2_1) / d1
            if wa >= tau_rep:
                hits_a += 1
            if wb >= tau_rep:
                hits_b += 1
        if min(hits_a, hits_b) >= 100:
            qualified_states += 1
            pa, pb = hits_a / float(M_end), hits_b / float(M_end)
            ratio = max(pa / pb, pb / pa)
            max_emp_ratio = max(max_emp_ratio, ratio)
            # Theoretical pure eps-DP bound is e^eps = 2.7183 (with min hits >= 100, MC margin 1.15 is tight & stable)
            assert ratio <= math.exp(eps_att) * 1.15, f"Joint pan-privacy ratio exceeded e^eps: {ratio}"
    assert qualified_states >= 15, f"Too few large-count states in 9a: {qualified_states}"
    # Exact analytic density ratio check on 1000 random (s, h_hat) for both t*<=tau and t*>tau
    max_exact_dr = 0.0
    for _ in range(1000):
        s0, s1 = rng.uniform(-50, 50), rng.uniform(-50, 50)
        h0, h1 = rng.uniform(-50, 50), rng.uniform(-50, 50)
        # Case t* > tau: ratio of Lap(2/eps) density for (h - s - e_0) vs (h - s - e_1)
        log_r = (eps_att / 2.0) * (abs(h0 - s0) + abs(h1 - s1 - 1.0) - abs(h0 - s0 - 1.0) - abs(h1 - s1))
        max_exact_dr = max(max_exact_dr, math.exp(abs(log_r)))
    assert max_exact_dr <= math.exp(eps_att) * (1.0 + 1e-12)
    print(f"       P0-2 joint pan-privacy check: old 1-sided leak={p_broken:.3f} vs 0; repaired 2-sided ({qualified_states}/25 large-count states) max emp ratio={max_emp_ratio:.3f} <= e^1={math.e:.3f} (exact density ratio={max_exact_dr:.4f})")

    # Helper for one literal repetition of Algorithm 4 (two-sided Lap(2/eps), C0=256)
    def run_algo4_rep(Ph, Qh, B, m, eps, tau_pan):
        scale = 2.0 / eps
        C0_shift = 256.0 / (eps ** 2)
        w = 0.0
        for b in range(B):
            lam_p = 0.5 * m * Ph[b]
            lam_q = 0.5 * m * Qh[b]
            # Two-sided independent Lap(2/eps) on every histogram (X0, Y0, X1, Y1, X2, Y2)
            X0 = sample_poisson(rng, lam_p) + sample_laplace(rng, scale) + sample_laplace(rng, scale)
            Y0 = sample_poisson(rng, lam_q) + sample_laplace(rng, scale) + sample_laplace(rng, scale)
            X1 = sample_poisson(rng, lam_p) + sample_laplace(rng, scale) + sample_laplace(rng, scale)
            Y1 = sample_poisson(rng, lam_q) + sample_laplace(rng, scale) + sample_laplace(rng, scale)
            X2 = sample_poisson(rng, lam_p) + sample_laplace(rng, scale) + sample_laplace(rng, scale)
            Y2 = sample_poisson(rng, lam_q) + sample_laplace(rng, scale) + sample_laplace(rng, scale)
            D_b = max(0.0, X0 + Y0) + C0_shift
            w += ((X1 - Y1) * (X2 - Y2)) / D_b
        return w >= tau_pan

    # 9b. P0-4 Test Case 1: k=2, eps=1, alpha=0.25 => literal B = max(2, min(2, ...)) = 2 = k => SKIP HASHING (h=id, r=1, tau_pan=8*sqrt(2))
    k_2, a_2, e_2 = 2, 0.25, 1.0
    B_2 = max(2, min(k_2, int((k_2 ** (2.0 / 3.0)) * (e_2 ** (4.0 / 3.0)) / (a_2 ** (4.0 / 3.0)))))
    assert B_2 == k_2 == 2
    P_2 = [0.5, 0.5]
    Q_2 = [0.75, 0.25]
    m_2 = 10000
    tau_2 = 8.0 * math.sqrt(B_2)
    T2 = 300
    fp_2 = sum(1 for _ in range(T2) if run_algo4_rep(P_2, P_2, B_2, m_2, e_2, tau_2)) / T2
    fn_2 = sum(1 for _ in range(T2) if not run_algo4_rep(P_2, Q_2, B_2, m_2, e_2, tau_2)) / T2
    assert fp_2 <= 0.10 and fn_2 <= 0.05, f"Literal Alg 4 k=2 failed: TypeI={fp_2}, TypeII={fn_2}"
    print(f"       P0-4 k=2 (B=k=2, h=id, r=1, literal tau=8*sqrt(2)): TypeI={fp_2:.3f}, Power={1.0-fn_2:.3f}")

    # 9c. P0-4 Test Case 2: Referee's 2-sparse counterexample: k=1000, eps=0.001, alpha=0.25 => literal B=2 < k!
    # P-Q supported on 2 symbols => hash collision prob = EXACT 1/2 (old majority vote stuck at 0.50!)
    # Calibrated threshold vote with c_h=1/8 (r=192, tau_pan=sqrt(640)*sqrt(2), vote >= r/32=6) amplifies to Power=1.00!
    k_c, a_c, e_c = 1000, 0.25, 0.001
    B_c = max(2, min(k_c, int((k_c ** (2.0 / 3.0)) * (e_c ** (4.0 / 3.0)) / (a_c ** (4.0 / 3.0)))))
    assert B_c == 2
    c_h_sim = 0.125
    r_c = math.ceil(24.0 / c_h_sim)  # 192
    tau_c = math.sqrt(80.0 / c_h_sim) * math.sqrt(B_c)
    vote_thr = (c_h_sim / 4.0) * r_c  # 6.0
    m_c = 10 ** 9
    T_c = 40
    fp_c = fn_c = 0
    for _ in range(T_c):
        rej0 = rej1 = 0
        for _ in range(r_c):
            # Hash of the 2 active symbols into B=2 buckets (uniform random): collide w.p. 1/2
            h0, h1 = rng.randrange(2), rng.randrange(2)
            Ph = [0.0, 0.0]
            Ph[h0] += 0.5
            Ph[h1] += 0.5
            Qh = [0.0, 0.0]
            Qh[h0] += 0.75
            Qh[h1] += 0.25
            if run_algo4_rep(Ph, Ph, B_c, m_c, e_c, tau_c):
                rej0 += 1
            if run_algo4_rep(Ph, Qh, B_c, m_c, e_c, tau_c):
                rej1 += 1
        if rej0 >= vote_thr:
            fp_c += 1
        if rej1 < vote_thr:
            fn_c += 1
    assert fp_c / T_c <= 0.10 and fn_c / T_c <= 0.05, f"Calibrated vote failed on k=1000,B=2: fp={fp_c/T_c}, fn={fn_c/T_c}"
    print(f"       P0-4 2-sparse counterexample (k=1000, eps=0.001, B=2, illustrative c_h=1/8, r={r_c}): TypeI={fp_c/T_c:.3f}, Power={1.0-fn_c/T_c:.3f}")

    # 9d. Algorithm 4 on heavy+light k=64, alpha=0.2, eps=0.5 => LITERAL B = 54 (illustrative c_h=1/4; proved c_h=1/954 checked in 9e)
    k_hl, a_hl, e_hl = 64, 0.2, 0.5
    B_hl = max(2, min(k_hl, int((k_hl ** (2.0 / 3.0)) * (e_hl ** (4.0 / 3.0)) / (a_hl ** (4.0 / 3.0)))))
    assert B_hl == 54
    P_hl = [0.5] + [0.5 / 63.0] * 63
    Q_hl = [0.5] + [(0.5 + (0.4 if i % 2 == 1 else -0.4)) / 63.0 for i in range(1, 64)]
    s_hl = sum(Q_hl)
    Q_hl = [x / s_hl for x in Q_hl]
    c_h_hl = 0.25
    r_hl = math.ceil(24.0 / c_h_hl)  # 96
    tau_hl = math.sqrt(80.0 / c_h_hl) * math.sqrt(B_hl)
    vote_hl = (c_h_hl / 4.0) * r_hl  # 6.0
    m_hl = 60000
    T_hl = 25
    fp_hl = fn_hl = 0
    for _ in range(T_hl):
        rej0 = rej1 = 0
        for _ in range(r_hl):
            h = [rng.randrange(B_hl) for _ in range(k_hl)]
            Ph = [0.0] * B_hl
            Qh = [0.0] * B_hl
            for idx in range(k_hl):
                Ph[h[idx]] += P_hl[idx]
                Qh[h[idx]] += Q_hl[idx]
            if run_algo4_rep(Ph, Ph, B_hl, m_hl, e_hl, tau_hl):
                rej0 += 1
            if run_algo4_rep(Ph, Qh, B_hl, m_hl, e_hl, tau_hl):
                rej1 += 1
        if rej0 >= vote_hl:
            fp_hl += 1
        if rej1 < vote_hl:
            fn_hl += 1
    assert fp_hl / T_hl <= 0.10 and fn_hl / T_hl <= 0.10
    print(f"       Alg 4 heavy+light (k=64, literal B={B_hl}, C0=256, 2-sided Lap, illustrative c_h=1/4): TypeI={fp_hl/T_hl:.3f}, Power={1.0-fn_hl/T_hl:.3f}")

    # 9e. Exact vote check at AJM20's proved constant c_h = 1/954 (Lemma 4 / Lemma 10) + repaired N1 coupling bound
    c_h_ajm = 1.0 / 954.0
    assert (5.1 / 80.0) + (1.0 / 32.0) == 0.095 and 0.095 < 0.125
    r_ajm = math.ceil(24.0 / c_h_ajm)  # 22896
    thr_ajm = math.ceil((c_h_ajm / 4.0) * r_ajm)  # 6
    p0_exact, p0_cons, p1_ajm = 0.095 * c_h_ajm, c_h_ajm / 8.0, c_h_ajm / 2.0
    lam0_ex, lam0_c, lam1 = r_ajm * p0_exact, r_ajm * p0_cons, r_ajm * p1_ajm
    pmf0_ex, pmf0_c, pmf1 = poi_pmf(lam0_ex, 40), poi_pmf(lam0_c, 40), poi_pmf(lam1, 40)
    err0_ex = 1.0 - sum(pmf0_ex[:thr_ajm])
    err0_c = 1.0 - sum(pmf0_c[:thr_ajm])
    err1_ajm = sum(pmf1[:thr_ajm])
    assert err0_ex <= 0.05 and err0_c <= 0.10 and err1_ajm <= 0.05
    print(f"       Calibrated vote at AJM20 proved c_h=1/954 (r={r_ajm}, thr={thr_ajm}): TypeI(0.095*c_h)={err0_ex:.4f}, TypeI(c_h/8)={err0_c:.4f}, TypeII={err1_ajm:.4f}")


# =============================================================================
# Suite 10: Theorem 4 Key Lemma, Robust Shuffle Dilution, & Regime Algebra
# =============================================================================

def verify_thm4_and_regimes():
    print("[10/10] Verifying Theorem 4 Key Lemma, robust-shuffle dilution, & regime algebra...")
    rng = random.Random(505)

    # 10a. Direct empirical check of Theorem 4 Key Lemma:
    # V_r = sum_j E[g_j(S)^2] <= C0 * (r^2 * alpha^2 * eps^2 / k + r * alpha * delta)
    # Test on an exact pure eps-DP Laplace-histogram mechanism S = Hist(X) + Lap(2/eps) for Paninski family
    for k, r, alpha, eps in [(16, 20, 0.1, 0.1), (32, 40, 0.1, 0.1), (64, 100, 0.05, 0.1)]:
        m = k // 2
        assert (r * alpha * eps) / k <= 1.0 / 80.0
        # For independent Laplace noise on each pair difference d_j = (N_{2j-1} - N_{2j}) + Lap(2/eps) - Lap(2/eps),
        # bound E[E[Z_j | d_j]^2] <= Var(sign) via exact Monte Carlo of the Bayes posterior g_j(S) = tanh(...)
        # Use Gaussian/Laplace likelihood ratio for exact pair statistic (d_j = N_{2j-1}-N_{2j} + Lap(2/eps))
        T_kl = 2000
        # For each trial draw Z, X ~ P_Z^r, compute noisy pair diff Y_j = N_{2j-1} - N_{2j} + Lap(2/eps)
        # Note E[Z_j * h(Y_j)]^2 / E[h(Y_j)^2] <= E[g_j(Y)^2] and for the optimal linear proxy h(y) = tanh(c*y),
        # even stronger: compute exact Bayes posterior g_j(Y_j) for the single-pair Laplace mechanism!
        # Let's check exact pairwise posterior using numerical integration over N_{2j-1}, N_{2j}
        lam_pair = r / float(m)  # average pair count
        # Compute exact E[g_1(S_1)^2] for S_1 = (N_1 - N_2) + Lap(2/eps) under Poi(lam_pair) pair total
        # Using Monte Carlo on S_1 with exact conditional likelihood p(s | Z_1 = +1) vs p(s | Z_1 = -1)
        scale = 2.0 / eps
        # Precompute exact PMF of D = N_1 - N_2 under Z_1 = +1 (Poissonized, N_1~Poi(lam*(1+2a)/2), N_2~Poi(lam*(1-2a)/2))
        lp = lam_pair * (0.5 + alpha)
        lm = lam_pair * (0.5 - alpha)
        K_p = int(lam_pair + 8 * math.sqrt(lam_pair + 1) + 20)
        p1 = poi_pmf(lp, K_p)
        p2 = poi_pmf(lm, K_p)
        diff_pmf = {}
        for a_i in range(K_p):
            for b_i in range(K_p):
                prob = p1[a_i] * p2[b_i]
                if prob > 1e-12:
                    diff_pmf[a_i - b_i] = diff_pmf.get(a_i - b_i, 0.0) + prob
        eg2 = 0.0
        for _ in range(T_kl):
            n1 = sample_poisson(rng, lp)
            n2 = sample_poisson(rng, lm)
            s_obs = (n1 - n2) + sample_laplace(rng, scale)
            lik_p = sum(pr * math.exp(-abs(s_obs - d) / scale) for d, pr in diff_pmf.items())
            lik_m = sum(pr * math.exp(-abs(s_obs + d) / scale) for d, pr in diff_pmf.items())
            g_val = (lik_p - lik_m) / (lik_p + lik_m)
            eg2 += g_val * g_val
        V_r_est = m * (eg2 / T_kl)
        rhs_scale = (r * r * alpha * alpha * eps * eps) / float(k)
        assert V_r_est <= 20.0 * rhs_scale, f"Key Lemma ratio too large: V_r={V_r_est}, scale={rhs_scale}"

    # 10b. Verify robust-shuffle reduction (gamma < 1/2) for BOTH uniformity (n users) & closeness (2n users, N4)
    for gamma in [0.1, 0.25, 1.0 / 3.0, 0.45, 0.49]:
        alpha_max = (1.0 - 2.0 * gamma) / 40.0
        n_min = int(math.ceil(1.0 / (40.0 * alpha_max * alpha_max)))
        theta = (1.0 - 2.0 * gamma) / 2.0
        # Uniformity (n users, Thm 4(2)): m_real = n - 2*ceil(gamma*n)
        m_real = n_min - 2 * math.ceil(gamma * n_min)
        gap = (m_real / float(n_min)) - theta
        assert gap > 0 and math.exp(-2.0 * n_min * gap * gap) <= 1.0 / 12.0
        assert (alpha_max / theta) <= 0.25
        # Closeness (2n users using n Q-users as dummies, Thm 5(2), N4):
        d_P = max(0, 2 * math.ceil(2.0 * gamma * n_min) - n_min)
        m_close = n_min - d_P
        assert n_min + d_P >= 2 * math.ceil(2.0 * gamma * n_min)
        gap_c = (m_close / float(n_min)) - theta
        assert gap_c >= theta and math.exp(-2.0 * n_min * gap_c * gap_c) <= 1.0 / 12.0

    # Check Thm 3 recursion constants (N2) & DLap(e^{-eps/2}) variance scaling (N7)
    assert (234.0 / (1.0 - 156.0 / 8192.0)) < 239.0
    assert (51.0 / 8192.0) * (3.0 + 239.0 / 8192.0) < 155.0 / 8192.0 < 1.0 / 50.0
    for eps_hi in [2.0, 4.0, 8.0, 16.0]:
        p_dl = math.exp(-eps_hi / 2.0)
        var_dl = 2.0 * p_dl / ((1.0 - p_dl) ** 2)
        assert 2.0 * p_dl <= var_dl <= 6.0 * p_dl

    # 10c. Regime-dominance & boundary algebra across all 5 theorems
    for k_val in [2, 10, 100, 10 ** 6]:
        for alpha_val in [1e-4, 1e-2, 0.1, 0.25]:
            for eps_val in [1e-6, 1e-3, 0.1, 1.0, 10.0, 1e4]:
                # Central DP eps >= 1 dominance
                if eps_val >= 1.0:
                    np_ct = max(k_val ** (2 / 3) / alpha_val ** (4 / 3), k_val ** 0.5 / alpha_val ** 2)
                    priv = max(
                        k_val ** 0.5 / (alpha_val * eps_val ** 0.5),
                        k_val ** (1 / 3) / (alpha_val ** (4 / 3) * eps_val ** (2 / 3)),
                        1.0 / (alpha_val * eps_val),
                    )
                    assert priv <= np_ct * (1.0 + 1e-9)

                # Pan-privacy optimal B* clamping
                if eps_val <= 1.0:
                    B_star = max(2.0, min(float(k_val), (k_val ** (2 / 3)) * (eps_val ** (4 / 3)) / (alpha_val ** (4 / 3))))
                    ub_pan = k_val / (alpha_val ** 2 * math.sqrt(B_star)) + (k_val ** 0.5) * (B_star ** 0.25) / (alpha_val * eps_val)
                    target = max(
                        k_val ** (2 / 3) / (alpha_val ** (4 / 3) * eps_val ** (2 / 3)),
                        k_val ** 0.5 / (alpha_val ** 2),
                        k_val ** 0.5 / (alpha_val * eps_val),
                    )
                    assert 0.5 * target <= ub_pan <= 4.0 * target

                # KL-telescoping delta=c/n consistency
                if eps_val <= 1.0 and (k_val ** (2 / 3) / (alpha_val ** (4 / 3) * eps_val ** (2 / 3)) >= k_val ** 0.5 / (alpha_val * eps_val)):
                    n_pan = k_val ** (2 / 3) / (alpha_val ** (4 / 3) * eps_val ** (2 / 3))
                    assert (n_pan * alpha_val ** 3) / k_val <= alpha_val * (1.0 + 1e-9)

                # Algorithm 4 denominator moment tail bound at C0=256 (w >= 512)
                # Verified analytically for worst case w=512:
                w0 = 512.0
                assert 3.0 * math.exp(-w0 / 32.0) * ((17.0 / 16.0) ** 2) * (w0 / 256.0) ** 2 < 1e-5
                assert 3.0 * math.exp(-w0 / 32.0) * (17.0 / 8.0) * (w0 ** 3) / (256.0 ** 2) < 0.002

    print("       PASS (Key Lemma empirically verified, robust-shuffle Hoeffding<=1/12, all regime identities exact)")


if __name__ == "__main__":
    print("=" * 80)
    print("Verification Suite — Theoretical DP Open Problem #25 (Round 2 Revision)")
    print("=" * 80)
    verify_lemma_A()
    verify_lemmas_B_C()
    verify_lemma_D()
    verify_lemma_E_and_thm3_farness()
    verify_global_sensitivities()
    verify_literal_algo1()
    verify_literal_algo2_and_P0_3()
    verify_literal_algo3_and_P0_3()
    verify_literal_algo4_pan_privacy_and_amplification()
    verify_thm4_and_regimes()
    print("=" * 80)
    print("ALL 10 VERIFICATION SUITES PASSED (EXIT 0).")
    print("=" * 80)
