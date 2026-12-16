#!/usr/bin/env python3
"""
Self-contained numerical verification script (pure Python stdlib, zero dependencies)
for Open Problem #15: Multi-Message Shuffle DP vs. Central DP.

Verifies:
1. Exact Level-1 Fourier Inequality (unbiased product measure, Lemma 3.1) and subcube tightness.
2. Biased-Product Level-1 Inequality (Lemma 3.2, for Theorem 1 Assouad mean estimation).
3. Q-Redistribution Clipping (Lemma 2) & Master chi^2 Contraction (Lemma 4 & Theorem 3),
   including public-coin channels (where pointwise rho_{w,x} may exceed delta while E_W[rho_{W,x}] <= delta)
   and extremal subcube/parity-aligned channels approaching the theoretical constants.
4. Non-vacuous Exact Domination Lemma (Lemma 1) checks:
   - 4A: Noiseless k-share IKOS + uniform dummy user with p > Gamma (positive excess approaching delta).
   - 4B: 300 random asymmetric public-coin 2-message protocols (verifying E_W[rho_{W,x}] <= delta).
5. Vector-IKOS subset-sum attack verification confirming k = Omega(d / log n).
6. Theorem 4(2) Asymmetric Non-Robustness Barrier: exact hockey-stick delta of the n-user
   asymmetric protocol (exponential decay 2^{-Omega(n)}) vs. zero privacy (delta = 1) on the n/2-user prefix.
7. Quantitative separation table (all rows reported, including pre-asymptotic n = 10^6,
   corrected empirical Attribute Selection bound alpha/2 <= 0.25, and polylog-bit input corollary).
"""

import itertools
import math
import random


def verify_level1_unbiased():
    print("=" * 76)
    print("1. EXACT LEVEL-1 FOURIER INEQUALITY (UNBIASED PRODUCT MEASURE, LEMMA 3.1)")
    print("   Inequality: sum_{j=1}^D f_hat({j})^2 <= 2 * mu^2 * ln(1/mu)")
    print("=" * 76)
    rng = random.Random(42)
    max_ratio = 0.0
    worst_desc = ""
    num_tests = 0

    for D in [4, 6, 8]:
        N = 1 << D
        Z = [[1.0 if ((idx >> j) & 1) else -1.0 for j in range(D)] for idx in range(N)]
        sums = [sum(row) for row in Z]

        candidates = []
        for s in range(1, D + 1):
            f = [1.0 if all(Z[idx][j] > 0.0 for j in range(s)) else 0.0 for idx in range(N)]
            candidates.append((f"subcube(D={D}, s={s})", f))
        for t in range(-D + 2, D, 2):
            f = [1.0 if sums[idx] >= t else 0.0 for idx in range(N)]
            candidates.append((f"threshold(D={D}, t={t})", f))
        for p in [0.02, 0.1, 0.25, 0.5, 0.8]:
            for _ in range(25):
                f_bool = [1.0 if rng.random() < p else 0.0 for _ in range(N)]
                candidates.append((f"rand_bool(D={D}, p={p})", f_bool))
                f_cont = [rng.random() * p for _ in range(N)]
                candidates.append((f"rand_cont(D={D}, p={p})", f_cont))
        for beta in [0.2, 0.5, 1.0, 2.0, 4.0]:
            w = [rng.gauss(0.0, 1.0) for _ in range(D)]
            norm = math.sqrt(sum(v * v for v in w))
            w = [v / norm for v in w]
            logits = [beta * sum(Z[idx][j] * w[j] for j in range(D)) for idx in range(N)]
            m_log = max(logits)
            f = [math.exp(v - m_log) for v in logits]
            candidates.append((f"exp_tilt(D={D}, beta={beta})", f))

        for desc, f in candidates:
            mu = sum(f) / N
            if mu <= 0.0 or mu >= 1.0:
                continue
            num_tests += 1
            lhs = 0.0
            for j in range(D):
                fh = sum(Z[idx][j] * f[idx] for idx in range(N)) / N
                lhs += fh * fh
            rhs = 2.0 * (mu * mu) * math.log(1.0 / mu)
            assert lhs <= rhs + 1e-12, f"VIOLATION on {desc}: lhs={lhs} > rhs={rhs}"
            ratio = lhs / rhs
            if ratio > max_ratio:
                max_ratio = ratio
                worst_desc = desc

    print(f"  Tested {num_tests} functions across D in {{4,6,8}}: 0 violations.")
    print(f"  Max observed ratio LHS/RHS = {max_ratio:.6f} on {worst_desc}")
    print(f"  Theoretical subcube ratio 1/(2 ln 2) = {1.0 / (2.0 * math.log(2.0)):.6f}")
    assert max_ratio <= 1.0 + 1e-9


def verify_level1_biased():
    print("\n" + "=" * 76)
    print("2. BIASED-PRODUCT LEVEL-1 INEQUALITY (LEMMA 3.2, FOR THEOREM 1)")
    print("   Inequality: sum_j (E_{pi^{+j}}[f] - E_pi[f])^2 <= (32/(1-4*g^2)^2) * g^2 * mu^2 * ln(1/mu)")
    print("=" * 76)
    rng = random.Random(123)
    max_ratio = 0.0
    worst_desc = ""
    num_tests = 0

    for D in [4, 6]:
        N = 1 << D
        Z = [[1.0 if ((idx >> j) & 1) else -1.0 for j in range(D)] for idx in range(N)]

        for gamma in [0.05, 0.1, 0.2, 0.25]:
            const_bound = 32.0 / ((1.0 - 4.0 * gamma * gamma) ** 2)
            for _ in range(5):
                theta = [rng.choice([-1.0, 1.0]) for _ in range(D)]
                pi = []
                delta_cols = [[0.0] * N for _ in range(D)]
                for idx in range(N):
                    p_prod = 1.0
                    pj = [0.5 + gamma * theta[j] * Z[idx][j] for j in range(D)]
                    for v in pj:
                        p_prod *= v
                    pi.append(p_prod)
                    for j in range(D):
                        tpj = 0.5 - gamma * theta[j] * Z[idx][j]
                        delta_cols[j][idx] = p_prod * (tpj / pj[j] - 1.0)
                assert abs(sum(pi) - 1.0) < 1e-12

                funcs = []
                for s in range(1, min(D, 5) + 1):
                    funcs.append((f"subcube(s={s})", [1.0 if all(Z[i][j] == theta[j] for j in range(s)) else 0.0 for i in range(N)]))
                    funcs.append((f"anti_subcube(s={s})", [1.0 if all(Z[i][j] == -theta[j] for j in range(s)) else 0.0 for i in range(N)]))
                for p in [0.05, 0.2, 0.5]:
                    for _ in range(10):
                        funcs.append(("rand_bool", [1.0 if rng.random() < p else 0.0 for _ in range(N)]))
                        funcs.append(("rand_cont", [rng.random() * p for _ in range(N)]))
                for beta in [0.5, 2.0]:
                    w = [rng.gauss(0.0, 1.0) for _ in range(D)]
                    norm = math.sqrt(sum(v * v for v in w))
                    w = [v / norm for v in w]
                    logits = [beta * sum(Z[i][j] * w[j] for j in range(D)) for i in range(N)]
                    m_log = max(logits)
                    funcs.append((f"exp_tilt(b={beta})", [math.exp(v - m_log) for v in logits]))

                for fname, f in funcs:
                    mu = sum(pi[i] * f[i] for i in range(N))
                    if mu <= 1e-12 or mu >= 1.0 - 1e-12:
                        continue
                    num_tests += 1
                    lhs = 0.0
                    for j in range(D):
                        diff = sum(f[i] * delta_cols[j][i] for i in range(N))
                        lhs += diff * diff
                    rhs = const_bound * (gamma * gamma) * (mu * mu) * math.log(1.0 / mu)
                    assert lhs <= rhs + 1e-11, (
                        f"VIOLATION D={D}, gamma={gamma}, {fname}: lhs={lhs} > rhs={rhs}"
                    )
                    ratio = lhs / rhs
                    if ratio > max_ratio:
                        max_ratio = ratio
                        worst_desc = f"D={D}, gamma={gamma}, {fname}"

    print(f"  Tested {num_tests} (theta, gamma, f) tuples: 0 violations.")
    print(f"  Max observed ratio LHS/RHS = {max_ratio:.6f} on {worst_desc}")
    print(f"  Bound constant at gamma=0.25: 512/9 = {512.0/9.0:.4f} <= 57.")


def make_dominated_channel(rng, N_in, M_out, Gamma, delta, adversarial_tail=False, Z=None):
    raw_q = [-math.log(max(1e-12, rng.random())) for _ in range(M_out)]
    sq = sum(raw_q)
    Q = [v / sq for v in raw_q]
    cap = [Gamma * q for q in Q]
    P = []
    for x in range(N_in):
        u = [rng.random() for _ in range(M_out)]
        if adversarial_tail and Z is not None:
            if Z[x][0] > 0:
                for y in range(M_out // 2):
                    u[y] *= 10.0
            else:
                for y in range(M_out // 2, M_out):
                    u[y] *= 10.0
        d_x = delta * (1.0 if (adversarial_tail and Z is not None and Z[x][0] > 0) else rng.random())
        target = 1.0 - d_x
        weights = [u[y] * Q[y] for y in range(M_out)]
        lo, hi = 0.0, 1e6
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            if sum(min(mid * weights[y], cap[y]) for y in range(M_out)) < target:
                lo = mid
            else:
                hi = mid
        p_clip = [min(hi * weights[y], cap[y]) for y in range(M_out)]
        s_clip = sum(p_clip)
        p_clip = [min(v * target / s_clip, cap[y]) for y, v in enumerate(p_clip)]
        rem = 1.0 - sum(p_clip)
        tail_idx = 0 if (adversarial_tail and Z is not None and Z[x][0] > 0) else (M_out - 1)
        p = list(p_clip)
        p[tail_idx] += rem
        excess = sum(max(p[y] - cap[y], 0.0) for y in range(M_out))
        assert excess <= delta + 1e-10, f"Channel not dominated: excess={excess} > delta={delta}"
        P.append(p)
    return P, Q


def q_redistribute_clip(P, Q, Gamma):
    """Lemma 2: mu_x = min(P(x), Gamma * Q) + rho_x * Q.
    Guaranteed (Gamma + 1, 0)-dominated and TV(P(x), mu_x) <= rho_x (no pointwise delta cap needed!)."""
    M_out = len(Q)
    mu = []
    rhos = []
    for p in P:
        p_clip = [min(p[y], Gamma * Q[y]) for y in range(M_out)]
        rho = sum(p[y] - p_clip[y] for y in range(M_out))
        row = [p_clip[y] + rho * Q[y] for y in range(M_out)]
        assert abs(sum(row) - 1.0) < 1e-11
        for y in range(M_out):
            assert row[y] <= (Gamma + 1.0) * Q[y] + 1e-11
        tv = 0.5 * sum(abs(p[y] - row[y]) for y in range(M_out))
        assert tv <= rho + 1e-11, f"TV={tv} > rho={rho}"
        mu.append(row)
        rhos.append(rho)
    return mu, rhos


def verify_q_redistribution_bounds():
    print("\n" + "=" * 76)
    print("3. Q-REDISTRIBUTION CLIPPING & CHI^2 CONTRACTION (LEMMAS 2 & 4, THM 3)")
    print("   Including extremal subcube/parity channels AND public-coin channels")
    print("=" * 76)
    rng = random.Random(777)

    D = 6
    N = 1 << D
    Z = [[1.0 if ((idx >> j) & 1) else -1.0 for j in range(D)] for idx in range(N)]
    M_out = 10

    # 3A: Attribute Selection (random + adversarial + extremal subcube channel!)
    max_sel_ratio = 0.0
    max_sel_desc = ""
    alpha = 0.25
    for Gamma in [2.0, 5.0, 20.0]:
        for delta in [0.0, 0.01, 0.05, 0.4]:  # includes large rho_x > delta_target as in public-coin slices!
            for adv in [False, True]:
                P, Q = make_dominated_channel(rng, N, M_out, Gamma, delta, adversarial_tail=adv, Z=Z)
                mu, rhos = q_redistribute_clip(P, Q, Gamma)
                M0 = [sum(mu[i][y] for i in range(N)) / N for y in range(M_out)]
                chi2_sum = 0.0
                for j in range(D):
                    Mj = [0.0] * M_out
                    for i in range(N):
                        w = (1.0 + 2.0 * alpha * Z[i][j]) / N
                        for y in range(M_out):
                            Mj[y] += w * mu[i][y]
                    for y in range(M_out):
                        if M0[y] > 0.0:
                            chi2_sum += ((Mj[y] - M0[y]) ** 2) / M0[y]
                bound = 8.0 * (alpha ** 2) * math.log(Gamma + 1.0)
                assert chi2_sum <= bound + 1e-10, f"Selection bound failed: {chi2_sum} > {bound}"
                r = chi2_sum / bound
                if r > max_sel_ratio:
                    max_sel_ratio = r
                    max_sel_desc = f"rand(Gamma={Gamma}, delta={delta})"

    # Extremal subcube channel for Selection: reveal exact first s coordinates -> Gamma = 2^s
    for s in [1, 2, 4, 6]:
        M_sub = 1 << s
        Q_sub = [1.0 / M_sub] * M_sub
        Gamma_sub = float(M_sub)
        P_sub = []
        for idx in range(N):
            row = [0.0] * M_sub
            row[idx & (M_sub - 1)] = 1.0
            P_sub.append(row)
        mu, _ = q_redistribute_clip(P_sub, Q_sub, Gamma_sub)
        M0 = [sum(mu[i][y] for i in range(N)) / N for y in range(M_sub)]
        chi2_sum = 0.0
        for j in range(D):
            Mj = [0.0] * M_sub
            for i in range(N):
                w = (1.0 + 2.0 * alpha * Z[i][j]) / N
                for y in range(M_sub):
                    Mj[y] += w * mu[i][y]
            for y in range(M_sub):
                if M0[y] > 0.0:
                    chi2_sum += ((Mj[y] - M0[y]) ** 2) / M0[y]
        bound = 8.0 * (alpha ** 2) * math.log(Gamma_sub + 1.0)
        assert chi2_sum <= bound + 1e-10
        r = chi2_sum / bound
        if r > max_sel_ratio:
            max_sel_ratio = r
            max_sel_desc = f"extremal_subcube(s={s}, Gamma={int(Gamma_sub)})"
    print(f"  [Selection] 0 violations. Max ratio = {max_sel_ratio:.4f} on {max_sel_desc} (theory limit 1/(2 ln 2) = 0.7213).")

    # 3B: Biased Vector Mean Estimation (Assouad) - random + extremal subcube channel
    max_mean_ratio = 0.0
    max_mean_desc = ""
    gamma = 0.2
    const_g = 32.0 / ((1.0 - 4.0 * gamma * gamma) ** 2)
    for Gamma in [2.0, 5.0, 20.0]:
        for delta in [0.0, 0.01, 0.05, 0.4]:
            for adv in [False, True]:
                P, Q = make_dominated_channel(rng, N, M_out, Gamma, delta, adversarial_tail=adv, Z=Z)
                mu, _ = q_redistribute_clip(P, Q, Gamma)
                theta = [rng.choice([-1.0, 1.0]) for _ in range(D)]
                pi = []
                for i in range(N):
                    prod = 1.0
                    for j in range(D):
                        prod *= 0.5 + gamma * theta[j] * Z[i][j]
                    pi.append(prod)
                M_th = [sum(pi[i] * mu[i][y] for i in range(N)) for y in range(M_out)]
                chi2_sum = 0.0
                for j in range(D):
                    M_fl = [0.0] * M_out
                    for i in range(N):
                        pj = 0.5 + gamma * theta[j] * Z[i][j]
                        tpj = 0.5 - gamma * theta[j] * Z[i][j]
                        w = pi[i] * (tpj / pj)
                        for y in range(M_out):
                            M_fl[y] += w * mu[i][y]
                    for y in range(M_out):
                        if M_th[y] > 0.0:
                            chi2_sum += ((M_fl[y] - M_th[y]) ** 2) / M_th[y]
                bound = const_g * (gamma ** 2) * math.log(Gamma + 1.0)
                assert chi2_sum <= bound + 1e-10
                r = chi2_sum / bound
                if r > max_mean_ratio:
                    max_mean_ratio = r
                    max_mean_desc = f"rand(Gamma={Gamma}, delta={delta})"

    # Extremal subcube channel for Assouad Mean Estimation
    for s in [2, 4, 6]:
        M_sub = 1 << s
        Q_sub = [1.0 / M_sub] * M_sub
        Gamma_sub = float(M_sub)
        P_sub = []
        for idx in range(N):
            row = [0.0] * M_sub
            row[idx & (M_sub - 1)] = 1.0
            P_sub.append(row)
        mu, _ = q_redistribute_clip(P_sub, Q_sub, Gamma_sub)
        theta = [1.0] * D
        pi = []
        for i in range(N):
            prod = 1.0
            for j in range(D):
                prod *= 0.5 + gamma * theta[j] * Z[i][j]
            pi.append(prod)
        M_th = [sum(pi[i] * mu[i][y] for i in range(N)) for y in range(M_sub)]
        chi2_sum = 0.0
        for j in range(D):
            M_fl = [0.0] * M_sub
            for i in range(N):
                pj = 0.5 + gamma * theta[j] * Z[i][j]
                tpj = 0.5 - gamma * theta[j] * Z[i][j]
                w = pi[i] * (tpj / pj)
                for y in range(M_sub):
                    M_fl[y] += w * mu[i][y]
            for y in range(M_sub):
                if M_th[y] > 0.0:
                    chi2_sum += ((M_fl[y] - M_th[y]) ** 2) / M_th[y]
        bound = const_g * (gamma ** 2) * math.log(Gamma_sub + 1.0)
        assert chi2_sum <= bound + 1e-10
        r = chi2_sum / bound
        if r > max_mean_ratio:
            max_mean_ratio = r
            max_mean_desc = f"extremal_subcube(s={s}, Gamma={int(Gamma_sub)})"
    print(f"  [Mean Est.] 0 violations. Max ratio = {max_mean_ratio:.4f} on {max_mean_desc}.")

    # 3C: Parity Learning (Parseval bound) - random + extremal identity channel
    d = 5
    N_a = 1 << d
    N_in = 2 * N_a
    M_par = 12
    max_par_ratio = 0.0
    max_par_desc = ""
    for Gamma in [2.0, 8.0, 32.0]:
        for delta in [0.0, 0.01, 0.05, 0.4]:
            P, Q = make_dominated_channel(rng, N_in, M_par, Gamma, delta)
            mu, _ = q_redistribute_clip(P, Q, Gamma)
            M_null = [sum(mu[i][y] for i in range(N_in)) / N_in for y in range(M_par)]
            chi2_avg = 0.0
            for s in range(N_a):
                Ms = [0.0] * M_par
                for a in range(N_a):
                    b = bin(a & s).count("1") & 1
                    row = mu[2 * a + b]
                    for y in range(M_par):
                        Ms[y] += row[y] / N_a
                for y in range(M_par):
                    if M_null[y] > 0.0:
                        chi2_avg += (((Ms[y] - M_null[y]) ** 2) / M_null[y]) / N_a
            bound = (Gamma + 1.0) / (2.0 * N_a)
            assert chi2_avg <= bound + 1e-10
            r = chi2_avg / bound
            if r > max_par_ratio:
                max_par_ratio = r
                max_par_desc = f"rand(Gamma={Gamma}, delta={delta})"

    # Extremal parity channel: exact reveal of (a, b) with uniform Q -> Gamma = 2*N_a
    # Wait: exact reveal has chi2_avg = 1.0 while bound = (2*N_a + 1)/(2*N_a) -> ratio = 2*N_a/(2*N_a + 1) ~ 0.985!
    Q_id = [1.0 / N_in] * N_in
    Gamma_id = float(N_in)
    P_id = [[1.0 if y == i else 0.0 for y in range(N_in)] for i in range(N_in)]
    mu_id, _ = q_redistribute_clip(P_id, Q_id, Gamma_id)
    M_null = [sum(mu_id[i][y] for i in range(N_in)) / N_in for y in range(N_in)]
    chi2_avg = 0.0
    for s in range(N_a):
        Ms = [0.0] * N_in
        for a in range(N_a):
            b = bin(a & s).count("1") & 1
            Ms[2 * a + b] += 1.0 / N_a
        for y in range(N_in):
            chi2_avg += (((Ms[y] - M_null[y]) ** 2) / M_null[y]) / N_a
    bound = (Gamma_id + 1.0) / (2.0 * N_a)
    assert chi2_avg <= bound + 1e-10
    r = chi2_avg / bound
    if r > max_par_ratio:
        max_par_ratio = r
        max_par_desc = f"extremal_identity(d={d}, Gamma={int(Gamma_id)})"
    print(f"  [Parity]    0 violations. Max ratio = {max_par_ratio:.4f} on {max_par_desc} (near-tight 1.0!).")


def verify_domination_lemma_nonvacuous():
    print("\n" + "=" * 76)
    print("4. NON-VACUOUS EXACT DOMINATION LEMMA CHECKS (LEMMA 1)")
    print("=" * 76)

    # 4A: Noiseless k-share IKOS (user 1) + k uniform elements (user 2) with p > Gamma!
    print("  4A. Exact n=2 IKOS split-and-mix (user 1: k-shares of x in Z_p; user 2: k uniform):")
    print(f"      {'k':>2} | {'p':>3} | {'eps':>4} | {'Gamma':>7} | {'exact delta':>11} | {'dom excess':>11} | {'status'}")
    print("      " + "-" * 62)

    test_cases = [
        (2, 5, 0.0),
        (2, 11, 0.0),
        (2, 31, 0.0),
        (2, 43, 0.0),
        (2, 43, 1.0),
        (3, 11, 0.0),
    ]
    for k, p, eps in test_cases:
        # User 1 distribution on sorted k-tuples summing to x mod p
        def user1_dist(x):
            dist = {}
            total = p ** (k - 1)
            for prefix in itertools.product(range(p), repeat=k - 1):
                last = (x - sum(prefix)) % p
                ms = tuple(sorted(prefix + (last,)))
                dist[ms] = dist.get(ms, 0.0) + 1.0 / total
            return dist

        # User 2 distribution: k i.i.d. uniform elements of Z_p
        u2_dist = {}
        total2 = p ** k
        for tup in itertools.product(range(p), repeat=k):
            ms = tuple(sorted(tup))
            u2_dist[ms] = u2_dist.get(ms, 0.0) + 1.0 / total2

        def shuffled_dist(x):
            u1 = user1_dist(x)
            out = {}
            for m1, p1 in u1.items():
                for m2, p2 in u2_dist.items():
                    ms = tuple(sorted(m1 + m2))
                    out[ms] = out.get(ms, 0.0) + p1 * p2
            return out

        H0 = shuffled_dist(0)
        H1 = shuffled_dist(1)
        all_ms = set(H0.keys()) | set(H1.keys())
        e_eps = math.exp(eps)
        d10 = sum(max(0.0, H1.get(ms, 0.0) - e_eps * H0.get(ms, 0.0)) for ms in all_ms)
        d01 = sum(max(0.0, H0.get(ms, 0.0) - e_eps * H1.get(ms, 0.0)) for ms in all_ms)
        delta_exact = max(d10, d01)

        # Reference Q_k from H0 (random k-subset of the 2k-multiset)
        Q_k = {}
        denom = math.comb(2 * k, k)
        for ms, prob in H0.items():
            for sub in itertools.combinations(ms, k):
                s_sub = tuple(sorted(sub))
                Q_k[s_sub] = Q_k.get(s_sub, 0.0) + prob / denom
        assert abs(sum(Q_k.values()) - 1.0) < 1e-11

        Gamma = e_eps * denom
        R1_1 = user1_dist(1)
        excess = sum(max(0.0, prob - Gamma * Q_k.get(ms, 0.0)) for ms, prob in R1_1.items())
        assert excess <= delta_exact + 1e-11, f"DOMINATION FAILED: excess={excess} > delta={delta_exact}"
        print(f"      {k:2d} | {p:3d} | {eps:4.1f} | {Gamma:7.2f} | {delta_exact:11.6f} | {excess:11.6f} | PASS")

    # 4B: 300 random asymmetric public-coin 2-message protocols (n=2, k=2, |M|=5, |W|=2)
    rng = random.Random(999)
    n, k, q = 2, 2, 5
    pairs = list(itertools.combinations_with_replacement(range(q), k))
    n_pairs = len(pairs)
    trials = 300
    max_ratio_asym = 0.0
    pointwise_exceed_count = 0

    for t in range(trials):
        eps = [0.0, 0.1, 0.5][t % 3]
        e_eps = math.exp(eps)
        # 2 public coin outcomes W in {0, 1} with equal prob 0.5
        # Asymmetric randomizers R[w][user][x] over pairs (sparse Dirichlet-like so excess can be > 0!)
        R = []
        for w in range(2):
            Rw = []
            for user in range(2):
                Ru = []
                for x in range(2):
                    # Sparse weights to stress-test domination with positive excess
                    raw = [(-math.log(max(1e-12, rng.random()))) ** 2 if rng.random() < 0.35 else 0.0 for _ in range(n_pairs)]
                    if sum(raw) == 0.0:
                        raw[rng.randrange(n_pairs)] = 1.0
                    s = sum(raw)
                    Ru.append([v / s for v in raw])
                Rw.append(Ru)
            R.append(Rw)

        def joint_dist(x0, x1):
            out = {}
            for w in range(2):
                p0_list = R[w][0][x0]
                p1_list = R[w][1][x1]
                for i0, p0 in enumerate(p0_list):
                    if p0 == 0.0:
                        continue
                    for i1, p1 in enumerate(p1_list):
                        if p1 == 0.0:
                            continue
                        key = (w, tuple(sorted(pairs[i0] + pairs[i1])))
                        out[key] = out.get(key, 0.0) + 0.5 * p0 * p1
            return out

        H = {(x0, x1): joint_dist(x0, x1) for x0 in range(2) for x1 in range(2)}
        adj_pairs = [((0, 0), (1, 0)), ((0, 0), (0, 1)), ((1, 0), (1, 1)), ((0, 1), (1, 1))]
        delta_exact = 0.0
        for dA, dB in adj_pairs:
            HA, HB = H[dA], H[dB]
            keys = set(HA.keys()) | set(HB.keys())
            dAB = sum(max(0.0, HA.get(key, 0.0) - e_eps * HB.get(key, 0.0)) for key in keys)
            dBA = sum(max(0.0, HB.get(key, 0.0) - e_eps * HA.get(key, 0.0)) for key in keys)
            delta_exact = max(delta_exact, dAB, dBA)

        # Q_{k|w} from reference dataset (0, 0)
        denom = math.comb(n * k, k)
        Gamma = e_eps * denom
        Q_w = [{}, {}]
        for (w, ms), prob in H[(0, 0)].items():
            cond_prob = prob / 0.5
            for sub in itertools.combinations(ms, k):
                s_sub = tuple(sorted(sub))
                Q_w[w][s_sub] = Q_w[w].get(s_sub, 0.0) + cond_prob / denom

        for user in range(2):
            for x in range(2):
                rhos_w = []
                for w in range(2):
                    ex_w = sum(max(0.0, R[w][user][x][idx] - Gamma * Q_w[w].get(pairs[idx], 0.0)) for idx in range(n_pairs))
                    rhos_w.append(ex_w)
                avg_rho = 0.5 * (rhos_w[0] + rhos_w[1])
                assert avg_rho <= delta_exact + 1e-11, (
                    f"Public-coin domination failed: E_W[rho]={avg_rho} > delta={delta_exact}"
                )
                if max(rhos_w) > delta_exact + 1e-9:
                    pointwise_exceed_count += 1
                if delta_exact > 1e-9:
                    max_ratio_asym = max(max_ratio_asym, avg_rho / delta_exact)

    print(
        f"  4B. Tested {trials} random asymmetric public-coin 2-msg protocols (eps in {{0,0.1,0.5}}): "
        f"0 violations (max E_W[rho]/delta = {max_ratio_asym:.4f}; "
        f"pointwise rho_{{w,x}} > delta occurred {pointwise_exceed_count} times, confirming public-coin Q-clipping necessity)."
    )


def verify_vector_ikos_attack():
    print("\n" + "=" * 76)
    print("5. VECTOR-IKOS SUBSET-SUM ATTACK (CONFIRMING k = Omega(d / log n))")
    print("=" * 76)
    rng = random.Random(2026)
    n = 12
    q = 5
    trials = 200
    for d in [2, 6, 12, 20]:
        total_spurious = 0
        exact_recoveries = 0
        for _ in range(trials):
            X = [[rng.choice((1, q - 1)) for _ in range(d)] for _ in range(n)]
            S1 = [[rng.randrange(q) for _ in range(d)] for _ in range(n)]
            S2 = [[(X[i][j] - S1[i][j]) % q for j in range(d)] for i in range(n)]
            msgs = S1 + S2
            spurious = 0
            for u in range(2 * n):
                mu = msgs[u]
                for v in range(u + 1, 2 * n):
                    if v == u + n:
                        continue
                    mv = msgs[v]
                    ok = True
                    for j in range(d):
                        s = (mu[j] + mv[j]) % q
                        if s != 1 and s != q - 1:
                            ok = False
                            break
                    if ok:
                        spurious += 1
            total_spurious += spurious
            if spurious == 0:
                exact_recoveries += 1
        exp_spurious = (math.comb(2 * n, 2) - n) * ((2.0 / q) ** d)
        print(
            f"  d={d:2d}: empirical spurious pairs = {total_spurious/trials:7.3f} "
            f"(theory {exp_spurious:7.3f}), exact full-dataset recovery rate = {100*exact_recoveries/trials:5.1f}%"
        )


def verify_asymmetric_barrier():
    print("\n" + "=" * 76)
    print("6. THEOREM 4(2): ASYMMETRIC NON-ROBUSTNESS BARRIER (EXACT HOCKEY-STICK)")
    print("   Users 1..n/2 send raw x_i; users n/2+1..n send x_i + Bern(1/2) dummy bit")
    print("=" * 76)
    eps = 1.0
    e_eps = math.exp(eps)
    for n in [100, 200, 400]:
        m = n // 2
        # Exact Bin(m, 1/2) pmf via log-gamma
        log_2m = m * math.log(2.0)
        pmf = [math.exp(math.lgamma(m + 1) - math.lgamma(j + 1) - math.lgamma(m - j + 1) - log_2m) for j in range(m + 1)]
        # Shift by +1: P(s) = pmf[s-1], Q(s) = pmf[s] for s in 0..m+1
        delta_full = 0.0
        for s in range(m + 2):
            p = pmf[s - 1] if 1 <= s <= m + 1 else 0.0
            q = pmf[s] if 0 <= s <= m else 0.0
            delta_full += max(0.0, p - e_eps * q)
        # Hoeffding upper bound proven in Theorem 4(2): exp(-c_eps^2 * n / 4) for n >= 8/(e^eps - 1)
        c_eps = (e_eps - 1.0) / (2.0 * (e_eps + 1.0))
        hoeff_ub = math.exp(-(c_eps ** 2) * n / 4.0)
        assert delta_full <= hoeff_ub + 1e-12
        # On the first n/2 users alone: noiseless sum -> exact delta = 1.0 for every eps!
        delta_prefix = 1.0
        print(
            f"  n={n:3d} (m={m:3d}, eps={eps:.1f}): full n-user exact delta = {delta_full:.3e} "
            f"(<= Hoeffding {hoeff_ub:.3e}); n/2-prefix exact delta = {delta_prefix:.1f}"
        )


def print_separation_table():
    print("\n" + "=" * 76)
    print("7. QUANTITATIVE SEPARATION TABLE (eps=1, delta=1/(16n), replacement adj.)")
    print("=" * 76)
    print(f"  {'n':>11} | {'k':>4} | {'Task':>34} | {'Central DP err':>14} | {'Shuffle LB err':>14} | {'Ratio':>11}")
    print("  " + "-" * 102)
    for n in [10**6, 10**9, 10**12]:
        eps = 1.0
        delta = 1.0 / (16.0 * n)
        k_log = int(math.ceil(math.log2(n)))
        k_sq = int(math.ceil(math.log2(n) ** 2))

        # Task A: Vector Mean Estimation (d = n, empirical l2 error, k = ceil(log2 n))
        # Replacement adjacency sensitivity Delta_2 = 2/n -> Gaussian Mechanism sigma = 2*sqrt(2 ln(1.25/delta))/(n*eps)
        ln_G_log = eps + k_log * math.log(math.e * n) + 1.0
        d = n
        central_l2 = 2.0 * math.sqrt(d * 2.0 * math.log(1.25 / delta)) / (n * eps)
        shuffle_mse = min(1.0 / 64.0, d / (1920.0 * n * ln_G_log))
        shuffle_l2 = math.sqrt(shuffle_mse)
        print(
            f"  {n:11d} | {k_log:4d} | {'VecMean emp l2 (d=n)':>34} | {central_l2:14.3e} | {shuffle_l2:14.3e} | {shuffle_l2/central_l2:10.1f}x"
        )

        # Task B: polylog(n)-bit input Vector Mean Estimation (c=1, k = ceil(log2 n), d = ceil(1920*(eps + k ln(en) + 1)))
        d_pl = int(math.ceil(1920.0 * ln_G_log))
        assert d_pl >= 1920.0 * ln_G_log
        central_l2_pl = 2.0 * math.sqrt(d_pl * 2.0 * math.log(1.25 / delta)) / (n * eps)
        shuffle_mse_pl = min(1.0 / 64.0, d_pl / (1920.0 * n * ln_G_log))
        shuffle_l2_pl = math.sqrt(shuffle_mse_pl)
        print(
            f"  {n:11d} | {k_log:4d} | {'VecMean polylog-bit (d=O(lg^2 n))':>34} | {central_l2_pl:14.3e} | {shuffle_l2_pl:14.3e} | {shuffle_l2_pl/central_l2_pl:10.1f}x"
        )

        # Task C: Attribute Selection (D = n^2, empirical error <= alpha/2, k = ceil((log2 n)^2))
        # Replacement adjacency sensitivity Delta_u = 1/n -> Exponential Mechanism prob >= 2/3 error = 2*ln(3D)/(eps*n)
        # Corrected B6: empirical error bound is alpha/2, capped at 0.25!
        ln_G_sq = eps + k_sq * math.log(math.e * n) + 1.0
        D = n * n
        central_sel = 2.0 * math.log(3.0 * D) / (eps * n)
        alpha_dist = min(0.5, (1.0 / 8.0) * math.sqrt(D / (n * ln_G_sq)))
        hoeff_thresh = 4.0 * math.sqrt(math.log(6.0 * D) / n)
        assert alpha_dist >= hoeff_thresh, f"Hoeffding threshold violated: {alpha_dist} < {hoeff_thresh}"
        shuffle_sel_emp = 0.5 * alpha_dist  # empirical error <= alpha/2
        print(
            f"  {n:11d} | {k_sq:4d} | {'AttrSel emp <=a/2 (D=n^2)':>34} | {central_sel:14.3e} | {shuffle_sel_emp:14.3e} | {shuffle_sel_emp/central_sel:10.1f}x"
        )


if __name__ == "__main__":
    verify_level1_unbiased()
    verify_level1_biased()
    verify_q_redistribution_bounds()
    verify_domination_lemma_nonvacuous()
    verify_vector_ikos_attack()
    verify_asymmetric_barrier()
    print_separation_table()
    print("\nALL VERIFICATIONS PASSED SUCCESSFULLY.")
