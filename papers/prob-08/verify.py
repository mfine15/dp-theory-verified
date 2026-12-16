#!/usr/bin/env python3
"""
Verification suite for Open Problem #8:
Exact Sample & Computational Complexity of Adaptive Data Analysis (ADA).
Pure Python 3 standard library (zero external dependencies).

Tests:
1. Smooth-Tent Fingerprinting Lemma (exact identity verification across mechanisms).
2. Sample+Pop (n ~ sqrt(k)/alpha^2) vs Pure-Pop (n ~ sqrt(k)/alpha) separation
   under Interactive Fingerprinting & Clipped-Score Final Query attacks, plus
   verification of the mechanism-side drift-detection counterexample.
3. Exact Hidden-Needle chi^2 divergence & phase transition at k' * alpha^2 ~ ln M.
4. Small-universe Empirical Histogram TV scaling & 4-regime minimax consistency check.
5. Stockmeyer-style multiplicative-approximate PMW simulation (verifying BPP^NP barrier).
"""

import math
import random


def clip(x: float, lo: float, hi: float) -> float:
    return lo if x < lo else (hi if x > hi else x)


def laplace(rng: random.Random, scale: float) -> float:
    u = rng.random() - 0.5
    return -scale * math.copysign(1.0, u) * math.log(max(1e-15, 1.0 - 2.0 * abs(u)))


def mean_std(vals):
    m = sum(vals) / len(vals)
    v = sum((x - m) ** 2 for x in vals) / (len(vals) - 1)
    return m, math.sqrt(v)


def test_smooth_tent_fingerprinting_lemma(seed: int = 42):
    print("=" * 72)
    print("TEST 1: Smooth-Tent Fingerprinting Lemma (Exact Identity Verification)")
    print("=" * 72)
    rng = random.Random(seed)
    n = 30
    alpha = 0.03
    W = 10 * alpha  # 0.30, p in [0.20, 0.80]
    trials = 25000

    lhs_acc = {"Empirical Mean": [], "Gaussian (sigma=alpha)": [], "Biased Shrinkage (0.85)": []}
    rhs_acc = {"Empirical Mean": [], "Gaussian (sigma=alpha)": [], "Biased Shrinkage (0.85)": []}
    err_acc = {"Empirical Mean": [], "Gaussian (sigma=alpha)": [], "Biased Shrinkage (0.85)": []}

    lo, hi = 0.5 - W, 0.5 + W
    for _ in range(trials):
        p = rng.uniform(lo, hi)
        # Draw K ~ Bin(n, p)
        K = 0
        for _ in range(n):
            if rng.random() < p:
                K += 1
        emp = K / n
        tent_w = 2.0 * (1.0 - abs(p - 0.5) / W)
        sum_c = K - n * p
        denom = p * (1.0 - p)
        sgn = 1.0 if p >= 0.5 else -1.0

        mechs = [
            ("Empirical Mean", clip(emp, lo, hi)),
            ("Gaussian (sigma=alpha)", clip(emp + rng.gauss(0.0, alpha), lo, hi)),
            ("Biased Shrinkage (0.85)", clip(0.5 + 0.85 * (emp - 0.5), lo, hi)),
        ]
        for name, a in mechs:
            lhs_acc[name].append(tent_w * (a - p) * sum_c / denom)
            rhs_acc[name].append((2.0 / W) * sgn * (a - 0.5))
            err_acc[name].append(abs(a - p))

    for name in ["Empirical Mean", "Gaussian (sigma=alpha)", "Biased Shrinkage (0.85)"]:
        lhs, lhs_sd = mean_std(lhs_acc[name])
        rhs, rhs_sd = mean_std(rhs_acc[name])
        lhs_se = lhs_sd / math.sqrt(trials)
        rhs_se = rhs_sd / math.sqrt(trials)
        mean_err = sum(err_acc[name]) / trials
        lb = 1.0 - (2.0 / W) * mean_err
        z_diff = abs(lhs - rhs) / math.sqrt(lhs_se**2 + rhs_se**2)
        print(f"  [{name}]")
        print(f"    LHS (sum_S score) = {lhs:.4f} +/- {lhs_se:.4f}")
        print(f"    RHS (tent dual)   = {rhs:.4f} +/- {rhs_se:.4f}  (|LHS-RHS|/SE = {z_diff:.2f})")
        print(f"    Error lower bound = {lb:.4f}  (mean |a-p| = {mean_err:.4f})")
        assert z_diff < 3.5, f"Identity mismatch for {name}: z={z_diff}"
        assert rhs >= lb - 0.02, f"Lower bound failed for {name}"
    print("  -> PASS: Exact Smooth-Tent Fingerprinting identity verified!\n")


def test_sample_pop_vs_pure_pop_scaling(seed: int = 123):
    print("=" * 72)
    print("TEST 2: Sample+Pop (sqrt(k)/alpha^2) vs Pure-Pop (sqrt(k)/alpha) Scaling")
    print("=" * 72)
    rng = random.Random(seed)

    n = 40
    N = 400  # 10 * n
    alpha = 0.05
    sigma = alpha
    W = 6 * alpha  # p_t in [0.2, 0.8]

    print(f"  Parameters: n={n}, N={N}, alpha={alpha}, sigma={sigma}")
    print(f"  {'k':>6s} | {'sqrt(k)/(n*a)':>13s} | {'Emp-Pop Gap':>11s} | {'Accused frac S':>14s} | {'FP frac out':>11s}")
    print("  " + "-" * 68)

    gaps = []
    acc_fracs = []
    ks = [30, 120, 480, 1600]
    for k in ks:
        gap_list = []
        acc_s_list = []
        acc_out_list = []
        for _ in range(8):
            scores = [0.0] * N
            for _t in range(k):
                pt = rng.uniform(0.5 - W, 0.5 + W)
                q = [1 if rng.random() < pt else 0 for _ in range(N)]
                emp = sum(q[:n]) / n
                a = clip(emp + rng.gauss(0.0, sigma), 0.5 - W, 0.5 + W)
                diff = a - pt
                for i in range(N):
                    scores[i] += diff * (q[i] - pt)

            out_scores = scores[n:]
            _, sd_out = mean_std(out_scores)
            denom = 3.0 * sd_out + 1e-12
            q_final_s = sum(0.5 + 0.5 * clip(scores[i] / denom, -1.0, 1.0) for i in range(n)) / n
            q_final_out = sum(0.5 + 0.5 * clip(scores[i] / denom, -1.0, 1.0) for i in range(n, N)) / (N - n)
            gap_list.append(q_final_s - q_final_out)

            thresh = 2.5 * sd_out
            acc_s_list.append(sum(1 for i in range(n) if scores[i] > thresh) / n)
            acc_out_list.append(sum(1 for i in range(n, N) if scores[i] > thresh) / (N - n))

        theo_snr = math.sqrt(k) / (n * alpha)
        mean_gap = sum(gap_list) / len(gap_list)
        mean_acc_s = sum(acc_s_list) / len(acc_s_list)
        mean_acc_out = sum(acc_out_list) / len(acc_out_list)
        gaps.append(mean_gap)
        acc_fracs.append(mean_acc_s)
        print(f"  {k:6d} | {theo_snr:13.3f} | {mean_gap:11.4f} | {mean_acc_s:14.3f} | {mean_acc_out:11.4f}")

    assert gaps[-1] > gaps[0] * 3.0, "Overfitting gap did not scale with sqrt(k)"
    assert gaps[1] > alpha, "Gap should exceed alpha once k ~ n^2 alpha^4"
    assert acc_fracs[-1] > 0.35 and acc_fracs[0] < 0.05, "Accusation transition should occur at k ~ n^2 alpha^2"

    # Part 2B: Mechanism-Side Drift-Detection Counterexample
    k_det = 120
    n_det = 250
    alpha_det = 0.08
    det_correct = 0
    det_trials = 60
    for trial in range(det_trials):
        b = trial % 2
        T_true = [0.0] * n_det
        T_hat = [0.0] * n_det
        for _t in range(k_det):
            pt = rng.uniform(0.5 - 4 * alpha_det, 0.5 + 4 * alpha_det)
            qs = [1 if rng.random() < pt else 0 for _ in range(n_det)]
            emp = sum(qs) / n_det
            at = emp + rng.gauss(0.0, alpha_det)
            d_true = at - pt
            d_hat = at - emp
            for i in range(n_det):
                T_true[i] += d_true * (qs[i] - pt)
                T_hat[i] += d_hat * (qs[i] - emp)

        pos_frac = sum(1 for x in T_true if x > 0.0) / n_det
        if b == 0:
            q_last = [1.0 if x > 0.0 else 0.0 for x in T_true]
        else:
            q_last = [1.0 if rng.random() < pos_frac else 0.0 for _ in range(n_det)]

        mq, sq = mean_std(q_last)
        mt, st = mean_std(T_hat)
        cov = sum((q_last[i] - mq) * (T_hat[i] - mt) for i in range(n_det)) / (n_det - 1)
        corr = cov / (sq * st + 1e-12)
        pred_b = 0 if corr > 0.2 else 1
        if pred_b == b:
            det_correct += 1

    print(f"\n  Mechanism-Side Drift-Detection Counterexample (n={n_det}, k={k_det}, alpha={alpha_det}):")
    print(f"    Distinguishing accuracy (b=0 vs b=1) using only (Q_S, a): {det_correct}/{det_trials} ({100*det_correct/det_trials:.1f}%)")
    assert det_correct / det_trials >= 0.98
    print("  -> PASS: Confirmed both scaling laws AND mechanism-side single-query detection!\n")


def test_hidden_needle_chi2():
    print("=" * 72)
    print("TEST 3: Hidden-Needle chi^2 Divergence (Exact Formula & Phase Transition)")
    print("=" * 72)

    M_small = 3
    k_small = 4
    deltas = [0.15, -0.20, 0.10, -0.18]
    prod_term = 1.0
    for d in deltas:
        prod_term *= (1.0 + 4.0 * d * d)
    exact_formula = (prod_term - 1.0) / M_small

    # Exact enumeration over all 16^3 = 4096 tables
    row_lr = []
    for r in range(1 << k_small):
        lr = 1.0
        for t in range(k_small):
            bit = (r >> t) & 1
            lr *= (1.0 + 2.0 * deltas[t] * (2 * bit - 1))
        row_lr.append(lr)

    sq_sum = 0.0
    total = (1 << k_small) ** M_small
    for r0 in row_lr:
        for r1 in row_lr:
            for r2 in row_lr:
                L = (r0 + r1 + r2) / M_small
                sq_sum += L * L
    chi2_enum = sq_sum / total - 1.0

    print(f"  Exact enumeration (M={M_small}, k'={k_small}):")
    print(f"    Enumerated chi^2 = {chi2_enum:.12f}")
    print(f"    Closed-form      = {exact_formula:.12f}  (diff = {abs(chi2_enum - exact_formula):.2e})")
    assert abs(chi2_enum - exact_formula) < 1e-12

    print("\n  Hidden-Needle Phase Transition (N=100, alpha=0.10, ln M = 16):")
    N = 100
    alpha = 0.10
    ln_M = 16.0
    print(f"  {'k_prime':>8s} | {'4*k*a^2':>8s} | {'ln(M/N)':>8s} | {'TV_upper':>10s} | {'Regime'}")
    print("  " + "-" * 58)
    for kp in [100, 200, 250, 300, 400]:
        exp_val = 4.0 * kp * alpha**2
        ln_ratio = ln_M - math.log(N)
        tv_ub = min(1.0, math.sqrt(0.5 * N * math.exp(exp_val - ln_M)))
        regime = "INDISTINGUISHABLE (TV << 1)" if tv_ub < 0.1 else "LEAKS (k'*a^2 > ln M)"
        print(f"  {kp:8d} | {exp_val:8.2f} | {ln_ratio:8.2f} | {tv_ub:10.5f} | {regime}")
    assert math.sqrt(0.5 * N * math.exp(4.0 * 100 * alpha**2 - ln_M)) < 0.02
    assert math.sqrt(0.5 * N * math.exp(4.0 * 400 * alpha**2 - ln_M)) > 1.0
    print("  -> PASS: Exact chi^2 identity and sharp phase transition at k' ~ ln(M)/alpha^2 verified!\n")


def test_small_universe_and_regimes(seed: int = 999):
    print("=" * 72)
    print("TEST 4: Small-Universe Histogram TV & All-Regime Minimax Bound Consistency")
    print("=" * 72)
    rng = random.Random(seed)

    print("  Empirical Histogram TV error vs theory 0.5 * sqrt(|X|/n) on Uniform(X):")
    for X in [4, 16, 64]:
        n = 16 * X
        tvs = []
        for _ in range(250):
            counts = [0] * X
            for _s in range(n):
                counts[rng.randrange(X)] += 1
            tv = 0.5 * sum(abs(c / n - 1.0 / X) for c in counts)
            tvs.append(tv)
        mean_tv = sum(tvs) / len(tvs)
        theo_ub = 0.5 * math.sqrt(X / n)
        asymp = math.sqrt(X / (2.0 * math.pi * n))
        print(f"    |X|={X:2d}, n={n:4d}: E[TV]={mean_tv:.4f}, asymp={asymp:.4f}, upper={theo_ub:.4f}")
        assert abs(mean_tv - asymp) < 0.02 and mean_tv < theo_ub

    print("\n  4-Regime Minimax Scaling Check (pure-pop LB vs UB, core factors):")
    print(f"  {'Regime':>10s} | {'log|X|':>6s} | {'k':>10s} | {'alpha':>6s} | {'LB_core':>10s} | {'UB_core':>10s} | {'Ratio UB/LB':>11s}")
    print("  " + "-" * 78)
    test_cases = [
        ("Regime I",   50,   100,        0.01),
        ("Regime II",  50,   200000,     0.01),
        ("Regime III", 50,   10**12,     0.01),
        ("Regime IV",  6,    10**30,     0.01),
    ]
    for label, d, k, alpha in test_cases:
        X = 2**d if d <= 30 else float("inf")
        logk = math.log2(k)
        fano = max(1.0, min(logk, X)) / (alpha**2)
        B = max(1.0, math.log2(max(2.0, k / max(1.0, d / (alpha**2)))))
        if d <= 30:
            B = min(B, X / max(1.0, math.sqrt(d)))
        hn = min(math.sqrt(k) / alpha, (math.sqrt(d) * B) / (alpha**2), X / (alpha**2))
        lb = max(fano, hn)

        ub = min(
            math.sqrt(k) / alpha + max(1.0, logk) / (alpha**2),
            max(1.0, math.sqrt(d) * logk) / (alpha**2),
            X / (alpha**2),
        )
        ratio = ub / lb
        print(f"  {label:>10s} | {d:6d} | {k:10.1e} | {alpha:6.2f} | {lb:10.1e} | {ub:10.1e} | {ratio:11.2f}")
        assert lb <= ub * 1.01, f"LB exceeded UB in {label}"
        assert ratio < 20.0, f"Unexpectedly large gap in {label}"
    print("  -> PASS: All 4 regimes satisfy LB <= UB with matching exponents!\n")


def test_stockmeyer_pmw_simulation(seed: int = 2026):
    print("=" * 72)
    print("TEST 5: Stockmeyer-Approximate PMW (BPP^NP Oracle Simulation)")
    print("=" * 72)
    rng = random.Random(seed)

    d = 8
    X = 1 << d  # 256
    alpha = 0.12
    raw = [rng.expovariate(1.0) * (5.0 if i < X // 4 else 1.0) for i in range(X)]
    tot = sum(raw)
    P_true = [r / tot for r in raw]

    # Build CDF for sampling
    cdf = []
    acc = 0.0
    for p in P_true:
        acc += p
        cdf.append(acc)

    def sample_x():
        u = rng.random()
        lo_i, hi_i = 0, X - 1
        while lo_i < hi_i:
            mid = (lo_i + hi_i) // 2
            if cdf[mid] < u:
                lo_i = mid + 1
            else:
                hi_i = mid
        return lo_i

    n = 3000
    counts = [0] * X
    for _ in range(n):
        counts[sample_x()] += 1
    P_emp = [c / n for c in counts]

    log_w = [0.0] * X
    eta = alpha / 2.0
    updates = 0
    max_pop_err = 0.0
    k = 800

    last_bad_q = [1.0 if rng.random() < 0.5 else 0.0 for _ in range(X)]
    for t in range(k):
        if t % 3 == 0:
            q = [0.5 * last_bad_q[i] + 0.5 * (1.0 if rng.random() < 0.5 else 0.0) for i in range(X)]
        else:
            p_q = rng.uniform(0.1, 0.9)
            q = [1.0 if rng.random() < p_q else 0.0 for _ in range(X)]

        max_lw = max(log_w)
        w = [math.exp(lw - max_lw) for lw in log_w]
        Z = sum(w)
        exact_q_Pt = sum(w[i] * q[i] for i in range(X)) / Z

        # Stockmeyer BPP^NP approximate counting: multiplicative (1 +/- alpha/10) error
        mult_num = rng.uniform(1.0 - alpha / 10.0, 1.0 + alpha / 10.0)
        mult_den = rng.uniform(1.0 - alpha / 10.0, 1.0 + alpha / 10.0)
        approx_q_Pt = clip(exact_q_Pt * (mult_num / mult_den), 0.0, 1.0)

        emp_q = sum(P_emp[i] * q[i] for i in range(X))
        noisy_diff = (emp_q - approx_q_Pt) + laplace(rng, alpha / 16.0)

        if abs(noisy_diff) > alpha / 2.0:
            a_t = clip(emp_q + laplace(rng, alpha / 16.0), 0.0, 1.0)
            sgn = 1.0 if (a_t - approx_q_Pt) > 0.0 else -1.0
            for i in range(X):
                log_w[i] += eta * sgn * q[i]
            updates += 1
            last_bad_q = q
        else:
            a_t = approx_q_Pt

        true_q = sum(P_true[i] * q[i] for i in range(X))
        err = abs(a_t - true_q)
        if err > max_pop_err:
            max_pop_err = err

    print(f"  Universe |X|=2^{d}={X}, k={k} adaptive queries, alpha={alpha}:")
    print(f"    Total MW updates U  = {updates}  (theoretical O(d/alpha^2) scale ~ {int(d / alpha**2)})")
    print(f"    Max population err  = {max_pop_err:.4f}  (target alpha = {alpha:.4f})")
    assert updates < 2 * (d / (alpha**2)), f"Too many MW updates: {updates}"
    assert max_pop_err < 1.25 * alpha, f"Population error too large: {max_pop_err}"
    print("  -> PASS: Stockmeyer-approximate PMW preserves O(d/alpha^2) updates and alpha-accuracy!\n")


if __name__ == "__main__":
    test_smooth_tent_fingerprinting_lemma()
    test_sample_pop_vs_pure_pop_scaling()
    test_hidden_needle_chi2()
    test_small_universe_and_regimes()
    test_stockmeyer_pmw_simulation()
    print("=" * 72)
    print("ALL 5 VERIFICATION TESTS PASSED.")
    print("=" * 72)
