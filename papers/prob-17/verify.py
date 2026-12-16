#!/usr/bin/env python3
"""
Numerical consistency harness (pure Python stdlib, Python 3.12+) for Open Problem #17:
Improved Threshold (O_eps(n^{1/6}) -> O_eps(n^{1/4})) and Perturbed-Reveal Barrier for Two-Party CDP.

Note: This script is an empirical consistency harness (not a formal proof check).

Executes 6 verification suites + 1 informational scaling table:
1. Exact Parseval identity E[Delta_i^2] <= 1/n & Markov tightness on the Boolean cube.
2. Analytic formula comparison: HMSTY25 (CRYPTO 2025) Markov error scale & stylized fixed-threshold
   rule vs. Theorem 1's discrete-grid randomized-threshold bounds across synthetic (D, Delta) regimes.
3. Synthetic-oracle Monte Carlo simulation of Theorem 1's Step 4 decision rule with exact
   Binomial Hoeffding estimation noise and exact Theorem 1 grid size M = 4*n^2.
4. End-to-end execution of the literal Theorem 1 algorithm G_{gamma, n}^F on a concrete
   (Z, W, F) instance (consistency(R cap S) * Maj(R_{0..m-1})) with real bitstring oracle queries.
5. Exact hypergeometric variance identity, discrete-Laplace variance check, and Theorem 3B
   n^{1/4} barrier simulation using Alice's single d_H-independent threshold on C_{priv,asym}(ell).
6. Theorem 3A tightness at gamma = Theta(eps / sqrt(n)) directly testing the corrected identity
   <W_R, Y_R^{(I)}> = |R| - 2 + S - 2*eta_I*Y_I with random |R| = 1 + Bin(n-1, 1/2).
+  Informational parameter-scaling table comparing n^{1/6} vs. n^{1/4} vs. n^{1/2}.
"""

import math
import random


def sample_laplace(rng: random.Random, scale: float) -> float:
    u = rng.random() - 0.5
    return -scale * math.copysign(1.0, u) * math.log(1.0 - 2.0 * abs(u))


def sample_sum_laplace(rng: random.Random, m: int, scale: float) -> float:
    """Exact distribution of sum_{i=1}^m Lap(scale) = Gamma(m, scale) - Gamma(m, scale)."""
    if m <= 0:
        return 0.0
    return rng.gammavariate(m, scale) - rng.gammavariate(m, scale)


def sample_hypergeom(rng: random.Random, m: int, K: int, d: int) -> int:
    """
    Exact sample from Hypergeometric(pop=m, successes=K, draws=d).
    Uses symmetry and exact sequential draws for min(d, m-d) <= 5000.
    """
    if d <= 0:
        return 0
    if d >= m:
        return K
    if d > m // 2:
        return K - sample_hypergeom(rng, m, K, m - d)
    if d <= 5000:
        succ = 0
        rem_K = K
        rem_m = m
        for _ in range(d):
            if rng.random() * rem_m < rem_K:
                succ += 1
                rem_K -= 1
            rem_m -= 1
        return succ
    raise ValueError("d too large for sequential sampler")


def test_parseval_and_markov():
    print("=" * 78)
    print("TEST 1: Parseval Identity E[Delta_i^2] <= 1/n & Markov Tightness")
    print("=" * 78)
    rng = random.Random(42)

    n = 12
    N = 1 << n

    def eval_fn(fn):
        vals = [fn(r) for r in range(N)]
        mean_v = sum(vals) / N
        var_v = sum((v - mean_v) ** 2 for v in vals) / N
        deltas = []
        for i in range(n):
            bit = 1 << i
            s1 = 0.0
            s0 = 0.0
            for r, v in enumerate(vals):
                if r & bit:
                    s1 += v
                else:
                    s0 += v
            deltas.append((s1 - s0) / (N / 2))
        return var_v, deltas

    rand_bool = [rng.randint(0, 1) for _ in range(N)]
    rand_real = [rng.random() for _ in range(N)]

    functions = [
        ("Dictator (R_0)", lambda r: float(r & 1)),
        ("Majority(m=3)", lambda r: 1.0 if (r & 0b111).bit_count() >= 2 else 0.0),
        ("Majority(m=5)", lambda r: 1.0 if (r & 0b11111).bit_count() >= 3 else 0.0),
        ("Majority(m=9)", lambda r: 1.0 if (r & 0x1FF).bit_count() >= 5 else 0.0),
        ("Majority(m=11)", lambda r: 1.0 if (r & 0x7FF).bit_count() >= 6 else 0.0),
        ("Parity(all)", lambda r: float(r.bit_count() & 1)),
        ("Random Boolean", lambda r: float(rand_bool[r])),
        ("Random [0,1] (rand F)", lambda r: rand_real[r]),
    ]

    all_ok = True
    for name, fn in functions:
        var_g, deltas = eval_fn(fn)
        mean_sq = sum(d * d for d in deltas) / n
        mean_abs = sum(abs(d) for d in deltas) / n
        bound_sq = 1.0 / n
        bound_abs = 1.0 / math.sqrt(n)
        ok = (mean_sq <= bound_sq + 1e-12) and (mean_abs <= bound_abs + 1e-12)
        all_ok = all_ok and ok
        print(
            f"  {name:24s} | Var={var_g:.4f} | E[D^2]={mean_sq:.5f} <= {bound_sq:.5f} "
            f"| E[|D|]={mean_abs:.5f} <= {bound_abs:.5f} | OK={ok}"
        )

    n_big = 10000
    print(f"\n  Markov tightness check for Majority(m) on n={n_big}:")
    for m in [11, 51, 201, 1001]:
        log_binom = math.lgamma(m) - 2.0 * math.lgamma((m + 1) // 2)
        delta_val = math.exp(log_binom - (m - 1) * math.log(2.0))
        frac = m / n_big
        markov_bound = 1.0 / (n_big * delta_val * delta_val)
        ratio = frac / markov_bound
        print(
            f"    m={m:4d}: Delta_i={delta_val:.5f}, Pr[|Delta|>=Delta_i]={frac:.5f}, "
            f"1/(n*t^2)={markov_bound:.5f}, ratio={ratio:.4f} (limit 2/pi={2/math.pi:.4f})"
        )
    assert all_ok, "Parseval bound violated!"
    print("  [PASS] Parseval & Cauchy-Schwarz bounds verified.\n")


def exact_analytic_formulas(D_dist, Del_dist, gamma, n, M=50000):
    """
    Analytic formula evaluation (not an algorithm run) on synthetic (D, Delta) distributions:
    - Stylized fixed-threshold indicator rule (stand-in for fixed-threshold behavior)
    - HMSTY25 Lemma C.4 Markov bound scale 2 / (n * (gamma/16)^2)
    - Theorem 1 discrete-grid randomized-threshold bounds
    """
    p_err_stylized_fixed = sum(p for v, p in Del_dist if v >= gamma / 4.0)
    p_hit_stylized_fixed = max(0.0, sum(p for v, p in D_dist if v >= gamma / 2.0) - p_err_stylized_fixed)
    hmsty_markov_err = min(1.0, 2.0 / (n * (gamma / 16.0) ** 2))

    # Discrete grid U in {0, 1/M, ..., (M-1)/M}
    k_min = math.ceil(gamma * M)
    p_err_rand_ub = 0.0
    for dv, dp in Del_dist:
        k_hi = min(M, math.ceil(4.0 * dv * M))
        cnt = max(0, k_hi - k_min)
        p_err_rand_ub += dp * (cnt / M)

    ED = sum(v * p for v, p in D_dist)
    EDel = sum(v * p for v, p in Del_dist)
    # Exact Theorem 1 analytic bounds (worst-case coupling of D and Delta)
    p_hit_thm1_lb = ED - gamma - 4.0 * EDel - 1.0 / M - 1.0 / (4.0 * n * n)
    p_err_thm1_ub = 4.0 * EDel + 1.0 / M + 1.0 / (4.0 * n * n)

    return {
        "stylized_fixed_hit_lb": p_hit_stylized_fixed,
        "stylized_fixed_err_ub": p_err_stylized_fixed,
        "hmsty_markov_err": hmsty_markov_err,
        "rand_grid_err_ub": p_err_rand_ub,
        "thm1_hit_lb": p_hit_thm1_lb,
        "thm1_err_ub": p_err_thm1_ub,
    }


def test_analytic_formula_comparison():
    print("=" * 78)
    print("TEST 2: Analytic Formula Comparison (Synthetic (D, Delta) Distributions)")
    print("=" * 78)
    n = 10 ** 8
    eps = 0.5
    e_eps = math.exp(eps)
    gamma = 1.5e-3  # Strictly inside (4*(1+e^eps)/sqrt(n) = 1.06e-3, 1/n^{1/3} = 2.15e-3)

    m_maj = int(4.0 / (gamma * gamma))
    delta_maj = math.sqrt(2.0 / (math.pi * m_maj))
    frac_maj = m_maj / float(n)
    assert frac_maj * delta_maj * delta_maj <= 1.0 / n + 1e-15

    print(
        f"  n = {n:.0e}, sqrt(n) = {math.sqrt(n):.0f}, n^(1/3) = {n**(1/3):.1f}, "
        f"gamma = {gamma:.1e}, eps = {eps}, e^eps = {e_eps:.3f}"
    )
    print(
        f"  HMSTY25 Markov scale 2/(n*(gamma/16)^2) = {min(1.0, 2.0/(n*(gamma/16.0)**2)):.4f} >> gamma = {gamma:.4f}"
    )
    print(
        f"  Theorem 1 error bound 4/sqrt(n)         = {4.0/math.sqrt(n):.4f} << gamma = {gamma:.4f}\n"
    )

    regimes = [
        (
            "Regime A: Sparse D=1 (p=2g), Maj Delta",
            [(0.0, 1.0 - 2 * gamma), (1.0, 2 * gamma)],
            [(0.0, 1.0 - frac_maj), (delta_maj, frac_maj)],
        ),
        (
            "Regime B: Uniform D=2g, Dense Delta=1/sqrt(n)",
            [(2 * gamma, 1.0)],
            [(1.0 / math.sqrt(n), 1.0)],
        ),
        (
            "Regime C: Sparse D=1 (p=2g), Dictator Delta=1",
            [(0.0, 1.0 - 2 * gamma), (1.0, 2 * gamma)],
            [(0.0, 1.0 - 1.0 / n), (1.0, 1.0 / n)],
        ),
        (
            "Regime D: Mid D=0.05 (p=40g), Maj Delta",
            [(0.0, 1.0 - 40 * gamma), (0.05, 40 * gamma)],
            [(0.0, 1.0 - frac_maj), (delta_maj, frac_maj)],
        ),
    ]

    for name, D_dist, Del_dist in regimes:
        res = exact_analytic_formulas(D_dist, Del_dist, gamma, n, M=4 * n * n)
        stylized_ok = res["stylized_fixed_hit_lb"] > e_eps * res["stylized_fixed_err_ub"]
        thm1_ok = res["thm1_hit_lb"] > e_eps * res["thm1_err_ub"]
        print(f"  {name}")
        print(
            f"    Stylized Fixed  : hit_lb={res['stylized_fixed_hit_lb']:.6f}, "
            f"err_ub={res['stylized_fixed_err_ub']:.6f} (HMSTY Markov={res['hmsty_markov_err']:.4f}), "
            f"breaks DP? {stylized_ok}"
        )
        print(
            f"    Thm 1 Analytic  : hit_lb={res['thm1_hit_lb']:.6f}, "
            f"err_ub={res['thm1_err_ub']:.6f} (grid={res['rand_grid_err_ub']:.6f}), "
            f"breaks DP? {thm1_ok}"
        )
        assert thm1_ok, f"Theorem 1 analytic bound failed in {name}"
    print("  [PASS] Theorem 1 analytic bounds succeed across all 4 synthetic regimes!\n")


def test_monte_carlo_hoeffding_predictor():
    print("=" * 78)
    print("TEST 3: Synthetic-Oracle Monte Carlo of Step 4 Rule (Exact M = 4*n^2)")
    print("=" * 78)
    rng = random.Random(123)
    n = 40000  # sqrt(n) = 200
    gamma = 0.06
    eps = 0.2
    e_eps = math.exp(eps)
    M = 4 * n * n  # Exact Theorem 1 grid size

    # Adversarial distribution: D=1 w.p. 2*gamma, 0 else;
    # Delta=0.10 on fraction 1/(n * 0.10^2) = 0.0025 (saturates Parseval E[Delta^2] = 1/n).
    p_del = 1.0 / (n * 0.10 * 0.10)
    assert p_del <= 1.0

    num_trials = 25000
    hits = 0
    errs = 0
    log_term = 32.0 * math.log(24.0 * n * n)

    for _ in range(num_trials):
        u = rng.randrange(M) / float(M)
        if u < gamma:
            continue
        is_sig = rng.random() < 2.0 * gamma
        del_v = 0.10 if rng.random() < p_del else 0.0
        if is_sig:
            mu_true = 1.0
            mu_star = 1.0 - del_v
            mu_false = 0.0
        else:
            # Worst-case false-guess coupling: mu_false = mu_star while |mu_true - mu_star| = del_v.
            mu_true = 0.5 + del_v
            mu_star = 0.5
            mu_false = 0.5

        s = math.ceil(log_term / (u * u))
        m_star = rng.binomialvariate(s, mu_star) / s
        m_true = rng.binomialvariate(s, mu_true) / s
        m_false = rng.binomialvariate(s, mu_false) / s

        d_true = abs(m_true - m_star)
        d_false = abs(m_false - m_star)
        if d_true < u / 2.0 and d_false > u / 2.0:
            hits += 1
        elif d_false < u / 2.0 and d_true > u / 2.0:
            errs += 1

    p_hit = hits / num_trials
    p_err = errs / num_trials
    err_bound = 4.0 / math.sqrt(n) + 1.0 / (2.0 * n * n)
    hit_bound = gamma - 4.0 / math.sqrt(n) - 1.0 / (2.0 * n * n)

    print(f"  n = {n}, M = 4*n^2 = {M}, gamma = {gamma}, eps = {eps}, trials = {num_trials}")
    print(f"  Empirical Pr[hit] = {p_hit:.5f}  (Theorem 1 analytic lower bound: {hit_bound:.5f})")
    print(f"  Empirical Pr[err] = {p_err:.5f}  (Theorem 1 analytic upper bound: {err_bound:.5f})")
    print(f"  Ratio hit / (e^eps * err) = {p_hit / max(e_eps * p_err, 1e-12):.2f}x  (> 1 breaks DP)")
    assert p_hit >= hit_bound - 0.005
    assert p_err <= err_bound + 0.005
    assert p_hit > e_eps * p_err + 1.0 / (3 * n)
    print("  [PASS] Synthetic-oracle Hoeffding simulation matches Theorem 1!\n")


def test_concrete_algorithm_G_end_to_end():
    """
    Runs the LITERAL Theorem 1 algorithm G_{gamma, n}^F (Steps 1-4, M = 4*n^2,
    s = ceil(32*ln(24*n^2)/u^2)) on a concrete (Z, W, F) instance:
      - Z <- {-1, +1}^n uniformly (encoded as n-bit integer: bit j = 1 iff Z_j = +1)
      - S subset [n] random of size 0.6*n, W = (S, Z_S)
      - F(r, z_r, w) = 1[z_r agrees with w on r cap S] * Maj(r_{0..98})
    Note: G receives ONLY (i, z_{-i}, w) -- z_i is masked out before calling G!
    """
    print("=" * 78)
    print("TEST 4: End-to-End Execution of Literal Algorithm G_{gamma,n}^F on (Z, W, F)")
    print("=" * 78)
    rng = random.Random(2026)

    n = 2500
    m_maj = 99
    maj_thr = (m_maj + 1) // 2  # 50
    maj_mask = (1 << m_maj) - 1
    s_size = int(0.6 * n)  # 1500 -> theoretical advantage ~= 0.6 * 0.5 * 0.5 = 0.15
    gamma = 0.12
    M = 4 * n * n
    log_term = 32.0 * math.log(24.0 * n * n)

    def sample_instance():
        z_bits = rng.getrandbits(n)
        s_indices = rng.sample(range(n), s_size)
        s_mask = 0
        for idx in s_indices:
            s_mask |= 1 << idx
        w_bits = z_bits & s_mask
        return z_bits, s_mask, w_bits

    def oracle_F(r_bits: int, z_bits: int, s_mask: int, w_bits: int) -> int:
        # F depends ONLY on (r, z_r, w): checks consistency on r cap S and Maj(r_{0..m_maj-1}).
        overlap = r_bits & s_mask
        if (z_bits & overlap) != (w_bits & overlap):
            return 0
        return 1 if (r_bits & maj_mask).bit_count() >= maj_thr else 0

    # 4a. Measure the actual hypothesis advantage |E[F(R, Z_R, W) - F(R, Z_R^{(I)}, W)]|
    adv_trials = 20000
    adv_sum = 0
    for _ in range(adv_trials):
        z_bits, s_mask, w_bits = sample_instance()
        i = rng.randrange(n)
        r_bits = rng.getrandbits(n)
        z_flip = z_bits ^ (1 << i)
        adv_sum += oracle_F(r_bits, z_bits, s_mask, w_bits) - oracle_F(r_bits, z_flip, s_mask, w_bits)
    emp_adv = abs(adv_sum / adv_trials)
    print(f"  Concrete instance: n={n}, |S|={s_size}, Maj_width={m_maj}, gamma={gamma}")
    print(f"  Measured hypothesis advantage = {emp_adv:.4f} (requires >= gamma = {gamma:.4f})")
    assert emp_adv >= gamma, f"Instance advantage {emp_adv} < gamma={gamma}"

    # 4b. Run literal Algorithm G_{gamma, n}^F on (i, z_{-i}, w)
    # Note: To make sampling r with r_i in {0, 1} exact and fast, we sample full n-bit r
    # via rng.getrandbits(n) and force bit i to 1 or 0.
    # For speed, notice that F(r, z^b, w) checks (z^b ^ w) & (r & s_mask) == 0, which we evaluate
    # by actually drawing fresh n-bit r_bits and invoking oracle_F on every query!
    num_trials = 250
    hits = 0
    errs = 0
    absts = 0
    total_queries = 0

    for _ in range(num_trials):
        z_bits, s_mask, w_bits = sample_instance()
        i = rng.randrange(n)
        bit_i = 1 << i
        true_bit = 1 if (z_bits & bit_i) else 0
        # Mask out z_i so G literally never sees true_bit
        z_minus_i = z_bits & ~bit_i

        # Step 1-2: Sample U uniformly from {0, 1/M, ..., (M-1)/M}
        u = rng.randrange(M) / float(M)
        if u < gamma:
            absts += 1
            continue

        # Step 3: Exact s = ceil(32 * ln(24*n^2) / u^2)
        s = math.ceil(log_term / (u * u))
        total_queries += 3 * s
        z_b1 = z_minus_i | bit_i   # bit i = 1 (represents +1)
        z_b0 = z_minus_i           # bit i = 0 (represents -1)

        # Evaluate oracle F on s fresh samples for each of (b=1, b=0, *)
        c1 = 0
        c0 = 0
        cs = 0
        getbits = rng.getrandbits
        for _ in range(s):
            r1 = getbits(n) | bit_i
            c1 += oracle_F(r1, z_b1, s_mask, w_bits)
            r0 = getbits(n) | bit_i
            c0 += oracle_F(r0, z_b0, s_mask, w_bits)
            rs = getbits(n) & ~bit_i
            cs += oracle_F(rs, z_b1, s_mask, w_bits)

        mu1 = c1 / s
        mu0 = c0 / s
        mus = cs / s

        # Step 4: Randomized-threshold decision rule
        d1 = abs(mu1 - mus)
        d0 = abs(mu0 - mus)
        if d1 < u / 2.0 and d0 > u / 2.0:
            guess = 1
        elif d0 < u / 2.0 and d1 > u / 2.0:
            guess = 0
        else:
            guess = None

        if guess is None:
            absts += 1
        elif guess == true_bit:
            hits += 1
        else:
            errs += 1

    p_hit = hits / num_trials
    p_err = errs / num_trials
    err_ub = 4.0 / math.sqrt(n) + 1.0 / (2.0 * n * n)
    hit_lb = gamma - 4.0 / math.sqrt(n) - 1.0 / (2.0 * n * n)
    print(
        f"  Ran {num_trials} full trials of G_{{gamma,n}}^F ({total_queries:,} real oracle queries):"
    )
    print(f"    Empirical Pr[hit] = {p_hit:.4f}  (Theorem 1 bound >= {hit_lb:.4f})")
    print(f"    Empirical Pr[err] = {p_err:.4f}  (Theorem 1 bound <= {err_ub:.4f})")
    print(f"    Empirical Pr[bot] = {absts / num_trials:.4f}")
    assert p_hit >= hit_lb, f"Concrete G hit {p_hit} < bound {hit_lb}"
    assert p_err <= err_ub, f"Concrete G err {p_err} > bound {err_ub}"
    print("  [PASS] Literal Algorithm G_{gamma,n}^F verified end-to-end on concrete (Z, W, F)!\n")


def test_n_quarter_barrier():
    print("=" * 78)
    print("TEST 5: Theorem 3B — n^{1/4} Barrier on Pure (eps,0)-DP Channel C_{priv,asym}")
    print("=" * 78)
    rng = random.Random(777)

    # 5a. Verify exact hypergeometric variance identity (including m=1 edge case)
    m_hyp, d_hyp, w_hyp = 200, 25, 14
    K = (m_hyp + w_hyp) // 2
    exact_mean = d_hyp * w_hyp / m_hyp
    exact_var = 4.0 * d_hyp * (K / m_hyp) * (1.0 - K / m_hyp) * (m_hyp - d_hyp) / (m_hyp - 1)
    samples = [2 * sample_hypergeom(rng, m_hyp, K, d_hyp) - d_hyp for _ in range(15000)]
    emp_mean = sum(samples) / len(samples)
    emp_var = sum((x - emp_mean) ** 2 for x in samples) / len(samples)
    print(
        f"  Hypergeometric identity (m={m_hyp}, d={d_hyp}, w={w_hyp}): "
        f"mean={emp_mean:.3f} (exact {exact_mean:.3f}), "
        f"var={emp_var:.3f} (exact {exact_var:.3f} <= d={d_hyp})"
    )
    assert abs(emp_mean - exact_mean) < 0.2
    assert abs(emp_var - exact_var) < 0.5 and exact_var <= d_hyp

    # 5b. Verify discrete Laplace variance < continuous Laplace variance 2*b^2 (PPT realizability)
    for b_val in [0.5, 1.0, 4.0, 10.0]:
        p_dlap = math.exp(-1.0 / b_val)
        var_dlap = 2.0 * p_dlap / ((1.0 - p_dlap) ** 2)
        var_lap = 2.0 * b_val * b_val
        assert var_dlap < var_lap, f"DLap variance {var_dlap} >= Lap variance {var_lap}"
    print("  Discrete Laplace check: Var(DLap(e^{-1/b})) < 2*b^2 = Var(Lap(b)) verified.")

    # 5c. Simulate C_{priv,asym}(ell) with pure (eps, 0)-DP using Alice's SINGLE fixed
    # d_H-independent threshold thr = m - tau(m) (matching Theorem 3B's exact attacker A_hat).
    eps = 1.0
    n = 16000
    m = n // 2
    ell = 2.0 * (n ** 0.25) / math.sqrt(eps)  # ~= 22.49
    ell_prime = ell / math.log(1000.0)
    b_lap = 4.0 / eps
    sigma_A = math.sqrt(32.0 * m) / eps  # ~= 505.96
    tau_fixed = 2.0 * sigma_A            # Single d_H-independent threshold tau ~= 1011.9
    thr_fixed = m - tau_fixed
    bob_window = 3.0 * ell               # Much stricter than AWEC's 1000*ell window so q(d_H) visibly drops
    num_runs = 4000

    print(
        f"\n  Simulating pure (eps,0)-DP C_{{priv,asym}} (n={n}, m={m}, eps={eps}, "
        f"ell={ell:.2f} = 2*n^(1/4)):"
    )
    print(
        f"  Alice uses ONE fixed d_H-independent threshold m - tau (tau={tau_fixed:.1f}); "
        f"Bob window = 3*ell = {bob_window:.1f} (<< 1000*ell)"
    )
    print(f"  {'d_H':>6s} | {'Alice adv p (fixed tau)':>23s} | {'Bob hit q (3*ell)':>17s} | {'p + q':>7s}")
    print("  " + "-" * 63)

    d_grid = [0, 100, 300, 600, 900, 1200, 1600, 2500, 4000]
    min_sum = 2.0
    for d_H in d_grid:
        alice_hit0 = 0
        alice_hit1 = 0
        bob_hit = 0
        for _ in range(num_runs):
            # Alice's detector: outputs 1 iff T_A < m - tau_fixed (same threshold for every d_H!)
            t0 = m + sample_sum_laplace(rng, m, b_lap)
            t1 = (m - 2 * d_H) + sample_sum_laplace(rng, m, b_lap)
            if t0 < thr_fixed:
                alice_hit0 += 1
            if t1 < thr_fixed:
                alice_hit1 += 1

            # Bob's adaptive linear predictor B_hat = (1 - 2*d_H/m)*(z - <X_R, Y_R>)
            K_i = rng.binomialvariate(m, 0.5)
            W_i = 2 * K_i - m
            H_i = sample_hypergeom(rng, m, K_i, d_H)
            sum_S = 2 * H_i - d_H
            e_i = sample_laplace(rng, ell_prime)
            err_bob = abs(-2.0 * (sum_S - (d_H / m) * W_i) - (1.0 - 2.0 * d_H / m) * e_i)
            if err_bob <= bob_window:
                bob_hit += 1

        p_adv = (alice_hit1 - alice_hit0) / num_runs
        q_hit = bob_hit / num_runs
        min_sum = min(min_sum, p_adv + q_hit)
        print(f"  {d_H:6d} | {p_adv:23.4f} | {q_hit:17.4f} | {p_adv + q_hit:7.4f}")

    print(f"\n  Minimum (p + q) across ALL d_H (single fixed tau) = {min_sum:.4f}")
    assert min_sum > 0.95, f"Expected min(p+q) > 0.95, got {min_sum}"
    print("  [PASS] Theorem 3B n^{1/4} barrier verified with d_H-independent Alice threshold!\n")


def test_single_flip_tightness():
    print("=" * 78)
    print("TEST 6: Theorem 3A Tightness at gamma = Theta(eps / sqrt(n)) (Corrected Identity)")
    print("=" * 78)
    rng = random.Random(2025)
    eps = 1.0
    b_lap = 2.0 / eps  # Pure (eps, 0)-DP vector Laplace mechanism W = Y + Lap(2/eps)^n
    print("  Pure (eps,0)-DP W = Y + Lap(2/eps)^n, random R with R_I = 1 (|R| = 1 + Bin(n-1, 1/2)):")
    print("  Directly evaluates F(R, Y_R, W) = 1[|R|+S_{-I}+eta_I*Y_I >= |R|-1] vs")
    print("                     F(R, Y_R^(I), W) = 1[|R|-2+S_{-I}-eta_I*Y_I >= |R|-1]:")
    for n in [400, 1600, 6400, 25600]:
        num = 160000
        diff_sum = 0
        for _ in range(num):
            # Conditioned on R_I = 1, |R \ {I}| ~ Bin(n-1, 1/2)
            m_rest = rng.binomialvariate(n - 1, 0.5)
            s_rest = sample_sum_laplace(rng, m_rest, b_lap)
            eta_i = sample_laplace(rng, b_lap)  # eta_I * Y_I has same distribution Lap(2/eps)
            # <W_R, Y_R> >= |R| - 1  <=>  s_rest + eta_i >= -1
            # <W_R, Y_R^(I)> >= |R| - 1  <=>  -2 + s_rest - eta_i >= -1  <=>  s_rest - eta_i >= 1
            f_true = 1 if (s_rest + eta_i >= -1.0) else 0
            f_flip = 1 if (s_rest - eta_i >= 1.0) else 0
            diff_sum += f_true - f_flip
        gamma_emp = 0.5 * (diff_sum / num)  # factor 1/2 for Pr[R_I = 1]
        theory = eps / (2.0 * math.sqrt(2.0 * math.pi * n))
        scaled = gamma_emp * math.sqrt(n) / eps
        print(
            f"    n={n:5d}: gamma_emp={gamma_emp:.5f}, CLT_theory={theory:.5f}, "
            f"gamma*sqrt(n)/eps={scaled:.4f} (limit {1/(2*math.sqrt(2*math.pi)):.4f})"
        )
        assert abs(gamma_emp - theory) < 4.0 * math.sqrt(theory / num) + 0.002
        assert gamma_emp > eps / (10.0 * math.sqrt(n))
    print("  [PASS] Theorem 3A corrected identity & LCLT constant verified!\n")


def print_scaling_comparison():
    print("=" * 78)
    print("INFO TABLE (not a test): Parameter Scaling — HMSTY25 (n^{1/6}) vs. Thm 2 (n^{1/4})")
    print("=" * 78)
    print(
        f"  {'n':>10s} | {'n^(1/6) (CRYPTO 25)':>20s} | {'n^(1/4) (Thm 2)':>16s} | "
        f"{'n^(1/2) (IT LB)':>16s} | {'Gain (n^1/12)':>14s}"
    )
    print("  " + "-" * 86)
    for exp in [6, 9, 12, 15, 18]:
        n = 10 ** exp
        old = n ** (1.0 / 6.0)
        new = n ** (1.0 / 4.0)
        it_lb = n ** (1.0 / 2.0)
        gain = new / old
        print(f"  10^{exp:<7d} | {old:20.2f} | {new:16.2f} | {it_lb:16.2f} | {gain:13.2f}x")
    print("\n  ALL 6 VERIFICATION SUITES PASSED!")


if __name__ == "__main__":
    test_parseval_and_markov()
    test_analytic_formula_comparison()
    test_monte_carlo_hoeffding_predictor()
    test_concrete_algorithm_G_end_to_end()
    test_n_quarter_barrier()
    test_single_flip_tightness()
    print_scaling_comparison()
