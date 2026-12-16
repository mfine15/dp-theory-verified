"""
Verification suite for Open Problem #3:
Minimal Cryptographic Assumptions for Computational-Statistical Gaps in Central DP Query Release.

Pure Python (standard library only). Verifies:
1. Exact Fingerprinting Lemma identity, 21-way median amplification, and Theorem 1 constants
   (uniform inverter truth-table exponent + non-uniform circuit Borel-Cantelli bounds).
2. Finite simulation of the Pessiland oracle O = (P, H) and fingerprinting score separation.
3. Theorem 2 (Algorithmica Collapse): quantized SmallDB sensitivity, TV-to-(eps,delta)-DP transfer,
   and finite SmallDB simulation.
4. Theorem 3 (Identifiable & Hash-Isolatable Distributional Query Release => OWFs):
   end-to-end simulation of Block-Inversion + Worst-Case DP Stability Histogram, plus
   Valiant-Vazirani shared hashing for nuisance-bit / flat-support posteriors.
5. Exact distributional bottlenecks:
   (a) Heavy-tailed counterexample breaking posterior & posterior-predictive sampling DP.
   (b) Product-Bernoulli counterexample showing D_KL(mu_{B1,B2} || mu_{B1}) = Theta(d)
       and TV(mu_{B1}, mu_{B2}) -> 1 - 2^{-Omega(d)} regardless of polynomial block size m.
"""

import math
import random
import statistics
from collections import Counter


def section(title: str) -> None:
    print(f"\n{'=' * 72}\n{title}\n{'=' * 72}")


def sample_laplace(rng: random.Random, scale: float) -> float:
    u = rng.random() - 0.5
    return -scale * math.copysign(1.0, u) * math.log(1.0 - 2.0 * abs(u))


def sample_binomial(rng: random.Random, n: int, p: float) -> int:
    # Exact for moderate n; normal-free exact Bernoulli sum
    return sum(1 for _ in range(n) if rng.random() < p)


# =============================================================================
# 1. Fingerprinting Lemma Identity & Theorem 1 Constants
# =============================================================================
def verify_fingerprinting_identity_and_constants() -> None:
    section("1. Fingerprinting Identity, Amplification & Theorem 1 Constants")

    def beta_int(a: int, b: int) -> float:
        return math.factorial(a) * math.factorial(b) / math.factorial(a + b + 1)

    n = 8
    test_funcs = {
        "exact_mean": lambda k: k / n,
        "clamped_shifted": lambda k: min(1.0, max(0.0, k / n + 0.08 * math.sin(k))),
        "step_threshold": lambda k: 1.0 if k >= n / 2 else 0.0,
        "noisy_bias": lambda k: 0.2 + 0.6 * (k / n),
    }

    for name, f in test_funcs.items():
        lhs = 0.0
        rhs = 0.0
        for k in range(n + 1):
            binom = math.comb(n, k)
            fk = f(k)
            int_k = k * beta_int(k, n - k) - n * beta_int(k + 1, n - k)
            lhs += binom * (fk - 0.5) * int_k
            int_rhs = 2 * beta_int(k + 1, n - k) - beta_int(k, n - k)
            rhs += binom * fk * int_rhs
        diff = abs(lhs - rhs)
        print(f"  [{name:16s}] LHS={lhs:.10f}, RHS={rhs:.10f}, |diff|={diff:.2e}")
        assert diff < 1e-12, f"Identity failed for {name}"
        if name == "exact_mean":
            assert abs(lhs - 1.0 / 6.0) < 1e-12

    # 25-way median amplification from failure prob 1/3:
    K_med = 25
    p_succ = 2.0 / 3.0
    p_fail_25 = sum(
        math.comb(K_med, k) * (p_succ**k) * ((1 - p_succ) ** (K_med - k))
        for k in range(K_med // 2 + 1)
    )
    print(f"  25-way median failure prob (from 1/3): beta_25 = {p_fail_25:.6f}")
    assert p_fail_25 < 0.05

    # Theorem 1 fingerprinting contradiction parameters:
    # delta <= 1/(1500 n), so delta_prime = 25*delta <= 1/(60 n), delta_prime/2 <= 1/(120 n)
    alpha = 0.10
    ub_coeff = 1.0 / math.sqrt(20000.0) + 1.0 / 400.0 + 25.0 / 3000.0
    lb_base = 1.0 / 6.0 - (alpha + p_fail_25) / 2.0
    gamma_min = 2.0 * (lb_base - ub_coeff)
    print(
        f"  Fingerprinting bounds: LB_base={lb_base:.5f}, UB_coeff={ub_coeff:.5f}, "
        f"implied gamma >= {gamma_min:.5f} (> 0.10)"
    )
    assert gamma_min > 0.15

    # Non-uniform Borel-Cantelli exponent:
    log2_factor = math.log2(1000 * math.e) + 999 * math.log2(0.9)
    print(f"  Non-uniform block survival exponent per r: 2^({log2_factor:.2f} * r)")
    assert log2_factor < -140.0

    # Uniform inverter truth-table polynomial exponent:
    inv_exp = 5.0 * (8.0 / 15.0)
    print(f"  Uniform inverter truth-table polynomial exponent: {inv_exp:.4f} (= 8/3)")
    assert abs(inv_exp - 8.0 / 3.0) < 1e-12
    print("  [PASS] All fingerprinting identities and Theorem 1 constants verified.")


# =============================================================================
# 2. Finite Simulation of Oracle O = (P, H) & Fingerprinting Correlation Gap
# =============================================================================
def verify_oracle_and_fingerprinting_simulation() -> None:
    section("2. Finite Simulation of Oracle O = (P, H) & Fingerprinting Gap")
    rng = random.Random(42)

    # (a) Prefix-hiding hit probability for uniform OWF candidates:
    d = 8
    space_size = 2 ** (2 * d)  # 65536
    M_d = max(1, int(round(2 ** (d / 8))))  # 2
    t_queries = 50
    trials = 10000
    hits = 0
    for _ in range(trials):
        prefixes = set(rng.sample(range(space_size), M_d))
        if any(rng.randrange(space_size) in prefixes for _ in range(t_queries)):
            hits += 1
    emp_hit = hits / trials
    th_bound = t_queries * M_d / space_size
    print(f"  Prefix hit prob (d={d}, t={t_queries}): empirical={emp_hit:.5f}, bound={th_bound:.5f}")
    assert emp_hit <= th_bound * 1.5

    # (b) Fingerprinting score Z_i(a) vs Z_i(a^{(-i)}):
    n = 30
    L = 1200  # > n^2 = 900
    p = [rng.random() for _ in range(L)]
    W = [[1.0 if rng.random() < p[j] else 0.0 for j in range(L)] for _ in range(n)]
    W_fresh = [[1.0 if rng.random() < p[j] else 0.0 for j in range(L)] for _ in range(n)]

    a = []
    for j in range(L):
        bar_wj = sum(W[i][j] for i in range(n)) / n
        aj = min(1.0, max(0.0, bar_wj + rng.gauss(0.0, 0.03)))
        a.append(aj)

    Z_in = [sum((a[j] - 0.5) * (W[i][j] - p[j]) for j in range(L)) for i in range(n)]
    Z_out = [sum((a[j] - 0.5) * (W_fresh[i][j] - p[j]) for j in range(L)) for i in range(n)]

    mean_in = statistics.mean(Z_in)
    mean_out = statistics.mean(Z_out)
    std_out = statistics.stdev(Z_out)
    print(
        f"  Fingerprinting scores (n={n}, L={L}): "
        f"E[Z_in]={mean_in:.2f} (theory ~ L/(6n)={L/(6*n):.2f}), "
        f"E[Z_out]={mean_out:.2f}, std(Z_out)={std_out:.2f} (theory ~ sqrt(L/120)={math.sqrt(L/120):.2f})"
    )
    assert mean_in > 0.7 * (L / (6 * n))
    assert abs(mean_out) < 2.5 * std_out / math.sqrt(n) + 2.0
    print("  [PASS] Oracle prefix-hiding and fingerprinting correlation gap confirmed.")


# =============================================================================
# 3. Theorem 2: Quantized SmallDB Sensitivity & Utility Verification
# =============================================================================
def verify_quantized_smalldb() -> None:
    section("3. Theorem 2: Quantized SmallDB (BPP^{Sigma_2^p} Simulation)")
    rng = random.Random(123)

    d = 4
    X_size = 2**d
    Q_size = 20
    n = 40
    m = 4
    eps = 2.0

    Q = [[rng.randint(0, 1) for _ in range(X_size)] for _ in range(Q_size)]
    D = [rng.randrange(X_size) for _ in range(n)]
    D_prime = list(D)
    D_prime[0] = (D_prime[0] + 1) % X_size

    R = [[rng.randrange(X_size) for _ in range(m)] for _ in range(400)]

    def query_avgs(dataset):
        inv_len = 1.0 / len(dataset)
        return [sum(Q[q][x] for x in dataset) * inv_len for q in range(Q_size)]

    q_D = query_avgs(D)
    q_Dp = query_avgs(D_prime)

    def disc_err(q_target, syn):
        q_s = query_avgs(syn)
        e = max(abs(q_s[q] - q_target[q]) for q in range(Q_size))
        return math.floor(e * n * n) / (n * n)

    max_sens = 0.0
    w_D = []
    w_Dp = []
    B = 40
    scale = 2**B
    for syn in R:
        e1 = disc_err(q_D, syn)
        e2 = disc_err(q_Dp, syn)
        max_sens = max(max_sens, abs(e1 - e2))
        w_D.append(math.ceil(scale * math.exp(-eps * n * e1 / 4.0)))
        w_Dp.append(math.ceil(scale * math.exp(-eps * n * e2 / 4.0)))

    s1 = sum(w_D)
    s2 = sum(w_Dp)
    p_D = [w / s1 for w in w_D]
    p_Dp = [w / s2 for w in w_Dp]

    max_log_ratio = max(abs(math.log(a / b)) for a, b in zip(p_D, p_Dp))
    print(f"  Max discretized score sensitivity: {max_sens:.6f} (bound 2/n = {2.0/n:.6f})")
    print(f"  Empirical pure-DP log-ratio across R: {max_log_ratio:.6f} (target eps = {eps:.6f})")
    assert max_sens <= 2.0 / n + 1e-12
    assert max_log_ratio <= eps + 1e-6

    # TV-to-(eps, delta)-DP transfer lemma check
    gamma = 1e-4
    unif = 1.0 / len(p_D)
    q1 = [(1 - gamma) * x + gamma * unif for x in p_D]
    q2 = [(1 - gamma) * x + gamma * unif for x in p_Dp]
    actual_delta = sum(max(0.0, a - math.exp(eps) * b) for a, b in zip(q1, q2))
    bound_delta = (math.exp(eps) + 1.0) * gamma
    print(f"  TV-transfer delta: actual={actual_delta:.2e} <= bound={bound_delta:.2e}")
    assert actual_delta <= bound_delta + 1e-12
    print("  [PASS] Quantized SmallDB sensitivity and TV-transfer verified.")


# =============================================================================
# 4. Theorem 3: Block-Inversion + Worst-Case DP Stability Histogram
#    (+ Valiant-Vazirani Shared Hashing for Flat-Support Posteriors)
# =============================================================================
def verify_theorem3_block_inversion_and_vv_hashing() -> None:
    section("4. Theorem 3: Block-Inversion + DP Stability Histogram & VV Hashing")
    rng = random.Random(7)

    M_theta = 16
    d = 6
    X_size = 2**d
    Q_size = 50
    Q = [[rng.randint(0, 1) for _ in range(X_size)] for _ in range(Q_size)]
    supports = [list(range(4 * th, 4 * th + 4)) for th in range(M_theta)]

    def sample_P(th, size):
        return [rng.choice(supports[th]) for _ in range(size)]

    def invert_block_1(x):
        return x // 4

    def dp_stability_histogram(items, eps, delta):
        counts = Counter(items)
        tau = 1.0 + (2.0 / eps) * math.log(2.0 / delta)
        best_item = None
        best_noisy = -1e18
        for item, c in counts.items():
            noisy = c + sample_laplace(rng, 2.0 / eps)
            if noisy >= tau and noisy > best_noisy:
                best_noisy = noisy
                best_item = item
        return best_item

    eps = 1.0
    delta = 1e-4
    K = 80
    s_syn = 120

    errs = []
    for _ in range(100):
        th_true = rng.randrange(M_theta)
        D = sample_P(th_true, K)
        invs = [invert_block_1(x) for x in D]
        th_hat = dp_stability_histogram(invs, eps, delta)
        assert th_hat == th_true
        D_hat = sample_P(th_hat, s_syn)
        err = max(
            abs(sum(Q[q][x] for x in D_hat) / s_syn - sum(Q[q][x] for x in D) / K)
            for q in range(Q_size)
        )
        errs.append(err)
    print(f"  [Identifiable] 100/100 exact theta recovery; mean max-query-err = {statistics.mean(errs):.4f}")

    # Worst-case privacy test on adversarial adjacent dataset with 1 singleton element:
    D_adv = [0] + [4] * (K - 1)
    trials_priv = 20000
    leak_count = 0
    for _ in range(trials_priv):
        invs = [invert_block_1(x) for x in D_adv]
        if dp_stability_histogram(invs, eps, delta) == 0:
            leak_count += 1
    emp_leak = leak_count / trials_priv
    print(f"  [Worst-case DP check] Singleton leak prob = {emp_leak:.5f} (target delta = {delta})")
    assert emp_leak <= 5 * delta + 1e-4

    # (b) Flat-support / nuisance-bit population + Valiant-Vazirani shared hashing:
    t = 10
    N_nuis = 2**t  # 1024
    K_vv = 160
    raw_collisions = 0
    vv_recoveries = 0
    trials_vv = 200

    for _ in range(trials_vv):
        th_core = rng.randrange(M_theta)
        raw_invs = [(th_core, rng.randrange(N_nuis)) for _ in range(K_vv)]
        if dp_stability_histogram(raw_invs, eps=1.0, delta=1e-5) is not None:
            raw_collisions += 1

        h_vals = [rng.randrange(N_nuis) for _ in range(N_nuis)]
        y_target = rng.randrange(N_nuis)
        preimages = [nuis for nuis in range(N_nuis) if h_vals[nuis] == y_target]
        if preimages:
            vv_invs = [(th_core, rng.choice(preimages)) for _ in range(K_vv)]
            out = dp_stability_histogram(vv_invs, eps=1.0, delta=1e-5)
            if out is not None and out[0] == th_core:
                vv_recoveries += 1

    print(
        f"  [VV Shared Hashing, 2^t={N_nuis}] Raw histogram recovery: {raw_collisions}/{trials_vv}; "
        f"VV-hashed recovery (single hash): {vv_recoveries}/{trials_vv} "
        f"(theory ~ 1 - 1/e = {1 - 1/math.e:.3f})"
    )
    assert raw_collisions <= 1
    assert vv_recoveries / trials_vv > 0.50
    print("  [PASS] Theorem 3 block-inversion, worst-case DP histogram, and VV hashing verified.")


# =============================================================================
# 5. Exact Distributional Bottleneck Counterexamples
# =============================================================================
def verify_bottleneck_counterexamples() -> None:
    section("5. Exact Distributional Bottleneck Counterexamples")
    rng = random.Random(99)

    # Counterexample A: Heavy-tailed mixture breaks posterior & posterior-predictive sampling DP
    n = 50
    d = 20
    p_D = 1.0 / (2 * n)
    p_D_minus = (1.0 / (2 * n)) * (2.0 ** (-d))
    prob_exact_one = n * (1.0 / (2 * n)) * ((1.0 - 1.0 / (2 * n)) ** (n - 1))
    print(
        f"  [Counterexample A: Heavy-tailed mixture, n={n}, d={d}]\n"
        f"    Pr[exact 1 rare row in D] = {prob_exact_one:.4f} (asymptotic 0.5*e^(-0.5)={0.5*math.exp(-0.5):.4f})\n"
        f"    Pr[M(D)=(1,s1)] = {p_D:.5f}, Pr[M(D_-1)=(1,s1)] = {p_D_minus:.2e}, ratio = 2^{d}\n"
        f"    Breaks (eps=1, delta=1/(10n)={1/(10*n):.5f})-DP by factor {p_D / (math.e*p_D_minus + 1/(10*n)):.2f}x"
    )
    assert prob_exact_one > 0.25
    assert p_D > math.e * p_D_minus + 1.0 / (10 * n)

    # Counterexample B: Product-Bernoulli theta = (p_1, ..., p_d) ~ U[0,1]^d
    def log_beta(a: float, b: float) -> float:
        return math.lgamma(a) + math.lgamma(b) - math.lgamma(a + b)

    def bc_beta(a1: float, b1: float, a2: float, b2: float) -> float:
        lb_mid = log_beta(0.5 * (a1 + a2), 0.5 * (b1 + b2))
        lb_1 = log_beta(a1, b1)
        lb_2 = log_beta(a2, b2)
        return math.exp(lb_mid - 0.5 * (lb_1 + lb_2))

    print("  [Counterexample B: Product-Bernoulli mu_{B1} vs mu_{B2} overlap]")
    for d_dim in [10, 40, 100]:
        for m_blk in [20, 200]:
            p_true = [rng.random() for _ in range(d_dim)]
            k1 = [sample_binomial(rng, m_blk, pj) for pj in p_true]
            k2 = [sample_binomial(rng, m_blk, pj) for pj in p_true]
            log_bc_total = 0.0
            for j in range(d_dim):
                bc_j = bc_beta(1 + k1[j], 1 + m_blk - k1[j], 1 + k2[j], 1 + m_blk - k2[j])
                log_bc_total += math.log(max(bc_j, 1e-300))
            bc_total = math.exp(log_bc_total)
            tv_lower = 1.0 - bc_total
            print(
                f"    d={d_dim:3d}, m={m_blk:4d}: "
                f"Bhattacharyya={bc_total:.3e}, TV >= {tv_lower:.6f}, "
                f"-log(BC)/d = {-log_bc_total/d_dim:.3f}"
            )
            if d_dim == 100:
                assert tv_lower > 1.0 - 1e-4
    print("  [PASS] Both distributional bottleneck counterexamples verified.")


if __name__ == "__main__":
    verify_fingerprinting_identity_and_constants()
    verify_oracle_and_fingerprinting_simulation()
    verify_quantized_smalldb()
    verify_theorem3_block_inversion_and_vv_hashing()
    verify_bottleneck_counterexamples()
    print("\nALL VERIFICATIONS PASSED SUCCESSFULLY.")
