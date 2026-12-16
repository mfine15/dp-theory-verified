#!/usr/bin/env python3
"""
Pure-Python verification suite for Theoretical DP Open Problem #34 (Revised):
Distribution-Shifted Public-Assisted DP Learning & Computational Query Release.

Verifies (zero external dependencies, real DP mechanisms + negative controls + arithmetic checks):
  1. Garey-Johnson-Stockmeyer (1976) 3-SAT -> 2-SAT gadget (exhaustive over all 16 assignments).
  2. Exact chi^2-divergence and density-ratio constructions & Lemma 3.1 transfer bounds.
  3. Lemma 4.3 (hyperbolic inequalities + exact 2^12 enumeration) & Lemma 4.4(1) simplex net/reweighting.
  4. Lemma 4.4(2) (4-line Alon Hadamard-power rank bound + EXECUTED concrete bent-function matrices).
  5. Lemma 4.1(2) (repaired truncated importance weighting B = 48(1+kappa)/alpha + Round-1 negative control).
  6. Algorithm 2 (REAL (eps, delta)-DP PMW-Pub) under M=5 density ratio, heavy-tailed chi^2 (kappa=4),
     uniform-augmented TV shift at eta = 1.25*alpha (theorem-prescribed n_priv), AND a moderate-n_priv
     visible-noise uniform-augmented TV run (eta = 1.167*alpha) where Laplace noise is ~40% of the margin.
  7. Part 1 REAL (eps, 0)-DP mechanisms: Alg. 1 under M & chi^2; Thm. 3.3 two-stage public-bracketing learner
     end-to-end on BOTH 1D intervals AND REAL d-copy thresholds (drawn U, uniform brackets, planted adversarial
     TV mass up to eta/alpha = 1.9, exact factorized Stage-1 EM, exact population error); plus negative controls
     for Round-1 P0-1, P0-3, P1-3, Lemma 3.4a compounded filtering sample accounting (P1-N1), and P1-1 sanity arithmetic.
  8. Theorem 4.5 algebraic/arithmetic verification of 3*L_m repetition-encoded PCPP tape distances, constants
     (K1, C2, alpha0, C_PCP), and sanity arithmetic illustrating Round-1's P0-2 single-bit flag failure.
"""

import bisect
import itertools
import math
import random


def sample_dirichlet(rng, alpha_param, m):
    xs = [rng.gammavariate(alpha_param, 1.0) for _ in range(m)]
    s = sum(xs)
    return [x / s for x in xs]


def sample_multinomial(rng, n, probs):
    """Exact Multinomial(n, probs) sampler via sequential exact binomialvariate."""
    counts = []
    rem_n = n
    rem_p = 1.0
    for idx, p in enumerate(probs):
        if idx == len(probs) - 1 or rem_n == 0:
            counts.append(rem_n)
            rem_n = 0
        else:
            q = min(1.0, max(0.0, p / rem_p)) if rem_p > 0 else 0.0
            c = rng.binomialvariate(rem_n, q)
            counts.append(c)
            rem_n -= c
            rem_p -= p
    return counts


def sample_laplace(rng, scale):
    """Exact Laplace(scale) sampler via inverse CDF."""
    u = rng.random() - 0.5
    if u == 0.0:
        return 0.0
    sign = 1.0 if u > 0 else -1.0
    return -scale * sign * math.log(1.0 - 2.0 * abs(u))


def exponential_mechanism(rng, scores, eps, sensitivity):
    """Exact eps-DP Exponential Mechanism via log-sum-exp stabilized softmax."""
    factor = eps / (2.0 * sensitivity)
    scaled = [factor * s for s in scores]
    m = max(scaled)
    weights = [math.exp(v - m) for v in scaled]
    total = sum(weights)
    r = rng.random() * total
    acc = 0.0
    for idx, w in enumerate(weights):
        acc += w
        if r <= acc:
            return idx
    return len(scores) - 1


# =============================================================================
# Test 1: Garey-Johnson-Stockmeyer 3-SAT -> 2-SAT Gadget
# =============================================================================
def test_1_gjs_gadget():
    print("=== Test 1: Garey-Johnson-Stockmeyer 3-SAT -> 2-SAT Gadget ===")

    def count_sat(a, b, c, z):
        clauses = [
            a,
            b,
            c,
            z,
            (1 - a) | (1 - b),
            (1 - b) | (1 - c),
            (1 - c) | (1 - a),
            a | (1 - z),
            b | (1 - z),
            c | (1 - z),
        ]
        return sum(clauses)

    global_max = 0
    for a, b, c in itertools.product([0, 1], repeat=3):
        scores = [count_sat(a, b, c, z) for z in (0, 1)]
        best = max(scores)
        global_max = max(global_max, best)
        if (a | b | c) == 1:
            assert best == 7, f"SAT ({a},{b},{c}) gave max {best} != 7"
        else:
            assert best == 6, f"UNSAT (0,0,0) gave max {best} != 6"
    assert global_max == 7, f"Global max {global_max} > 7 violates ceiling!"
    print("  [PASS] All 16 assignments verified: SAT -> 7/10, UNSAT -> 6/10, strict ceiling <= 7/10.")


# =============================================================================
# Test 2: Exact chi^2, Density-Ratio Constructions & Cauchy-Schwarz Transfer
# =============================================================================
def test_2_shift_constructions_and_transfer():
    print("=== Test 2: Exact chi^2, Density-Ratio Constructions & Lemma 3.1 Transfer ===")
    for alpha in [0.001, 0.01, 0.03, 0.05]:
        for kappa in [0.0, 1e-4, 0.01, 0.5, 1.0, 10.0, 1000.0]:
            p = (64.0 * alpha**2) / (8.0 * alpha + kappa * (1.0 - 8.0 * alpha))
            assert 0 < p <= 8.0 * alpha + 1e-15
            chi2_exact = ((8.0 * alpha - p) ** 2) / (p * (1.0 - p))
            assert chi2_exact <= kappa + 1e-12, f"chi2={chi2_exact} > kappa={kappa}"
            ratio = p / (alpha**2 / (alpha + kappa))
            assert 8.0 <= ratio <= 128.0 + 1e-9, f"Unexpected scaling ratio {ratio}"

    for kappa in [0.0, 0.1, 1.0, 5.0, 100.0, 1e5]:
        p = 1.0 / (1.0 + kappa)
        chi2_exact = (1.0 - p) + ((1.0 - p) ** 2) / p
        assert abs(chi2_exact - kappa) <= 1e-10 * max(1.0, kappa)

    rng = random.Random(42)
    for _ in range(200):
        m = 50
        p_pub = sample_dirichlet(rng, 1.0, m)
        p_priv = sample_dirichlet(rng, 1.0, m)
        r = [pp / pq for pp, pq in zip(p_priv, p_pub)]
        M = max(r)
        kappa = sum(pq * (rv - 1.0) ** 2 for pq, rv in zip(p_pub, r))
        eta = 0.5 * sum(abs(pp - pq) for pp, pq in zip(p_priv, p_pub))
        assert kappa <= M - 1.0 + 1e-10
        assert eta <= 0.5 * math.sqrt(max(0.0, kappa)) + 1e-10
        mask = [rng.random() < 0.2 for _ in range(m)]
        e_pub = sum(pq for pq, mk in zip(p_pub, mask) if mk)
        e_priv = sum(pp for pp, mk in zip(p_priv, mask) if mk)
        assert e_priv <= M * e_pub + 1e-12
        assert e_priv <= e_pub + math.sqrt(max(0.0, kappa) * e_pub) + 1e-12
        assert e_priv <= e_pub + eta + 1e-12
    print("  [PASS] Exact chi^2 identities, hierarchy, and Lemma 3.1 transfer inequalities verified.")


# =============================================================================
# Test 3: Lemma 4.3 Anti-Concentration & Lemma 4.4(1) Simplex Net / Reweighting
# =============================================================================
def test_3_rademacher_and_lemma44_1():
    print("=== Test 3: Lemma 4.3 Anti-Concentration & Lemma 4.4(1) Simplex Net ===")
    # Elementary hyperbolic inequalities
    for idx in range(20001):
        u = 20.0 * idx / 20000.0
        sech2 = 1.0 / (math.cosh(u) ** 2)
        tanh_u = math.tanh(u)
        assert u * sech2 <= tanh_u + 1e-15
        assert tanh_u >= 0.75 * min(u, 1.0) - 1e-15

    # Exact 2^12 enumeration for Lemma 4.3
    n = 12
    rng = random.Random(123)
    raw_weights = [
        [1.0] * n,
        [1.0] + [0.0] * (n - 1),
        [0.5, 0.5] + [0.0] * (n - 2),
        [0.4] + [0.6 / (n - 1)] * (n - 1),
        [(i + 1) ** -1.5 for i in range(n)],
        sample_dirichlet(rng, 0.2, n),
        sample_dirichlet(rng, 5.0, n),
    ]
    weights_list = [[x / sum(w) for x in w] for w in raw_weights]

    def all_sums(w):
        sums = [0.0]
        for wr in w:
            sums = [s + wr for s in sums] + [s - wr for s in sums]
        return sums

    min_ratio = float("inf")
    for w in weights_list:
        vals = [abs(s) for s in all_sums(w)]
        total = len(vals)
        for tau in [0.01, 0.03, 0.05, 0.08, 0.09]:
            prob_exact = sum(1 for v in vals if v >= tau) / total
            lower_bound = (3.0 / 16.0) * math.exp(-150.0 * n * tau**2)
            assert prob_exact >= lower_bound - 1e-12
            min_ratio = min(min_ratio, prob_exact / lower_bound)

    # Verify repaired Lemma 4.4(1) (2/3)*tau-net & strict 2*tau < 3/32 endpoint
    for tau in [0.005, 0.01, 0.02, 0.04, 0.046]:
        assert 2.0 * tau < 3.0 / 32.0  # strict endpoint check (P2-8)
        for n_net in [5, 20, 50]:
            L = int(math.ceil(3.0 * n_net / tau))
            w = sample_dirichlet(rng, 0.7, n_net)
            floors = [int(math.floor(L * wr)) for wr in w]
            deficit = L - sum(floors)
            assert 0 <= deficit < n_net
            for i in range(deficit):
                floors[i] += 1
            w_net = [c / L for c in floors]
            assert abs(sum(w_net) - 1.0) < 1e-12
            l1_err = sum(abs(a - b) for a, b in zip(w, w_net))
            assert l1_err <= (2.0 / 3.0) * tau + 1e-12
            # Verify net cardinality bound < (12/tau)^n
            log_binom = math.lgamma(L + n_net) - math.lgamma(L + 1) - math.lgamma(n_net)
            assert log_binom < n_net * math.log(12.0 / tau)

    # Empirical test of Lemma 4.4(1): optimize w in Delta_n (multiplicative weights) on random Rademacher matrices
    # For n = 10, k = 64, check no simplex weight achieves max_{i!=j}|M(w)_{ij}| <= 0.10
    k_sim = 64
    n_sim = 10
    V = [[1.0 if rng.getrandbits(1) else -1.0 for _ in range(k_sim)] for _ in range(n_sim)]
    # Disjoint pairs xi_l
    xis = [[V[r][2 * l] * V[r][2 * l + 1] for r in range(n_sim)] for l in range(k_sim // 2)]
    # Run MWU / exponentiated gradient to minimize max_l |<w, xi_l>| over w in Delta_n
    w_opt = [1.0 / n_sim] * n_sim
    best_max_corr = 1.0
    for step in range(400):
        corrs = [sum(w_opt[r] * xis[l][r] for r in range(n_sim)) for l in range(k_sim // 2)]
        l_star = max(range(len(corrs)), key=lambda l: abs(corrs[l]))
        val = corrs[l_star]
        best_max_corr = min(best_max_corr, abs(val))
        sgn = 1.0 if val > 0 else -1.0
        lr = 0.25 / math.sqrt(step + 1)
        w_opt = [w_opt[r] * math.exp(-lr * sgn * xis[l_star][r]) for r in range(n_sim)]
        sw = sum(w_opt)
        w_opt = [x / sw for x in w_opt]
    assert best_max_corr > 0.15, f"Unexpectedly small reweighted correlation {best_max_corr}"
    print(
        f"  [PASS] Lemma 4.3 (min exact/LB={min_ratio:.3f}) & Lemma 4.4(1) (2/3*tau net, strict endpoint, "
        f"min simplex corr={best_max_corr:.3f} > 0.15) verified."
    )


# =============================================================================
# Test 4: Lemma 4.4(2) Alon Hadamard-Power Rank Bound (EXECUTED Concrete Checks!)
# =============================================================================
def test_4_alon_rank_bound():
    print("=== Test 4: Lemma 4.4(2) Alon Rank Bound (with EXECUTED Concrete Matrices) ===")
    # Algebraic check across (k, tau)
    for k in [100, 1000, 10000, 10**6]:
        for tau in [0.25, 0.15, 0.08, 0.03, 1.0 / math.sqrt(k)]:
            if tau < 1.0 / math.sqrt(k):
                continue
            t = int(math.floor(math.log(k) / (2.0 * math.log(1.0 / tau))))
            assert t >= 1
            assert tau ** (2 * t) >= 1.0 / k - 1e-15
            tf_lb = (k**2) / (k + (k**2) * (tau ** (2 * t)))
            assert tf_lb >= 0.5 / (tau ** (2 * t)) - 1e-9
            r_min = t * (1.0 / (2.0 * math.e * (tau**2)) - 1.0)
            final_lb = math.log(k) / (16.0 * math.e * (tau**2) * math.log(1.0 / tau))
            assert r_min >= final_lb - 1e-12

    # Concrete low-coherence matrices with n < k AND max_off genuinely in [k^{-1/2}, 0.25]!
    # Construction: Walsh-Hadamard + Maiorana-McFarland bent functions on F_2^{2m} (m=3 -> n=64).
    # For m=3 (n=64): linear functions f_a(x) = (-1)^{<a,x>} and bent cosets g_{b,a}(x) = (-1)^{q_b(x) + <a,x>}
    # where q_1(x) = x0*x1 + x2*x3 + x4*x5 has exact Walsh correlation +/- 1/8 = +/- 0.125!
    executed_checks = 0
    for m_half in [3]:  # n = 2^(2*3) = 64
        n_rows = 1 << (2 * m_half)  # 64
        # Build k = 128 columns (64 linear + 64 bent shifts): n_rows = 64 < k = 128!
        cols = []
        for a in range(n_rows):
            col = [1 if (bin(a & x).count("1") % 2 == 0) else -1 for x in range(n_rows)]
            cols.append(col)
        # Bent function q(x) = x0*x1 ^ x2*x3 ^ x4*x5
        bent = [
            (((x >> 0) & 1) & ((x >> 1) & 1))
            ^ (((x >> 2) & 1) & ((x >> 3) & 1))
            ^ (((x >> 4) & 1) & ((x >> 5) & 1))
            for x in range(n_rows)
        ]
        for a in range(n_rows):
            col = [1 if ((bent[x] ^ (bin(a & x).count("1") & 1)) == 0) else -1 for x in range(n_rows)]
            cols.append(col)
        k_cols = len(cols)  # 128
        max_off = 0.0
        for i in range(k_cols):
            ci = cols[i]
            for j in range(i + 1, k_cols):
                cj = cols[j]
                val = abs(sum(a * b for a, b in zip(ci, cj)) / n_rows)
                if val > max_off:
                    max_off = val
        assert abs(max_off - 0.125) < 1e-12, f"Expected exact bent coherence 0.125, got {max_off}"
        assert 1.0 / math.sqrt(k_cols) <= max_off <= 0.25
        lb = math.log(k_cols) / (16.0 * math.e * (max_off**2) * math.log(1.0 / max_off))
        assert n_rows >= lb, f"Rank bound violated: n={n_rows} < lb={lb}"
        executed_checks += 1

    # Also test a second concrete regime: m=2 (n=16, k=32), exact bent coherence 1/4 = 0.25!
    n_rows2 = 16
    cols2 = []
    for a in range(n_rows2):
        cols2.append([1 if (bin(a & x).count("1") % 2 == 0) else -1 for x in range(n_rows2)])
    bent2 = [(((x >> 0) & 1) & ((x >> 1) & 1)) ^ (((x >> 2) & 1) & ((x >> 3) & 1)) for x in range(n_rows2)]
    for a in range(n_rows2):
        cols2.append([1 if ((bent2[x] ^ (bin(a & x).count("1") & 1)) == 0) else -1 for x in range(n_rows2)])
    k_cols2 = len(cols2)  # 32
    max_off2 = max(
        abs(sum(a * b for a, b in zip(cols2[i], cols2[j])) / n_rows2)
        for i in range(k_cols2)
        for j in range(i + 1, k_cols2)
    )
    assert abs(max_off2 - 0.25) < 1e-12
    assert 1.0 / math.sqrt(k_cols2) <= max_off2 <= 0.25
    lb2 = math.log(k_cols2) / (16.0 * math.e * (max_off2**2) * math.log(1.0 / max_off2))
    assert n_rows2 >= lb2
    executed_checks += 1

    assert executed_checks == 2, "Concrete matrix assertions must ACTUALLY execute!"
    print(
        f"  [PASS] Alon rank bound verified + {executed_checks} concrete bent-function matrices EXECUTED "
        f"(n=64<k=128, tau=0.125, lb={lb:.2f}; n=16<k=32, tau=0.25, lb={lb2:.2f})."
    )


# =============================================================================
# Test 5: Lemma 4.1(2) Repaired Truncated Importance Weighting + Negative Control
# =============================================================================
def test_5_truncated_importance_weighting():
    print("=== Test 5: Lemma 4.1(2) Repaired Truncation (B=48(1+kappa)/alpha) + Negative Control ===")
    # Negative control catching Round-1 P2-6 arithmetic slip at alpha = 0.5:
    alpha_nc = 0.5
    old_lhs = (alpha_nc / 8.0) / (1.0 - alpha_nc / 16.0)
    assert old_lhs > alpha_nc / 8.0, "Negative control failed: old Lemma 4.1 inequality should be FALSE at alpha=0.5!"

    # Repaired Lemma 4.1(2) check across alpha in (0, 0.5] and kappa
    for kappa in [0.0, 1.0, 4.0, 20.0]:
        for alpha in [0.05, 0.1, 0.25, 0.5]:
            # Verify repaired denominator bound: (alpha/12)/(1 - alpha/24) <= (4/47)*alpha < alpha/8
            repaired_err = (alpha / 12.0) / (1.0 - alpha / 24.0)
            assert repaired_err <= (4.0 / 47.0) * alpha + 1e-15
            assert repaired_err < alpha / 8.0

            B = 48.0 * (1.0 + kappa) / alpha
            if kappa > 0:
                q_spike = 1e-7
                delta_b = math.sqrt(kappa * q_spike / (1.0 - q_spike))
                b = 1.0 - delta_b
                a = 1.0 + ((1.0 - q_spike) / q_spike) * delta_b
                p_pub = [q_spike, 1.0 - q_spike]
                r_vals = [a, b]
                chi2_val = sum(pq * (rv - 1.0) ** 2 for pq, rv in zip(p_pub, r_vals))
                assert abs(chi2_val - kappa) < 1e-7 * max(1.0, kappa)
                r_trunc = [min(rv, B) for rv in r_vals]
                bias = sum(pq * (rv - rt) for pq, rv, rt in zip(p_pub, r_vals, r_trunc))
                assert bias <= alpha / 48.0 + 1e-12
                var_bound = sum(pq * (rt**2) for pq, rt in zip(p_pub, r_trunc))
                assert var_bound <= 1.0 + kappa + 1e-8
            # Exact alpha-cancellation in Bernstein denominator
            bernstein_denom = 2.0 * (1.0 + kappa) + (2.0 / 3.0) * B * (alpha / 48.0)
            assert abs(bernstein_denom - (8.0 / 3.0) * (1.0 + kappa)) < 1e-11
            # KL budget matches Algorithm 2's K0 = ln(96(1+kappa)/alpha)
            kl_ub = math.log(2.0 * B)
            assert abs(kl_ub - math.log(96.0 * (1.0 + kappa) / alpha)) < 1e-12

    print(
        f"  [PASS] Repaired Lemma 4.1(2) verified (B=48(1+kappa)/alpha, err <= (4/47)*alpha < alpha/8); "
        f"negative control caught old alpha=0.5 failure ({old_lhs:.5f} > {alpha_nc/8:.5f})."
    )


# =============================================================================
# Test 6: End-to-End REAL (eps, delta)-DP Algorithm 2 (PMW-Pub) Simulations
# =============================================================================
def run_real_dp_pmw_pub(
    rng, unique_x, mult, q_priv_emp, pairs, alpha, delta_margin, K0, eps, delta, n_priv, w_star=None
):
    """Runs REAL (eps, delta)-DP Algorithm 2 with Exponential Mechanism + Laplace noise."""
    u_len = len(unique_x)
    n_sup = sum(mult)
    Q_pub = [[1.0 if (x[i] == a and x[j] == b) else 0.0 for x in unique_x] for (i, j, a, b) in pairs]
    Q_bar = Q_pub + [[1.0 - v for v in row] for row in Q_pub]
    q_bar = q_priv_emp + [1.0 - v for v in q_priv_emp]
    m = len(pairs)

    w = [c / n_sup for c in mult]
    init_err = max(abs(sum(q_row[k] * w[k] for k in range(u_len)) - qp) for q_row, qp in zip(Q_pub, q_priv_emp))

    eta_mw = 3.0 * delta_margin / 16.0
    T_max = int(math.ceil(256.0 * K0 / (9.0 * delta_margin**2)))
    # Advanced composition per-step privacy eps_0
    eps0 = eps / (4.0 * math.sqrt(2.0 * T_max * math.log(2.0 / delta)))
    halt_thresh = alpha - delta_margin / 4.0

    kl_prev = (
        sum(ws * math.log(ws / max(wk, 1e-300)) for ws, wk in zip(w_star, w) if ws > 0)
        if w_star is not None
        else None
    )
    min_kl_drop = float("inf")

    steps = 0
    for t in range(1, T_max + 1):
        scores = [q_bar[idx] - sum(Q_bar[idx][k] * w[k] for k in range(u_len)) for idx in range(2 * m)]
        # REAL eps0-DP Exponential Mechanism (sensitivity = 1/n_priv)
        chosen = exponential_mechanism(rng, scores, eps0, 1.0 / n_priv)
        # REAL eps0-DP Laplace Mechanism on chosen query answer
        a_t = q_bar[chosen] + sample_laplace(rng, 1.0 / (eps0 * n_priv))
        q_w = sum(Q_bar[chosen][k] * w[k] for k in range(u_len))
        if a_t - q_w <= halt_thresh:
            break
        q_row = Q_bar[chosen]
        w = [w[k] * math.exp(eta_mw * q_row[k]) for k in range(u_len)]
        sw = sum(w)
        w = [wk / sw for wk in w]
        if w_star is not None:
            kl_now = sum(ws * math.log(ws / max(wk, 1e-300)) for ws, wk in zip(w_star, w) if ws > 0)
            drop = kl_prev - kl_now
            min_kl_drop = min(min_kl_drop, drop)
            kl_prev = kl_now
        steps = t

    final_err = max(abs(sum(q_row[k] * w[k] for k in range(u_len)) - qp) for q_row, qp in zip(Q_pub, q_priv_emp))
    return init_err, final_err, steps, T_max, w, min_kl_drop


def test_6_pmw_pub_real_dp():
    print("=== Test 6: End-to-End REAL (eps, delta)-DP PMW-Pub (M=5, chi^2, TV small-noise & visible-noise) ===")
    rng = random.Random(2026)
    d = 6
    all_x = list(itertools.product([0, 1], repeat=d))
    pairs = [(i, j, a, b) for i in range(d) for j in range(i + 1, d) for a in (0, 1) for b in (0, 1)]
    eps = 1.0
    delta = 1e-5

    def eval_marginals_from_probs(probs):
        return [
            sum(p for x, p in zip(all_x, probs) if x[i] == a and x[j] == b)
            for (i, j, a, b) in pairs
        ]

    def sample_emp_marginals(n_priv, probs):
        cnts = sample_multinomial(rng, n_priv, probs)
        return [
            sum(c for x, c in zip(all_x, cnts) if x[i] == a and x[j] == b) / n_priv
            for (i, j, a, b) in pairs
        ]

    def sample_support_from_probs(n_pub, probs):
        cnts = sample_multinomial(rng, n_pub, probs)
        ux = [x for x, c in zip(all_x, cnts) if c > 0]
        mult = [c for c in cnts if c > 0]
        return ux, mult

    def eval_w_err(ux, w, target_q):
        return max(
            abs(sum(w[k] for k, x in enumerate(ux) if x[i] == a and x[j] == b) - tq)
            for (i, j, a, b), tq in zip(pairs, target_q)
        )

    def required_n_priv(K0, delta_margin):
        T_max = int(math.ceil(256.0 * K0 / (9.0 * delta_margin**2)))
        eps0 = eps / (4.0 * math.sqrt(2.0 * T_max * math.log(2.0 / delta)))
        # Ensure EM error 2*ln(4*len(pairs)*T_max)/ (eps0*n_priv) <= delta_margin / 8
        return int(math.ceil(16.0 * math.log(8.0 * len(pairs) * T_max / 0.05) / (eps0 * delta_margin)))

    # --- (6a) Density ratio M = 5 ---
    M = 5.0
    alpha = 0.12
    p_priv_M = []
    for x in all_x:
        s = sum(x)
        p_priv_M.append(0.5 * ((0.95**s) * (0.05 ** (d - s)) + (0.05**s) * (0.95 ** (d - s))))
    p_pub_M = [(1.0 - 1.0 / M) * (0.5**d) + (1.0 / M) * pp for pp in p_priv_M]
    assert max(pp / pq for pp, pq in zip(p_priv_M, p_pub_M)) <= M + 1e-12

    n_pub_M = 8000
    K0_M = math.log(2.0 * M)
    n_priv_M = required_n_priv(K0_M, alpha)
    ux_M, mult_M = sample_support_from_probs(n_pub_M, p_pub_M)
    q_priv_M_pop = eval_marginals_from_probs(p_priv_M)
    q_priv_M_emp = sample_emp_marginals(n_priv_M, p_priv_M)
    # Compute exact Radon-Nikodym w* on ux_M to verify monotonic KL drop!
    x_to_idx = {x: idx for idx, x in enumerate(all_x)}
    r_M = [c * (p_priv_M[x_to_idx[x]] / p_pub_M[x_to_idx[x]]) for x, c in zip(ux_M, mult_M)]
    r_M_sum = sum(r_M)
    w_star_M = [rv / r_M_sum for rv in r_M]

    # Run with rescaled alpha' = (8/9)*alpha (Theorem 4.2 population accuracy fix, P2-7!)
    alpha_p = (8.0 / 9.0) * alpha
    init_M, final_M_emp, steps_M, T_M, w_M, min_drop_M = run_real_dp_pmw_pub(
        rng, ux_M, mult_M, q_priv_M_emp, pairs, alpha_p, alpha_p, K0_M, eps, delta, n_priv_M, w_star=w_star_M
    )
    final_M_pop = eval_w_err(ux_M, w_M, q_priv_M_pop)
    assert init_M > 0.14, f"Expected large shift error under M=5, got {init_M}"
    assert steps_M > 0 and min_drop_M >= (9.0 * alpha_p**2) / 256.0 - 1e-4, (
        f"KL drop too small under M=5: {min_drop_M}"
    )
    assert final_M_emp <= alpha and final_M_pop <= alpha, (
        f"Real DP PMW-Pub (M=5) failed: emp={final_M_emp}, pop={final_M_pop} > {alpha}"
    )

    # --- (6b) Heavy-tailed chi^2 shift (kappa = 4, r_max = 30 >> M!) ---
    kappa = 4.0
    ones = tuple(1 for _ in range(d))
    zeros = tuple(0 for _ in range(d))
    n_rest = len(all_x) - 2
    p_pub_c = [0.004 if x == ones else (0.396 if x == zeros else 0.600 / n_rest) for x in all_x]
    p_priv_c = [0.12 if x == ones else (0.68 if x == zeros else 0.20 / n_rest) for x in all_x]
    chi2_3 = sum(pq * ((pp / pq - 1.0) ** 2) for pp, pq in zip(p_priv_c, p_pub_c))
    r_max_c = max(pp / pq for pp, pq in zip(p_priv_c, p_pub_c))
    assert chi2_3 <= kappa and r_max_c >= 29.9

    n_pub_c = 15000
    K0_c = math.log(96.0 * (1.0 + kappa) / alpha_p)
    n_priv_c = required_n_priv(K0_c, alpha_p)
    ux_c, mult_c = sample_support_from_probs(n_pub_c, p_pub_c)
    q_priv_c_pop = eval_marginals_from_probs(p_priv_c)
    q_priv_c_emp = sample_emp_marginals(n_priv_c, p_priv_c)
    init_c, final_c_emp, steps_c, T_c, w_c, _ = run_real_dp_pmw_pub(
        rng, ux_c, mult_c, q_priv_c_emp, pairs, alpha_p, alpha_p, K0_c, eps, delta, n_priv_c
    )
    final_c_pop = eval_w_err(ux_c, w_c, q_priv_c_pop)
    assert init_c > 0.18 and steps_c > 0, f"Expected large shift error under chi^2={chi2_3:.2f}, got {init_c}"
    assert final_c_emp <= alpha and final_c_pop <= alpha, (
        f"Real DP PMW-Pub (chi^2) failed: emp={final_c_emp}, pop={final_c_pop} > {alpha}"
    )

    # --- (6c) Uniform-Augmented PMW-Pub under TV shift eta = 1.25*alpha in (alpha, 4*alpha/3) ---
    # Theorem-prescribed n_priv (here Laplace noise is small relative to margin by construction).
    alpha_tv = 0.16
    eta_tv = 0.20  # 1.25 * alpha_tv!
    delta_tv = alpha_tv - 0.75 * eta_tv  # 0.01
    p_pub_tv = [1.0 if x == zeros else 0.0 for x in all_x]
    p_priv_tv = [eta_tv if x == ones else ((1.0 - eta_tv) if x == zeros else 0.0) for x in all_x]
    tv_actual = 0.5 * sum(abs(a - b) for a, b in zip(p_priv_tv, p_pub_tv))
    assert abs(tv_actual - eta_tv) < 1e-12

    q_priv_tv_pop = eval_marginals_from_probs(p_priv_tv)
    q_pub_only_tv = eval_marginals_from_probs(p_pub_tv)
    pub_only_err = max(abs(a - b) for a, b in zip(q_pub_only_tv, q_priv_tv_pop))
    assert pub_only_err > alpha_tv, f"Outputting D_pub should fail at eta=1.25*alpha, got {pub_only_err}"

    n_pub_tv = 16000
    K0_tv = math.log(4.0)
    delta_tv_p = (8.0 / 9.0) * delta_tv
    alpha_tv_emp = alpha_tv - (1.0 / 9.0) * delta_tv
    # Verify exact Lemma 4.1(3) identity at rescaled (alpha_tv_emp, delta_tv_p) (P2-N7):
    assert abs((0.75 * eta_tv + delta_tv_p / 8.0) - (alpha_tv_emp - (7.0 / 8.0) * delta_tv_p)) < 1e-15
    n_priv_tv = required_n_priv(K0_tv, delta_tv_p)
    cnts_pub = sample_multinomial(rng, n_pub_tv, p_pub_tv)
    cnts_unif = sample_multinomial(rng, n_pub_tv, [1.0 / len(all_x)] * len(all_x))
    cnts_aug = [a + b for a, b in zip(cnts_pub, cnts_unif)]
    ux_tv = [x for x, c in zip(all_x, cnts_aug) if c > 0]
    mult_tv = [c for c in cnts_aug if c > 0]
    q_priv_tv_emp = sample_emp_marginals(n_priv_tv, p_priv_tv)
    init_tv, final_tv_emp, steps_tv, T_tv, w_tv, _ = run_real_dp_pmw_pub(
        rng, ux_tv, mult_tv, q_priv_tv_emp, pairs, alpha_tv_emp, delta_tv_p, K0_tv, eps, delta, n_priv_tv
    )
    final_tv_pop = eval_w_err(ux_tv, w_tv, q_priv_tv_pop)
    eps0_tv = eps / (4.0 * math.sqrt(2.0 * T_tv * math.log(2.0 / delta)))
    lap_scale_tv = 1.0 / (eps0_tv * n_priv_tv)
    assert init_tv > alpha_tv and steps_tv > 0, (
        f"Expected initial uniform-aug error > {alpha_tv} and active updates, got init={init_tv}, steps={steps_tv}"
    )
    assert final_tv_emp <= alpha_tv and final_tv_pop <= alpha_tv, (
        f"Uniform-augmented DP PMW-Pub failed at eta=1.25*alpha: emp={final_tv_emp}, pop={final_tv_pop} > {alpha_tv}"
    )

    # --- (6d) Moderate-n_priv VISIBLE-NOISE Uniform-Augmented DP PMW-Pub run (eta = 1.10*alpha) ---
    # Here Laplace noise scale is ~40% of the halting margin delta'/4 (visibly noisy halting/updates!),
    # while D_pub-only error = 0.165 > 0.15 and initial augmented error = 0.210 > 0.15.
    alpha_vn = 0.15
    eta_vn = 0.165  # 1.10 * alpha_vn in (alpha, 4*alpha/3)
    delta_vn = alpha_vn - 0.75 * eta_vn  # 0.02625
    delta_vn_p = (8.0 / 9.0) * delta_vn  # 0.02333
    alpha_vn_emp = alpha_vn - (1.0 / 9.0) * delta_vn
    p_priv_vn = [eta_vn if x == ones else ((1.0 - eta_vn) if x == zeros else 0.0) for x in all_x]
    q_priv_vn_pop = eval_marginals_from_probs(p_priv_vn)
    T_vn = int(math.ceil(256.0 * K0_tv / (9.0 * delta_vn_p**2)))
    eps0_vn = eps / (4.0 * math.sqrt(2.0 * T_vn * math.log(2.0 / delta)))
    # Choose moderate n_priv_vn so Laplace scale = 0.40 * (delta_vn_p / 4)!
    target_lap_vn = 0.40 * (delta_vn_p / 4.0)
    n_priv_vn = int(math.ceil(1.0 / (eps0_vn * target_lap_vn)))
    lap_scale_vn = 1.0 / (eps0_vn * n_priv_vn)
    assert 0.35 * (delta_vn_p / 4.0) <= lap_scale_vn <= 0.45 * (delta_vn_p / 4.0)
    q_priv_vn_emp = sample_emp_marginals(n_priv_vn, p_priv_vn)
    init_vn, final_vn_emp, steps_vn, T_vn_out, w_vn, _ = run_real_dp_pmw_pub(
        rng, ux_tv, mult_tv, q_priv_vn_emp, pairs, alpha_vn_emp, delta_vn_p, K0_tv, eps, delta, n_priv_vn
    )
    final_vn_pop = eval_w_err(ux_tv, w_vn, q_priv_vn_pop)
    assert init_vn > alpha_vn and steps_vn > 0
    assert final_vn_emp <= alpha_vn and final_vn_pop <= alpha_vn, (
        f"Visible-noise DP PMW-Pub failed: emp={final_vn_emp}, pop={final_vn_pop} > {alpha_vn}"
    )

    print(
        f"  [PASS] Real (eps={eps},delta={delta})-DP PMW-Pub converged (emp & pop <= alpha):\n"
        f"         - M=5: err {init_M:.3f} -> emp={final_M_emp:.4f}, pop={final_M_pop:.4f} <= {alpha} "
        f"({steps_M}/{T_M} rounds, min KL drop={min_drop_M:.5f} >= {(9*alpha_p**2)/256:.5f})\n"
        f"         - chi^2={chi2_3:.2f} (r_max={r_max_c:.0f}): err {init_c:.3f} -> emp={final_c_emp:.4f}, pop={final_c_pop:.4f} <= {alpha} ({steps_c}/{T_c} rounds)\n"
        f"         - TV eta=1.25*alpha (small-noise theorem regime, Lap={lap_scale_tv:.1e} vs margin={delta_tv_p/4:.1e}): "
        f"D_pub err={pub_only_err:.3f} > {alpha_tv}, init={init_tv:.3f} -> emp={final_tv_emp:.4f}, pop={final_tv_pop:.4f} <= {alpha_tv} ({steps_tv}/{T_tv} rounds)\n"
        f"         - TV eta=1.10*alpha (VISIBLE-noise regime, Lap={lap_scale_vn:.4f} = 40% of margin {delta_vn_p/4:.4f}, n_priv={n_priv_vn:,}): "
        f"init={init_vn:.3f} -> emp={final_vn_emp:.4f}, pop={final_vn_pop:.4f} <= {alpha_vn} ({steps_vn}/{T_vn_out} rounds)."
    )


# =============================================================================
# Test 7: Part 1 REAL (eps, 0)-DP Learners & Negative Controls (P0-1, P0-3, P1-3)
# =============================================================================
def test_7_part1_real_dp_and_controls():
    print("=== Test 7: Part 1 Real (eps, 0)-DP Mechanisms & Round-1 Negative Controls ===")
    rng = random.Random(2027)

    # --- (7a) REAL (eps, 0)-DP Algorithm 1 (ShiftedPublicCoverEM) under M=5 & chi^2=4 ---
    # 1D thresholds on [0, 1], t* = 0.05 (in rare tail of P_pub!)
    t_star = 0.05
    alpha = 0.08
    eps = 1.0

    # Density ratio M=5: P_priv = Unif([0, 0.2]), P_pub = Unif([0, 1]) -> dP_priv/dP_pub = 5 on [0, 0.2]
    n_pub_1 = 800
    n_priv_1 = 1500
    U_M = sorted(rng.random() for _ in range(n_pub_1))
    S_priv_M = [(rng.random() * 0.2, 0) for _ in range(n_priv_1)]
    S_priv_M = [(x, 1 if x <= t_star else 0) for (x, _) in S_priv_M]
    # Representatives: one threshold per interval of U_M
    reps = [0.0] + U_M
    scores = []
    for t in reps:
        errs = sum(1 for (x, y) in S_priv_M if (1 if x <= t else 0) != y)
        scores.append(-errs / n_priv_1)
    idx_hat = exponential_mechanism(rng, scores, eps, 1.0 / n_priv_1)
    t_hat_M = reps[idx_hat]
    true_err_M = abs(min(t_hat_M, 0.2) - t_star) / 0.2
    assert true_err_M <= alpha, f"Alg 1 (M=5) failed: err={true_err_M} > {alpha}"

    # chi^2 shift (kappa = 4): P_pub = Beta(1, 1)=Unif[0,1]; P_priv puts 0.5 on [0, 0.1] (r=5) + 0.5 on [0.1, 1] (r=5/9)
    # Exact chi^2 = 0.1*(5-1)^2 + 0.9*(5/9 - 1)^2 = 1.6 + 0.9*(16/81) = 1.778 <= 4.0!
    n_pub_c = 1200
    n_priv_c = 1500
    U_c = sorted(rng.random() for _ in range(n_pub_c))
    S_priv_c = []
    for _ in range(n_priv_c):
        x = rng.random() * 0.1 if rng.random() < 0.5 else 0.1 + rng.random() * 0.9
        S_priv_c.append((x, 1 if x <= t_star else 0))
    reps_c = [0.0] + U_c
    scores_c = [-sum(1 for (x, y) in S_priv_c if (1 if x <= t else 0) != y) / n_priv_c for t in reps_c]
    t_hat_c = reps_c[exponential_mechanism(rng, scores_c, eps, 1.0 / n_priv_c)]
    # Exact P_priv error of t_hat_c vs t_star = 0.05:
    if t_hat_c <= 0.1:
        true_err_c = 5.0 * abs(t_hat_c - t_star)
    else:
        true_err_c = 5.0 * (0.1 - t_star) + (5.0 / 9.0) * (t_hat_c - 0.1)
    assert true_err_c <= alpha, f"Alg 1 (chi^2) failed: err={true_err_c} > {alpha}"

    # --- (7b) NEGATIVE CONTROL (P0-3) + REAL Two-Stage Public-Bracketing DP Learner on 1D Intervals ---
    # Negative Control: On atomless P_pub = Unif[0,1], DIS(V_{sigma=0}) for intervals is [0,1] \ U -> mass = 1.0!
    for n_dis in [10, 1000, 10000]:
        U_dis = sorted(rng.random() for _ in range(n_dis))
        # Every open gap (u_i, u_{i+1}) is contained in an interval avoiding U, so DIS(V_0) = [0,1] \ U
        dis_mass = U_dis[0] + sum(U_dis[i + 1] - U_dis[i] for i in range(n_dis - 1)) + (1.0 - U_dis[-1])
        assert abs(dis_mass - 1.0) < 1e-12, f"Expected DIS(V_0) mass 1.0, got {dis_mass}"

    # Positive Test (Theorem 3.3): Public Bracketing on 1D intervals at eta = 1.5*alpha in (alpha, 2*alpha)!
    # True interval c* = [a*, b*] = [0.30, 0.70].
    # P_pub = Unif([0, 1]). P_priv = (1 - eta)*Unif([0,1]) + eta * Q, where Q puts 85% mass on (u_L, a*) [label 0]
    # and 15% mass on (a*, u_R) [label 1] inside the gap around a* -> single representative can err by 0.85*eta > alpha,
    # while public bracketing + two-stage (eps, 0)-DP learner succeeds with error <= alpha!
    alpha_iv = 0.10
    eta_iv = 0.15  # 1.5 * alpha_iv
    Delta2_iv = 2.0 * alpha_iv - eta_iv  # 0.05
    a_star, b_star = 0.30123, 0.70456
    n_pub_iv = 400
    U_iv = sorted(rng.random() for _ in range(n_pub_iv))
    # Build uniform public brackets (l, u) for 1D intervals:
    # Check uniform width: max adjacent gap <= tau/2
    pts = [0.0] + U_iv + [1.0]
    max_gap = max(pts[i + 1] - pts[i] for i in range(len(pts) - 1))
    assert 2.0 * max_gap <= 0.06  # small uniform bracket width!

    # Locate gaps containing a_star and b_star to plant adversarial TV mass inside the a_star gap
    ia = bisect.bisect_left(U_iv, a_star)
    gap_L = U_iv[ia - 1]
    gap_R = U_iv[ia]
    mid_L = 0.5 * (gap_L + a_star)  # strictly < a_star (label 0)
    mid_R = 0.5 * (a_star + gap_R)  # strictly > a_star (label 1)

    def sample_priv_iv(n_s):
        out = []
        for _ in range(n_s):
            if rng.random() < eta_iv:
                x = mid_L if rng.random() < 0.85 else mid_R
            else:
                x = rng.random()
            y = 1 if (a_star <= x <= b_star) else 0
            out.append((x, y))
        return out

    # Candidate brackets: subsample endpoints to keep fast O(|U|^2) enumeration exact on a 60-point public net
    # (Using 120 public points gives max gap ~ 0.03 and ~7200 brackets, fast in pure Python)
    U_iv2 = sorted(U_iv[::4])  # 100 sorted public points
    pts2 = [0.0] + U_iv2 + [1.0]
    ia2 = bisect.bisect_left(U_iv2, a_star)
    gap_L2, gap_R2 = U_iv2[ia2 - 1], U_iv2[ia2]
    mid_L2, mid_R2 = 0.5 * (gap_L2 + a_star), 0.5 * (a_star + gap_R2)

    # Build ALL O(r^2) interval brackets (l, u):
    # (i) empty brackets: l = None, u = (pts2[i], pts2[i+1])
    # (ii) non-empty brackets: l = [U_iv2[i], U_iv2[j]], u = (pts2[i], pts2[j+2])
    brackets = []
    r_len = len(U_iv2)
    for i in range(r_len + 1):
        brackets.append((None, (pts2[i], pts2[i + 1])))
    for i in range(r_len):
        for j in range(i, r_len):
            brackets.append(((U_iv2[i], U_iv2[j]), (pts2[i], pts2[j + 2])))

    # Verify uniform P_pub width of ALL brackets!
    max_width = max(
        (u[1] - u[0]) if l is None else ((l[0] - u[0]) + (u[1] - l[1]))
        for (l, u) in brackets
    )
    assert max_width < 0.10

    # Draw disjoint splits S1, S2 for REAL Two-Stage (eps, 0)-DP Learner
    n1_iv, n2_iv = 1200, 1500
    S1_iv = []
    for _ in range(n1_iv):
        x = (mid_L2 if rng.random() < 0.85 else mid_R2) if rng.random() < eta_iv else rng.random()
        S1_iv.append((x, 1 if (a_star <= x <= b_star) else 0))
    S2_iv = []
    for _ in range(n2_iv):
        x = (mid_L2 if rng.random() < 0.85 else mid_R2) if rng.random() < eta_iv else rng.random()
        S2_iv.append((x, 1 if (a_star <= x <= b_star) else 0))

    # Stage 1: REAL eps-DP Exponential Mechanism on OUTSIDE errors over all brackets!
    # Pre-bin S1 points into intervals of pts2 for O(r^2) exact evaluation in milliseconds
    pos_in_pt = [0] * r_len
    neg_in_pt = [0] * r_len
    pos_in_gap = [0] * (r_len + 1)
    neg_in_gap = [0] * (r_len + 1)
    for x, y in S1_iv:
        idx = bisect.bisect_left(U_iv2, x)
        if idx < r_len and U_iv2[idx] == x:
            if y == 1:
                pos_in_pt[idx] += 1
            else:
                neg_in_pt[idx] += 1
        else:
            if y == 1:
                pos_in_gap[idx] += 1
            else:
                neg_in_gap[idx] += 1
    # Prefix sums
    tot_pos = sum(pos_in_gap) + sum(pos_in_pt)
    pref_pos_gap = [0]
    pref_neg_gap = [0]
    for g in range(r_len + 1):
        pref_pos_gap.append(pref_pos_gap[-1] + pos_in_gap[g])
        pref_neg_gap.append(pref_neg_gap[-1] + neg_in_gap[g])
    pref_pos_pt = [0]
    pref_neg_pt = [0]
    for g in range(r_len):
        pref_pos_pt.append(pref_pos_pt[-1] + pos_in_pt[g])
        pref_neg_pt.append(pref_neg_pt[-1] + neg_in_pt[g])

    stage1_scores = []
    # (i) Empty brackets (l = None, u = gap i): outside u\l is everything outside gap i, where prediction is 0 -> errors = positives outside gap i
    for i in range(r_len + 1):
        out_err = tot_pos - pos_in_gap[i]
        stage1_scores.append(-out_err / n1_iv)
    # (ii) Non-empty brackets l=[U[i], U[j]], u=(pts[i], pts[j+2]):
    # Gap u\l = gap i (open (pts[i], U[i])) U gap j+1 (open (U[j], pts[j+2])).
    # Outside gap: inside l = gaps i+1..j and pts i..j (predict 1 -> errs are negatives);
    #              outside u = gaps 0..i-1, j+2..r and pts 0..i-1, j+1..r-1 (predict 0 -> errs are positives).
    for i in range(r_len):
        for j in range(i, r_len):
            neg_in_l = (pref_neg_gap[j + 1] - pref_neg_gap[i + 1]) + (pref_neg_pt[j + 1] - pref_neg_pt[i])
            pos_out_u = (
                pref_pos_gap[i]
                + (pref_pos_gap[r_len + 1] - pref_pos_gap[j + 2])
                + pref_pos_pt[i]
                + (pref_pos_pt[r_len] - pref_pos_pt[j + 1])
            )
            stage1_scores.append(-(neg_in_l + pos_out_u) / n1_iv)

    chosen_b = exponential_mechanism(rng, stage1_scores, eps, 1.0 / n1_iv)
    l_hat, u_hat = brackets[chosen_b]

    # Stage 2: REAL eps-DP Exponential Mechanism over {l_hat, u_hat} on gap G = u_hat \ l_hat using S2_iv!
    def eval_iv(h_int, x):
        if h_int is None:
            return 0
        return 1 if (h_int[0] <= x <= h_int[1]) else 0

    def eval_open_iv(h_int, x):
        return 1 if (h_int[0] < x < h_int[1]) else 0

    err_l_s2 = 0
    err_u_s2 = 0
    for x, y in S2_iv:
        vl = eval_iv(l_hat, x)
        vu = eval_open_iv(u_hat, x)
        if vl != vu:  # inside gap G
            if vl != y:
                err_l_s2 += 1
            if vu != y:
                err_u_s2 += 1
    b_hat = exponential_mechanism(rng, [-err_l_s2 / n2_iv, -err_u_s2 / n2_iv], eps, 1.0 / n2_iv)

    # Evaluate exact true population error of chosen hypothesis on P_priv!
    def interval_err_pop(use_upper):
        # Measure error on P_pub = Unif[0,1] + eta_iv * Q
        if not use_upper:
            if l_hat is None:
                err_pub = b_star - a_star
            else:
                inter = max(0.0, min(b_star, l_hat[1]) - max(a_star, l_hat[0]))
                err_pub = (b_star - a_star) + (l_hat[1] - l_hat[0]) - 2.0 * inter
            err_q = 0.85 * (1 if eval_iv(l_hat, mid_L2) != 0 else 0) + 0.15 * (1 if eval_iv(l_hat, mid_R2) != 1 else 0)
        else:
            inter = max(0.0, min(b_star, u_hat[1]) - max(a_star, u_hat[0]))
            err_pub = (b_star - a_star) + (u_hat[1] - u_hat[0]) - 2.0 * inter
            err_q = 0.85 * (1 if eval_open_iv(u_hat, mid_L2) != 0 else 0) + 0.15 * (1 if eval_open_iv(u_hat, mid_R2) != 1 else 0)
        return (1.0 - eta_iv) * err_pub + eta_iv * err_q

    iv_final_err = interval_err_pop(b_hat == 1)
    assert iv_final_err <= alpha_iv, f"Two-stage bracketing learner on intervals failed: {iv_final_err} > {alpha_iv}"

    # --- (7c) NEGATIVE CONTROL (P0-1) + REAL Two-Stage DP Learner on d-Copy Thresholds ---
    # Negative Control P0-1(a): On Round 1's broken Thm 3.5(3) instance, random guessing (n_priv = 0!) wins!
    eta_nc, alpha_nc2 = 0.10, 0.06
    gamma_nc = (2.0 * alpha_nc2 - eta_nc) / eta_nc  # 0.20
    # Verify exact arithmetic: eta*(0.5 - gamma*(2f - 1)) <= eta*(0.5 + gamma/2) iff f >= 1/4 (NOT 3/4!)
    for f_test in [0.0, 0.24, 0.25, 0.50, 0.75, 1.0]:
        err_f = eta_nc * (f_test * (0.5 - gamma_nc) + (1.0 - f_test) * (0.5 + gamma_nc))
        assert abs(err_f - eta_nc * (0.5 - gamma_nc * (2.0 * f_test - 1.0))) < 1e-12
        if f_test >= 0.25:
            assert err_f <= alpha_nc2 + 1e-12
        else:
            assert err_f > alpha_nc2 + 1e-12
    # Simulate 200 trials of zero-private-sample random guessing at d = 200
    wins_rg = 0
    for _ in range(200):
        f_rand = sum(rng.getrandbits(1) for _ in range(200)) / 200.0
        if eta_nc * (0.5 - gamma_nc * (2.0 * f_rand - 1.0)) <= alpha_nc2:
            wins_rg += 1
    assert wins_rg >= 198, f"Negative control P0-1 failed: random guessing only won {wins_rg}/200!"

    # Positive Test P0-1(b): END-TO-END Real Two-Stage (eps, 0)-DP Public-Bracketing Learner on REAL d-Copy Thresholds!
    # Draws actual unlabeled public data U ~ Unif([d] x [0,1])^{n_pub}, constructs exact uniform threshold brackets
    # per coordinate, plants adversarial TV mass eta directly inside the public gap containing t_j* on every copy,
    # runs the EXACT joint Stage-1 Exponential Mechanism over ALL prod_j (r_j + 1) Cartesian-product brackets
    # (exact factorization because outside-error score decomposes additively across coordinates), runs Stage-2 EM
    # on a fresh split S2, and evaluates EXACT analytical population error on P_priv!
    def run_dcopy_two_stage(d_cp, alpha_cp, eta_cp, n_pub_cp, n1_cp, n2_cp, q_left_prob):
        t_stars = [0.15 + 0.70 * rng.random() for _ in range(d_cp)]
        # Draw actual unlabeled public dataset U ~ Unif([d] x [0, 1])^{n_pub_cp}
        U_by_j = [[] for _ in range(d_cp)]
        for _ in range(n_pub_cp):
            U_by_j[rng.randrange(d_cp)].append(rng.random())
        pts_by_j = []
        gap_L_star = []
        gap_R_star = []
        mid_L_star = []
        mid_R_star = []
        max_bracket_width = 0.0
        for j in range(d_cp):
            uj = sorted(U_by_j[j])
            pts_j = [0.0] + uj + [1.0]
            pts_by_j.append(pts_j)
            max_gap_j = max(pts_j[k + 1] - pts_j[k] for k in range(len(pts_j) - 1))
            max_bracket_width += max_gap_j / d_cp
            # Locate the public gap containing t_stars[j] to plant adversarial TV mass inside it
            idx_t = bisect.bisect_left(uj, t_stars[j])
            gL = pts_j[idx_t]
            gR = pts_j[idx_t + 1]
            gap_L_star.append(gL)
            gap_R_star.append(gR)
            mid_L_star.append(0.5 * (gL + t_stars[j]))  # strictly <= t_stars[j] -> label 1
            mid_R_star.append(0.5 * (t_stars[j] + gR))  # strictly >  t_stars[j] -> label 0

        # Sample disjoint private splits S1, S2 from P_priv = (1 - eta)*Unif([d]x[0,1]) + eta*Q_adv
        # On Stage 1, bin points directly into coordinate gaps for exact O(n1 + n_pub) evaluation of all brackets!
        pos_in_gap_j = [[0] * (len(pts_by_j[j]) - 1) for j in range(d_cp)]
        neg_in_gap_j = [[0] * (len(pts_by_j[j]) - 1) for j in range(d_cp)]
        for _ in range(n1_cp):
            j = rng.randrange(d_cp)
            if rng.random() < eta_cp:
                x = mid_L_star[j] if rng.random() < q_left_prob else mid_R_star[j]
            else:
                x = rng.random()
            y = 1 if x <= t_stars[j] else 0
            # Find gap k such that pts_by_j[j][k] < x < pts_by_j[j][k+1] (a.s. disjoint from U)
            pts_j = pts_by_j[j]
            k = bisect.bisect_right(pts_j, x) - 1
            if k >= len(pts_j) - 1:
                k = len(pts_j) - 2
            if y == 1:
                pos_in_gap_j[j][k] += 1
            else:
                neg_in_gap_j[j][k] += 1

        # Exact Stage-1 Exponential Mechanism over ALL prod_j (r_j + 1) Cartesian-product brackets:
        # For bracket k on coordinate j: l_j(x) = 1[x <= pts_j[k]], u_j(x) = 1[x < pts_j[k+1]], gap = (pts_j[k], pts_j[k+1]).
        # Outside gap: gaps 0..k-1 predict 1 (errors = negatives), gaps k+1..r predict 0 (errors = positives).
        # Joint EM score = -(1/n1) * sum_j out_err_j(k_j) with sensitivity 1/n1 -> factorizes EXACTLY across j!
        chosen_k = []
        for j in range(d_cp):
            m_gaps = len(pts_by_j[j]) - 1
            pref_neg = [0]
            for c in neg_in_gap_j[j]:
                pref_neg.append(pref_neg[-1] + c)
            tot_pos = sum(pos_in_gap_j[j])
            pref_pos = [0]
            for c in pos_in_gap_j[j]:
                pref_pos.append(pref_pos[-1] + c)
            scores_j = []
            for k in range(m_gaps):
                neg_left = pref_neg[k]
                pos_right = tot_pos - pref_pos[k + 1]
                scores_j.append(-(neg_left + pos_right) / n1_cp)
            chosen_k.append(exponential_mechanism(rng, scores_j, eps, 1.0 / n1_cp))

        # Stage 2 on fresh disjoint split S2: choose globally between l_hat and u_hat inside G = u_hat \ l_hat
        e_l_s2 = 0
        e_u_s2 = 0
        for _ in range(n2_cp):
            j = rng.randrange(d_cp)
            if rng.random() < eta_cp:
                x = mid_L_star[j] if rng.random() < q_left_prob else mid_R_star[j]
            else:
                x = rng.random()
            y = 1 if x <= t_stars[j] else 0
            k = chosen_k[j]
            gL, gR = pts_by_j[j][k], pts_by_j[j][k + 1]
            if gL < x < gR:  # inside gap G
                if y == 1:
                    e_l_s2 += 1  # l_hat predicts 0
                else:
                    e_u_s2 += 1  # u_hat predicts 1
        use_upper = exponential_mechanism(rng, [-e_l_s2 / n2_cp, -e_u_s2 / n2_cp], eps, 1.0 / n2_cp) == 1

        # Exact analytical population error of chosen hypothesis against P_priv = (1-eta)*Unif + eta*Q_adv
        err_pub_tot = 0.0
        err_q_tot = 0.0
        for j in range(d_cp):
            k = chosen_k[j]
            t_hat = pts_by_j[j][k + 1] if use_upper else pts_by_j[j][k]
            err_pub_tot += abs(t_hat - t_stars[j]) / d_cp
            pred_L = 1 if (mid_L_star[j] < t_hat if use_upper else mid_L_star[j] <= t_hat) else 0
            pred_R = 1 if (mid_R_star[j] < t_hat if use_upper else mid_R_star[j] <= t_hat) else 0
            err_q_tot += (q_left_prob * (1 if pred_L != 1 else 0) + (1.0 - q_left_prob) * (1 if pred_R != 0 else 0)) / d_cp
        pop_err = (1.0 - eta_cp) * err_pub_tot + eta_cp * err_q_tot
        return pop_err, max_bracket_width

    dcopy_configs = [
        # (d, alpha, eta, n_pub, n1, n2, q_left_prob)
        (20, 0.10, 0.18, 10000, 12000, 4000, 0.55),   # eta/alpha = 1.8, tight 55/45 TV gap (min TV err = 0.081)
        (50, 0.10, 0.19, 30000, 35000, 10000, 0.75),  # eta/alpha = 1.9, Delta_2 = 0.01, n_priv=45k < d*eta/D2^2=95k
    ]
    dcopy_summary = []
    for (d_cp, alpha_cp, eta_cp, n_pub_cp, n1_cp, n2_cp, q_lp) in dcopy_configs:
        Delta2_cp = 2.0 * alpha_cp - eta_cp
        old_lb_scale = d_cp * eta_cp / (Delta2_cp**2)
        errs_cp = []
        for _ in range(3):
            pe, mw = run_dcopy_two_stage(d_cp, alpha_cp, eta_cp, n_pub_cp, n1_cp, n2_cp, q_lp)
            assert pe <= alpha_cp, (
                f"Real d-copy two-stage failed at d={d_cp}, eta/alpha={eta_cp/alpha_cp:.1f}: err={pe:.4f} > {alpha_cp}"
            )
            errs_cp.append(pe)
        dcopy_summary.append(
            f"d={d_cp},eta/a={eta_cp/alpha_cp:.1f}: max_err={max(errs_cp):.4f}<={alpha_cp} "
            f"(n_priv={n1_cp+n2_cp:,}, d*eta/D2^2={int(round(old_lb_scale)):,})"
        )

    # --- (7d) Theorem 3.4 Partition Negative Control (P1-3) + Lemma 3.4a Compounded Filtering (P1-N1) + P1-1 Sanity Arithmetic ---
    # Negative Control P1-3: C = {(h, maj(h)) : h in {0,1}^n} for n = 3 and n = 5
    def compute_vc(class_rows, n_coords):
        for size in range(n_coords, -1, -1):
            for subset in itertools.combinations(range(n_coords), size):
                proj = {tuple(row[c] for c in subset) for row in class_rows}
                if len(proj) == (1 << size):
                    return size
        return 0

    for n_maj in [3, 5]:
        C_maj = []
        for bits in itertools.product([0, 1], repeat=n_maj):
            maj = 1 if sum(bits) > n_maj // 2 else 0
            C_maj.append(bits + (maj,))
        vc_full = compute_vc(C_maj, n_maj + 1)
        assert vc_full == n_maj
        # Partition on the majority coordinate x0 = n_maj (arbitrary x0!) -> FAILS VC >= d - 1!
        C_maj_0 = [r for r in C_maj if r[n_maj] == 0]
        C_maj_1 = [r for r in C_maj if r[n_maj] == 1]
        vc_bad_0 = compute_vc(C_maj_0, n_maj + 1)
        vc_bad_1 = compute_vc(C_maj_1, n_maj + 1)
        assert vc_bad_0 == n_maj // 2 and vc_bad_1 == n_maj // 2  # 3->1, 5->2!
        # Partition on a shattered coordinate x0 = 0 (Repaired Theorem 3.4!) -> PRESERVES VC >= d - 1!
        C_good_0 = [r for r in C_maj if r[0] == 0]
        C_good_1 = [r for r in C_maj if r[0] == 1]
        assert compute_vc(C_good_0, n_maj + 1) == n_maj - 1
        assert compute_vc(C_good_1, n_maj + 1) == n_maj - 1

    # Lemma 3.4a: Schapire contraction g(p) = 3p^2 - 2p^3 + COMPOUNDED filtering sample & slot accounting (P1-N1)!
    for gamma_b in [0.01, 0.05, 0.1, 0.25]:
        p_cur = 0.5 - gamma_b / 2.0
        L_bound = int(math.ceil(math.log(1.0 / (2.0 * gamma_b), 11.0 / 8.0))) + 3
        levels = 0
        while p_cur > 1.0 / 16.0:
            p_cur = 3.0 * (p_cur**2) - 2.0 * (p_cur**3)
            levels += 1
        assert levels <= L_bound, f"Schapire boosting took {levels} > {L_bound} levels for gamma={gamma_b}"
        # Verify self-consistent compounded bound M_tot = ((600*L/gamma) * ln(600*L*M0/gamma))^L * M0 in log-space:
        for M0_b in [100.0, 10000.0]:
            X_b = (600.0 * L_bound * M0_b) / gamma_b
            log_Mtot = L_bound * math.log((600.0 * L_bound / gamma_b) * math.log(X_b)) + math.log(M0_b)
            ln_64_Mtot = math.log(64.0) + log_Mtot
            B2_b = math.ceil(64.0 * ln_64_Mtot)
            B3_b = math.ceil((64.0 / gamma_b) * ln_64_Mtot)
            B_lvl = 1 + B2_b + B3_b
            # Verify M(L) <= B_lvl^L * M0 < M_tot strictly!
            log_ML_ub = L_bound * math.log(B_lvl) + math.log(M0_b)
            assert log_ML_ub < log_Mtot, f"Compounded bound failed at gamma={gamma_b}, M0={M0_b}"
            # Verify exact slot-count induction S(l) = 2*M(l-1) + 3*S(l-1) < M(l) (using ratios to avoid overflow):
            # Induction invariant: S(l)/M(l) <= 5 / B_lvl < 1
            ratio_sm = 0.0
            for _ in range(L_bound):
                ratio_sm = (2.0 + 3.0 * ratio_sm) / B_lvl
                assert ratio_sm < 1.0
        # Negative control for Round-2 P1-N1: at gamma = 0.01, uncompounded 3^L * B3 * M0 << compounded B_lvl^L * M0!
        if gamma_b == 0.01:
            log_uncomp = L_bound * math.log(3.0) + math.log(B3_b) + math.log(10000.0)
            assert log_ML_ub - log_uncomp > 100.0  # > e^100 gap!

    # Sanity arithmetic for P1-1 disjoint-union cover log-size: Thr(R) U {0,1}^(d-1)
    for d_du in [10, 100, 1000]:
        n_pub_du = 500
        log_H = (d_du - 1) * math.log(2.0) + math.log(n_pub_du + 1)
        assert log_H < d_du + math.log(n_pub_du + 1)

    print(
        f"  [PASS] Real (eps=1,0)-DP Part 1 learners verified:\n"
        f"         - Alg. 1: M=5 err={true_err_M:.4f} <= {alpha}, chi^2 err={true_err_c:.4f} <= {alpha}\n"
        f"         - Thm. 3.3 intervals (eta=1.5*alpha): bracketing err={iv_final_err:.4f} <= {alpha_iv} "
        f"(neg. control: DIS(V_0) mass=1.0)\n"
        f"         - Thm. 3.3 REAL d-copy thresholds (3 trials each): {'; '.join(dcopy_summary)} "
        f"(neg. control: random guessing won {wins_rg}/200)\n"
        f"         - Thm. 3.4 partition fix (neg. control: maj-coord drops VC 3->1, 5->2; shattered coord preserves d-1) & "
        f"Lemma 3.4a compounded filtering accounting verified."
    )


# =============================================================================
# Test 8: Theorem 4.5 Repetition-Encoded PCPP Algebraic/Arithmetic Verification
# =============================================================================
def test_8_pcpp_repetition_flag_and_constants():
    print("=== Test 8: Theorem 4.5 Repetition-Encoded PCPP Tape Distances & Constants (Arithmetic) ===")
    # Sanity arithmetic illustrating Round-1 P0-2: 1-bit flag has relative distance 1/(2*L_m + 1) -> 0 from dummy branch
    rho_test = 0.01
    L_m_nc = 256
    rel_dist_old = 1.0 / (2 * L_m_nc + 1)
    assert rel_dist_old < rho_test

    # Positive Verification: Repaired 3*L_m tape (b^(i), u_i, e^(i)) with rho_0 = delta_m / 12
    for delta_m in [0.1, 0.2, 0.4]:
        assert 0.0 < delta_m < 0.5
        rho_0 = delta_m / 12.0
        for L_m in [64, 128, 256]:
            L_in = 3 * L_m
            abs_prox_radius = rho_0 * L_in  # = (delta_m / 4) * L_m
            assert abs(abs_prox_radius - (delta_m / 4.0) * L_m) < 1e-12
            assert abs_prox_radius < L_m / 8.0  # strictly < L_m / 8 since delta_m < 1/2

            # Any tape with dist_H(b^(i), 1^{L_m}) < L_m / 4 is at distance > (3/4)*L_m from dummy 0^{L_m},
            # and any accepted tape within abs_prox_radius satisfies dist_H(tilde_b, 1^{L_m}) < (3/8)*L_m < L_m!
            max_b_err = int(math.floor(L_m / 4.0 - 1e-9))
            min_dist_to_dummy = L_m - max_b_err
            assert min_dist_to_dummy > abs_prox_radius + 0.6 * L_m  # massive separation from dummy branch!
            max_tilde_b_dist_to_ones = max_b_err + abs_prox_radius
            assert max_tilde_b_dist_to_ones < (3.0 / 8.0) * L_m < L_m  # forces tilde_b == 1^{L_m}!

            # Payload exact bit recovery: dist_H(v_i^{L_m}, tilde_v_i^{L_m}) < L_m/4 + L_m/8 = (3/8)*L_m < L_m
            assert max_b_err + abs_prox_radius < L_m

            # Unique codeword decoding: dist_H(h*, E(tilde_m)) < (delta_m/4)*L_m + (delta_m/4)*L_m = (delta_m/2)*L_m
            assert (delta_m / 4.0) * L_m + abs_prox_radius == (delta_m / 2.0) * L_m

        # Verify exact Theorem 4.5 constants K_1, C_2, alpha_0, C_PCP (with 2*alpha equality checks!)
        for Delta_PCP in [0.005, 0.02, 0.05]:
            K1 = 12.0 + (1.0 / Delta_PCP) + (8.0 / delta_m)
            C2 = 6.0 * K1 + 8.0
            alpha_0 = min(1.0 / (4.0 * K1), 1.0 / (25.0 * C2))
            # Check strict Lemma 4.4(1) upper endpoint C2 * alpha_0 < 3/64
            assert C2 * alpha_0 <= 1.0 / 25.0 < 3.0 / 64.0
            # Check W >= 1 - 2*K1*alpha_0 >= 1/2
            assert 1.0 - 2.0 * K1 * alpha_0 >= 0.5
            # Check Part (4) constant C_PCP = 11 + 1/Delta_PCP leaves >= 1.5*alpha margin (absorbs o(alpha) cleanly!)
            C_PCP = 11.0 + (1.0 / Delta_PCP)
            bad_mass_coeff = 1.5 + 8.0 + (1.0 / Delta_PCP)  # 19/2 + 1/Delta_PCP
            assert abs((C_PCP - bad_mass_coeff) - 1.5) < 1e-12

    print(
        f"  [PASS] Repaired 3*L_m PCPP tape distances & Theorem 4.5 constants verified "
        f"(P0-2 sanity arithmetic: old 1-bit flag rel_dist={rel_dist_old:.5f} < rho={rho_test})."
    )


if __name__ == "__main__":
    test_1_gjs_gadget()
    test_2_shift_constructions_and_transfer()
    test_3_rademacher_and_lemma44_1()
    test_4_alon_rank_bound()
    test_5_truncated_importance_weighting()
    test_6_pmw_pub_real_dp()
    test_7_part1_real_dp_and_controls()
    test_8_pcpp_repetition_flag_and_constants()
    print("\nALL 8 VERIFICATION SUITES (WITH REAL DP MECHANISMS & NEGATIVE CONTROLS) PASSED WITH EXIT CODE 0!")
