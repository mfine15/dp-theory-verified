#!/usr/bin/env python3
"""
Pure-stdlib numerical verification suite for Open Problem #29
(Adaptive DP-OPE / Proper Online Classification & Companion OCO Results).

Zero external dependencies (uses only Python standard library: heapq, math, random, sys).
Scope of verification:
  1. Lemma 1.1: exact Beta(alpha, alpha) Stein identity & weight bound (numerical quadrature).
  2. Lemma 1.2: exact Beta(alpha, alpha) tail lower bound across dense (alpha, r) grid.
  3. Lemma 1.3 & Theorem 1 / Corollary 1.1 constants: 2,000 random (eps, delta)-DP discrete
     distribution pairs, Kaas-Buhrman median bound, Chernoff tail, Step-4 constants, and
     scaling comparison vs. Li-Ye (2610.29575, Thm 1.3).
  4. Theorem 1 empirical simulations + non-private negative controls:
     (a) multi-seed Private MWU in strictly-positive LB regimes vs. non-private FTL violating
         the Step-3 privacy fingerprinting inequality;
     (b) causal 5-epoch non-private FTL achieving actual regret strictly below Theorem 1's LB.
  5. Theorem 2 & Proposition 3: exact Littlestone tree shattering check for the hypercube
     class and doubling-epoch sum check.
  6. Proposition 4 (BN-OGD proof of KMS+21 rate) & Corollary 4.1 (Blocked Noisy Hedge):
     exact 3-case constant checks, multi-seed adaptive non-smooth simulation, Gaussian MGF
     inequality check, and small-N adaptive DP-OPE simulation.
  7. Proposition 5a & Theorem 5b: scaled Beta(2,2) Stein identity & 1/32 oblivious lower
     bound, FTPL Gamma/2D-embedding bound, exact binary-tree level-1 node covariance for odd
     and even blocks, analytical constants & Factor-1 derivative sign, all-eta adaptive attacks
     (unpadded and padded Binary Tree + FTRL, including large-eta regimes), and explicit
     negative controls (random +/-1 signs and g=0 both fail the dyadic lower bound).
"""

import heapq
import math
import random
import sys


def simpson_integrate(fn, a, b, n=2000):
    """Composite Simpson's rule with even n subintervals."""
    assert n % 2 == 0 and n >= 2
    h = (b - a) / n
    total = fn(a) + fn(b)
    for k in range(1, n):
        x = a + k * h
        total += (4.0 if k % 2 == 1 else 2.0) * fn(x)
    return total * (h / 3.0)


def log_beta(a, b):
    return math.lgamma(a) + math.lgamma(b) - math.lgamma(a + b)


def beta_func(a, b):
    return math.exp(log_beta(a, b))


def std_normal_pdf(x):
    return math.exp(-0.5 * x * x) / math.sqrt(2.0 * math.pi)


def std_normal_cdf(x):
    return 0.5 * (1.0 + math.erf(x / math.sqrt(2.0)))


def binom_cdf(k_max, n, p):
    """Exact Binomial(n, p) CDF up to k_max using log-space terms."""
    total = 0.0
    lp = math.log(p)
    lq = math.log(1.0 - p)
    ln_fact = math.lgamma(n + 1)
    for k in range(0, min(k_max, n) + 1):
        log_prob = ln_fact - math.lgamma(k + 1) - math.lgamma(n - k + 1) + k * lp + (n - k) * lq
        total += math.exp(log_prob)
    return total


def check_1_lemma_1_1_beta_stein():
    """Verify Lemma 1.1 (Compactly-supported Beta(alpha, alpha) Stein Identity)."""
    print("[1/7] Checking Lemma 1.1: Exact Beta(alpha, alpha) Stein Identity...")
    Delta = 0.25
    T = 6
    outcomes = []
    for mask in range(1 << T):
        bits = [(mask >> j) & 1 for j in range(T)]
        outcomes.append((bits, sum(bits)))

    test_funcs = {
        "threshold": [1.0 if s <= 2 else 0.0 for _, s in outcomes],
        "nonlinear": [math.sin(0.7 * s) + 0.3 * b[0] * b[3] for b, s in outcomes],
        "weighted": [math.exp(-0.4 * s) * (1.0 + b[1] - 0.5 * b[5]) for b, s in outcomes],
    }

    for alpha in [2.0, 3.5, 10.0, 40.0]:
        Z_alpha = beta_func(0.5, alpha)

        max_w = 0.0
        for idx in range(2001):
            u = -1.0 + 2.0 * idx / 2000.0
            p = 0.5 - Delta * u
            w = (Delta * Delta * (1.0 - u * u)) / (2.0 * alpha * p * (1.0 - p))
            assert w >= -1e-15, f"Negative weight for alpha={alpha}"
            if w > max_w:
                max_w = w
        assert max_w <= 1.0 / (6.0 * alpha) + 1e-15, f"Weight bound violated for alpha={alpha}"

        for name, f_vals in test_funcs.items():
            f_by_s = [0.0] * (T + 1)
            for (_, s), fv in zip(outcomes, f_vals):
                f_by_s[s] += fv

            def lhs_fn(u):
                p = 0.5 - Delta * u
                q = 1.0 - p
                g_u = 0.0
                for s in range(T + 1):
                    g_u += f_by_s[s] * (p**s) * (q ** (T - s))
                dens = ((1.0 - u * u) ** (alpha - 1.0)) / Z_alpha
                return (0.5 - p) * g_u * dens

            def rhs_fn(u):
                p = 0.5 - Delta * u
                q = 1.0 - p
                w_u = (Delta * Delta * (1.0 - u * u)) / (2.0 * alpha * p * q)
                inner = 0.0
                for s in range(T + 1):
                    inner += f_by_s[s] * (T * p - s) * (p**s) * (q ** (T - s))
                dens = ((1.0 - u * u) ** (alpha - 1.0)) / Z_alpha
                return w_u * inner * dens

            lhs = simpson_integrate(lhs_fn, -1.0, 1.0, n=1200)
            rhs = simpson_integrate(rhs_fn, -1.0, 1.0, n=1200)
            err = abs(lhs - rhs)
            assert err < 1e-10, f"Stein identity failed for alpha={alpha}, f={name}: err={err}"

    print("  PASS: Beta(alpha, alpha) Stein identity & weight bound verified to < 1e-10.")


def check_2_lemma_1_2_tail_bound():
    """Verify Lemma 1.2: Pr_{u ~ pi_alpha}[u >= r] >= (1/16) * exp(-3 * alpha * r^2)."""
    print("[2/7] Checking Lemma 1.2: Exact Beta(alpha, alpha) Tail Lower Bound...")
    for i in range(1, 5001):
        x = 0.5 * i / 5000.0
        assert -math.log(1.0 - x) <= 1.4 * x, f"-ln(1-x) <= 1.4x failed at x={x}"

    alphas = [2.0, 2.5, 3.0, 5.0, 10.0, 25.0, 50.0, 100.0, 500.0]
    min_ratio = float("inf")
    for alpha in alphas:
        Z_alpha = beta_func(0.5, alpha)
        assert Z_alpha < 2.51 / math.sqrt(alpha), f"Z_alpha bound failed at alpha={alpha}"

        def dens(u):
            return ((1.0 - u * u) ** (alpha - 1.0)) / Z_alpha

        for j in range(0, 51):
            r = 0.5 * j / 50.0
            exact_prob = simpson_integrate(dens, r, 1.0, n=400)
            lb_prob = (1.0 / 16.0) * math.exp(-3.0 * alpha * r * r)
            ratio = exact_prob / lb_prob
            if ratio < min_ratio:
                min_ratio = ratio
            assert exact_prob >= lb_prob, f"Tail bound violated at alpha={alpha}, r={r}"

    print(f"  PASS: Tail lower bound holds everywhere (min exact/LB ratio = {min_ratio:.4f} >= 1.0).")


def check_3_lemma_1_3_and_theorem_1_constants():
    """Stress-test Lemma 1.3 on 2,000 random valid DP pairs, verify constants & Li-Ye comparison."""
    print("[3/7] Checking Lemma 1.3 (2,000 random DP pairs), Theorem 1 & Corollary 1.1 constants...")
    # 1. Kaas-Buhrman binomial median bound
    for T in [1, 2, 5, 16, 64, 100, 257]:
        for j in range(21):
            p = 0.25 + 0.5 * j / 20.0
            cdf = binom_cdf(math.ceil(T * p), T, p)
            assert cdf >= 0.5 - 1e-12, f"Binomial median bound failed at T={T}, p={p}: cdf={cdf}"

    # 2. Chernoff failure expectation: T * exp(-T/4) <= 1 for T >= 64
    for T in [64, 65, 100, 1000, 100000]:
        assert T * math.exp(-T / 4.0) <= 1.0, f"T*exp(-T/4) > 1 at T={T}"

    # 3. Exact Step-4 constants
    c_signal = 1.0 / (4.0 * math.sqrt(3.0))
    c_priv = 1.0 / (6.0 * math.sqrt(6.0))
    c_diff = c_signal - c_priv
    assert c_signal > 0.1443
    assert c_priv < 0.0681
    assert c_diff > 0.0762
    assert c_diff / math.sqrt(24.0) > 0.0155
    assert c_diff / math.sqrt(2.0) > 0.0538

    # 4. Random stress test of Lemma 1.3 over 2,000 valid (eps, delta)-indistinguishable pairs
    rng = random.Random(202603)
    max_ratio = 0.0
    for trial in range(2000):
        eps = rng.uniform(1e-3, 1.0)
        delta = 0.0 if trial % 5 == 0 else 10.0 ** rng.uniform(-5.0, -1.0)
        M = rng.uniform(1.0, 50.0)
        k_pts = rng.randint(2, 8)
        # Construct zero-mean distribution P' on [-M, M]
        pts = sorted([rng.uniform(-M, M) for _ in range(k_pts)])
        raw = [rng.random() + 0.05 for _ in range(k_pts)]
        s_raw = sum(raw)
        q_probs = [w / s_raw for w in raw]
        mean_q = sum(x * p for x, p in zip(pts, q_probs))
        # Shift points to enforce E[Z'] = 0 and rescale to [-M, M]
        pts = [x - mean_q for x in pts]
        max_abs = max(abs(x) for x in pts)
        if max_abs > 1e-12:
            scale = rng.uniform(0.1, 1.0) * M / max_abs
            pts = [x * scale for x in pts]
        ez2 = sum(x * x * p for x, p in zip(pts, q_probs))
        # Build a maximal upward-tilted (eps, delta)-indistinguishable distribution P for Z:
        # Greedily push mass upward from smallest points to largest points (and to +M) within DP constraints.
        ext_pts = pts + [M]
        ext_q = q_probs + [0.0]
        p_probs = list(ext_q)
        # Start from minimum allowed mass on negative points (e^{-eps} q_i) and push to largest points
        e_pos = math.exp(eps)
        e_neg = math.exp(-eps)
        # First apply pure multiplicative tilt respecting e^{-eps} q <= p <= e^{eps} q
        lo = [e_neg * q for q in ext_q]
        hi = [e_pos * q for q in ext_q]
        p_probs = list(lo)
        rem = 1.0 - sum(p_probs)
        for idx in range(len(ext_pts) - 1, -1, -1):
            add = min(rem, hi[idx] - p_probs[idx])
            p_probs[idx] += add
            rem -= add
        # Then shift mass from lowest points to +M while respecting BOTH tv_fwd <= delta and tv_bwd <= delta
        fwd_rem = delta
        bwd_rem = delta
        for idx in range(len(ext_pts) - 1):
            # Reducing p_i below e^{-eps} q_i increases tv_bwd by e^eps per unit removed
            free_part = max(0.0, p_probs[idx] - e_neg * ext_q[idx])
            take_free = min(fwd_rem, free_part)
            p_probs[idx] -= take_free
            p_probs[-1] += take_free
            fwd_rem -= take_free
            take_below = min(fwd_rem, p_probs[idx], bwd_rem * e_neg)
            p_probs[idx] -= take_below
            p_probs[-1] += take_below
            fwd_rem -= take_below
            bwd_rem -= take_below * e_pos
        # Verify exact (eps, delta)-indistinguishability:
        # sum_i max(0, p_i - e^eps q_i) <= delta and sum_i max(0, q_i - e^eps p_i) <= delta
        tv_fwd = sum(max(0.0, p - e_pos * q) for p, q in zip(p_probs, ext_q))
        tv_bwd = sum(max(0.0, q - e_pos * p) for p, q in zip(p_probs, ext_q))
        assert tv_fwd <= delta + 1e-12 and tv_bwd <= delta + 1e-12
        ez = sum(x * p for x, p in zip(ext_pts, p_probs))
        bound = 2.0 * eps * math.sqrt(ez2) + 2.0 * delta * M
        assert ez <= bound + 1e-11, f"Lemma 1.3 violated: {ez} > {bound}"
        if bound > 1e-9:
            max_ratio = max(max_ratio, ez / bound)

    # 5. Verify exact Step 3-4 algebraic inequality across 5,000 random (T, N, k, eps) tuples
    for _ in range(5000):
        T = rng.randint(64, 10**7)
        k = rng.choice([1, 2, 4, 8, 16])
        if T < k:
            continue
        N = int(T * (200.0 * (10.0 ** rng.uniform(0.0, 6.0))))
        eps = 10.0 ** rng.uniform(-4.0, 0.0)
        L = math.log(N / (64.0 * T))
        alpha = max(2.0 * L, 24.0 * eps * eps * T / (k * L))
        r = math.sqrt(L / (3.0 * alpha))
        assert r < 0.5
        step3_lb = (T * r / 4.0) - (eps * (T**1.5) / (3.0 * alpha * math.sqrt(k))) - 2.0
        final_lb = min(0.053 * T, 0.0155 * math.sqrt(k * T) * L / eps) - 2.0
        assert step3_lb >= final_lb - 1e-9

    # 6. Compare Theorem 1 gain vs. Li-Ye (2610.29575, Thm 1.3: sqrt(T)/(eps*log T))
    T = 10**6
    N = (64 * T) ** 2
    L = math.log(N / (64 * T))
    eps = 0.05
    our_rate = math.sqrt(T) * L / eps
    li_ye_rate = math.sqrt(T) / (eps * math.log(T))
    gain = our_rate / li_ye_rate
    assert abs(gain - L * math.log(T)) < 1e-6

    print(f"  PASS: Lemma 1.3 (2,000 DP pairs, max ratio = {max_ratio:.4f}), Thm 1/Cor 1.1 constants, and Li-Ye gain (~{gain:.1f}x) verified.")


def check_4_theorem_1_empirical_and_controls():
    """Multi-seed Theorem 1 test in strictly-positive LB regimes + two non-private negative controls."""
    print("[4/7] Testing Theorem 1 (multi-seed private MWU + non-private negative controls)...")

    # Part 4a: T=100, N=20000, strictly positive Theorem 1 LB at EVERY tested eps, 4 seeds
    T = 100
    N = 200 * T
    L = math.log(N / (64 * T))
    delta = 1e-4
    seeds = [2026, 2027, 2028, 2029]

    for eps in [0.05, 0.03, 0.02]:
        alpha = max(2.0 * L, 24.0 * (eps**2) * T / L)
        thm1_lb = min(0.053 * T, 0.0155 * math.sqrt(T) * L / eps) - 2.0
        assert thm1_lb > 1.0, f"Expected strictly positive Thm 1 LB at eps={eps}, got {thm1_lb}"
        step3_signal_ub = eps * (T**1.5) / (3.0 * alpha)

        priv_regs = []
        priv_signals = []
        nonpriv_signals = []

        for sd in seeds:
            rng = random.Random(sd + int(eps * 10000))
            p = [0.5 - 0.25 * (2.0 * rng.betavariate(alpha, alpha) - 1.0) for _ in range(N)]

            # 1) Private MWU (Jain-Thakurta 2014 calibration)
            eta = min(math.sqrt(math.log(N) / T), eps / math.sqrt(8.0 * T * math.log(1.0 / delta)))
            cum_p = [0.0] * N
            burned_p = [False] * N
            loss_p = 0.0
            sig_p = 0.0

            # 2) Non-private FTL (negative control: picks unburned expert with smallest cum loss)
            cum_np = [0.0] * N
            burned_np = [False] * N
            sig_np = 0.0

            for _ in range(T):
                # Private MWU action
                min_c = min(cum_p)
                weights = [math.exp(-eta * (c - min_c)) for c in cum_p]
                r_draw = rng.random() * sum(weights)
                acc = 0.0
                a_p = N - 1
                for i, w in enumerate(weights):
                    acc += w
                    if acc >= r_draw:
                        a_p = i
                        break

                # Non-private FTL action (unburned argmin)
                best_val = 1e18
                a_np = 0
                for i in range(N):
                    if not burned_np[i] and cum_np[i] < best_val:
                        best_val = cum_np[i]
                        a_np = i

                if not burned_p[a_p]:
                    sig_p += 0.5 - p[a_p]
                if not burned_np[a_np]:
                    sig_np += 0.5 - p[a_np]

                # Draw shared X_{t, i} ~ Bern(p_i)
                for i in range(N):
                    x_ti = 1.0 if rng.random() < p[i] else 0.0
                    ell_p = 1.0 if burned_p[i] else x_ti
                    ell_np = 1.0 if burned_np[i] else x_ti
                    if i == a_p:
                        loss_p += ell_p
                    cum_p[i] += ell_p
                    cum_np[i] += ell_np
                burned_p[a_p] = True
                burned_np[a_np] = True

            priv_regs.append(loss_p - min(cum_p))
            priv_signals.append(sig_p)
            nonpriv_signals.append(sig_np)

        mean_priv_reg = sum(priv_regs) / len(priv_regs)
        mean_priv_sig = sum(priv_signals) / len(priv_signals)
        mean_np_sig = sum(nonpriv_signals) / len(nonpriv_signals)
        print(
            f"    eps={eps:4.2f} ({len(seeds)} seeds): priv MWU reg={mean_priv_reg:5.2f} >= LB={thm1_lb:4.2f} | "
            f"Step3 sig: priv={mean_priv_sig:5.2f} <= UB={step3_signal_ub:5.2f} < non-priv FTL={mean_np_sig:5.2f}"
        )
        assert mean_priv_reg >= thm1_lb, "Private MWU mean regret fell below Thm 1 LB"
        assert mean_priv_sig <= step3_signal_ub, "Private MWU exceeded Step-3 DP fingerprinting bound"
        assert mean_np_sig > 2.0 * step3_signal_ub, "Non-private FTL should strongly violate Step-3 DP bound"

    # Part 4b: True causal non-private learner strictly beating Theorem 1's actual regret LB
    #          against the true overall best expert (including burned experts), over 5 seeds.
    T_big = 3000
    N_big = 200 * T_big
    L_big = math.log(N_big / (64 * T_big))
    eps_big = 0.005
    alpha_big = max(2.0 * L_big, 24.0 * eps_big * eps_big * T_big / L_big)
    lb_big = min(0.053 * T_big, 0.0155 * math.sqrt(T_big) * L_big / eps_big) - 2.0
    epochs = [30, 90, 270, 810, 1800]
    assert sum(epochs) == T_big

    np_big_regs = []
    for sd in [701, 702, 703, 704, 705]:
        rng = random.Random(sd)
        p_arr = [0.5 - 0.25 * (2.0 * rng.betavariate(alpha_big, alpha_big) - 1.0) for _ in range(N_big)]
        cum = [0] * N_big
        alive = list(range(N_big))
        learner_loss = 0
        t_start = 0
        for ep_idx, m in enumerate(epochs):
            if ep_idx == 0:
                chosen = alive[:m]
                alive = alive[m:]
            else:
                chosen = heapq.nsmallest(m, alive, key=lambda i: cum[i])
                chosen_set = set(chosen)
                alive = [i for i in alive if i not in chosen_set]
            for r, i in enumerate(chosen):
                # Expert i is unburned for the first r rounds of this epoch, played on round t_start+r,
                # and burned (loss 1/round) for the remaining T_big - (t_start + r + 1) rounds.
                pre_loss = rng.binomialvariate(r, p_arr[i]) if r > 0 else 0
                play_loss = rng.binomialvariate(1, p_arr[i])
                post_burned = T_big - (t_start + r + 1)
                learner_loss += play_loss
                cum[i] += pre_loss + play_loss + post_burned
            for i in alive:
                cum[i] += rng.binomialvariate(m, p_arr[i])
            t_start += m
        best_overall = min(cum)
        np_big_regs.append(learner_loss - best_overall)

    mean_np_big_reg = sum(np_big_regs) / len(np_big_regs)
    print(
        f"    Causal non-private 5-epoch FTL (T={T_big}, N={N_big}, eps={eps_big}, 5 seeds, true overall min): "
        f"regrets={np_big_regs}, mean={mean_np_big_reg:.1f} << Thm 1 LB={lb_big:.1f} (FAILS LB as expected)"
    )
    assert mean_np_big_reg < 0.85 * lb_big, "Expected causal non-private learner to strictly beat Thm 1 LB"
    print("  PASS: Theorem 1 verified with positive LBs, multi-seed private MWU, and non-private failures.")


def check_5_theorem_2_and_proposition_3():
    """Verify Theorem 2 Littlestone shattering and Proposition 3 epoch sums."""
    print("[5/7] Checking Theorem 2 (Littlestone shattering) & Proposition 3 (doubling epochs)...")

    # 1. Exact Littlestone tree shattering for C = {h_0, ..., h_{2^d - 1}} on {0,1}^{2^d}, h_i(x) = x_i
    for d_L in [2, 3, 4, 5]:
        N = 1 << d_L
        concepts = [lambda x, idx=i: x[idx] for i in range(N)]

        def build_tree(indices, depth):
            if depth == 0:
                assert len(indices) == 1
                return ("leaf", indices[0])
            mid = len(indices) // 2
            left_idx = indices[:mid]
            right_idx = indices[mid:]
            x = [0] * N
            for i in right_idx:
                x[i] = 1
            return ("node", x, build_tree(left_idx, depth - 1), build_tree(right_idx, depth - 1))

        tree = build_tree(list(range(N)), d_L)
        seen_leaves = set()
        # Verify every root-to-leaf label path b in {0,1}^{d_L} is realized by a distinct concept in C
        for path_mask in range(1 << d_L):
            node = tree
            constraints = []
            for bit_pos in range(d_L - 1, -1, -1):
                bit = (path_mask >> bit_pos) & 1
                tag, x_node, left, right = node
                assert tag == "node"
                constraints.append((x_node, bit))
                node = right if bit == 1 else left
            tag, leaf_idx = node
            assert tag == "leaf"
            seen_leaves.add(leaf_idx)
            h = concepts[leaf_idx]
            assert all(h(x_node) == bit for x_node, bit in constraints)
        assert len(seen_leaves) == N and N == (1 << d_L)

    # 2. Verify Proposition 3 doubling-epoch sum bound
    for T in [100, 10000, 10**6]:
        for d_vc, d_L in [(1, 10), (10, 10), (50, 200)]:
            for eps in [0.5, 0.05]:
                K = math.ceil(math.log2(T + 1))
                stat_sum = 0.0
                priv_sum = 0.0
                for k in range(K):
                    n_k = 1 << k
                    e_next = min(2 * n_k, T)
                    stat_sum += e_next * math.sqrt(d_vc / n_k)
                    priv_sum += e_next * (d_L * math.log(d_L + 1.0)) / (eps * n_k)
                assert stat_sum <= 10.0 * math.sqrt(d_vc * T)
                assert priv_sum <= 3.0 * (d_L * math.log(d_L + 1.0) * K) / eps

    print("  PASS: Theorem 2 Littlestone shattering & Proposition 3 epoch bounds verified.")


def check_6_proposition_4_and_corollary_4_1():
    """Verify Proposition 4 (BN-OGD proof of KMS+21 rate) and Corollary 4.1 (Gaussian MGF + Hedge)."""
    print("[6/7] Checking Proposition 4 (BN-OGD) & Corollary 4.1 (Gaussian MGF + Blocked Noisy Hedge)...")
    rng = random.Random(42)

    # 1. Exact 3-case constant verification for Proposition 4 across 5,000 random tuples
    max_prop4_ratio = 0.0
    for _ in range(5000):
        T = rng.randint(10, 10**6)
        d = rng.randint(1, 10**4)
        D = rng.uniform(0.5, 5.0)
        G = rng.uniform(0.5, 5.0)
        k_user = rng.choice([1, 2, 5])
        eps = 10.0 ** rng.uniform(-3.0, 0.0)
        delta = 10.0 ** rng.uniform(-6.0, -2.0)
        sigma = 2.0 * k_user * G * math.sqrt(2.0 * math.log(1.25 / delta)) / eps
        B = min(T, max(1, math.ceil(math.sqrt(d) * sigma / G)))
        K = math.ceil(T / B)
        exact_bound = min(D * G * T, D * math.sqrt(K * (B * B * G * G + d * sigma * sigma)) + D * math.sqrt(K * d) * sigma)
        stated_ub = (
            3.0 * D * G * math.sqrt(T)
            + 5.0 * D * G * math.sqrt(2.0 * math.sqrt(2.0 * math.log(1.25 / delta)) * k_user * math.sqrt(d) / eps) * math.sqrt(T)
        )
        assert exact_bound <= stated_ub + 1e-9, f"Prop 4 UB violated: {exact_bound} > {stated_ub}"
        max_prop4_ratio = max(max_prop4_ratio, exact_bound / stated_ub)

    # 2. Multi-seed empirical simulation of BN-OGD on non-smooth adaptive convex losses
    d = 16
    T = 1600
    D = 2.0
    G = 1.0
    delta = 1e-4
    inv_sqrt_d = 1.0 / math.sqrt(d)
    for k_user in [1, 4]:
        for eps in [0.5, 0.2]:
            sigma = 2.0 * k_user * G * math.sqrt(2.0 * math.log(1.25 / delta)) / eps
            B = min(T, max(1, math.ceil(math.sqrt(d) * sigma / G)))
            K = math.ceil(T / B)
            eta = D / math.sqrt(K * (B**2 * G**2 + d * sigma**2))
            regs = []
            for sd in [11, 12, 13, 14]:
                r_sim = random.Random(sd + 100 * k_user)
                x = [0.0] * d
                target = [inv_sqrt_d] * d
                total_loss = 0.0
                opt_loss = 0.0
                t_idx = 0
                for _ in range(K):
                    v_k = [0.0] * d
                    block_len = min(B, T - t_idx)
                    for _ in range(block_len):
                        for j in range(d):
                            sgn = 1.0 if x[j] >= target[j] else -1.0
                            y_j = target[j] + 0.15 * sgn * inv_sqrt_d
                            diff_j = x[j] - y_j
                            total_loss += abs(diff_j) * inv_sqrt_d
                            opt_loss += abs(target[j] - y_j) * inv_sqrt_d
                            v_k[j] += (1.0 if diff_j >= 0.0 else -1.0) * inv_sqrt_d
                        t_idx += 1
                    for j in range(d):
                        x[j] -= eta * (v_k[j] + r_sim.gauss(0.0, sigma))
                    norm_x = math.sqrt(sum(c * c for c in x))
                    if norm_x > 1.0:
                        x = [c / norm_x for c in x]
                regs.append(total_loss - opt_loss)
            mean_reg = sum(regs) / len(regs)
            prop4_ub = (
                3.0 * D * G * math.sqrt(T)
                + 5.0 * D * G * math.sqrt(2.0 * math.sqrt(2.0 * math.log(1.25 / delta)) * k_user * math.sqrt(d) / eps) * math.sqrt(T)
            )
            assert mean_reg <= prop4_ub

    # 3. Corollary 4.1: verify Gaussian MGF Jensen step numerically + simulate Blocked Noisy Hedge at N=2
    N_mgf = 5
    p_w = [0.1, 0.25, 0.3, 0.2, 0.15]
    v_vec = [0.4, 1.2, 0.1, 2.0, 0.7]
    eta_m = 0.25
    sig_m = 1.5
    rhs_mgf = -(1.0 / eta_m) * math.log(sum(pi * math.exp(-eta_m * vi) for pi, vi in zip(p_w, v_vec))) - 0.5 * eta_m * sig_m * sig_m
    mc_vals = []
    for _ in range(4000):
        z = [rng.gauss(0.0, sig_m) for _ in range(N_mgf)]
        mc_vals.append(-(1.0 / eta_m) * math.log(sum(pi * math.exp(-eta_m * (vi + zi)) for pi, vi, zi in zip(p_w, v_vec, z))))
    lhs_mgf = sum(mc_vals) / len(mc_vals)
    assert lhs_mgf >= rhs_mgf - 0.02, f"Gaussian MGF step failed: {lhs_mgf} < {rhs_mgf}"

    # Simulate Blocked Noisy Hedge for N=2, T=400, eps=1/sqrt(T)=0.05 (where sqrt(T)/eps = T = 400!)
    T_h = 400
    N_h = 2
    eps_h = 1.0 / math.sqrt(T_h)
    delta_h = 1e-4
    sigma_h = math.sqrt(N_h * 2.0 * math.log(1.25 / delta_h)) / eps_h
    B_h = min(T_h, max(1, math.ceil(sigma_h)))
    K_h = math.ceil(T_h / B_h)
    eta_h = math.sqrt(2.0 * math.log(N_h) / (K_h * (0.25 * B_h * B_h + sigma_h * sigma_h)))
    hedge_regs = []
    for sd in range(10):
        rh = random.Random(500 + sd)
        cum_noisy = [0.0, 0.0]
        cum_true = [0.0, 0.0]
        learner_loss = 0.0
        t_idx = 0
        for _ in range(K_h):
            m_c = min(cum_noisy)
            w0 = math.exp(-eta_h * (cum_noisy[0] - m_c))
            w1 = math.exp(-eta_h * (cum_noisy[1] - m_c))
            p0 = w0 / (w0 + w1)
            p1 = 1.0 - p0
            block_len = min(B_h, T_h - t_idx)
            v_blk = [0.0, 0.0]
            for _ in range(block_len):
                # Adaptive adversary puts loss 1 on whichever expert has higher weight, except expert 0 slightly better
                if p0 >= p1:
                    ell = [1.0, 0.4] if rh.random() < 0.7 else [0.0, 1.0]
                else:
                    ell = [0.3, 1.0]
                learner_loss += p0 * ell[0] + p1 * ell[1]
                v_blk[0] += ell[0]
                v_blk[1] += ell[1]
                cum_true[0] += ell[0]
                cum_true[1] += ell[1]
                t_idx += 1
            cum_noisy[0] += v_blk[0] + rh.gauss(0.0, sigma_h)
            cum_noisy[1] += v_blk[1] + rh.gauss(0.0, sigma_h)
        hedge_regs.append(learner_loss - min(cum_true))
    mean_hedge = sum(hedge_regs) / len(hedge_regs)
    cor41_ub = 4.0 * math.sqrt(T_h * math.log(N_h)) + 6.0 * ((2.0 * math.log(1.25 / delta_h)) ** 0.25) * (N_h**0.25) * math.sqrt(T_h * math.log(N_h)) / math.sqrt(eps_h)
    assert mean_hedge <= cor41_ub
    print(f"    Prop 4 max exact/UB ratio = {max_prop4_ratio:.4f} <= 1.0; Cor 4.1 (N=2, eps=1/sqrt(T)): mean reg={mean_hedge:.1f} <= UB={cor41_ub:.1f}")
    print("  PASS: Proposition 4 & Corollary 4.1 (Gaussian MGF + small-N Hedge) verified.")


def check_7_proposition_5a_and_theorem_5b():
    """Verify Prop 5a Gamma/2D-embedding bound and Thm 5b all-eta attack (unpadded & padded) + negative controls."""
    print("[7/7] Checking Proposition 5a & Theorem 5b (all-eta dyadic attack + negative controls)...")

    # 1. Proposition 5a: scaled Beta(2,2) Stein identity, E|u|=3/8, 1/32 LB constant, & FTPL Gamma bound
    T_stein = 5
    f_by_k = [0.0] * (T_stein + 1)
    for mask in range(1 << T_stein):
        bits = [(mask >> b) & 1 for b in range(T_stein)]
        k_plus = sum(bits)
        y_sum = 2 * k_plus - T_stein
        f_val = math.sin(0.5 * y_sum) + 0.25 * bits[0] * (1 - bits[-1])
        f_by_k[k_plus] += f_val
    for s_val in [0.1, 0.25, 0.5]:
        def lhs_5a(u):
            p = 0.5 * (1.0 + s_val * u)
            q = 1.0 - p
            g_u = sum(f_by_k[k] * (p**k) * (q ** (T_stein - k)) for k in range(T_stein + 1))
            return u * g_u * 0.75 * (1.0 - u * u)

        def rhs_5a(u):
            p = 0.5 * (1.0 + s_val * u)
            q = 1.0 - p
            w_u = (1.0 - u * u) / (4.0 * (1.0 - (s_val * u) ** 2))
            assert 0.0 <= w_u <= 0.25 + 1e-15
            inner = sum(f_by_k[k] * ((2 * k - T_stein) - T_stein * s_val * u) * (p**k) * (q ** (T_stein - k)) for k in range(T_stein + 1))
            return s_val * w_u * inner * 0.75 * (1.0 - u * u)

        err_5a = abs(simpson_integrate(lhs_5a, -1.0, 1.0, n=1200) - simpson_integrate(rhs_5a, -1.0, 1.0, n=1200))
        assert err_5a < 1e-10, f"Prop 5a scaled Beta(2,2) Stein identity failed at s={s_val}: err={err_5a}"

    e_abs_u = simpson_integrate(lambda u: abs(u) * 0.75 * (1.0 - u * u), -1.0, 1.0, n=1000)
    assert abs(e_abs_u - 0.375) < 1e-10
    rng_5a = random.Random(202655)
    for _ in range(10000):
        T_v = rng_5a.randint(1, 10**6)
        d_v = rng_5a.randint(1, 10**5)
        eps_v = 10.0 ** rng_5a.uniform(-4.0, 0.0)
        delta_v = rng_5a.uniform(0.0, 1.0 / (8.0 * T_v))
        s_v = min(0.5, math.sqrt(d_v) / (2.0 * eps_v * T_v))
        lhs_lb = T_v * s_v * (0.375 - s_v * T_v * eps_v / (2.0 * math.sqrt(d_v)) - s_v * T_v * delta_v)
        rhs_lb = (1.0 / 32.0) * min(T_v, math.sqrt(d_v) / eps_v)
        assert lhs_lb >= rhs_lb - 1e-12

    for d in range(2, 201):
        exact = math.exp(math.lgamma((d - 1) / 2.0) - math.lgamma(d / 2.0)) / math.sqrt(2.0)
        assert exact <= 2.0 / math.sqrt(d)
    assert math.sqrt(math.pi / 2.0) <= math.sqrt(2.0)

    # 2. Exact binary-tree node accounting for ALL m = 0..31 (both odd and even!)
    def prefix_nodes(n):
        nodes = []
        rem = n
        pos = 0
        j = n.bit_length()
        while j >= 0:
            blk = 1 << j
            if rem >= blk:
                nodes.append((j, pos // blk))
                pos += blk
                rem -= blk
            j -= 1
        return set(nodes)

    for m in range(32):
        s_4m = prefix_nodes(4 * m)
        s_4m2 = prefix_nodes(4 * m + 2)
        s_4m3 = prefix_nodes(4 * m + 3)
        z1 = (1, 2 * m)
        z0 = (0, 4 * m + 2)
        assert s_4m2 == s_4m | {z1}, f"Level-1 node check failed at m={m}"
        assert s_4m3 == s_4m | {z1, z0}, f"Level-0+1 node check failed at m={m}"
        assert z1 not in s_4m and z0 not in s_4m
        # Verify z1 never appeared in any prefix n < 4m + 2
        for n_prev in range(4 * m + 2):
            assert z1 not in prefix_nodes(n_prev)
        for n_prev in range(4 * m + 3):
            assert z0 not in prefix_nodes(n_prev)

    # 3. Analytical constants & Factor-1 derivative sign for Theorem 5b
    p_ge1 = 2.0 * (1.0 - std_normal_cdf(1.0))
    assert p_ge1 > 0.317
    assert 0.317 * 0.48 * 0.12 > 0.018
    for y_over_sig in [-2.0, -0.5, 0.5, 2.0]:
        h_fd = 1e-6
        mass = lambda r: std_normal_cdf(1.0 - r) - std_normal_cdf(-1.0 - r)
        fd_deriv = (mass(y_over_sig + h_fd) - mass(y_over_sig - h_fd)) / (2.0 * h_fd)
        exact_deriv = std_normal_pdf(-1.0 - y_over_sig) - std_normal_pdf(1.0 - y_over_sig)
        assert abs(fd_deriv - exact_deriv) < 1e-8
        assert exact_deriv * (-y_over_sig) > 0.0
    h1_1 = simpson_integrate(
        lambda u: min(1.0, u) * (std_normal_pdf(u - 1.0) - std_normal_pdf(u + 1.0)),
        0.0,
        10.0,
        n=2000,
    )
    assert h1_1 > 0.60 and 0.5 * (std_normal_cdf(0.5) + std_normal_cdf(1.5) - 1.0) > 0.31
    assert 2.0 * std_normal_pdf(1.0) > 0.48 and 0.5 * std_normal_pdf(1.0) > 0.12

    # 4. Helper to build unpadded or padded tree noises
    def build_tree_noises(rng, T_len, sig, padded=False):
        L = math.ceil(math.log2(T_len + 1))
        nodes = {}
        xi = [0.0] * (T_len + 1)
        for n in range(1, T_len + 1):
            tot = 0.0
            cnt = 0
            rem = n
            pos = 0
            for j in range(L, -1, -1):
                blk = 1 << j
                if rem >= blk:
                    key = (j, pos // blk)
                    if key not in nodes:
                        nodes[key] = rng.gauss(0.0, sig)
                    tot += nodes[key]
                    pos += blk
                    rem -= blk
                    cnt += 1
            if padded and cnt < L:
                tot += rng.gauss(0.0, sig * math.sqrt(L - cnt))
            xi[n] = tot
        return xi

    def eval_adversaries(T_len, sig, eta, padded=False, mode="attack", trials=12, seed=7):
        rng = random.Random(seed)
        # Constant adversary
        c_regs = []
        for _ in range(trials):
            xi = build_tree_noises(rng, T_len, sig, padded=padded)
            loss = 0.0
            for t in range(1, T_len + 1):
                x_t = max(-1.0, min(1.0, -eta * ((t - 1) + xi[t - 1])))
                loss += x_t
            c_regs.append(loss + T_len)
        reg_const = sum(c_regs) / len(c_regs)

        # Dyadic (or negative-control) adversary on t = 4m + 4 observing x_{4m+3}
        d_regs = []
        d_losses = []
        for _ in range(trials):
            xi = build_tree_noises(rng, T_len, sig, padded=padded)
            G = 0.0
            loss = 0.0
            x_prev = 0.0
            for t in range(1, T_len + 1):
                if t % 4 == 0:
                    if mode == "attack":
                        g_t = 1.0 if x_prev >= 0.0 else -1.0
                    elif mode == "random":
                        g_t = 1.0 if rng.random() < 0.5 else -1.0
                    elif mode == "zero":
                        g_t = 0.0
                else:
                    g_t = 0.0
                x_t = max(-1.0, min(1.0, -eta * (G + xi[t - 1])))
                loss += g_t * x_t
                G += g_t
                x_prev = x_t
            d_regs.append(loss + abs(G))
            d_losses.append(loss)
        reg_dyad = sum(d_regs) / len(d_regs)
        loss_dyad = sum(d_losses) / len(d_losses)
        return reg_const, reg_dyad, loss_dyad

    # 5. Stress test unpadded Binary Tree + FTRL across small, medium, and HUGE eta
    #    (specifically including the referee's stress cases: (4096, 20, mult=10) and (16384, 3, mult=3000)!)
    stress_cases = [
        (4096, 20.0, 0.1),
        (4096, 20.0, 1.0),
        (4096, 20.0, 10.0),
        (16384, 3.0, 3000.0),
    ]
    for T_s, sig_s, mult in stress_cases:
        eta = mult / math.sqrt(T_s * sig_s)
        reg_c, reg_d, loss_d = eval_adversaries(T_s, sig_s, eta, padded=False, mode="attack", trials=8, seed=100 + int(mult))
        lb_dyad = 0.09 * (T_s // 4) * min(1.0, eta * sig_s)
        lb_combined = min(0.018 * T_s, 0.047 * math.sqrt(T_s * sig_s))
        assert max(reg_c, reg_d) >= lb_combined, f"Combined Thm 5b LB violated at mult={mult}"
        assert loss_d >= lb_dyad and reg_d >= lb_dyad, f"Dyadic LB violated at T={T_s}, mult={mult}: {loss_d} < {lb_dyad}"
        if mult >= 10.0:
            # Explicit negative controls MUST FAIL the dyadic LB at large eta!
            _, reg_rnd, loss_rnd = eval_adversaries(T_s, sig_s, eta, padded=False, mode="random", trials=8, seed=200 + int(mult))
            _, reg_zero, _ = eval_adversaries(T_s, sig_s, eta, padded=False, mode="zero", trials=4, seed=300)
            print(
                f"    Unpadded T={T_s}, sig={sig_s:4.1f}, eta*sqrt(Tsig)={mult:6.1f}: "
                f"dyad reg={reg_d:7.1f} (loss={loss_d:7.1f}) >= LB={lb_dyad:6.1f} | "
                f"NEG CONTROLS: rand reg={reg_rnd:5.1f} (loss={loss_rnd:5.1f}), zero={reg_zero:4.1f} (FAIL LB)"
            )
            assert reg_rnd < 0.6 * lb_dyad and loss_rnd < 0.5 * lb_dyad
            assert reg_d > 10.0 * max(1.0, reg_rnd)
            assert reg_zero < 1e-9, "Zero adversary should have 0 regret"

    # 6. Also verify Padded Binary Tree + FTRL (same algorithm as Proposition 5a!) at large eta + negative controls
    T_p, sig_p = 4096, 20.0
    L_p = math.ceil(math.log2(T_p + 1))
    eta_p = 100.0 / math.sqrt(T_p * sig_p)
    reg_cp, reg_dp, loss_dp = eval_adversaries(T_p, sig_p, eta_p, padded=True, mode="attack", trials=16, seed=401)
    _, reg_rp, loss_rp = eval_adversaries(T_p, sig_p, eta_p, padded=True, mode="random", trials=16, seed=402)
    lb_dyad_p = (0.018 / L_p) * (T_p // 4) * min(1.0, eta_p * sig_p)
    lb_comb_p = min((0.0036 / L_p) * T_p, (0.021 / math.sqrt(L_p)) * math.sqrt(T_p * sig_p))
    print(
        f"    Padded   T={T_p}, sig={sig_p:4.1f}, eta*sqrt(Tsig)= 100.0: "
        f"dyad reg={reg_dp:7.1f} (loss={loss_dp:7.1f}) >= LB={lb_dyad_p:5.1f} | "
        f"NEG CONTROL: rand reg={reg_rp:5.1f} (loss={loss_rp:5.1f})"
    )
    assert loss_dp >= lb_dyad_p and reg_dp >= lb_dyad_p and max(reg_cp, reg_dp) >= lb_comb_p
    assert loss_rp < 0.25 * loss_dp and reg_dp > 5.0 * reg_rp
    print("  PASS: Proposition 5a & Theorem 5b (unpadded + padded, all-eta, negative controls) verified.")


def main():
    check_1_lemma_1_1_beta_stein()
    check_2_lemma_1_2_tail_bound()
    check_3_lemma_1_3_and_theorem_1_constants()
    check_4_theorem_1_empirical_and_controls()
    check_5_theorem_2_and_proposition_3()
    check_6_proposition_4_and_corollary_4_1()
    check_7_proposition_5a_and_theorem_5b()
    print("\nALL 7 VERIFICATION CHECKS PASSED SUCCESSFULLY!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
