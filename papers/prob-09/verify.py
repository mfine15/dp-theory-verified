#!/usr/bin/env python3
"""
Verification suite (pure Python stdlib, zero dependencies) for Open Problem #9:
Unconditional Space Lower Bounds for Streaming DP and Pan-Privacy (Revised).

Verifies:
1. 1-Lipschitz Star-Graph Lemma for Boyer-Moore (exhaustive check on T=6, d=4)
   and exact sensitivity of the score q(sigma, i) = v * 1[i == c].
2. 1-Pass Pure eps-DP Bucket-Capping algorithm (Theorem 2):
   - Worst-case adversarial user sensitivity <= C.
   - Exact Theorem 2 parameters (C, B, k, prime P >> 6*T^2) for BOTH Binary Sum
     and Binary Median (two-array eps/2 construction), verifying zero overflow bias
     and accuracy within error Delta.
   - Empirical space-error frontier scaling.
3. Exact g-duplicated DISJ_{M, L'} reduction (Theorem 1):
   - Group-privacy gap > 0.50 and exact 9-fold repetition error <= 0.081 < 1/4.
   - Parameter grid check over T in [100, 10^6], eps in [0.001, 0.3465],
     Delta in [1/(2*eps), T/20] for both Binary Sum and Binary Median.
   - Genuine value-stream computations for Binary Sum, F_0, F_p (0<p<1),
     ||f||_p (p>=1), Heavy Hitters, and Binary Median (including W=0 edge case).
4. Theorem 4 (Twin-Block Pan-Privacy Reconstruction) & Lemma 4.1:
   - Twin-block fixed prefix length t_0 = b*m*d' and exact substitution distance b*m.
   - Exact twin-block Bilinear F_p identity and Symmetrized Differencing to < 1e-9.
   - Exhaustive check of Lemma 4.1 (m_q = 400*d') over all 3^{d'}-1 nonzero vectors
     at d'=6, plus exact robust decoding at m_q = 400*d' (d'=8) under 4% corruption.
   - Lower-bound optimization crossover at p = 1/2 within the (b, m) family.
5. Regression Audit Tests & Theorem 5A Verification:
   - Regression 5a (Fable §1.1): Falsifies naive Monotone Count-Min path-independence
     (0.48T heavy + 0.52T light stream).
   - Regression 5b (Fable §1.2): Reproduces Attack A state+output privacy violation
     (Pr_sigma[E] ~ 1.23e-2 >> delta = 1e-4, scaling up to 7.1e6 * delta).
   - Regression 5c (Fable §1.3): Reproduces Attack B state-only privacy violation.
   - Check 5d (Theorem 5A): Exhaustive DFS verification that binary search over {0..n}
     visits at most 2*ceil(log2(n+1)) non-ambiguous queries and achieves error <= Delta + 0.5.
"""

import itertools
import math
import random
import statistics


# =============================================================================
# TEST 1: Exhaustive Verification of 1-Lipschitz Boyer-Moore Star-Graph Lemma
# =============================================================================
def boyer_moore(stream):
    cand, count = None, 0
    for x in stream:
        if count == 0:
            cand, count = x, 1
        elif x == cand:
            count += 1
        else:
            count -= 1
            if count == 0:
                cand = None
    return (cand, count)


def d_star(s1, s2):
    c1, v1 = s1
    c2, v2 = s2
    if v1 == 0 and v2 == 0:
        return 0
    if c1 == c2:
        return abs(v1 - v2)
    return v1 + v2


def test_boyer_moore_lipschitz():
    print("=" * 72)
    print("TEST 1: Exhaustive 1-Lipschitz Star-Graph Lemma for Boyer-Moore (Thm 5B)")
    print("=" * 72)
    T, d = 6, 4
    states = {}
    for seq in itertools.product(range(d), repeat=T):
        states[seq] = boyer_moore(seq)

    max_dist = 0
    max_q_sens = 0
    pairs_checked = 0
    for seq, st1 in states.items():
        for pos in range(T):
            for alt in range(d):
                if alt == seq[pos]:
                    continue
                seq2 = seq[:pos] + (alt,) + seq[pos + 1:]
                st2 = states[seq2]
                dist = d_star(st1, st2)
                if dist > max_dist:
                    max_dist = dist
                for i in range(d):
                    q1 = st1[1] if st1[0] == i else 0
                    q2 = st2[1] if st2[0] == i else 0
                    diff = abs(q1 - q2)
                    if diff > max_q_sens:
                        max_q_sens = diff
                pairs_checked += 1

    print(f"  Checked {pairs_checked:,} adjacent stream pairs (T={T}, d={d}).")
    print(f"  Max d_star(BM(s), BM(s')) = {max_dist} (theoretical bound: <= 2)")
    print(f"  Max sensitivity of q(s, i) = v*1[i==c] = {max_q_sens} (theoretical bound: <= 2)")
    assert max_dist == 2, f"Expected max_dist == 2, got {max_dist}"
    assert max_q_sens == 2, f"Expected max_q_sens == 2, got {max_q_sens}"

    max_add_rem = 0
    for seq, st1 in states.items():
        for pos in range(T):
            seq2 = seq[:pos] + seq[pos + 1:]
            dist = d_star(st1, boyer_moore(seq2))
            if dist > max_add_rem:
                max_add_rem = dist
    print(f"  Max add/remove d_star = {max_add_rem} (theoretical bound: <= 1)")
    assert max_add_rem == 1
    print("  [PASS] 1-Lipschitz Star-Graph Lemma verified exhaustively.\n")


# =============================================================================
# TEST 2: 1-Pass Pure eps-DP Bucket-Capping Algorithm (Theorem 2)
# =============================================================================
class KWiseHash:
    """Explicit k-wise independent hash family h: [N] -> [B] over prime P >> 6*T^2."""
    def __init__(self, B, k, rng, P=2305843009213693951):  # 2^61 - 1 Mersenne prime
        self.B = B
        self.P = P
        self.coeffs = [rng.randrange(P) for _ in range(k)]

    def __call__(self, u):
        acc = 0
        for c in reversed(self.coeffs):
            acc = (acc * u + c) % self.P
        return acc % self.B


def sample_laplace(scale, rng):
    u = rng.random() - 0.5
    while abs(u) >= 0.5:
        u = rng.random() - 0.5
    return -scale * math.copysign(1.0, u) * math.log(1.0 - 2.0 * abs(u))


def bucket_capping_count(stream, target_val, B, C, eps, k_indep, rng):
    h = KWiseHash(B, k_indep, rng)
    buckets = [0] * B
    for u, x in stream:
        if x == target_val:
            b = h(u)
            if buckets[b] < C:
                buckets[b] += 1
    raw_sum = sum(buckets)
    noise = sample_laplace(C / eps, rng)
    overflowed = any(v == C for v in buckets)
    return raw_sum, raw_sum + noise, overflowed


def test_bucket_capping():
    print("=" * 72)
    print("TEST 2: 1-Pass Pure eps-DP Bucket-Capping (Theorem 2: Sum & Binary Median)")
    print("=" * 72)
    rng = random.Random(42)

    # 2a. Worst-case sensitivity <= C against adversarial user injecting 5000 items
    T_sens = 4000
    eps_sens = 0.2
    base_stream = [(u, 1 if u % 2 == 0 else 0) for u in range(T_sens)]
    adv_user = 9999999
    adv_stream = base_stream + [(adv_user, 1)] * 5000
    B_test, C_test = 100, 120
    max_sens = 0
    for _ in range(30):
        seed = rng.randrange(10**9)
        raw1, _, _ = bucket_capping_count(base_stream, 1, B_test, C_test, eps_sens, 8, random.Random(seed))
        raw2, _, _ = bucket_capping_count(adv_stream, 1, B_test, C_test, eps_sens, 8, random.Random(seed))
        max_sens = max(max_sens, abs(raw2 - raw1))
    print(f"  Adversarial sensitivity check (5000 injections by 1 user, cap C={C_test}):")
    print(f"    Observed max |sum(base) - sum(adv)| = {max_sens} <= {C_test}")
    assert max_sens <= C_test

    # 2b. Exact Theorem 2 parameter verification for Binary Sum AND Binary Median
    T_exact = 40000
    eps = 0.5
    beta = 0.05
    # Theorem 2 threshold for Binary Sum: Delta >= 32 * ln(2/beta) * ln(16*T/beta) / eps
    Delta_sum = math.ceil(32.0 * math.log(2.0 / beta) * math.log(16.0 * T_exact / beta) / eps)
    C_exact = math.floor(eps * Delta_sum / math.log(2.0 / beta))
    B_exact = math.ceil(3.0 * T_exact / C_exact)
    k_exact = 2 * math.ceil(math.log(16.0 * T_exact / beta))
    assert C_exact >= 8 * k_exact, f"Theorem 2 condition C >= 8k failed: {C_exact} < {8*k_exact}"
    assert 2305843009213693951 > 6 * T_exact * T_exact

    # Test Binary Sum with exact Theorem 2 parameters
    honest_sum_stream = [(u, 1) for u in range(28000)] + [(28000 + u, 0) for u in range(12000)]
    sum_trials = 25
    sum_overflows = 0
    sum_failures = 0
    for _ in range(sum_trials):
        raw, noisy, ov = bucket_capping_count(honest_sum_stream, 1, B_exact, C_exact, eps, k_exact, rng)
        if ov or raw != 28000:
            sum_overflows += 1
        if abs(noisy - 28000) > Delta_sum:
            sum_failures += 1
    print(f"  Exact Theorem 2 Binary Sum (T={T_exact}, eps={eps}, beta={beta}, Delta={Delta_sum}):")
    print(f"    Exact params: C={C_exact}, B={B_exact}, k={k_exact} (8k={8*k_exact} <= C)")
    print(f"    Overflows: {sum_overflows}/{sum_trials}, Error > Delta: {sum_failures}/{sum_trials}")
    assert sum_overflows == 0
    assert sum_failures <= 3  # expected <= 1.25

    # Test Binary Median with exact Theorem 2 two-array construction (eps/2, beta/2 each)
    eps_half = eps / 2.0
    beta_half = beta / 2.0
    Delta_med = math.ceil(32.0 * math.log(2.0 / beta_half) * math.log(16.0 * T_exact / beta_half) / eps_half)
    C_med = math.floor(eps_half * Delta_med / math.log(2.0 / beta_half))
    B_med = math.ceil(3.0 * T_exact / C_med)
    k_med = 2 * math.ceil(math.log(16.0 * T_exact / beta_half))
    assert C_med >= 8 * k_med
    # Create a stream with n_0 = T/2 - 1.2*Delta_med zeros and n_1 = T/2 + 1.2*Delta_med ones
    # so rank(0) = n_0 < n/2 - Delta_med -> true Delta-rank-error median MUST be 1
    n_0 = int(T_exact // 2 - math.ceil(1.2 * Delta_med))
    n_1 = T_exact - n_0
    med_stream = [(u, 0) for u in range(n_0)] + [(n_0 + u, 1) for u in range(n_1)]
    med_trials = 25
    med_correct = 0
    med_overflows = 0
    for _ in range(med_trials):
        raw0, hat0, ov0 = bucket_capping_count(med_stream, 0, B_med, C_med, eps_half, k_med, rng)
        raw1, hat1, ov1 = bucket_capping_count(med_stream, 1, B_med, C_med, eps_half, k_med, rng)
        if ov0 or ov1 or raw0 != n_0 or raw1 != n_1:
            med_overflows += 1
        out = 0 if hat0 >= hat1 else 1
        # Check rank error <= Delta_med: for out=1 need n_0 <= T/2 + Delta_med (always true here);
        # for out=0 need n_0 >= T/2 - Delta_med (false here).
        if out == 1:
            med_correct += 1
    print(f"  Exact Theorem 2 Binary Median (two arrays at eps/2={eps_half}, beta/2={beta_half}):")
    print(f"    Exact params: C={C_med}, B={B_med}, k={k_med}, Delta={Delta_med}")
    print(f"    Overflows: {med_overflows}/{med_trials}, Valid Delta-rank-error outputs: {med_correct}/{med_trials}")
    assert med_overflows == 0
    assert med_correct >= 22

    # 2c. Empirical space-error frontier scaling (practical constants, clearly labeled)
    T_emp = 8000
    eps_emp = 0.2
    honest_emp = [(u, 1) for u in range(6000)] + [(6000 + u, 0) for u in range(2000)]
    print(f"  Empirical Space-Error Scaling (T={T_emp}, eps={eps_emp}, practical cap C=ceil(2.5*T/B)):")
    print(f"  {'B':>6} | {'C':>6} | {'S_bits':>8} | {'MaxBias':>8} | {'Emp_MedErr':>10} | {'B*Err/T':>8}")
    for B in [20, 40, 80, 160]:
        C = int(math.ceil(2.5 * T_emp / B)) + 40
        errs, biases = [], []
        for _ in range(20):
            raw, noisy, _ = bucket_capping_count(honest_emp, 1, B, C, eps_emp, 10, rng)
            biases.append(abs(raw - 6000))
            errs.append(abs(noisy - 6000))
        med_err = statistics.median(errs)
        s_bits = B * math.ceil(math.log2(C + 1))
        print(f"  {B:>6} | {C:>6} | {s_bits:>8} | {max(biases):>8} | {med_err:>10.1f} | {B*med_err/T_emp:>8.2f}")
        assert max(biases) == 0
    print("  [PASS] Bucket-Capping exact Theorem 2 parameters & Binary Median verified.\n")


# =============================================================================
# TEST 3: Exact Constants & Concrete Reductions from L'-Player DISJ_{M, L'}
# =============================================================================
def test_disj_reductions():
    print("=" * 72)
    print("TEST 3: Multi-Pass DISJ_{M, L'} Constants, Parameter Grid & 5 Reductions")
    print("=" * 72)

    # 3a. Group-privacy gap and exact 9-fold repetition error
    beta = 0.10
    min_gap = 1.0
    min_pyes = 1.0
    for eps in [0.001, 0.01, 0.05, 0.1, 0.25, 0.34, 0.3465]:
        delta = eps / 20.0
        g = math.floor(math.log(2) / (2 * eps))
        assert g >= 1
        exact_factor = (1.0 - math.exp(-g * eps)) / (math.exp(eps) - 1.0)
        p_yes = math.exp(-g * eps) * (1.0 - beta) - exact_factor * delta
        p_no = beta
        min_gap = min(min_gap, p_yes - p_no)
        min_pyes = min(min_pyes, p_yes)
        assert exact_factor <= g + 1e-12
        assert p_yes >= 0.618
    err_yes_9 = sum(math.comb(9, k) * (0.618**k) * ((1.0 - 0.618)**(9 - k)) for k in range(4))
    err_no_9 = sum(math.comb(9, k) * (0.10**k) * ((1.0 - 0.10)**(9 - k)) for k in range(4, 10))
    print(f"  Min P_YES(E) = {min_pyes:.4f} >= 0.618, min gap = {min_gap:.4f} > 0.50")
    print(f"  Exact 9-fold repetition errors (threshold 3.5): YES={err_yes_9:.4f} (< 0.081), NO={err_no_9:.4f} (< 0.009)")
    assert err_yes_9 < 0.081 and err_no_9 < 0.01 and max(err_yes_9, err_no_9) < 0.25

    # 3b. Full parameter grid check for Binary Sum & Binary Median (Delta in [1/(2eps), T/20])
    grid_checked = 0
    for T in [100, 500, 2000, 10000, 1000000]:
        for eps in [0.001, 0.01, 0.05, 0.1, 0.25, 0.3465]:
            g = math.floor(math.log(2) / (2 * eps))
            lo, hi = 1.0 / (2.0 * eps), T / 20.0
            if lo > hi:
                continue
            for Delta in [lo, 0.5 * (lo + hi), hi]:
                # Binary Sum
                L_sum = max(2, math.ceil((2.0 * Delta + 1.0) / g))
                M_sum = (T // g) - L_sum
                assert L_sum <= 4.0 * Delta / g + 1e-9
                assert M_sum >= T / (2.0 * g)
                assert g * (M_sum + L_sum) <= T
                # Binary Median
                k1 = math.floor(2.0 * Delta) + 1
                L_med = max(2, math.ceil((4.0 * Delta + 2.0) / g))
                M_med = ((T - k1) // (2 * g)) - L_med
                assert L_med <= 8.0 * Delta / g + 1e-9
                assert M_med >= T / (8.0 * g)
                assert 2 * g * (M_med + L_med) + k1 <= T
                assert g * L_med >= 4.0 * Delta + 2.0 > k1 + 2.0 * Delta
                grid_checked += 1
    print(f"  Parameter grid check (Sum & Median, Delta in [1/(2eps), T/20]): {grid_checked} configs OK.")

    # 3c. Concrete value-stream checks for ALL 5 reductions (computing true F_0, F_p, ||f||_p, HH, Median)
    T, eps, Delta = 10000, 0.1, 50.5  # non-integer Delta to test floor/ceil handling!
    g = math.floor(math.log(2) / (2 * eps))  # g = 3
    L_sum = max(2, math.ceil((2 * Delta + 1) / g))
    M_sum = (T // g) - L_sum
    rng = random.Random(123)

    A_no = [[] for _ in range(L_sum)]
    for i in range(M_sum):
        if rng.random() < 0.7:
            A_no[rng.randrange(L_sum)].append(i)

    A_yes = [[] for _ in range(L_sum)]
    u_star = 0
    for j in range(L_sum):
        A_yes[j].append(u_star)
    for i in range(1, M_sum):
        if rng.random() < 0.7:
            A_yes[rng.randrange(L_sum)].append(i)

    def build_streams(A_sets):
        # Returns (binary_sum_stream, distinct_timestamp_stream)
        s_bin, s_dist = [], []
        ts = 0
        for Aj in A_sets:
            for u in Aj:
                for r in range(g):
                    ts += 1
                    s_bin.append(((u, r), 1))
                    s_dist.append(((u, r), ts))
        return s_bin, s_dist

    deleted_users = {(u_star, r) for r in range(g)}
    bin_no, dist_no = build_streams(A_no)
    bin_yes, dist_yes = build_streams(A_yes)
    bin_base = [rec for rec in bin_yes if rec[0] not in deleted_users]
    dist_base = [rec for rec in dist_yes if rec[0] not in deleted_users]

    assert len(bin_no) <= T and len(bin_yes) <= T and len(bin_base) <= T
    assert len({u for u, _ in bin_no}) == len(bin_no)
    assert len({u for u, _ in bin_base}) == len(bin_base)

    # Helper to compute exact frequency table of values
    def val_freqs(stream):
        freq = {}
        for _, v in stream:
            freq[v] = freq.get(v, 0) + 1
        return freq

    # (1) Binary Sum & (4) 1-item Heavy Hitters
    W_yes = sum(len(Aj) for Aj in A_yes)
    assert sum(v for _, v in bin_yes) - sum(v for _, v in bin_base) == g * L_sum >= 2 * Delta + 1
    assert val_freqs(bin_yes)[1] - val_freqs(bin_base)[1] == g * L_sum >= 2 * Delta + 1

    # (2) Distinct Elements F_0 (true distinct value count!)
    f0_no = len(val_freqs(dist_no))
    f0_yes = len(val_freqs(dist_yes))
    f0_base = len(val_freqs(dist_base))
    assert f0_no == len(dist_no) and f0_yes == g * W_yes and f0_base == g * W_yes - g * L_sum
    assert f0_yes - f0_base >= 2 * Delta + 1

    # (3a) F_p for 0 < p < 1 on distinct-timestamp stream
    for p in [0.25, 0.5, 0.75]:
        fp_yes = sum(c**p for c in val_freqs(dist_yes).values())
        fp_base = sum(c**p for c in val_freqs(dist_base).values())
        assert abs((fp_yes - fp_base) - g * L_sum) < 1e-9
        assert fp_yes - fp_base >= 2 * Delta + 1

    # (3b) ||f||_p = F_p^{1/p} for p >= 1 on 1-element domain
    for p in [1.0, 1.5, 2.0, 3.0]:
        lp_yes = (sum(c**p for c in val_freqs(bin_yes).values())) ** (1.0 / p)
        lp_base = (sum(c**p for c in val_freqs(bin_base).values())) ** (1.0 / p)
        assert abs((lp_yes - lp_base) - g * L_sum) < 1e-9
        assert lp_yes - lp_base >= 2 * Delta + 1

    # (5) Binary Median (including W = 0 edge case!)
    k1 = math.floor(2 * Delta) + 1
    L_med = max(2, math.ceil((4 * Delta + 2) / g))
    for W_test in [0, 10, 300]:
        # NO instance with W = W_test
        n1_no = g * W_test + k1
        n0_no = g * W_test
        ntot_no = n1_no + n0_no
        assert n0_no < ntot_no / 2.0 - Delta, "NO instance must forbid output 0"
    # YES/base instance (always has W >= L_med)
    for W_test in [L_med, L_med + 50, 300]:
        n1_base = g * W_test - g * L_med + k1
        n0_base = g * W_test
        ntot_base = n1_base + n0_base
        assert n1_base >= k1
        assert n0_base > ntot_base / 2.0 + Delta, "BASE instance must forbid output 1"

    print(f"  Concrete value-stream reductions verified (Delta={Delta}, g={g}, L'={L_sum}):")
    print(f"    F_0 gap = {f0_yes - f0_base}, F_p (0<p<1) & ||f||_p (p>=1) gap = {g*L_sum} >= {2*Delta+1:.1f}")
    print(f"    Binary Median verified for W=0 edge case and YES/base instances (k1={k1}, L_med={L_med}).")
    print("  [PASS] Theorem 1 constants, grid, and all 5 concrete reductions verified.\n")


# =============================================================================
# TEST 4: Twin-Block Bilinear F_p Identity, Lemma 4.1 & Robust Decoder (Thm 4)
# =============================================================================
def test_pan_privacy_fp():
    print("=" * 72)
    print("TEST 4: Twin-Block Bilinear F_p Identity, Lemma 4.1 & Robust Decoder (Thm 4)")
    print("=" * 72)
    rng = random.Random(2026)

    # 4a. Twin-block padded prefix & Exact Bilinear F_p identity + Symmetrized Differencing
    d_prime, b, m = 16, 4, 5
    x_tilde = [rng.randint(0, 1) for _ in range(d_prime)]
    y_vec = [rng.choice((-1, 1)) for _ in range(d_prime)]
    y_tilde = [(v + 1) // 2 for v in y_vec]
    y_bar = [1 - v for v in y_tilde]
    z_vec = [2 * v - 1 for v in x_tilde]

    def build_twin_prefix(x_bits):
        # Active blocks B_j = [2*j*b .. (2*j+1)*b - 1], twin blocks B'_j = [(2*j+1)*b .. (2*j+2)*b - 1]
        prefix = []
        for j, bit in enumerate(x_bits):
            base = (2 * j) * b if bit == 1 else (2 * j + 1) * b
            for off in range(b):
                prefix.extend([base + off] * m)
        return prefix

    def build_suffix(y_bits):
        suffix = []
        for j, bit in enumerate(y_bits):
            if bit == 1:
                base = (2 * j) * b
                for off in range(b):
                    suffix.extend([base + off] * m)
        return suffix

    sig1 = build_twin_prefix(x_tilde)
    assert len(sig1) == b * m * d_prime, "Twin-block prefix must have fixed deterministic length!"
    # Flip single coordinate x_tilde[0] and verify exact substitution distance = b*m at fixed positions
    x_flip = [1 - x_tilde[0]] + x_tilde[1:]
    sig1_flip = build_twin_prefix(x_flip)
    assert len(sig1_flip) == len(sig1)
    subst_dist = sum(1 for a, c in zip(sig1, sig1_flip) if a != c)
    assert subst_dist == b * m, f"Expected substitution distance {b*m}, got {subst_dist}"

    sig2_plus = build_suffix(y_tilde)
    sig2_minus = build_suffix(y_bar)

    def stream_fp(stream, p):
        freq = {}
        for item in stream:
            freq[item] = freq.get(item, 0) + 1
        if p == 0.0:
            return float(len(freq))
        return sum(float(c) ** p for c in freq.values())

    dot_xy = sum(a * c for a, c in zip(x_tilde, y_tilde))
    sum_y = sum(y_tilde)
    sum_y_vec = sum(y_vec)
    dot_zy = sum(a * c for a, c in zip(z_vec, y_vec))

    for p in [0.0, 0.25, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0, 4.0]:
        mp = 1.0 if p == 0.0 else float(m) ** p
        fp_plus = stream_fp(sig1 + sig2_plus, p)
        fp_minus = stream_fp(sig1 + sig2_minus, p)
        formula_plus = b * mp * d_prime + b * mp * sum_y + (2.0**p - 2.0) * b * mp * dot_xy
        assert abs(fp_plus - formula_plus) < 1e-9, f"Twin-block identity mismatch at p={p}"
        diff_formula = (2.0**(p - 1.0)) * b * mp * sum_y_vec + 0.5 * (2.0**p - 2.0) * b * mp * dot_zy
        assert abs((fp_plus - fp_minus) - diff_formula) < 1e-9, f"Differencing mismatch at p={p}"
    print(f"  Twin-block fixed prefix length t_0={len(sig1)} and exact subst distance b*m={subst_dist} verified.")
    print("  Twin-block Bilinear F_p identity & Symmetrized Differencing verified to < 1e-9 for p in [0, 4].")

    # 4b. Exhaustive check of Lemma 4.1 at exact m_q = 400*d' (d' = 6 -> 3^6 - 1 = 728 nonzero vectors)
    d_lem = 6
    m_q_lem = 400 * d_lem  # 2400 rows (exact theorem parameter)
    Y_lem = [[rng.choice((-1, 1)) for _ in range(d_lem)] for _ in range(m_q_lem)]
    min_good_frac = 1.0
    for u in itertools.product((-2, 0, 2), repeat=d_lem):
        norm_sq = sum(v * v for v in u)
        if norm_sq == 0:
            continue
        thr_sq = 0.25 * norm_sq  # (0.5 * ||u||_2)^2
        good = 0
        for row in Y_lem:
            ip = sum(r * v for r, v in zip(row, u))
            if ip * ip >= thr_sq - 1e-12:
                good += 1
        frac = good / m_q_lem
        if frac < min_good_frac:
            min_good_frac = frac
    print(f"  Exhaustive Lemma 4.1 check (d'={d_lem}, exact m_q=400*d'={m_q_lem}, all 728 nonzero u):")
    print(f"    Minimum fraction of rows with |<y, u>| >= 0.5*||u||_2: {min_good_frac:.4f} >= 0.10")
    assert min_good_frac >= 0.10

    # 4c. End-to-end robust decoder at exact m_q = 400*d' (d' = 8, m_q = 3200, 2^8 = 256 candidates)
    d_p = 8
    m_q = 400 * d_p  # exact theorem parameter
    Y = [[rng.choice((-1, 1)) for _ in range(d_p)] for _ in range(m_q)]
    z_true = [rng.choice((-1, 1)) for _ in range(d_p)]
    eps_p, delta_p = math.log(2) / 2.0, 0.025
    dp_upper = (math.exp(eps_p) + delta_p) / (1.0 + math.exp(eps_p))

    all_bits = [tuple(1 if (mask >> j) & 1 else -1 for j in range(d_p)) for mask in range(1 << d_p)]
    true_vals = [sum(row[j] * z_true[j] for j in range(d_p)) for row in Y]

    print(f"  Exact robust decoder at d'={d_p}, exact m_q=400*d'={m_q}, 4% adversarial row corruption:")
    print(f"    Single-bit ({eps_p:.3f}, {delta_p})-DP upper bound on avg bit accuracy: {dp_upper:.3f}")
    for eta_frac in [0.06, 0.20, 0.60]:
        eta = eta_frac * math.sqrt(d_p)
        a = [tv + rng.uniform(-2.0 * eta, 2.0 * eta) for tv in true_vals]
        bad_idx = rng.sample(range(m_q), int(0.04 * m_q))
        for idx in bad_idx:
            a[idx] += rng.choice((-1e6, 1e6))

        thr = 2.0 * eta + 1e-9
        best_matches = -1
        best_w = None
        for w in all_bits:
            matches = 0
            for k in range(m_q):
                row = Y[k]
                val = (row[0]*w[0] + row[1]*w[1] + row[2]*w[2] + row[3]*w[3]
                       + row[4]*w[4] + row[5]*w[5] + row[6]*w[6] + row[7]*w[7])
                if abs(val - a[k]) <= thr:
                    matches += 1
            if matches > best_matches:
                best_matches = matches
                best_w = w
        bit_acc = sum(1 for j in range(d_p) if best_w[j] == z_true[j]) / d_p
        status = "VIOLATES DP!" if bit_acc > dp_upper else "within DP bound"
        print(f"    eta = {eta_frac:.2f}*sqrt(d') = {eta:.2f} -> bit accuracy = {bit_acc:.3f} ({status})")
        if eta_frac == 0.06:
            assert bit_acc > 0.90 > dp_upper
    print("  [PASS] Twin-block Bilinear F_p identity, Lemma 4.1, and robust decoder verified.\n")


# =============================================================================
# TEST 5: Regression Audit for Withdrawn Theorem 5C & Theorem 5A Binary Search
# =============================================================================
def test_regressions_and_5a():
    print("=" * 72)
    print("TEST 5: Withdrawn Theorem 5C Regression Counterexamples & Theorem 5A Audit")
    print("=" * 72)
    rng = random.Random(7)

    # 5a. Regression (Fable §1.1): Falsify path-independence of naive Monotone Count-Min
    eps, delta = 0.5, 1e-4
    w = 10
    r = math.ceil(math.log2(4.0 * 10000 / delta))
    s = math.sqrt(2.0 * r) * math.sqrt(2.0 * math.log(2.5 / delta)) / eps
    T_base = math.ceil(5.0 * s * math.sqrt(2.0 * math.log(40.0 * r / delta)))
    T = 4 * T_base
    tau = 0.5 * T
    P = 2305843009213693951

    n_heavy = int(0.48 * T)
    n_light = T - n_heavy
    y_item = 42
    path_indep_failures = 0
    trials_5a = 10
    for _ in range(trials_5a):
        a_h = [rng.randrange(1, P) for _ in range(r)]
        b_h = [rng.randrange(0, P) for _ in range(r)]
        def cols_of(x):
            return [((a_h[j] * x + b_h[j]) % P) % w for j in range(r)]
        C = [[rng.gauss(0.0, s) for _ in range(w)] for _ in range(r)]
        L_set = set()
        # 0.48*T copies of y, THEN 0.52*T distinct light items
        y_cols = cols_of(y_item)
        for _ in range(n_heavy):
            min_v = float("inf")
            for j in range(r):
                C[j][y_cols[j]] += 1.0
                if C[j][y_cols[j]] < min_v:
                    min_v = C[j][y_cols[j]]
            if min_v >= tau:
                L_set.add(y_item)
        for light_id in range(1000, 1000 + n_light):
            lc = cols_of(light_id)
            min_v = float("inf")
            for j in range(r):
                C[j][lc[j]] += 1.0
                if C[j][lc[j]] < min_v:
                    min_v = C[j][lc[j]]
            if min_v >= tau:
                L_set.add(light_id)
        final_y_min = min(C[j][y_cols[j]] for j in range(r))
        # Path-independence fails when y not in L_set yet final_y_min >= tau
        if (y_item not in L_set) and (final_y_min >= tau):
            path_indep_failures += 1
    print(f"  [Regression 5a — Fable §1.1] Path-independence counterexample (0.48T heavy + 0.52T light):")
    print(f"    Identity L_T == {{x : min_j C_T[j, h_j(x)] >= tau}} FAILED in {path_indep_failures}/{trials_5a} runs (expected: all).")
    assert path_indep_failures == trials_5a

    # 5b. Regression (Fable §1.2): Attack A exact state+output privacy violation
    print("  [Regression 5b — Fable §1.2] Attack A exact state+output privacy violation:")
    for eps_a, delta_a in [(0.5, 1e-4), (0.5, 1e-6), (0.5, 1e-9), (0.1, 1e-6)]:
        r_a = math.ceil(math.log2(4.0 * 10000 / delta_a))
        s_a = math.sqrt(2.0 * r_a) * math.sqrt(2.0 * math.log(2.5 / delta_a)) / eps_a
        T_a = math.ceil(5.0 * s_a * math.sqrt(2.0 * math.log(40.0 * r_a / delta_a)))
        tau_a = 0.5 * T_a
        F = lambda n: (0.5 * (1.0 + math.erf((n - tau_a) / (s_a * math.sqrt(2.0))))) ** r_a
        max_prob = max(F(n) - F(n - 1) for n in range(int(tau_a), T_a))
        ratio = max_prob / delta_a
        print(f"    (eps={eps_a}, delta={delta_a:.0e}): Pr_sigma[E] = {max_prob:.4e} vs Pr_sigma'[E] = 0 ({ratio:.1f}x > delta)")
        assert max_prob > 100.0 * delta_a

    # 5c. Regression (Fable §1.3): Attack B state-only privacy violation (Monte Carlo)
    eps_b, delta_b = 0.5, 1e-4
    r_b = math.ceil(math.log2(4.0 * 10000 / delta_b))
    s_b = math.sqrt(2.0 * r_b) * math.sqrt(2.0 * math.log(2.5 / delta_b)) / eps_b
    T_b = math.ceil(5.0 * s_b * math.sqrt(2.0 * math.log(40.0 * r_b / delta_b)))
    tau_b = 0.5 * T_b
    # Choose n near mode of max(Z_j) + n ~ tau_b (where F(n) ~ 0.5)
    n_b = max(range(int(tau_b), T_b), key=lambda n: (0.5*(1+math.erf((n-tau_b)/(s_b*math.sqrt(2)))))**r_b - (0.5*(1+math.erf((n-1-tau_b)/(s_b*math.sqrt(2)))))**r_b)
    # Under sigma = y^n u vs sigma' = y^n u' (intrusion at t = n+1):
    # E = { y in L_{n+1} (i.e. min_j(Z_j + n) >= tau_b) AND min_j(Z_j + n + 1[h_j(u)=h_j(y)] - 1[h_j(u')=h_j(y)]) < tau_b }
    # Under sigma': C_j = Z_j + n + 1[h_j(u')=h_j(y)], so C_j - 1[h_j(u')=h_j(y)] = Z_j + n >= tau_b whenever y in L -> Pr_{sigma'}[E] = 0!
    # Under sigma: C_j = Z_j + n + 1[h_j(u)=h_j(y)], so if some row j has h_j(u')=h_j(y), h_j(u)!=h_j(y), and Z_j+n in [tau_b, tau_b+1), E occurs!
    mc_trials = 20000
    hits = 0
    for _ in range(mc_trials):
        zs = [rng.gauss(0.0, s_b) + n_b for _ in range(r_b)]
        if min(zs) >= tau_b:
            # Independent uniform collisions with prob 1/w = 0.1 each for u and u'
            for j in range(r_b):
                coll_u = 1 if rng.randrange(w) == 0 else 0
                coll_up = 1 if rng.randrange(w) == 0 else 0
                if zs[j] + coll_u - coll_up < tau_b:
                    hits += 1
                    break
    prob_b = hits / mc_trials
    print(f"  [Regression 5c — Fable §1.3] Attack B state-only leakage at (eps={eps_b}, delta={delta_b:.0e}):")
    print(f"    Monte Carlo Pr_sigma[E] = {prob_b:.4e} vs Pr_sigma'[E] = 0 ({prob_b/delta_b:.1f}x > delta)")
    assert prob_b > 5.0 * delta_b

    # 5d. Theorem 5A: Exhaustive DFS verification of non-adaptive outside-query bound |Q(r*)| <= 2*ceil(log2(n+1))
    max_q_ratio = 0.0
    for n in [10, 31, 32, 64, 100]:
        bound = 2 * math.ceil(math.log2(n + 1))
        for Delta in [0, 1, 2, 5, 10]:
            for r_star in range(n + 1):
                visited = set()
                outside = set()
                def dfs(lo, hi):
                    if hi - lo <= 1:
                        est = 0.5 * (lo + hi)
                        assert abs(est - r_star) <= Delta + 0.5 + 1e-9
                        return
                    if (lo, hi) in visited:
                        return
                    visited.add((lo, hi))
                    mid = (lo + hi) // 2
                    if mid < r_star - Delta:
                        outside.add(mid)
                        dfs(mid, hi)
                    elif mid > r_star + Delta:
                        outside.add(mid)
                        dfs(lo, mid)
                    else:
                        dfs(mid, hi)
                        dfs(lo, mid)
                dfs(0, n)
                assert len(outside) <= bound
                max_q_ratio = max(max_q_ratio, len(outside) / bound)
    print(f"  [Check 5d — Theorem 5A] Binary-search outside-query bound verified exhaustively:")
    print(f"    max |Q(r*)| / (2*ceil(log2(n+1))) = {max_q_ratio:.3f} <= 1.0, error <= Delta + 0.5 always.")
    print("  [PASS] All withdrawn-5C counterexamples reproduced & Theorem 5A bound verified.\n")


if __name__ == "__main__":
    test_boyer_moore_lipschitz()
    test_bucket_capping()
    test_disj_reductions()
    test_pan_privacy_fp()
    test_regressions_and_5a()
    print("ALL 5 VERIFICATION & REGRESSION SUITES PASSED!")
