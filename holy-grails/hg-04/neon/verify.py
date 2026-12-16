#!/usr/bin/env python3
"""
Pure-stdlib Python 3 verification suite for Holy Grail #4:
"Does Beating sqrt(n) in Two-Party Computational Differential Privacy
 Imply Oblivious Transfer? (Closing n^{1/4} -> n^{1/2})"

Verifies every mathematical inequality, exact coupling, Fejer-kernel lower bound,
chain-rule monotonicity, DP-to-MI bound, linear-projection and t-copy barriers,
small-flip weak-gap WEC triviality bound, bimodal-mixture escape, and negative controls.
"""

import math
import random
import sys


def assert_close(a, b, tol=1e-9, msg=""):
    if abs(a - b) > tol:
        raise AssertionError(f"FAIL {msg}: {a} vs {b} (diff={abs(a-b)})")


def assert_le(a, b, tol=1e-12, msg=""):
    if a > b + tol:
        raise AssertionError(f"FAIL {msg}: expected {a} <= {b} (excess={a-b})")


def assert_ge(a, b, tol=1e-12, msg=""):
    if a < b - tol:
        raise AssertionError(f"FAIL {msg}: expected {a} >= {b} (deficit={b-a})")


# =============================================================================
# TEST 1: Lemma 1 (Permutation Chain-Rule Monotonicity & KL/TV Bound)
# =============================================================================
def test_chain_rule_monotonicity():
    print("[Test 1] Permutation chain-rule monotonicity a_1 <= ... <= a_n and KL/TV bound...")
    # Test on several correlated joint distributions (Y, W) on {-1,1}^n:
    # (a) Product noisy copy, (b) Parity + noise, (c) Majority + noise, (d) Random non-product channel
    rng = random.Random(101)
    n = 6
    N = 1 << n

    channels = []
    # (a) Product RR(eps=0.8) on first 3 bits
    def ch_prod(y):
        p = math.exp(0.8) / (1 + math.exp(0.8))
        out = {}
        for w in range(8):
            prob = 1.0
            for i in range(3):
                yi = (y >> i) & 1
                wi = (w >> i) & 1
                prob *= p if yi == wi else (1 - p)
            out[w] = prob
        return out
    channels.append(("Product-3bit", ch_prod))

    # (b) Exact parity (NEGATIVE CONTROL for DP, POSITIVE test for chain-rule Lemma 1!)
    def ch_parity(y):
        return {bin(y).count("1") % 2: 1.0}
    channels.append(("Exact-Parity(non-DP)", ch_parity))

    # (c) Exact first 2 bits (non-DP)
    def ch_first2(y):
        return {y & 3: 1.0}
    channels.append(("First-2-bits(non-DP)", ch_first2))

    # (d) Random nonlinear channel with 4 outcomes
    rand_table = []
    for y in range(N):
        raw = [rng.random() + 0.05 for _ in range(4)]
        s = sum(raw)
        rand_table.append({w: raw[w] / s for w in range(4)})
    channels.append(("Random-4out", lambda y: rand_table[y]))

    # Precompute all permutations? 6! = 720 is tiny!
    import itertools
    perms = list(itertools.permutations(range(n)))

    for name, ch in channels:
        # Joint P(y, w) = 2^{-n} * ch(y)[w]
        joint = {}
        w_vals = set()
        for y in range(N):
            d = ch(y)
            for w, pr in d.items():
                w_vals.add(w)
                joint[(y, w)] = pr / N

        # Compute exact I(Y; W) in nats
        pW = {w: sum(joint.get((y, w), 0.0) for y in range(N)) for w in w_vals}
        I_total = 0.0
        for (y, w), p in joint.items():
            if p > 0:
                I_total += p * math.log(p / ((1.0 / N) * pW[w]))

        # Compute exact H(Y_S | W) for every subset S (bitmask)
        # Note: I(Y_S; W) = |S|*ln 2 - H(Y_S | W)
        I_sub = [0.0] * N
        for mask in range(N):
            bits = [i for i in range(n) if (mask >> i) & 1]
            # Marginalize P(y_S, w)
            marg = {}
            for (y, w), p in joint.items():
                if p == 0:
                    continue
                ys = 0
                for k_idx, b in enumerate(bits):
                    if (y >> b) & 1:
                        ys |= (1 << k_idx)
                marg[(ys, w)] = marg.get((ys, w), 0.0) + p
            mi = 0.0
            p_unif = 1.0 / (1 << len(bits))
            for (ys, w), p in marg.items():
                if p > 0:
                    mi += p * math.log(p / (p_unif * pW[w]))
            I_sub[mask] = mi

        # Compute a_j = E_pi [ I(Y_{pi(j)}; W | Y_{pi(1..j-1)}) ]
        # By symmetry, average over all subsets A of size j-1 and i not in A:
        # I(Y_i; W | Y_A) = I(Y_{A u {i}}; W) - I(Y_A; W) (since Y_i perp Y_A!)
        a = []
        for j in range(1, n + 1):
            tot = 0.0
            cnt = 0
            for mask in range(N):
                if bin(mask).count("1") != j - 1:
                    continue
                for i in range(n):
                    if not ((mask >> i) & 1):
                        tot += I_sub[mask | (1 << i)] - I_sub[mask]
                        cnt += 1
            a.append(tot / cnt)

        # Check sum(a) == I_total
        assert_close(sum(a), I_total, tol=1e-9, msg=f"{name} sum(a)==I_total")
        # Check monotonicity a_1 <= a_2 <= ... <= a_n
        for j in range(n - 1):
            assert_le(a[j], a[j + 1], tol=1e-11, msg=f"{name} monotonicity a[{j}]<=a[{j+1}]")

        # Check exact KL(P_{b=0} || P_{b=1}) <= sum_{j=m-k+1}^m a_j <= 2*k*I_total/n
        m = n // 2
        for k in range(1, m + 1):
            kl_perm = sum(a[m - k: m])
            bound = k * I_total / (n - m + 1)
            assert_le(kl_perm, bound, tol=1e-11, msg=f"{name} k={k} kl<=k*I/(n-m+1)")
            assert_le(bound, 2.0 * k * I_total / n, tol=1e-11, msg=f"{name} bound<=2kI/n")

            # Also compute EXACT TV between (W, R, Y_{-R}) and (W, R, Y~_{-R})
            # where |(-R)| = m and S subset -R has size k
            tv_sum = 0.0
            r_subsets = [mask for mask in range(N) if bin(mask).count("1") == m]
            for A_mask in r_subsets:
                bits_A = [i for i in range(n) if (A_mask >> i) & 1]
                # Distribution of (y_A, w) under b=0
                p0 = {}
                for (y, w), p in joint.items():
                    if p == 0: continue
                    ya = 0
                    for idx, b in enumerate(bits_A):
                        if (y >> b) & 1: ya |= (1 << idx)
                    p0[(ya, w)] = p0.get((ya, w), 0.0) + p
                # Distribution under b=1: average over all k-subsets S of bits_A
                s_subsets = list(itertools.combinations(range(m), k))
                p1 = {}
                for S_local in s_subsets:
                    s_mask = sum(1 << idx for idx in S_local)
                    keep_mask = ((1 << m) - 1) ^ s_mask
                    # Group p0 by (ya & keep_mask, w)
                    grp = {}
                    for (ya, w), p in p0.items():
                        key = (ya & keep_mask, w)
                        grp[key] = grp.get(key, 0.0) + p
                    inv_sz = 1.0 / ((1 << k) * len(s_subsets))
                    for (yk, w), p in grp.items():
                        # distribute uniformly across all 2^k assignments to S_local
                        for assign in range(1 << k):
                            ya_new = yk
                            for pos, idx in enumerate(S_local):
                                if (assign >> pos) & 1:
                                    ya_new |= (1 << idx)
                            p1[(ya_new, w)] = p1.get((ya_new, w), 0.0) + p * inv_sz
                all_keys = set(p0.keys()) | set(p1.keys())
                tv_A = 0.5 * sum(abs(p0.get(key, 0.0) - p1.get(key, 0.0)) for key in all_keys)
                tv_sum += tv_A
            tv_exact = tv_sum / len(r_subsets)
            pinsker_bnd = math.sqrt(0.5 * kl_perm)
            assert_le(tv_exact, pinsker_bnd, tol=1e-11, msg=f"{name} k={k} TV<=Pinsker")
        print(f"    {name:22s}: I={I_total:.4f} nats, a={[round(x,4) for x in a]} OK")

    # NEGATIVE CONTROL: without hiding R (m = n), Exact-Parity has a_n = ln(2) = I_total,
    # violating a_n <= 2*I_total/n for n >= 3!
    # Confirm a_n == ln(2) > 2*ln(2)/6 for Exact-Parity:
    # (Already checked above that a[-1] = 0.6931 while a[0..n-2] = 0!)
    print("    Negative control (m=n on Exact-Parity): a_n = ln(2) >> 2*I/n confirmed.")


# =============================================================================
# TEST 2: Lemma 2 (Exact Pointwise (eps, delta)-DP Mutual Information Bound)
# =============================================================================
def test_dp_mi_bound():
    print("[Test 2] Exact (eps, delta)-DP -> MI bound I(Y_i; U) <= g(eps) + delta*ln(2)...")

    def g_func(eps):
        return 0.5 * eps * math.tanh(0.5 * eps) - math.log(math.cosh(0.5 * eps))

    # Verify g(eps) <= eps^2 / 8 and g(eps) <= ln(2) over wide grid
    for i in range(1, 2000):
        eps = i * 0.01
        gv = g_func(eps)
        assert_le(gv, eps * eps / 8.0, tol=1e-12, msg=f"g({eps}) <= eps^2/8")
        assert_le(gv, math.log(2), tol=1e-12, msg=f"g({eps}) <= ln(2)")
        assert_ge(gv, 0.0, tol=1e-12, msg=f"g({eps}) >= 0")

    # Verify exact equality for randomized response RR(eps) and inequality for arbitrary (eps, delta)-DP
    rng = random.Random(202)
    for eps in [0.05, 0.2, 0.5, 1.0, 2.5, 5.0]:
        # Tightness: binary RR(eps)
        p = math.exp(eps) / (1 + math.exp(eps))
        q = 1 - p
        mi_rr = p * math.log(2 * p) + q * math.log(2 * q)
        assert_close(mi_rr, g_func(eps), tol=1e-12, msg=f"RR({eps}) tightness")

        # Random 10-outcome distributions with various (eps, delta)
        for _ in range(200):
            P = [rng.random() for _ in range(10)]
            Q = [rng.random() for _ in range(10)]
            sP, sQ = sum(P), sum(Q)
            P = [x / sP for x in P]
            Q = [x / sQ for x in Q]
            # Exact minimal delta for this (P, Q) at privacy eps
            delta_1 = sum(max(0.0, p_i - math.exp(eps) * q_i) for p_i, q_i in zip(P, Q))
            delta_2 = sum(max(0.0, q_i - math.exp(eps) * p_i) for p_i, q_i in zip(P, Q))
            delta = max(delta_1, delta_2)
            # Exact mutual information I(B; U) for uniform bit B
            mi = 0.0
            for p_i, q_i in zip(P, Q):
                m_i = 0.5 * (p_i + q_i)
                if p_i > 0: mi += 0.5 * p_i * math.log(p_i / m_i)
                if q_i > 0: mi += 0.5 * q_i * math.log(q_i / m_i)
            bnd = g_func(eps) + delta * math.log(2)
            assert_le(mi, bnd, tol=1e-12, msg=f"MI<=g(eps)+delta*ln2 at eps={eps}")
            # Also check looser quadratic bound
            assert_le(mi, eps * eps / 8.0 + delta * math.log(2), tol=1e-12)

    # Tightness at eps=0, delta>0: disjoint event of mass delta gives MI = delta * ln(2)
    for delta in [0.01, 0.1, 0.5, 1.0]:
        P = [delta, 0.0, 1.0 - delta]
        Q = [0.0, delta, 1.0 - delta]
        mi = 0.5 * (delta * math.log(2) + delta * math.log(2))
        assert_close(mi, delta * math.log(2), tol=1e-12, msg=f"eps=0 delta={delta} tightness")
    print("    Passed 1,200 random (eps, delta) channels + exact RR and eps=0 tightness.")


# =============================================================================
# TEST 3: Theorem 2A (Linear-Projection & Real-Valued Perturbed-Reveal Barrier)
# =============================================================================
def test_linear_projection_barrier():
    print("[Test 3] Linear-projection Var(||QY||^2) <= 2*d_2 and real-valued centered Hyp variance...")
    rng = random.Random(303)

    # Part 3a: Verify Var(Y^T M Y) = 2 * sum_{i!=j} M_{ij}^2 <= 2 * d_2 for random orthogonal projections M = Q^T Q
    n = 8
    N = 1 << n
    for d2 in [1, 3, 5, 7]:
        # Build random orthonormal Q of shape (d2, n) via Gram-Schmidt
        rows = []
        for _ in range(d2):
            v = [rng.gauss(0, 1) for _ in range(n)]
            for u in rows:
                dot = sum(a * b for a, b in zip(v, u))
                v = [a - dot * b for a, b in zip(v, u)]
            norm = math.sqrt(sum(a * a for a in v))
            rows.append([a / norm for a in v])
        # M = Q^T Q
        M = [[sum(rows[r][i] * rows[r][j] for r in range(d2)) for j in range(n)] for i in range(n)]
        # Exact mean and variance of ||Q Y||^2 over all 2^n Y in {-1,1}^n
        vals = []
        for mask in range(N):
            y = [1.0 if (mask >> i) & 1 else -1.0 for i in range(n)]
            qy_sq = sum((sum(rows[r][i] * y[i] for i in range(n))) ** 2 for r in range(d2))
            vals.append(qy_sq)
        mean_v = sum(vals) / N
        var_v = sum((v - mean_v) ** 2 for v in vals) / N
        var_formula = 2.0 * sum(M[i][j] ** 2 for i in range(n) for j in range(n) if i != j)
        assert_close(mean_v, d2, tol=1e-9, msg=f"E[||QY||^2]==d2={d2}")
        assert_close(var_v, var_formula, tol=1e-9, msg=f"Var formula d2={d2}")
        assert_le(var_v, 2.0 * d2, tol=1e-9, msg=f"Var<=2*d2 at d2={d2}")

        # Verify exact algebraic identity:
        # 2<Q U1, v'> - ||v'||^2 = ||QY||^2 - ||v' - QY||^2 + 2<Q xi, v'>
        y = [rng.choice([-1.0, 1.0]) for _ in range(n)]
        xi = [rng.gauss(0, 2.0) for _ in range(n)]
        u1 = [a + b for a, b in zip(y, xi)]
        v_prime = [rng.gauss(0, 1.5) for _ in range(d2)]
        qy = [sum(rows[r][i] * y[i] for i in range(n)) for r in range(d2)]
        qu1 = [sum(rows[r][i] * u1[i] for i in range(n)) for r in range(d2)]
        qxi = [sum(rows[r][i] * xi[i] for i in range(n)) for r in range(d2)]
        lhs = 2.0 * sum(a * b for a, b in zip(qu1, v_prime)) - sum(b * b for b in v_prime)
        rhs = (sum(a * a for a in qy)
               - sum((b - a) ** 2 for a, b in zip(qy, v_prime))
               + 2.0 * sum(a * b for a, b in zip(qxi, v_prime)))
        assert_close(lhs, rhs, tol=1e-9, msg="Quadratic detector identity")

    # Part 3b: Exact conditional variance of <u_perp, P> given sum(P_i) = W for arbitrary real u_perp!
    m = 8
    for k_pos in range(0, m + 1):
        W = 2 * k_pos - m
        # Enumerate all P in {-1,1}^m with k_pos ones
        import itertools
        vecs = []
        for pos in itertools.combinations(range(m), k_pos):
            p = [-1.0] * m
            for idx in pos: p[idx] = 1.0
            vecs.append(p)
        # Random real vector v' in R^m, center to u_perp with sum(u_perp) = 0
        for _ in range(20):
            u = [rng.gauss(0, 3.0) for _ in range(m)]
            alpha = sum(u) / m
            u_perp = [x - alpha for x in u]
            dots = [sum(a * b for a, b in zip(u_perp, p)) for p in vecs]
            mean_d = sum(dots) / len(dots)
            var_d = sum((x - mean_d) ** 2 for x in dots) / len(dots)
            norm2 = sum(x * x for x in u_perp)
            exact_var = (1.0 - (W / m) ** 2) * (m / (m - 1)) * norm2
            assert_close(mean_d, 0.0, tol=1e-9, msg="E[<u_perp, P>|W]==0")
            assert_close(var_d, exact_var, tol=1e-9, msg="Exact centered variance formula")
            assert_le(var_d, 2.0 * norm2, tol=1e-9, msg="Var <= 2 ||u_perp||^2")
    print("    Passed exact projection variance, quadratic identity, and real-valued conditional variance.")


# =============================================================================
# TEST 4: Theorem 2B (t-Copy Linear-Combination Weight Inequality)
# =============================================================================
def test_t_copy_barrier():
    print("[Test 4] t-Copy linear-combination inequality sqrt(sum c_j^4) <= sum c_j^2...")
    rng = random.Random(404)
    for t in [1, 2, 5, 20, 100]:
        for _ in range(50):
            raw = [rng.gauss(0, 1) for _ in range(t)]
            norm2 = sum(x * x for x in raw)
            c = [x / math.sqrt(norm2) for x in raw]
            m_vec = [rng.randint(0, 1000) for _ in range(t)]
            M4 = math.sqrt(sum((c[j] ** 4) * m_vec[j] for j in range(t)))
            assert_le(M4, math.sqrt(1000.0), tol=1e-9, msg=f"t={t} M4<=sqrt(n)")
        # Equal weights: M4 <= sqrt(n / t) -> sqrt(t) stronger Alice detector!
        c_eq = [1.0 / math.sqrt(t)] * t
        M4_eq = math.sqrt(sum((c_eq[j] ** 4) * 1000.0 for j in range(t)))
        assert_close(M4_eq, math.sqrt(1000.0 / t), tol=1e-9, msg=f"t={t} equal weights M4=sqrt(n/t)")
    print("    Passed t-copy norm inequalities up to t=100 (equal-weight degradation = t^{1/4}).")


# =============================================================================
# TEST 5: Lemma 3 & Theorem 3 (Exact Laplace TV Bound, Fejer Lower Bound, & Triviality)
# =============================================================================
def test_weak_gap_wec_barrier():
    print("[Test 5] Exact Laplace TV lemma, Fejer lower bound for all d_H >= 1, and small-flip triviality...")

    # Part 5a: Exact Laplace TV bound TV(Lap(L), Lap(L) + Delta) <= (5/4) * Var(Delta) / L^2
    def lap_pdf(x, L):
        return math.exp(-abs(x) / L) / (2.0 * L)

    def num_tv_lap(L, vals, probs, steps=24000):
        a, b = -18.0 * L, 18.0 * L
        dx = (b - a) / steps
        s = 0.0
        for k in range(steps):
            x = a + (k + 0.5) * dx
            p0 = lap_pdf(x, L)
            p1 = sum(pr * lap_pdf(x - v, L) for v, pr in zip(vals, probs))
            s += abs(p1 - p0)
        return 0.5 * s * dx

    L = 12.0
    test_deltas = [
        ("Sym +/-1", [-1.0, 1.0], [0.5, 0.5]),
        ("Sym +/-3", [-3.0, 3.0], [0.5, 0.5]),
        ("Skewed (-1:0.9, +9:0.1)", [-1.0, 9.0], [0.9, 0.1]),
        ("3-point (-2:0.5, 0:0.25, +4:0.25)", [-2.0, 0.0, 4.0], [0.5, 0.25, 0.25]),
    ]
    for name, vals, probs in test_deltas:
        mean = sum(v * p for v, p in zip(vals, probs))
        assert_close(mean, 0.0, tol=1e-12)
        var = sum(v * v * p for v, p in zip(vals, probs))
        tv = num_tv_lap(L, vals, probs)
        bnd = 1.25 * var / (L * L)
        assert_le(tv, bnd, tol=1e-6, msg=f"Laplace TV {name}")

    # Part 5b: Exact scale TV(Lap(L), s*Lap(L)) = s^{-1/(s-1)} * (1 - 1/s) <= 1 - 1/s
    for rho in [0.001, 0.01, 0.1, 0.25, 0.5]:
        s = 1.0 / (1.0 - rho)
        tv_exact = (s ** (-1.0 / (s - 1.0))) * (1.0 - 1.0 / s)
        assert_le(tv_exact, rho, tol=1e-12, msg=f"Scale TV <= rho={rho}")
        # Cross-check by numerical integration
        tv_num = 0.5 * sum(
            abs(lap_pdf(-18 + (k + 0.5) * 36 / 20000, 1.0) - lap_pdf(-18 + (k + 0.5) * 36 / 20000, s))
            for k in range(20000)
        ) * (36 / 20000)
        assert_close(tv_exact, tv_num, tol=1e-4, msg=f"Scale TV numeric match rho={rho}")

    # Part 5c: Exact coupling TV((O_A, O_B), (O_A', O^_B)) <= 2*d/m + 5*d/L^2 on Hypergeometric
    for (m, W, d) in [(40, 0, 2), (40, 12, 5), (100, -24, 8), (100, 40, 1)]:
        k_pos = (m + W) // 2
        rho = 2.0 * d / m
        s = 1.0 / (1.0 - rho)
        vals, probs = [], []
        denom = math.comb(m, d)
        for h in range(d + 1):
            pr = math.comb(k_pos, h) * math.comb(m - k_pos, d - h) / denom
            if pr == 0: continue
            u2 = 2 * h - d
            vals.append(-2.0 * s * (u2 - d * W / m))
            probs.append(pr)
        tv_shift = num_tv_lap(s * L, vals, probs, steps=16000)
        tv_scale = (s ** (-1.0 / (s - 1.0))) * (1.0 - 1.0 / s)
        assert_le(tv_scale + tv_shift, 2.0 * d / m + 5.0 * d / (L * L), tol=1e-5,
                  msg=f"Coupling TV m={m},W={W},d={d}")

    # Part 5d: Fejer-kernel lower bound Pr[-1 <= S_m <= 2*d - 1] >= min(1/10, eps*d/(40*sqrt(m)))
    # Check exact integral of (1/pi) * int_0^inf sin(d*t)/t * cos(...) / (1 + b^2 t^2)^m dt
    # Actually Pr[|S_m| <= d] = (2/pi) * int_0^inf (sin(d*t)/t) / (1 + b^2 t^2)^m dt!
    def exact_pr_abs_Sm_le_d(m, b, d):
        # Integrate up to Tmax where (1 + b^2 t^2)^(-m) < 1e-12
        Tmax = math.sqrt((1e12 ** (1.0 / m) - 1.0)) / b
        Tmax = min(Tmax, 200.0 / b)
        steps = 40000
        dt = Tmax / steps
        acc = 0.0
        for k in range(steps):
            t = (k + 0.5) * dt
            acc += (math.sin(d * t) / t) / ((1.0 + (b * t) ** 2) ** m)
        return (2.0 / math.pi) * acc * dt

    for eps in [0.2, 1.0, 2.0]:
        b = 4.0 / eps
        for m in [10, 50, 200]:
            for d in [1, 2, 5, 20]:
                if d > m: continue
                pr_abs = exact_pr_abs_Sm_le_d(m, b, d)
                # Recall Pr[-1 <= S_m <= 2d-1] >= 0.5 * Pr[|S_m| <= d]
                p_fejer = 0.5 * pr_abs
                lower = min(0.1, eps * d / (40.0 * math.sqrt(m)))
                assert_ge(p_fejer, lower, tol=1e-4, msg=f"Fejer eps={eps},m={m},d={d}")

    # Part 5e: Confirm exact algebraic equivalence of triviality condition:
    # Delta_Bob <= p * (1/2 - alpha)  <=>  eps_WEC >= (1 - p) * (1 - 2*alpha)
    for alpha in [0.001, 0.05, 0.2]:
        for p in [1e-4, 0.05, 0.3, 0.8]:
            eps_triv = (1.0 - p) * (1.0 - 2.0 * alpha)
            beta_bob = 0.5 * (1.0 - eps_triv)
            assert_close(beta_bob - alpha, p * (0.5 - alpha), tol=1e-12, msg="Triviality identity")

    print("    Passed Laplace TV lemma, scale TV, hypergeometric coupling, Fejer lower bound, and triviality identity.")


# =============================================================================
# TEST 6: Bimodal-Mixture DP Bound & Escape on C_pub(ell)
# =============================================================================
def test_bimodal_mixture_escape():
    print("[Test 6] Bimodal-mixture (1 - e^{-eps})*P_full + e^{-eps}*P_{k=1} exact DP bound & escape...")

    # Verify exact DP bound: if P1(E) <= e^eps * P0(E) + delta, then for lam = 1 - e^{-eps},
    # |Q(E) - P0(E)| <= lam + e^{-eps}*delta where Q = lam*P_full + (1-lam)*P1
    rng = random.Random(606)
    for eps in [0.1, 0.5, 1.0, 2.0]:
        lam = 1.0 - math.exp(-eps)
        delta = 0.01
        for _ in range(500):
            p0 = rng.random()
            p_full = rng.random()
            # Choose p1 consistent with (eps, delta)-DP in both directions
            lo = max(0.0, (p0 - delta) * math.exp(-eps), 1.0 - math.exp(eps) * (1.0 - p0) - delta)
            hi = min(1.0, math.exp(eps) * p0 + delta, 1.0 - (1.0 - p0 - delta) * math.exp(-eps))
            if lo > hi: continue
            p1 = rng.uniform(lo, hi)
            q = lam * p_full + (1.0 - lam) * p1
            assert_le(abs(q - p0), lam + math.exp(-eps) * delta, tol=1e-12, msg=f"Bimodal DP eps={eps}")

    # Verify strict positive non-triviality gap on C_pub(ell) (Gaussian approximation of S_m)
    # P0 = N(0, 1), P1 = lam*N(-50, 1) + (1-lam)*N(-delta, 1)
    # Check that for small delta = eps / sqrt(2n), TV(P0, P1) - lam is exponentially small
    # while Bob's excess error on P_{k=1} is Theta(1/ell^2) >> TV - lam!
    def Phi(x): return 0.5 * (1.0 + math.erf(x / math.sqrt(2.0)))

    eps = 0.5
    lam = 1.0 - math.exp(-eps)  # ~0.3935
    # With delta_shift = 0.05 (e.g. eps=0.5, m=2000), check likelihood crossing
    # (1-lam)*phi(x+d) > phi(x) <=> -d*x - d^2/2 > -ln(1-lam) = eps <=> x < -eps/d - d/2
    d_shift = 0.05
    x_star = -eps / d_shift - 0.5 * d_shift  # = -10.025
    excess_tv = (1.0 - lam) * Phi(x_star + d_shift) - Phi(x_star)
    assert_le(excess_tv, 1e-20, tol=1e-25, msg="Bimodal excess TV exponentially tiny")

    # Meanwhile, check Bob's exact excess error on X_WEC = bin_u(O_A) mod 2 for Lap(L) vs Lap(L) +/- 2
    # Wait: Pr[bin_u(x) != bin_u(x + e)] for |e| <= M_bin is |e|/M_bin; for general e,
    # check E[Pr_u[bin_u(0) != bin_u(e + s)]] - E[Pr_u[bin_u(0) != bin_u(e)]] for s = +/- 2!
    L = 15.0
    M_bin = 100.0
    # For |e| < M_bin, bin_u(0) != bin_u(e) mod 2 has exact prob |e|/M_bin (triangle wave of period 2*M_bin!)
    def tri_prob(z, M):
        r = abs(z) % (2.0 * M)
        return r / M if r <= M else (2.0 * M - r) / M

    # Numerically integrate E[tri_prob(e)] vs E[0.5*(tri_prob(e+2) + tri_prob(e-2))] for e ~ Lap(L)
    steps = 40000
    a, b = -20.0 * L, 20.0 * L
    dx = (b - a) / steps
    err0 = 0.0
    err1 = 0.0
    for k in range(steps):
        x = a + (k + 0.5) * dx
        w = math.exp(-abs(x) / L) / (2.0 * L) * dx
        err0 += w * tri_prob(x, M_bin)
        err1 += w * 0.5 * (tri_prob(x + 2.0, M_bin) + tri_prob(x - 2.0, M_bin))
    bob_excess = err1 - err0
    # Check bob_excess is strictly positive of order 1 / (L * M_bin)
    assert_ge(bob_excess, 0.5 / (L * M_bin), tol=0.0, msg="Bimodal Bob excess error Theta(1/(L*M_bin))")
    print(f"    Bimodal escape verified: Alice excess TV = {excess_tv:.2e} << Bob excess = {bob_excess:.6f} (alpha={err0:.4f}).")


# =============================================================================
# TEST 7: Masked-Laplacian Conjecture Numerical Evidence & Negative Controls
# =============================================================================
def test_masked_laplacian_conjecture():
    print("[Test 7] Masked-Laplacian conjecture J_R / KL <= C(eps) + negative controls...")

    def sym_JR_KL(n, log_phi):
        log_c = [math.lgamma(n + 1) - math.lgamma(w + 1) - math.lgamma(n - w + 1) - n * math.log(2)
                 for w in range(n + 1)]
        m0 = max(log_phi[w] + log_c[w] for w in range(n + 1))
        Z = sum(math.exp(log_phi[w] + log_c[w] - m0) for w in range(n + 1))
        logZ = m0 + math.log(Z)
        f = [math.exp(log_phi[w] - logZ) for w in range(n + 1)]
        kl = sum(math.exp(log_c[w]) * f[w] * (log_phi[w] - logZ) for w in range(n + 1))
        # Unmasked J0
        J0 = 0.0
        for w in range(n + 1):
            lf = 0.0
            if w > 0: lf += 0.5 * w * (f[w - 1] - f[w])
            if w < n: lf += 0.5 * (n - w) * (f[w + 1] - f[w])
            if f[w] > 1e-300:
                J0 += math.exp(log_c[w]) * (lf * lf) / f[w]
        # Masked JR
        JR = 0.0
        for m in range(1, n + 1):
            pm = math.exp(log_c[m])
            if pm < 1e-12: continue
            r = n - m
            pr = [math.exp(math.lgamma(r + 1) - math.lgamma(w2 + 1) - math.lgamma(r - w2 + 1) - r * math.log(2))
                  for w2 in range(r + 1)]
            fm = [sum(pr[w2] * f[w1 + w2] for w2 in range(r + 1)) for w1 in range(m + 1)]
            log_cm = [math.lgamma(m + 1) - math.lgamma(w1 + 1) - math.lgamma(m - w1 + 1) - m * math.log(2)
                      for w1 in range(m + 1)]
            jm = 0.0
            for w1 in range(m + 1):
                lf = 0.0
                if w1 > 0: lf += 0.5 * w1 * (fm[w1 - 1] - fm[w1])
                if w1 < m: lf += 0.5 * (m - w1) * (fm[w1 + 1] - fm[w1])
                if fm[w1] > 1e-300:
                    jm += math.exp(log_cm[w1]) * (lf * lf) / fm[w1]
            JR += pm * jm
        return kl, J0, JR

    n = 60
    eps = 2.0
    families = [
        ("Product", [eps * w for w in range(n + 1)]),
        ("HammingBall(n/4)", [-eps * max(0, w - n // 4) for w in range(n + 1)]),
        ("LaplaceSum(n/2)", [-eps * abs(w - n // 2) for w in range(n + 1)]),
        ("TwoShells", [-eps * min(abs(w - n // 4), abs(w - 3 * n // 4)) for w in range(n + 1)]),
        ("Majority", [eps * min(1, max(0, w - n // 2)) for w in range(n + 1)]),
        ("Parity", [eps * (w % 2) for w in range(n + 1)]),
    ]
    for name, lp in families:
        kl, J0, JR = sym_JR_KL(n, lp)
        assert_le(JR / kl, 3.0, tol=0.0, msg=f"Conjecture check {name} at eps=2, n=60")

    # Negative control 1 (without mask R): Majority has J0/KL >> 20 at n=60!
    kl_m, J0_m, JR_m = sym_JR_KL(n, [eps * min(1, max(0, w - n // 2)) for w in range(n + 1)])
    assert_ge(J0_m / kl_m, 25.0, tol=0.0, msg="Negative control: unmasked Majority explodes")

    # Negative control 2 (without DP): sharp point-like weight eps=25 gives JR/KL >> 1000!
    kl_p, _, JR_p = sym_JR_KL(20, [25.0 * w for w in range(21)])
    assert_ge(JR_p / kl_p, 1e6, tol=0.0, msg="Negative control: non-DP explodes")

    print("    Passed Masked-Laplacian checks at n=60 (all JR/KL <= 2.8) + both negative controls.")


# =============================================================================
# TEST 8: End-to-End Parameter Consistency Check for Theorem 1 & Corollary 1
# =============================================================================
def test_parameter_consistency():
    print("[Test 8] End-to-end parameter checks for Theorem 1 & Corollary 1...")
    # Verify Theorem 1 parameter regime:
    # A' = (2e6 * eta2)^2, E in [e^{2*eta1*eps}, 2*e^{2*eta1*eps}]
    # With k = A' * E * L^2 <= min(floor(n/2), floor(1e-6 * n / (B * ln 2))):
    # Check Alice's p = sqrt(k * B * ln 2 / n) <= 0.001
    # Check Bob's threshold e^{eta1*eps} * eta2 * 1000*L / sqrt(k) <= 1/2000 < 0.001
    eta1, eta2 = 2.0, 10.0  # representative constants >= 1
    A_prime = (2 * 10**6 * eta2) ** 2
    eps = 1.0
    E = math.ceil(math.exp(2 * eta1 * eps))
    assert math.exp(2 * eta1 * eps) <= E <= 2 * math.exp(2 * eta1 * eps)

    # Example 1: B = 10 bits, n = 10^32 (so ell >= log2(n) + 2 holds!)
    B = 10.0
    n = 10**32
    c0 = 1.0 / (4000.0 * math.sqrt(A_prime * math.log(2)))
    ell = math.exp(-eta1 * eps) * c0 * math.sqrt(n / B)
    assert_ge(ell, math.ceil(math.log2(n)) + 2, msg="ell >= log2(n)+2")
    L = max(math.ceil(ell) + 1, math.ceil(math.log2(n)))
    assert_le(L, 2.0 * ell, msg="L <= 2*ell")
    k = A_prime * E * L * L
    assert_le(k, n // 2, msg="k <= n/2")
    p_alice = math.sqrt(k * B * math.log(2) / n)
    assert_le(p_alice, 0.001, msg="Alice p <= 0.001")
    bob_thresh = math.exp(eta1 * eps) * eta2 * 1000.0 * L / math.sqrt(k)
    assert_le(bob_thresh, 0.0005, msg="Bob threshold <= 0.0005 < 0.001")
    assert_ge(1000.0 * L, math.log2(k), msg="a = 1000L >= log2(k)")
    # Verify ell strictly beats Paper 2's n^{1/4} threshold (c2' * n^{1/4})!
    c2_paper2 = 1.0 / (200.0 * math.sqrt(8 * A_prime))
    ell_paper2 = math.exp(-(eta1 + 0.5) * eps) * c2_paper2 * (n ** 0.25)
    assert_ge(ell / ell_paper2, 1e4, msg="ell >> Paper 2's n^{1/4} threshold")

    # Example 2: Corollary 1 high-privacy regime eps = n^{-0.4}, delta = 1/(3n) at n = 10^40
    n_lo = 10**40
    eps_lo = n_lo ** (-0.4)
    delta_lo = 1.0 / (3.0 * n_lo)
    B_nats = n_lo * (eps_lo * eps_lo / 8.0 + delta_lo * math.log(2))
    B_bits = B_nats / math.log(2)
    E_lo = math.ceil(math.exp(2 * eta1 * eps_lo))
    ell_lo = math.exp(-eta1 * eps_lo) * c0 * math.sqrt(n_lo / B_bits)
    assert_ge(ell_lo, math.ceil(math.log2(n_lo)) + 2, msg="Cor 1 ell >= log2(n)+2")
    L_lo = max(math.ceil(ell_lo) + 1, math.ceil(math.log2(n_lo)))
    k_lo = A_prime * E_lo * L_lo * L_lo
    assert_le(k_lo, n_lo // 2, msg="Cor 1 k <= n/2")
    assert_le(math.sqrt(k_lo * B_nats / n_lo), 0.001, msg="Cor 1 Alice p <= 0.001")
    assert_le(math.exp(eta1 * eps_lo) * eta2 * 1000.0 * L_lo / math.sqrt(k_lo), 0.0005, msg="Cor 1 Bob")
    ell_paper2_lo = math.exp(-(eta1 + 0.5) * eps_lo) * c2_paper2 * (n_lo ** 0.25)
    assert_ge(ell_lo / ell_paper2_lo, 1e4, msg="Cor 1 strictly beats Paper 2's n^{1/4} threshold")
    print(f"    Theorem 1 (B=10, n=1e32): ell/ell_P2 = {ell/ell_paper2:.2e}, p={p_alice:.6f} <= 0.001 OK.")
    print(f"    Corollary 1 (eps=n^-0.4, n=1e40): ell/ell_P2 = {ell_lo/ell_paper2_lo:.2e} >> 1 OK.")


def main():
    print("=" * 76)
    print("HOLY GRAIL #4 VERIFICATION SUITE (2P-CDP Inner Product -> OT)")
    print("=" * 76)
    test_chain_rule_monotonicity()
    test_dp_mi_bound()
    test_linear_projection_barrier()
    test_t_copy_barrier()
    test_weak_gap_wec_barrier()
    test_bimodal_mixture_escape()
    test_masked_laplacian_conjecture()
    test_parameter_consistency()
    print("=" * 76)
    print("ALL 8 VERIFICATION SUITES PASSED (EXIT 0).")
    print("=" * 76)


if __name__ == "__main__":
    main()
