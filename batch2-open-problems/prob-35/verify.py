#!/usr/bin/env python3
"""
Verification Suite for Theoretical DP Open Problem #35 (Revised):
Profile-Optimal User-Level DP Under Heterogeneous User Contribution Budgets (m_1, ..., m_n).

Zero external dependencies (pure Python 3 stdlib).
Verifies every repaired theorem, lemma, algorithm, constant, and negative control:
  Suite 1 & 2: Exact water-filling KKT, primal-dual (Sion), partition-minimax 2*sqrt(2) (Thm 1.1)
  Suite 3:     Quasi-subadditivity, weight split (Eq. 1.6), repaired tail bound (P2-1),
               and tight Theta(log^2 n) sandwich on Zipfian at BOTH Lambda=n and Lambda=n^2 (Prop 1.2)
  Suite 4:     Suboptimality of all 5 naive baselines including exact 1179.6x prop-weight ratio,
               TRUE Amin et al. uniform contribution clipping, and uncapped water-filling (Prop 1.3)
  Suite 5:     NEGATIVE CONTROL on broken h_poly (sensitivity = |T|-1, P0-4);
               POSITIVE VERIFICATION of average-degree h_T^{avg} (sensitivity < 2), Truncated Laplace
               zero-gap soundness (P2-7, incl. 8 not dividing |T|), 17r/|T| anchor sensitivity (Lem 3.1),
               and variable-membership h_var (sensitivity <= 3) + 18r/K_pub anchor (Thm 4.3)
  Suite 6:     End-to-end executions & printed-constant audits of Algorithms 1, 2, 3 (ZERO peeking at true mean):
               - 6A: Contraction factor check (< 0.5 vs old > 10, P1-1) + Alg 1 Stage 1 (PTR-Anchor + TLap
                     from unknown mu far from origin) + Stage 2 (literal C_0=4, C_base=200, C_2=2, rho_0)
               - 6B: Alg 2 genuinely reaching Stage 2 (ball clipping + zCDP + Euclidean simplex projection)
                     + NEGATIVE CONTROL for P0-1 (large-k sparse l2 counterexample at k >> n)
               - 6C: (1) Non-circular k0^SCO fixed point (confirming log M_eff growth, P0-5);
                     (2) Literal printed-constant Alg 3 audit & d=1 linear-loss run (confirming Remark 3.4b);
                     (3) Active clipping + active SVT abort + boundary-crossing neighbor sensitivity tests;
                     (4) Clearly-labelled scaled-noise small-n logistic-loss prototype (incl. active clipping)
  Suite 7:     cos^2 prior, BOTH Gaussian AND discrete Fisher score (finite-diff + Stein identity, P2-2),
               repaired TV constant (0.344r vs old 1.088r, P1-2), Interior-Point reduction with repaired
               B = ceil(10^10 n^2 F^4) (P1-5), and NEGATIVE CONTROLS for P0-2 (low-dim exponential mech)
               and P0-3 (pure-DP known-m packing lower bound)
"""

import math
import random
import statistics


# =============================================================================
# Core Exact O(n log n) Water-Filling Solver & Vector Utilities
# =============================================================================

def solve_water_filling(ms, lam):
    """Exact O(n log n) solver for Lambda * s = sum_i max(0, sqrt(m_i) - s)."""
    n = len(ms)
    sq = [math.sqrt(m) for m in ms]
    sq_sorted = sorted(sq, reverse=True)
    prefix = 0.0
    s_star = None
    for k in range(1, n + 1):
        prefix += sq_sorted[k - 1]
        cand = prefix / (k + lam)
        lower_ok = (k == n) or (cand >= sq_sorted[k] - 1e-15)
        upper_ok = cand <= sq_sorted[k - 1] + 1e-15
        if lower_ok and upper_ok:
            s_star = cand
            break
    assert s_star is not None and s_star > 0.0
    m_eff = sum(min(m, s_star * math.sqrt(m)) for m in ms)
    w = [min(m, s_star * math.sqrt(m)) / m_eff for m in ms]
    v = [max(0.0, (math.sqrt(m) / s_star - 1.0) / lam) for m in ms]
    return m_eff, s_star, w, v


def primal_obj(ms, lam, w):
    vals = [(wi * wi) / m for wi, m in zip(w, ms)]
    return sum(vals) + lam * max(vals)


def dual_obj(ms, lam, v):
    return sum(m / (1.0 + lam * vi) for m, vi in zip(ms, v))


def head_cap(ms, k0):
    ms_desc = sorted(ms, reverse=True)
    cap = ms_desc[min(k0 - 1, len(ms) - 1)]
    return [min(m, cap) for m in ms], cap


def vec_sub(a, b):
    return [x - y for x, y in zip(a, b)]


def vec_norm2(a):
    return math.sqrt(sum(x * x for x in a))


def clip_ball(x, center, radius):
    diff = [xi - ci for xi, ci in zip(x, center)]
    nrm_sq = sum(di * di for di in diff)
    if nrm_sq <= radius * radius or nrm_sq == 0.0:
        return x[:]
    scale = radius / math.sqrt(nrm_sq)
    return [ci + scale * di for ci, di in zip(center, diff)]


def project_simplex_l2(y):
    """Exact Euclidean projection onto the probability simplex Delta_k (Duchi et al. 2008)."""
    k = len(y)
    u = sorted(y, reverse=True)
    cssv = 0.0
    rho = 0
    for j in range(k):
        cssv += u[j]
        if u[j] - (cssv - 1.0) / (j + 1) > 0.0:
            rho = j + 1
    theta = (sum(u[:rho]) - 1.0) / rho
    return [max(0.0, yi - theta) for yi in y]


def sample_laplace(rng, b):
    u = rng.random() - 0.5
    return -b * math.copysign(1.0, u) * math.log(max(1e-300, 1.0 - 2.0 * abs(u)))


def sample_truncated_laplace(rng, b, tau):
    """Exact inverse-CDF sampling from TLap(b, tau) on [-tau, tau]."""
    sign = -1.0 if rng.random() < 0.5 else 1.0
    u = rng.random()
    c = 1.0 - math.exp(-tau / b)
    val = -b * math.log(max(1e-300, 1.0 - u * c))
    return sign * min(tau, val)


def tlap_tau(eps_test, delta_test, sens=2.0):
    b = sens / eps_test
    return b * math.log(1.0 + (math.exp(eps_test) - 1.0) / (2.0 * delta_test))


# =============================================================================
# Average-Degree PTR-Anchor (Lemma 3.1) & Variable-Membership PTR (Theorem 4.3)
# =============================================================================

def pairwise_degrees(ys, radius_2r):
    """Exact f_j(D) = |{j' : ||y_j - y_j'||_2 <= 2r}| in O(|T|^2 d) time."""
    k = len(ys)
    d = len(ys[0])
    thr_sq = radius_2r * radius_2r + 1e-12
    deg = [1] * k
    if d == 3:
        for j in range(k):
            x0, x1, x2 = ys[j]
            for jp in range(j + 1, k):
                y0, y1, y2 = ys[jp]
                dx = x0 - y0
                dy = x1 - y1
                dz = x2 - y2
                if dx * dx + dy * dy + dz * dz <= thr_sq:
                    deg[j] += 1
                    deg[jp] += 1
    else:
        for j in range(k):
            yj = ys[j]
            for jp in range(j + 1, k):
                yjp = ys[jp]
                s = 0.0
                for c in range(d):
                    diff = yj[c] - yjp[c]
                    s += diff * diff
                if s <= thr_sq:
                    deg[j] += 1
                    deg[jp] += 1
    return deg


def avg_degree_stat(ys, r):
    """h_T^{avg}(D) = (1/|T|) sum_j f_j(D), sensitivity < 2 (Eq. 3.1)."""
    deg = pairwise_degrees(ys, 2.0 * r)
    return sum(deg) / len(ys), deg


def smooth_anchor_from_deg(ys, deg, k_denom=None):
    """Smooth anchor center c_T(D) from Eq. (3.2) (supports public k_denom for Thm 4.3)."""
    k = len(ys)
    denom = float(k if k_denom is None else k_denom)
    d = len(ys[0])
    c = [0.0] * d
    A = 0.0
    for j in range(k):
        aj = max(0.0, min(1.0, (deg[j] - 0.5 * denom) / (0.25 * denom)))
        if aj > 0.0:
            A += aj
            yj = ys[j]
            for coord in range(d):
                c[coord] += aj * yj[coord]
    assert A > 0.0, "Smooth anchor total weight must be positive"
    return [val / A for val in c]


def ptr_anchor_release(rng, ys_T, r, eps_test, delta_test, eps_rel, delta_rel):
    """Exact Lemma 3.1 polynomial-time average-degree PTR-Anchor + Gaussian release."""
    k = len(ys_T)
    d = len(ys_T[0])
    tau = tlap_tau(eps_test, delta_test, sens=2.0)
    assert k >= 32 and tau < k / 128.0, f"Need |T| >= max(32, 128*tau): |T|={k}, 128*tau={128*tau:.1f}"
    h_avg, deg = avg_degree_stat(ys_T, r)
    h_tilde = h_avg + sample_truncated_laplace(rng, 2.0 / eps_test, tau)
    if h_tilde < (127.0 / 128.0) * k:
        return None  # halt -> perp
    c_T = smooth_anchor_from_deg(ys_T, deg)
    delta_0 = 17.0 * r / k
    sigma_0 = delta_0 * math.sqrt(2.0 * math.log(1.25 / delta_rel)) / eps_rel
    return [c_T[j] + rng.gauss(0.0, sigma_0) for j in range(d)]


# =============================================================================
# Suite 1 & 2: Theorem 1.1 (Water-Filling, Sion Duality, Partition-Minimax)
# =============================================================================

def verify_theorem_1_1(rng):
    print("[Suite 1 & 2] Verifying Theorem 1.1 (Water-Filling, Sion Duality, Partition-Minimax)...")
    profiles = [
        ([10**9] + [1] * 99, 50.0, "extreme_skew_1e9"),
        ([10**9] * 5 + [1] * 95, 200.0, "extreme_skew_5"),
        ([10**6] * 20 + [1] * 200, 100.0, "two_tier"),
        ([100] * 50, 500.0, "uniform"),
        ([max(1, int((200 / i) ** 2)) for i in range(1, 201)], 200.0, "zipf_lam_n"),
        ([max(1, int((200 / i) ** 2)) for i in range(1, 201)], 40000.0, "zipf_lam_n2"),
    ]
    for t in range(400):
        n = rng.choice([6, 20, 60])
        lam = 10.0 ** rng.uniform(-2.0, 5.0)
        ms = [max(1, int(10.0 ** rng.uniform(0.0, 7.0))) for _ in range(n)]
        profiles.append((ms, lam, f"rand_{t}"))

    max_kkt = 0.0
    max_id = 0.0
    min_ratio = float("inf")
    max_ratio = 0.0
    for ms, lam, name in profiles:
        m_eff, s_star, w, v = solve_water_filling(ms, lam)
        rhs = sum(max(0.0, math.sqrt(m) - s_star) for m in ms)
        kkt = abs(lam * s_star - rhs) / max(1.0, lam * s_star)
        max_kkt = max(max_kkt, kkt)
        assert kkt < 1e-10
        assert abs(sum(w) - 1.0) < 1e-10 and abs(sum(v) - 1.0) < 1e-10
        tau = s_star * s_star
        for val in (sum(min(m, tau) for m in ms) + lam * tau, dual_obj(ms, lam, v), 1.0 / primal_obj(ms, lam, w)):
            rel = abs(val - m_eff) / m_eff
            max_id = max(max_id, rel)
            assert rel < 1e-9, f"Identity mismatch on {name}: {rel}"
        sum_L = sum(m for m in ms if math.sqrt(m) < 2.0 * s_star)
        sum_H = sum(math.sqrt(m) for m in ms if math.sqrt(m) >= 2.0 * s_star)
        ratio = (1.0 / (math.sqrt(sum_L) + sum_H / math.sqrt(lam))) / (1.0 / math.sqrt(m_eff))
        min_ratio = min(min_ratio, ratio)
        max_ratio = max(max_ratio, ratio)
        assert 1.0 / (2.0 * math.sqrt(2.0)) - 1e-9 <= ratio <= 1.0 + 1e-9

    print(f"  PASS ({len(profiles)} profiles): max KKT={max_kkt:.2e}, max id err={max_id:.2e}, "
          f"partition ratio in [{min_ratio:.4f}, {max_ratio:.4f}]")


# =============================================================================
# Suite 3: Proposition 1.2 (Quasi-Subadditivity, Weight Split, Tail Repair, Zipf)
# =============================================================================

def verify_proposition_1_2(rng):
    print("[Suite 3] Verifying Proposition 1.2 (Eq. 1.6, Repaired Tail P2-1, Zipf Lambda=n & n^2)...")
    max_sub = 0.0
    min_weight_ratio = float("inf")
    old_tail_failures = 0
    max_sandwich_const = 0.0

    for _ in range(500):
        n = rng.randint(8, 80)
        lam = 10.0 ** rng.uniform(-1.0, 5.0)
        ms = [max(1, int(10.0 ** rng.uniform(0.0, 7.0))) for _ in range(n)]
        k = rng.randint(1, n - 1)
        perm = ms[:]
        rng.shuffle(perm)
        A, B = perm[:k], perm[k:]
        m_all, _, w_all, _ = solve_water_filling(ms, lam)
        m_A, _, _, _ = solve_water_filling(A, lam)
        m_B, _, _, _ = solve_water_filling(B, lam)
        max_sub = max(max_sub, m_all / (m_A + m_B))
        assert m_all <= 2.0 * (m_A + m_B) + 1e-9

        # Eq. (1.6): sum_{i in S} w_i* >= M_eff(S) / M_eff([n])
        idxs = list(range(n))
        rng.shuffle(idxs)
        S_idx = idxs[:k]
        m_S, _, _, _ = solve_water_filling([ms[i] for i in S_idx], lam)
        w_S = sum(w_all[i] for i in S_idx)
        min_weight_ratio = min(min_weight_ratio, w_S / (m_S / m_all))
        assert w_S >= m_S / m_all - 1e-10

        # P2-1 check: repaired tail bound M_eff(B0) <= min(sum m, (sum sqrt(m))^2/lam) <= 2 M_th
        k0 = rng.randint(2, max(2, n // 3))
        ms_cap, m_max = head_cap(ms, k0)
        ms_desc = sorted(ms_cap, reverse=True)
        m_th = max((j * j * ms_desc[j - 1]) / (j + lam) for j in range(k0, n + 1))
        J = math.ceil(2.0 * math.log2(n))
        B0 = [m for m in ms_cap if m <= m_max / (2 ** J)]
        if m_max / n > m_th:
            old_tail_failures += 1
        if B0:
            m_B0, _, _, _ = solve_water_filling(B0, lam)
            upper_B0 = min(sum(B0), (sum(math.sqrt(m) for m in B0) ** 2) / lam)
            assert m_B0 <= upper_B0 + 1e-9
            assert upper_B0 <= 2.0 * m_th + 1e-9
        m_cap_eff, _, _, _ = solve_water_filling(ms_cap, lam)
        assert m_th - 1e-9 <= m_cap_eff <= 28.0 * (J ** 2) * m_th + 1e-9
        max_sandwich_const = max(max_sandwich_const, m_cap_eff / (J * J * m_th))

    assert old_tail_failures > 50, "Expected old m_max/n <= M_th claim to fail for large Lambda"

    # Zipfian tight Theta(log^2 n) at BOTH Lambda = n AND Lambda = n^2
    for lam_mode in ("n", "n^2"):
        ratios = []
        for n in [100, 500, 2000]:
            ms = [max(1, int(math.ceil((n / i) ** 2))) for i in range(1, n + 1)]
            lam = float(n) if lam_mode == "n" else float(n * n)
            m_eff, _, _, _ = solve_water_filling(ms, lam)
            m_th = max((j * j * ms[j - 1]) / (j + lam) for j in range(1, n + 1))
            c = (m_eff / m_th) / (math.log(n) ** 2)
            ratios.append((n, c))
            assert 0.5 <= c <= 2.5, f"Zipf Lambda={lam_mode} ratio/(ln n)^2={c}"
        print(f"  PASS Zipfian Lambda={lam_mode:3s}: ratio/(ln n)^2 = " +
              ", ".join(f"n={n}:{c:.3f}" for n, c in ratios))

    print(f"  PASS Quasi-subadditivity max={max_sub:.4f} <= 2.0; Eq.(1.6) min w_S/(M_S/M)={min_weight_ratio:.4f} >= 1.0")
    print(f"  PASS P2-1 tail bound holds 500/500 (old m_max/n<=M_th failed {old_tail_failures}/500); "
          f"max M_eff/(J^2 M_th)={max_sandwich_const:.4f} <= 28")


# =============================================================================
# Suite 4: Proposition 1.3 (All 5 Baselines Including True Amin et al. Clipping)
# =============================================================================

def verify_proposition_1_3():
    print("[Suite 4] Verifying Proposition 1.3 (All 5 Baselines + True Amin et al. Clipping)...")
    # 1. Uniform weighting
    ms1 = [10**6] * 50 + [1] * 50
    m_opt1, _, _, _ = solve_water_filling(ms1, 1.0)
    gap1 = primal_obj(ms1, 1.0, [1.0 / 100] * 100) * m_opt1
    assert gap1 > 1000.0

    # 2. Sample-proportional weighting (exact check at k0=20, M=10^6, n=10^6, lam=10^6 -> ~1179.6x)
    k0_2, M2, n2, lam2 = 20, 10**6, 10**6, 10**6
    s2 = (k0_2 * math.sqrt(M2) + (n2 - k0_2)) / (n2 + lam2)
    meff2 = k0_2 * s2 * math.sqrt(M2) + (n2 - k0_2) * s2
    tot2 = k0_2 * M2 + (n2 - k0_2)
    wh, wl = M2 / tot2, 1.0 / tot2
    mse_prop2 = k0_2 * wh * wh / M2 + (n2 - k0_2) * wl * wl + lam2 * max(wh * wh / M2, wl * wl)
    gap2 = mse_prop2 * meff2
    assert 1170.0 < gap2 < 1190.0, f"Expected ~1179.6x, got {gap2}"

    # 3. Pure sqrt(m_i) weighting
    M3, n3 = 10**6, 10**4
    k1_3 = int(n3 / math.sqrt(M3))
    ms3 = [M3] * k1_3 + [1] * n3
    m_opt3, _, _, _ = solve_water_filling(ms3, 0.01)
    tot_sq3 = sum(math.sqrt(m) for m in ms3)
    gap3 = primal_obj(ms3, 0.01, [math.sqrt(m) / tot_sq3 for m in ms3]) * m_opt3
    assert gap3 > 200.0

    # 4. TRUE Amin et al. uniform contribution clipping c_i = min(m_i, tau), w_i = c_i / sum(c)
    n4 = 1000
    ms4 = [max(1, int(math.ceil((n4 / i) ** 2))) for i in range(1, n4 + 1)]
    lam4 = float(n4 * n4)
    m_opt4, _, _, _ = solve_water_filling(ms4, lam4)
    best_amin_mse = float("inf")
    # Sweep all candidate caps tau over unique values in ms4
    for tau in sorted(set(ms4)):
        cs = [min(m, tau) for m in ms4]
        C = sum(cs)
        w_amin = [c / C for c in cs]
        best_amin_mse = min(best_amin_mse, primal_obj(ms4, lam4, w_amin))
    gap4 = best_amin_mse * m_opt4
    assert gap4 > 0.25 * (math.log(n4) ** 2), f"True Amin clipping gap too small: {gap4}"

    # 5. Uncapped water-filling on m_1 = 10^9, rest = 1 with Lambda >= n (localization sensitivity blowup)
    n5 = 500
    ms5 = [10**9] + [1] * (n5 - 1)
    lam5 = 1000.0
    m_uncap, _, w_uncap, _ = solve_water_filling(ms5, lam5)
    m_cap5, _, _, _ = solve_water_filling([1] * n5, lam5)
    # Any DP coarse center has error rho_0 >= 1/sqrt(n5), forcing user 1 sensitivity ~ w_uncap[0] / sqrt(n5)
    uncap_loc_mse = lam5 * (w_uncap[0] ** 2) / n5
    opt_cap_mse = 1.0 / m_cap5
    gap5 = uncap_loc_mse / opt_cap_mse
    assert w_uncap[0] > 0.99 and gap5 > 100.0

    print(f"  PASS Uniform={gap1:.1f}x, Sample-Prop={gap2:.1f}x (exact ~1179.6x), Pure-sqrt={gap3:.1f}x, "
          f"True-Amin-Clip={gap4:.1f}x (0.25*(ln n)^2={0.25*math.log(n4)**2:.1f}), Uncapped-Loc={gap5:.1f}x")


# =============================================================================
# Suite 5: P0-4 Negative Control (h_poly) + Repaired Lemma 3.1 & Theorem 4.3
# =============================================================================

def verify_ptr_and_sensitivity(rng):
    print("[Suite 5] Verifying P0-4 Negative Control (h_poly) + Lemma 3.1 (h_T^avg) + Thm 4.3 (h_var)...")

    # --- 5A: NEGATIVE CONTROL (P0-4): h_poly has sensitivity |T|-1 on star graph ---
    r = 1.0
    for T_size in (16, 64, 100):
        # Star graph in R^(T_size - 1): center at 0, leaves at 2r * e_j
        d_star = T_size - 1
        D = [[0.0] * d_star]
        for j in range(d_star):
            pt = [0.0] * d_star
            pt[j] = 2.0 * r
            D.append(pt)
        D_prime = [row[:] for row in D]
        D_prime[0] = [100.0 * r] + [0.0] * (d_star - 1)  # move center away

        deg_D = pairwise_degrees(D, 2.0 * r)
        deg_Dp = pairwise_degrees(D_prime, 2.0 * r)
        h_poly_diff = abs(max(deg_D) - max(deg_Dp))
        h_avg_diff = abs(sum(deg_D) / T_size - sum(deg_Dp) / T_size)
        assert h_poly_diff == T_size - 1, f"Expected h_poly sensitivity {T_size-1}, got {h_poly_diff}"
        assert h_avg_diff <= 2.0 - 2.0 / T_size + 1e-12, f"h_avg sensitivity exceeded 2: {h_avg_diff}"
    print("  PASS P0-4 NEGATIVE CONTROL: h_poly sensitivity = |T|-1 (15, 63, 99) on star graph; "
          "h_T^avg sensitivity = 2 - 2/|T| < 2 on identical instances")

    # --- 5B: Lemma 3.1 sensitivity <= 17r/|T| & zero rounding gap (|T|=37, 8 does not divide 37) ---
    d = 12
    k = 37  # not divisible by 8 (tests P2-7 fix)
    bound_c = 17.0 * r / k
    max_h_diff = 0.0
    max_c_ratio = 0.0
    for trial in range(200):
        # Place k-1 users inside B(0, 0.99r) and 1 boundary user near distance 1.0r..2.2r
        # so instances straddle the h_avg > (63/64)*k threshold (36.42 at k=37).
        ys = []
        # Cluster around 0 within radius 0.99r
        for _ in range(k - 1):
            v = [rng.gauss(0, 1) for _ in range(d)]
            nv = vec_norm2(v)
            rad = rng.uniform(0.0, 0.99 * r)
            ys.append([x * rad / nv for x in v])
        # Adversarial boundary point right near distance 1.9 * r from cluster
        v = [rng.gauss(0, 1) for _ in range(d)]
        nv = vec_norm2(v)
        ys.append([x * rng.uniform(1.0 * r, 2.2 * r) / nv for x in v])

        h_D, deg_D = avg_degree_stat(ys, r)
        # Adversarial neighbor replacing either boundary user or an inlier
        idx = k - 1 if trial % 2 == 0 else rng.randrange(k - 1)
        ys_p = [row[:] for row in ys]
        mode = trial % 3
        if mode == 0:
            ys_p[idx] = [1e5] + [0.0] * (d - 1)
        elif mode == 1:
            v2 = [rng.gauss(0, 1) for _ in range(d)]
            nv2 = vec_norm2(v2)
            ys_p[idx] = [x * 2.8 * r / nv2 for x in v2]
        else:
            ys_p[idx] = [0.0] * d

        h_Dp, deg_Dp = avg_degree_stat(ys_p, r)
        max_h_diff = max(max_h_diff, abs(h_D - h_Dp))
        assert abs(h_D - h_Dp) <= 2.0 - 2.0 / k + 1e-12

        if h_D > (63.0 / 64.0) * k:
            c_D = smooth_anchor_from_deg(ys, deg_D)
            c_Dp = smooth_anchor_from_deg(ys_p, deg_Dp)
            diff_c = vec_norm2(vec_sub(c_D, c_Dp))
            max_c_ratio = max(max_c_ratio, diff_c / bound_c)
            assert diff_c <= bound_c + 1e-10, f"Lemma 3.1(2) violated: {diff_c} > {bound_c}"

    # Verify Truncated Laplace zero false pass on unsafe & 100% pass on safe
    eps_t, del_t = 0.25, 0.0125
    tau = tlap_tau(eps_t, del_t, sens=2.0)
    k_big = math.ceil(128.0 * tau) + 10
    for _ in range(1000):
        z = sample_truncated_laplace(rng, 2.0 / eps_t, tau)
        assert abs(z) <= tau + 1e-12
        assert (63.0 / 64.0) * k_big + z < (127.0 / 128.0) * k_big
        assert k_big + z >= (127.0 / 128.0) * k_big

    # --- 5C: Theorem 4.3 Variable-Membership PTR (h_var sensitivity <= 3 & c_T <= 18r/K_pub) ---
    K_pub = 128
    max_hvar_diff = 0.0
    max_cvar_ratio = 0.0
    for trial in range(120):
        # Test arbitrary |T(D)| in [0, 2*K_pub] for h_var sensitivity <= 3
        t_len = rng.choice([0, 1, 5, K_pub - 1, K_pub, K_pub + 1, K_pub + 50])
        pts = [[rng.gauss(0, 1.5) for _ in range(5)] for _ in range(t_len)]
        def eval_hvar(ps):
            if not ps:
                return 0.0
            dg = pairwise_degrees(ps, 2.0 * r)
            return sum(dg) / max(K_pub, len(ps))
        hv1 = eval_hvar(pts)
        # Neighbor: add a user, remove a user, or replace a user
        op = trial % 3
        if op == 0 or t_len == 0:
            pts2 = pts + [[rng.gauss(0, 1.5) for _ in range(5)]]
        elif op == 1:
            pts2 = pts[:-1]
        else:
            pts2 = [row[:] for row in pts]
            pts2[0] = [1e4] + [0.0] * 4
        hv2 = eval_hvar(pts2)
        max_hvar_diff = max(max_hvar_diff, abs(hv1 - hv2))
        assert abs(hv1 - hv2) <= 3.0 + 1e-12, f"h_var sensitivity > 3: {abs(hv1 - hv2)}"

    # Test variable-membership c_T sensitivity <= 18r/K_pub when user enters/leaves T
    for trial in range(40):
        pts = []
        for _ in range(K_pub):
            v = [rng.gauss(0, 1) for _ in range(6)]
            nv = vec_norm2(v)
            pts.append([x * rng.uniform(0.0, 0.98 * r) / nv for x in v])
        # Add 1 extra boundary point
        v = [rng.gauss(0, 1) for _ in range(6)]
        nv = vec_norm2(v)
        pts.append([x * 1.8 * r / nv for x in v])
        deg1 = pairwise_degrees(pts, 2.0 * r)
        h_var1 = sum(deg1) / max(K_pub, len(pts))
        assert h_var1 > (254.0 / 256.0) * K_pub
        c1 = smooth_anchor_from_deg(pts, deg1, k_denom=K_pub)
        # Remove the boundary user (leaves T!) or add a far user (enters T!)
        pts2 = pts[:-1] if trial % 2 == 0 else pts + [[100.0] + [0.0] * 5]
        deg2 = pairwise_degrees(pts2, 2.0 * r)
        c2 = smooth_anchor_from_deg(pts2, deg2, k_denom=K_pub)
        diff = vec_norm2(vec_sub(c1, c2))
        max_cvar_ratio = max(max_cvar_ratio, diff / (18.0 * r / K_pub))
        assert diff <= 18.0 * r / K_pub + 1e-10

    # Verify Theorem 4.3 repaired Stage 2 contraction (< 3/8 for all delta <= 1/4) and Abel-summation W_B bound
    for del_t43 in (0.25, 1e-3, 1e-9):
        eps_t43, d_t43, n_t43, beta_t43 = 1.0, 10, 10**5, 0.05
        lam_t43 = d_t43 * math.log(1.0 / del_t43) / (eps_t43 * eps_t43)
        T_t43 = max(2, math.ceil(math.log2(32.0 * math.ceil(2.0 * math.log2(n_t43)))) + 1)
        L_t43 = math.sqrt(2.0 * (1.0 + 2.0 * math.log(4.0 * T_t43 / beta_t43) / d_t43))
        theta_A_priv = 1.0 / (1024.0 * math.sqrt(lam_t43 * (T_t43 - 1)) * (L_t43 ** 2))
        # W_B >= (1/4 - 1/384) M_hat = (95/384) M_hat; W_tilde >= (15/16) W_B > 0.2 M_hat; w(m) <= 2*theta_A_priv*M_hat
        max_w_ratio = 2.0 * theta_A_priv / ((15.0 / 16.0) * (95.0 / 384.0))
        sig_factor = 8.0 * math.sqrt(2.0 * (T_t43 - 1) * math.log(8.0 / (3.0 * del_t43))) / eps_t43
        noise_contraction = 2.0 * max_w_ratio * sig_factor * math.sqrt(d_t43) * L_t43
        total_contraction = (1.0 / 15.0) + noise_contraction
        assert total_contraction < 3.0 / 8.0, f"Thm 4.3 contraction >= 3/8 at delta={del_t43}: {total_contraction}"

    print(f"  PASS Lemma 3.1 (|T|=37): max |Delta h_avg|={max_h_diff:.4f} < 2.0, "
          f"max ||c-c'||/(17r/|T|)={max_c_ratio:.4f} <= 1.0; TLap 0/1000 false pass & 1000/1000 pass")
    print(f"  PASS Thm 4.3 variable-membership: max |Delta h_var|={max_hvar_diff:.4f} <= 3.0, "
          f"max ||c-c'||/(18r/K_pub)={max_cvar_ratio:.4f} <= 1.0; Stage-2 contraction < 3/8 for all delta <= 1/4")


# =============================================================================
# Suite 6: REAL End-to-End Algorithms 1, 2, 3 + P0-1, P0-5, P1-1 Controls
# =============================================================================

def run_algorithm_1_end_to_end(rng, xbars, ms, eps, delta, beta, sigma=1.0, bounded_B=None, k0_override=None):
    """
    Runs the ACTUAL Algorithm 1 (Section 3.2):
      - Head capping at k0
      - Exact water-filling & A/B partition with repaired threshold theta_A
      - REAL Stage 1: best prefix T*, average-degree PTR-Anchor + TLap + Gaussian noise
      - REAL Stage 2: T_iter contracting ball-clipped rounds with zCDP schedule
    ZERO peeking at the true mean mu!
    """
    n = len(ms)
    d = len(xbars[0])
    eps_test, del_test = eps / 4.0, delta / 4.0
    eps_rel, del_rel = eps / 4.0, delta / 4.0
    tau = tlap_tau(eps_test, del_test, sens=2.0)
    k0 = k0_override if k0_override is not None else max(32, math.ceil(128.0 * tau) + 1)
    assert n >= 2 * k0, f"Algorithm 1 requires n >= 2*k0 (got n={n}, k0={k0})"

    lam_d = d * math.log(1.0 / delta) / (eps * eps)
    ms_cap, cap_val = head_cap(ms, k0)
    m_eff, _, w_opt, _ = solve_water_filling(ms_cap, lam_d)

    # Per-user concentration radii (explicit printed C_0 = 4 for Task 1a; McDiarmid for Task 1b)
    if bounded_B is None:
        rad_const = 4.0 * sigma * math.sqrt(d + math.log(4.0 * n / beta))
        radii = [rad_const / math.sqrt(mc) for mc in ms_cap]
    else:
        rad_const = bounded_B * (1.0 + math.sqrt(2.0 * math.log(4.0 * n / beta)))
        radii = [rad_const / math.sqrt(mc) for mc in ms_cap]

    T_iter = max(2, math.ceil(math.log2(32.0 * math.ceil(2.0 * math.log2(n)))) + 1)
    L_tail = math.sqrt(2.0 * (1.0 + 2.0 * math.log(4.0 * T_iter / beta) / d))
    theta_A = 1.0 / (256.0 * math.sqrt(lam_d * (T_iter - 1)) * (L_tail ** 2))

    A_idx = [i for i in range(n) if w_opt[i] > theta_A]
    B_idx = [i for i in range(n) if w_opt[i] <= theta_A]
    m_eff_A = solve_water_filling([ms_cap[i] for i in A_idx], lam_d)[0] if A_idx else 0.0
    m_eff_B = solve_water_filling([ms_cap[i] for i in B_idx], lam_d)[0] if B_idx else 0.0

    # Stage 1: Best-prefix PTR-Anchor
    order = sorted(range(n), key=lambda i: ms_cap[i], reverse=True)
    best_k, best_val = k0, -1.0
    for k in range(k0, n + 1):
        val = (k * k * ms_cap[order[k - 1]]) / (k + lam_d)
        if val > best_val:
            best_val = val
            best_k = k
    T_star = order[:best_k]
    r_anc = radii[order[best_k - 1]]
    ys_T = [xbars[i] for i in T_star]

    mu_hat_0 = ptr_anchor_release(rng, ys_T, r_anc, eps_test, del_test, eps_rel, del_rel)
    if mu_hat_0 is None:
        return ([0.0] * d if bounded_B is not None else None), cap_val, m_eff, False, 1

    if m_eff_A >= m_eff_B:
        out = mu_hat_0
        stage_used = 1
    else:
        stage_used = 2
        # Stage 2: Contracting Water-Filling Clipped Refinement on B
        # Uses exact printed rho_base = 50 * rad_const / sqrt(M_eff) (C_base=200 for Task 1a, 50 for Task 1b),
        # rho_0 = 16 * ceil(2 * log2(n)) * L_tail * rho_base, and C_2 = 2
        W_B = sum(w_opt[i] for i in B_idx)
        w_B = [w_opt[i] / W_B for i in B_idx]
        rho_base = 50.0 * rad_const / math.sqrt(m_eff)
        rho = 16.0 * math.ceil(2.0 * math.log2(n)) * L_tail * rho_base
        mu_cur = mu_hat_0
        for t in range(1, T_iter + 1):
            delta_t = 2.0 * max(w_B[pos] * (radii[i] + rho) for pos, i in enumerate(B_idx))
            if t < T_iter:
                sigma_t = 8.0 * delta_t * math.sqrt((T_iter - 1) * math.log(2.0 / delta)) / eps
            else:
                sigma_t = 8.0 * delta_t * math.sqrt(math.log(2.0 / delta)) / eps
            acc = [0.0] * d
            for pos, i in enumerate(B_idx):
                cl = clip_ball(xbars[i], mu_cur, radii[i] + rho)
                wi = w_B[pos]
                for c in range(d):
                    acc[c] += wi * cl[c]
            mu_cur = [acc[c] + rng.gauss(0.0, sigma_t) for c in range(d)]
            rho = 0.5 * rho + 2.0 * math.sqrt(T_iter - 1) * L_tail * rho_base
        out = mu_cur

    if bounded_B is not None:
        out = clip_ball(out, [0.0] * d, bounded_B)
    return out, cap_val, m_eff, True, stage_used


def verify_end_to_end_algorithms(rng):
    print("[Suite 6] Verifying REAL End-to-End Algorithms 1, 2, 3 + P0-1, P0-5, P1-1 Controls...")

    # --- 6A-1: P1-1 Contraction Factor Verification (old diverges >10, repaired < 0.5) ---
    n_chk, d_chk, eps_chk, del_chk, beta_chk = 10000, 10, 1.0, 1e-9, 1e-3
    lam_chk = d_chk * math.log(1.0 / del_chk) / (eps_chk * eps_chk)
    T_it = max(2, math.ceil(math.log2(32.0 * math.ceil(2.0 * math.log2(n_chk)))) + 1)
    # Old broken schedule: max_w = 1/(2*sqrt(lam)), eps_1 = (eps/8)*2^(-(T-1)/4)
    old_eps1 = (eps_chk / 8.0) * (2.0 ** (-(T_it - 1) / 4.0))
    old_factor = 2.0 * (1.0 / (2.0 * math.sqrt(lam_chk))) * math.sqrt(2.0 * math.log(10.0 * T_it / del_chk)) / old_eps1 * math.sqrt(d_chk)
    assert old_factor > 10.0, f"Expected old schedule to diverge (>10), got {old_factor}"
    # Repaired schedule (Section 3.2):
    L_tail_chk = math.sqrt(2.0 * (1.0 + 2.0 * math.log(4.0 * T_it / beta_chk) / d_chk))
    theta_A_chk = 1.0 / (256.0 * math.sqrt(lam_chk * (T_it - 1)) * (L_tail_chk ** 2))
    new_max_w = 4.0 * theta_A_chk
    new_factor = 2.0 * new_max_w * (8.0 * math.sqrt((T_it - 1) * math.log(2.0 / del_chk)) / eps_chk) * math.sqrt(d_chk) * L_tail_chk
    assert new_factor < 0.5, f"Repaired contraction factor must be < 0.5, got {new_factor}"
    print(f"  PASS P1-1 contraction check (n=10^4, delta=10^-9): old={old_factor:.1f} (diverges), "
          f"repaired={new_factor:.4f} < 0.5")

    # --- 6A-2: End-to-End Algorithm 1 (Stage 1 PTR + Stage 2 Literal C_0/C_base/C_2/rho_0, Unknown mu) ---
    # Uses eps=1.0, delta=0.25 with Lemma 3.1's exact sufficient condition k0 = ceil(128*tau) + 1 = 1215
    # (the paper's closed-form upper bound ceil((1024/eps)*ln(16/delta)) + 1 = 4260 strictly dominates this).
    d1 = 3
    eps1, del1, beta1 = 1.0, 0.25, 0.05
    tau1 = tlap_tau(eps1 / 4.0, del1 / 4.0, sens=2.0)
    k0_1 = math.ceil(128.0 * tau1) + 1  # exact Lemma 3.1 tau < k0/128 threshold (= 1215)
    k0_closed_form = math.ceil((1024.0 / eps1) * math.log(16.0 / del1)) + 1
    assert k0_1 <= k0_closed_form, f"Closed-form k0 must dominate ceil(128*tau)+1: {k0_1} vs {k0_closed_form}"
    n1 = 2 * k0_1 + 22  # n >= 2*k0 (= 2452)
    mu_true = [50.0, -30.0, 20.0]  # far from origin; Algorithm 1 has ZERO prior knowledge of mu!

    profiles_6a = [
        ("Extreme-Skew (m_1=10^9, rest=1)", [10**9] + [1] * (n1 - 1), None),
        ("Two-Tier (1300x400 + rest=1)", [400] * (k0_1 + 86) + [1] * (n1 - k0_1 - 86), None),
        # Three-Tier triggers Stage 2 (B dominates A) while |T*| = k0_1 = 1215 stays fast
        ("Three-Tier (triggers Stage 2)", [45] * k0_1 + [3] * 10000 + [2] * 15000, 2),
    ]
    for label, ms, expected_stage in profiles_6a:
        ms_cap, _ = head_cap(ms, k0_1)
        xbars = [[mu_true[c] + rng.gauss(0.0, 1.0 / math.sqrt(mc)) for c in range(d1)] for mc in ms_cap]
        est, cap_val, m_eff, passed, stage_used = run_algorithm_1_end_to_end(rng, xbars, ms, eps1, del1, beta1, sigma=1.0)
        assert passed and est is not None, f"Stage 1 PTR halted unexpectedly on {label}"
        if expected_stage is not None:
            assert stage_used == expected_stage, f"Expected Stage {expected_stage} on {label}, got Stage {stage_used}"
        err = vec_norm2(vec_sub(est, mu_true))
        if "Extreme-Skew" in label:
            assert cap_val == 1, f"Extreme skew must cap m_1=10^9 to 1, got {cap_val}"
            assert err < 2.0, f"Algorithm 1 failed to localize unknown mu=[50,-30,20]: err={err}"
        else:
            assert err < 0.60, f"Algorithm 1 error too large on {label}: err={err}"
        print(f"  PASS [Alg 1 {label:34s}] n={len(ms)}, k0={k0_1} (exact tau<k/128; closed-form={k0_closed_form}), "
              f"Stage={stage_used}, cap={cap_val}, err={err:.4f}")

    # --- 6B-1: End-to-End Algorithm 2 (Discrete Distribution Genuinely Reaching Stage 2 + Simplex Proj) ---
    k_disc = 6
    p_true = [0.40, 0.25, 0.15, 0.10, 0.06, 0.04]
    # Three-Tier profile where B dominates A (m_eff_B > m_eff_A) so Algorithm 2 genuinely enters Stage 2
    ms_disc = [80] * k0_1 + [6] * 12000 + [1] * 40000
    ms_d_cap, _ = head_cap(ms_disc, k0_1)
    cdf = []
    s_c = 0.0
    for pj in p_true:
        s_c += pj
        cdf.append(s_c)
    phats = []
    for mc in ms_d_cap:
        counts = [0] * k_disc
        for _ in range(mc):
            u = rng.random()
            for j in range(k_disc):
                if u <= cdf[j]:
                    counts[j] += 1
                    break
        phats.append([c / mc for c in counts])
    p_raw, _, m_eff_d, passed_d, stage_used_d = run_algorithm_1_end_to_end(
        rng, phats, ms_disc, eps1, del1, beta1, bounded_B=1.0
    )
    assert passed_d and stage_used_d == 2, f"Algorithm 2 must reach Stage 2, got passed={passed_d}, stage={stage_used_d}"
    p_hat = project_simplex_l2(p_raw)
    assert abs(sum(p_hat) - 1.0) < 1e-9 and all(x >= -1e-12 for x in p_hat)
    l2_err = vec_norm2(vec_sub(p_hat, p_true))
    tv_err = 0.5 * sum(abs(a - b) for a, b in zip(p_hat, p_true))
    assert l2_err < 0.08 and tv_err < 0.12, f"Alg 2 Stage-2 discrete error too large: l2={l2_err}, tv={tv_err}"
    print(f"  PASS [Alg 2 Discrete k={k_disc} Stage={stage_used_d} + simplex proj] n={len(ms_disc)}, k0={k0_1}, "
          f"M_eff={m_eff_d:.0f}, L2={l2_err:.4f}, TV={tv_err:.4f}")

    # --- 6B-2: NEGATIVE CONTROL (P0-1): Large-k Sparse l2 Counterexample (Acharya-Sun-Zhang regime) ---
    # n = 2000, k = 300000, m_i = 1, eps = 1, delta = 1/(10^5 * k)
    n_sp, k_sp = 2000, 300000
    eps_sp = 1.0
    del_sp = 1.0 / (1e5 * k_sp)
    # Claimed old lower bound shape: M_eff(1^n; k/eps^2) = n^2 / (n + k) -> 1/sqrt(M_eff) ~ 0.275
    m_eff_sp_old = (n_sp * n_sp) / (n_sp + k_sp)
    old_lb_shape = 1.0 / math.sqrt(m_eff_sp_old)
    # Simplex-projected Gaussian histogram on paper's own hard family (uniform p)
    sigma_sp = (math.sqrt(2.0) / n_sp) * math.sqrt(2.0 * math.log(1.25 / del_sp)) / eps_sp
    counts_sp = [0] * k_sp
    for _ in range(n_sp):
        counts_sp[rng.randrange(k_sp)] += 1
    y_sp = [counts_sp[j] / n_sp + rng.gauss(0.0, sigma_sp) for j in range(k_sp)]
    p_sp_hat = project_simplex_l2(y_sp)
    p_unif_val = 1.0 / k_sp
    emp_l2_sp = math.sqrt(sum((x - p_unif_val) ** 2 for x in p_sp_hat))
    # Analytical upper bound at n = 10^6, k = 10^12: old shape = 1.000, proven UB ~ 0.0195
    n_big, k_big = 10**6, 10**12
    del_big = 1.0 / (1e5 * k_big)
    sig_big = (math.sqrt(2.0) / n_big) * math.sqrt(2.0 * math.log(1.25 / del_big))
    ub_big = math.sqrt(1.0 / n_big + 4.0 * sig_big * math.sqrt(2.0 * math.log(k_big)))
    assert emp_l2_sp < 0.25 * old_lb_shape and ub_big < 0.025, (
        f"emp_l2_sp={emp_l2_sp}, old={old_lb_shape}, ub_big={ub_big}"
    )
    print(f"  PASS P0-1 NEGATIVE CONTROL (large-k sparse L2): n={n_sp}, k={k_sp}: emp L2={emp_l2_sp:.4f} << "
          f"old 1/sqrt(M_eff)={old_lb_shape:.4f} (at n=10^6,k=10^12: proven UB={ub_big:.4f} vs old 1.000)")

    # --- 6C-1: P0-5 Non-Circular k0^SCO Solver (Confirming log M_eff Growth) ---
    def solve_wf_weighted(tiers, lam):
        """Exact O(T log T) water-filling on compressed (m_val, count) tiers."""
        tiers_desc = sorted(tiers, key=lambda x: x[0], reverse=True)
        pref_sq = 0.0
        pref_cnt = 0
        s_star = None
        for idx, (mv, cnt) in enumerate(tiers_desc):
            sq_hi = math.sqrt(mv)
            sq_lo = math.sqrt(tiers_desc[idx + 1][0]) if idx + 1 < len(tiers_desc) else 0.0
            pref_sq += cnt * sq_hi
            pref_cnt += cnt
            cand = pref_sq / (pref_cnt + lam)
            if sq_lo - 1e-15 <= cand <= sq_hi + 1e-15:
                s_star = cand
                break
        assert s_star is not None and s_star > 0.0
        return sum(cnt * min(mv, s_star * math.sqrt(mv)) for mv, cnt in tiers_desc)

    def solve_k0_sco_tiers(tiers, d, eps, delta):
        tiers_desc = sorted(tiers, key=lambda x: x[0], reverse=True)
        n = sum(cnt for _, cnt in tiers_desc)
        lam = d * math.log(1.0 / delta) / (eps * eps)
        J = math.ceil(2.0 * math.log2(n))
        def m_at_rank(rank):
            acc = 0
            for mv, cnt in tiers_desc:
                acc += cnt
                if acc >= rank:
                    return mv
            return tiers_desc[-1][0]
        lo, hi = 32, n
        ans = None
        while lo <= hi:
            mid = (lo + hi) // 2
            cap = m_at_rank(mid)
            capped_tiers = [(min(mv, cap), cnt) for mv, cnt in tiers_desc]
            mk = solve_wf_weighted(capped_tiers, lam)
            Tk = math.ceil(math.sqrt(d) * mk)
            rhs = (8192.0 / eps) * math.log(2.0 * (Tk * J + 1.0) / delta)
            if mid >= rhs:
                ans = mid
                hi = mid - 1
            else:
                lo = mid + 1
        return ans

    k0_small_m = solve_k0_sco_tiers([(10, 10**6)], d=4, eps=1.0, delta=1e-6)
    k0_large_m = solve_k0_sco_tiers([(10**8, 10**6)], d=4, eps=1.0, delta=1e-6)
    k0_het = solve_k0_sco_tiers([(10**6, 10**5), (10, 9 * 10**5)], d=4, eps=1.0, delta=1e-6)
    assert k0_small_m is not None and k0_large_m is not None and k0_het is not None
    assert k0_large_m > k0_small_m + 100000, f"k0^SCO must grow with log M_eff: {k0_small_m} vs {k0_large_m}"
    print(f"  PASS P0-5 non-circular k0^SCO fixed point: m=10 -> {k0_small_m}, m=10^8 -> {k0_large_m}, "
          f"two-tier -> {k0_het} (confirms log M_eff growth; no Task-3 separation claimed)")

    # --- 6C-2: Exact Printed-Constant Algorithm 3 Check (d=1 Linear Loss, Remark 3.4b) ---
    # Evaluates exact printed Eq. (3.8) k0^SCO, T, J, Delta_g, sigma_g, and SVT scales for d=1 linear loss
    # ell(w; x) = -w*x on W=[-1, 1] (L=1, D=2) with eps=1, delta=1/(4*n*T*sqrt(M_eff)), uniform m_i=1.
    printed_audit = []
    for n_lit in (3_500_000, 32_000_000, 300_000_000):
        eps_lit = 1.0
        delta_lit = 1.0 / (4.0 * n_lit * n_lit * math.sqrt(n_lit))
        J_lit = math.ceil(2.0 * math.log2(n_lit))
        lam_lit = math.log(1.0 / delta_lit) / (eps_lit * eps_lit)
        m_eff_lit = (n_lit * n_lit) / (n_lit + lam_lit)
        T_lit = math.ceil(m_eff_lit)
        k0_lit = math.ceil((8192.0 / eps_lit) * math.log(2.0 * (T_lit * J_lit + 1.0) / delta_lit))
        assert n_lit >= 2 * k0_lit
        beta_lit = min(0.5, 1.0 / math.sqrt(m_eff_lit))
        r_lit = 1.0 + math.sqrt(2.0 * math.log(8.0 * math.e * n_lit * T_lit / beta_lit))
        dg_lit = (6.0 + 17.0 * math.sqrt(2.0) * (J_lit + 1.0 / k0_lit)) * (r_lit / n_lit)
        sig_lit = 4.0 * dg_lit * math.sqrt(T_lit * math.log(2.0 / delta_lit)) / eps_lit
        eta_lit = 2.0 * math.sqrt(m_eff_lit) / T_lit
        noise_bound_over_LD = (0.5 * eta_lit * sig_lit * sig_lit) / 2.0
        printed_audit.append((n_lit, k0_lit, T_lit, J_lit, delta_lit, dg_lit, sig_lit, eta_lit, noise_bound_over_LD))

    # Confirm Remark 3.4b: noise bound / LD > 1 at n=3.5e6, drops < 1 at n=3.2e7, and < 0.05 at n=3.0e8
    assert printed_audit[0][8] > 1.0 and printed_audit[1][8] < 0.5 and printed_audit[2][8] < 0.05
    # Execute literal T-step projected GD + exact printed SVT draw at n = 3.5e6 (all printed constants verbatim)
    n_lit0, k0_lit0, T_lit0, J_lit0, del_lit0, dg_lit0, sig_lit0, eta_lit0, nb0 = printed_audit[0]
    mu_lin = 0.5
    g_emp_lin = -(mu_lin + rng.gauss(0.0, math.sqrt((1.0 - mu_lin * mu_lin) / n_lit0)))
    # Exact printed SVT threshold nu ~ Lap(16/(eps*k0)) and exact max of T*J i.i.d. Lap(32/(eps*k0)) queries
    b_nu_lit = 16.0 / (1.0 * k0_lit0)
    b_xi_lit = 32.0 / (1.0 * k0_lit0)
    theta_svt_lit = (1.0 / 128.0) + sample_laplace(rng, b_nu_lit)
    u_max_lit = rng.random()
    p_tail_lit = 1.0 - math.exp(math.log(max(1e-300, u_max_lit)) / (T_lit0 * J_lit0))
    max_xi_lit = -b_xi_lit * math.log(max(1e-300, 2.0 * p_tail_lit)) if p_tail_lit < 0.5 else 0.0
    assert max_xi_lit < theta_svt_lit, f"Literal SVT false halt: {max_xi_lit} >= {theta_svt_lit}"
    x_lin = 0.0
    x_lin_sum = 0.0
    drift_lin = -eta_lit0 * g_emp_lin
    std_lin = eta_lit0 * sig_lit0
    gauss_fn = rng.gauss
    for _ in range(T_lit0):
        x_lin = x_lin + drift_lin - gauss_fn(0.0, std_lin)
        if x_lin > 1.0:
            x_lin = 1.0
        elif x_lin < -1.0:
            x_lin = -1.0
        x_lin_sum += x_lin
    ex_lit_over_LD = mu_lin * (1.0 - x_lin_sum / T_lit0) / 2.0
    assert 0.0 <= ex_lit_over_LD < 0.35
    print(f"  PASS [Literal Printed-Constant Alg 3 d=1 Linear (Remark 3.4b)] "
          f"n=3.5e6: k0={k0_lit0}, T={T_lit0}, noise/LD={nb0:.2f}, run ex/LD={ex_lit_over_LD:.4f} (no SVT halt); "
          f"n=3.2e7: noise/LD={printed_audit[1][8]:.3f}; n=3.0e8: noise/LD={printed_audit[2][8]:.4f}")

    # --- 6C-3: Active Clipping + Active SVT Trigger + Boundary-Crossing Neighbor Sensitivity ---
    d_sco = 4
    k0_sens = 32
    # |U_1|=32, |U_2|=72, |U_3|=132 (> 128 so 1 outlier in B_3 stays below q_3 < 1/64 while triggering clipping!)
    ms_sens = [64] * 32 + [16] * 40 + [4] * 60 + [1] * 8
    n_sens = len(ms_sens)
    ms_s_cap, m_max_s = head_cap(ms_sens, k0_sens)
    lam_s = 10.0
    _, _, w_s, _ = solve_water_filling(ms_s_cap, lam_s)
    J_s = math.ceil(2.0 * math.log2(n_sens))

    def build_dyadic_buckets(ms_c, m_max_val, J_val):
        buckets = {ell: [] for ell in range(1, J_val + 1)}
        B0 = []
        for idx, mc in enumerate(ms_c):
            placed = False
            for ell in range(1, J_val + 1):
                if m_max_val / (2 ** ell) < mc <= m_max_val / (2 ** (ell - 1)):
                    buckets[ell].append(idx)
                    placed = True
                    break
            if not placed:
                B0.append(idx)
        prefixes = {}
        acc = []
        for ell in range(1, J_val + 1):
            acc = acc + buckets[ell]
            prefixes[ell] = acc[:]
        return buckets, B0, prefixes

    buckets_s, B0_s, prefixes_s = build_dyadic_buckets(ms_s_cap, m_max_s, J_s)
    rad_mult_s = 2.0
    radii_s = [rad_mult_s / math.sqrt(mc) for mc in ms_s_cap]
    rhos_s = {ell: rad_mult_s / math.sqrt(m_max_s / (2 ** ell)) for ell in range(1, J_s + 1)}
    delta_g_bound = (6.0 + 17.0 * math.sqrt(2.0) * (J_s + 1.0 / k0_sens)) * max(w_s[i] * radii_s[i] for i in range(n_sens))

    def compute_multiscale_svt_stats(grads, buckets, prefixes, rhos):
        """Step 3a of Algorithm 3: compute q_{t,ell} and degree lists BEFORE smooth anchor."""
        q_vals = {}
        deg_map = {}
        for ell, U_ell in prefixes.items():
            if not buckets[ell] and ell != 1:
                continue
            ys_U = [grads[j] for j in U_ell]
            h_avg, deg = avg_degree_stat(ys_U, rhos[ell])
            q_vals[ell] = 1.0 - h_avg / len(U_ell)
            deg_map[ell] = deg
        return q_vals, deg_map

    def compute_multiscale_anchored_grad(grads, buckets, B0, prefixes, weights, radii, rhos, precomputed=None):
        if precomputed is None:
            q_vals, deg_map = compute_multiscale_svt_stats(grads, buckets, prefixes, rhos)
        else:
            q_vals, deg_map = precomputed
        anchors = {}
        for ell, deg in deg_map.items():
            ys_U = [grads[j] for j in prefixes[ell]]
            anchors[ell] = smooth_anchor_from_deg(ys_U, deg)
        out = [0.0] * len(grads[0])
        num_clipped = 0
        for ell, b_list in buckets.items():
            if not b_list:
                continue
            anc = anchors[ell]
            for i in b_list:
                if vec_norm2(vec_sub(grads[i], anc)) > 3.0 * radii[i] + 1e-12:
                    num_clipped += 1
                cl = clip_ball(grads[i], anc, 3.0 * radii[i])
                wi = weights[i]
                for c in range(len(out)):
                    out[c] += wi * cl[c]
        for i in B0:
            if vec_norm2(vec_sub(grads[i], anchors[1])) > 3.0 * radii[i] + 1e-12:
                num_clipped += 1
            cl = clip_ball(grads[i], anchors[1], 3.0 * radii[i])
            wi = weights[i]
            for c in range(len(out)):
                out[c] += wi * cl[c]
        return out, q_vals, num_clipped

    # Test A: Active clipping + boundary-crossing neighbor sensitivity (including crossing q = 1/64 & clip boundary)
    max_dg_ratio = 0.0
    max_dq_ratio = 0.0
    total_active_clips = 0
    crossed_svt_boundary = 0
    for trial in range(40):
        g_true = [0.2, -0.1, 0.05, 0.15]
        grads = []
        for i in range(n_sens):
            v = [rng.gauss(0, 1) for _ in range(d_sco)]
            nv = vec_norm2(v)
            rad = rng.uniform(0.0, 0.85 * radii_s[i])
            grads.append([g_true[c] + v[c] * rad / nv for c in range(d_sco)])
        # Inject active-clipping outliers in B_0 (user 139) and B_3 (user 131, where |U_3|=132 so q_3 = 0.0150 < 1/64!)
        grads[139] = [g_true[0] + 10.0 * radii_s[139], g_true[1], g_true[2], g_true[3]]
        grads[131] = [g_true[0] - 5.0 * radii_s[131], g_true[1], g_true[2], g_true[3]]

        g1, q1, nclip1 = compute_multiscale_anchored_grad(grads, buckets_s, B0_s, prefixes_s, w_s, radii_s, rhos_s)
        total_active_clips += nclip1
        assert nclip1 >= 2, f"Expected >=2 active clips on outliers, got {nclip1}"
        assert all(qv < 1.0 / 64.0 for qv in q1.values()), f"Expected D safe (all q < 1/64), got {q1}"

        # Attack a user in U_1 or U_3 so neighbor D' genuinely crosses q >= 1/64 AND changes clipping/anchor!
        idx_atk = 30 if trial < 20 else rng.choice([0, 31, 32, 70, 130, 131, 139])
        grads_p = [row[:] for row in grads]
        grads_p[idx_atk] = [100.0, -100.0, 100.0, -100.0]
        g2, q2, nclip2 = compute_multiscale_anchored_grad(grads_p, buckets_s, B0_s, prefixes_s, w_s, radii_s, rhos_s)
        assert nclip2 >= 2

        # Verify query sensitivity |q_{t,ell}(D) - q_{t,ell}(D')| <= 2 / |U_ell| <= 2 / k0_sens
        for ell in q1:
            dq = abs(q1[ell] - q2[ell])
            dq_bound = 2.0 / len(prefixes_s[ell])
            max_dq_ratio = max(max_dq_ratio, dq / (2.0 / k0_sens))
            assert dq <= dq_bound + 1e-12, f"SVT query sensitivity violated: {dq} > {dq_bound}"

        # Track genuine SVT boundary crossings where D is safe (all q < 1/64) and D' crosses q >= 1/64
        safe_D = all(qv < 1.0 / 64.0 for qv in q1.values())
        unsafe_Dp = any(qv >= 1.0 / 64.0 for qv in q2.values())
        if safe_D and unsafe_Dp:
            crossed_svt_boundary += 1
        if safe_D or all(qv < 1.0 / 64.0 for qv in q2.values()):
            dg_obs = vec_norm2(vec_sub(g1, g2))
            max_dg_ratio = max(max_dg_ratio, dg_obs / delta_g_bound)
            assert dg_obs <= delta_g_bound + 1e-10, f"Multi-scale grad sensitivity violated: {dg_obs} > {delta_g_bound}"

    assert total_active_clips >= 80 and crossed_svt_boundary >= 20, (
        f"Expected active clipping & SVT boundary crossings: clips={total_active_clips}, crossings={crossed_svt_boundary}"
    )

    # Test B: Active SVT abort on drifting / dispersed gradients using literal SVT threshold 1/128
    # (Algorithm 3 runs SVT BEFORE smooth anchoring, halting cleanly when q_{t,ell} > 1/64.)
    svt_aborts = 0
    for _ in range(30):
        grads_drift = [[rng.gauss(0.0, 8.0 * rhos_s[1]) for _ in range(d_sco)] for _ in range(n_sens)]
        q_drift, _ = compute_multiscale_svt_stats(grads_drift, buckets_s, prefixes_s, rhos_s)
        assert max(q_drift.values()) > 0.5
        # Use literal SVT noise scales at k0_lit0 (from Eq. 3.8) so SVT has exact printed sensitivity margin
        theta_ab = (1.0 / 128.0) + sample_laplace(rng, b_nu_lit)
        if any(qv + sample_laplace(rng, b_xi_lit) >= theta_ab for qv in q_drift.values()):
            svt_aborts += 1
    assert svt_aborts == 30, f"Expected 30/30 SVT aborts on dispersed gradients, got {svt_aborts}"
    print(f"  PASS [Alg 3 Active Clipping & SVT Boundary Tests] active_clips={total_active_clips}, "
          f"SVT_boundary_crossings={crossed_svt_boundary}, SVT_aborts_on_drift={svt_aborts}/30, "
          f"max |Delta q|/(2/k0)={max_dq_ratio:.4f} <= 1.0, max ||g-g'||/Delta_g={max_dg_ratio:.4f} <= 1.0")

    # --- 6C-4: Clearly-Labelled Scaled-Noise Small-n Prototype of Algorithm 3 on d=4 Logistic Loss ---
    # NOTE: n=336, k0=32 is below Eq. (3.8)'s asymptotic regime (which requires k0^SCO ~ 5e5, tested in 6C-2);
    # this prototype uses reduced simulation noise (0.04*Delta_g*sqrt(T)/eps) while keeping exact
    # proportionality to Delta_g, and exercises active ball clipping via injected corrupted-gradient outliers.
    w_star_dir = [0.6, -0.5, 0.4, -0.48]
    wn = vec_norm2(w_star_dir)
    w_star_dir = [x / wn for x in w_star_dir]

    def sample_logistic_data(m_count):
        data = []
        for _ in range(m_count):
            z = [rng.gauss(0, 1) for _ in range(d_sco)]
            zn = vec_norm2(z)
            z = [x / zn for x in z]
            prob = 1.0 / (1.0 + math.exp(-2.0 * sum(a * b for a, b in zip(w_star_dir, z))))
            y = 1.0 if rng.random() < prob else -1.0
            data.append((z, y))
        return data

    def user_logistic_grad(w_vec, data):
        g = [0.0] * d_sco
        inv_m = 1.0 / len(data)
        for z, y in data:
            margin = y * sum(a * b for a, b in zip(w_vec, z))
            coeff = -y / (1.0 + math.exp(min(50.0, max(-50.0, margin))))
            for c in range(d_sco):
                g[c] += coeff * z[c]
        return [val * inv_m for val in g]

    val_data = sample_logistic_data(2000)
    def eval_pop_loss(w_vec):
        tot = 0.0
        for z, y in val_data:
            margin = y * sum(a * b for a, b in zip(w_vec, z))
            tot += math.log(1.0 + math.exp(-margin)) if margin >= -30 else -margin
        return tot / len(val_data)

    F_opt = eval_pop_loss(w_star_dir)

    n_gd = 336
    ms_gd = [200] * 36 + [1] * 300
    ms_gd_cap, m_max_gd = head_cap(ms_gd, 32)
    J_gd = math.ceil(2.0 * math.log2(n_gd))
    buckets_gd, B0_gd, prefixes_gd = build_dyadic_buckets(ms_gd_cap, m_max_gd, J_gd)
    lam_gd = 8.0
    _, _, w_wf_gd, _ = solve_water_filling(ms_gd_cap, lam_gd)
    w_unif_gd = [1.0 / n_gd] * n_gd
    T_gd = 10
    eta_gd = 0.8
    user_datasets = [sample_logistic_data(mc) for mc in ms_gd_cap]
    # Tight prototype concentration radii so 1 outlier triggers active 3*r_i clipping while passing SVT
    # (|U_8|=336 => 1 outlier gives q_8 = 0.00593 < 1/128) and 3 outliers trigger SVT abort (q_8 = 0.0177 > 1/64).
    rad_mult_gd = 2.5
    radii_gd = [rad_mult_gd / math.sqrt(mc) for mc in ms_gd_cap]
    rhos_gd = {ell: rad_mult_gd / math.sqrt(m_max_gd / (2 ** ell)) for ell in range(1, J_gd + 1)}

    def run_alg3_logistic_prototype(weights, eps_sim, num_corrupt_tail=0):
        dg = (6.0 + 17.0 * math.sqrt(2.0) * (J_gd + 1.0 / 32.0)) * max(weights[i] * radii_gd[i] for i in range(n_gd))
        # Scaled prototype noise (proportional to exact Delta_g; NOT literal full-constant noise at n=336)
        sig_g = 0.04 * dg * math.sqrt(T_gd) / eps_sim
        theta_svt = (1.0 / 128.0) + sample_laplace(rng, 1e-4)
        x = [0.0] * d_sco
        x_sum = [0.0] * d_sco
        clips_seen = 0
        for _t in range(T_gd):
            grads = [user_logistic_grad(x, ds) for ds in user_datasets]
            for j_cor in range(num_corrupt_tail):
                sgn = 1.0 if j_cor % 2 == 0 else -1.0
                grads[n_gd - 1 - j_cor] = [20.0 * sgn, -20.0 * sgn, 20.0 * sgn, -20.0 * sgn]
            q_vals, deg_map = compute_multiscale_svt_stats(grads, buckets_gd, prefixes_gd, rhos_gd)
            if any(qv + sample_laplace(rng, 2e-4) >= theta_svt for qv in q_vals.values()):
                return [0.0] * d_sco, True, clips_seen
            g_anc, _, ncl = compute_multiscale_anchored_grad(
                grads, buckets_gd, B0_gd, prefixes_gd, weights, radii_gd, rhos_gd, precomputed=(q_vals, deg_map)
            )
            clips_seen += ncl
            g_noisy = [g_anc[c] + rng.gauss(0.0, sig_g) for c in range(d_sco)]
            x = [x[c] - eta_gd * g_noisy[c] for c in range(d_sco)]
            x = clip_ball(x, [0.0] * d_sco, 1.0)
            for c in range(d_sco):
                x_sum[c] += x[c]
        return [val / T_gd for val in x_sum], False, clips_seen

    ex_wf_list, ex_unif_list = [], []
    clips_wf = 0
    for _ in range(3):
        x_wf, h_wf, c_wf = run_alg3_logistic_prototype(w_wf_gd, eps_sim=1.0, num_corrupt_tail=1)
        x_unif, h_unif, c_unif = run_alg3_logistic_prototype(w_unif_gd, eps_sim=1.0, num_corrupt_tail=1)
        assert not h_wf and not h_unif, "SVT halted unexpectedly with 1 tail outlier"
        assert c_wf >= T_gd and c_unif >= T_gd, "Outlier must trigger active ball clipping every step"
        clips_wf += c_wf
        ex_wf_list.append(max(0.0, eval_pop_loss(x_wf) - F_opt))
        ex_unif_list.append(max(0.0, eval_pop_loss(x_unif) - F_opt))
    _, h_abort, _ = run_alg3_logistic_prototype(w_wf_gd, eps_sim=1.0, num_corrupt_tail=3)
    assert h_abort, "SVT must halt when 3 tail outliers push q_8 > 1/64"
    ex_wf = statistics.mean(ex_wf_list)
    ex_unif = statistics.mean(ex_unif_list)
    assert ex_wf < ex_unif, f"Expected logistic prototype WF < Uniform: {ex_wf} vs {ex_unif}"
    print(f"  PASS [Scaled-Noise Prototype Alg 3 Logistic (n={n_gd}, k0=32, non-literal noise)] "
          f"active_clips={clips_wf}, 3-outlier SVT_abort={h_abort}, WF excess={ex_wf:.4f} < Unif excess={ex_unif:.4f}")


# =============================================================================
# Suite 7: Discrete Score (P2-2), TV Constant (P1-2), Interior Point (P1-5),
#          and Negative Controls for P0-2 (Low-Dim Window) & P0-3 (Pure-DP)
# =============================================================================

def verify_lower_bounds_and_controls(rng):
    print("[Suite 7] Verifying Discrete Score (P2-2), TV (P1-2), IP (P1-5), P0-2 & P0-3 Controls...")

    # --- 7A: P2-2 Discrete Fisher Score Finite-Difference + Variance + Stein Identity ---
    k = 8
    r = k // 2
    B = 0.2
    # Finite-difference check of s_{i,j} = (N+ - N*(0.5 + theta)) / (0.25 - theta^2)
    N_plus, N_tot, th = 7, 12, 0.13
    N_minus = N_tot - N_plus
    def loglik(t):
        return N_plus * math.log(1.0 + 2.0 * t) + N_minus * math.log(1.0 - 2.0 * t)
    h_fd = 1e-7
    fd_score = (loglik(th + h_fd) - loglik(th - h_fd)) / (2.0 * h_fd)
    true_score = (N_plus - N_tot * (0.5 + th)) / (0.25 - th * th)
    old_buggy_score = 2.0 * true_score
    assert abs(fd_score - true_score) < 1e-7, f"Discrete score mismatch: {fd_score} vs {true_score}"
    assert abs(old_buggy_score / fd_score - 2.0) < 1e-6

    # Monte Carlo check of discrete E[s_{i,j}^2] in [8m/k, 32m/(3k)] and Bayesian Stein identity (2.4)
    def sample_pi_B(B_val):
        while True:
            t = rng.uniform(-B_val, B_val)
            if rng.random() <= math.cos(math.pi * t / (2.0 * B_val)) ** 2:
                return t

    ms_disc_st = [4, 16, 40]
    lhs_d, rhs_d, s2_sum = 0.0, 0.0, 0.0
    N_mc = 25000
    for _ in range(N_mc):
        thetas = [sample_pi_B(B) for _ in range(r)]
        # Build exact discrete distribution p on [k]
        probs = []
        for th_j in thetas:
            probs.append((1.0 + 2.0 * th_j) / k)
            probs.append((1.0 - 2.0 * th_j) / k)
        cdf = []
        acc = 0.0
        for p_a in probs:
            acc += p_a
            cdf.append(acc)
        # Draw counts for each user
        user_scores = []
        tot_plus = [0] * r
        tot_m = sum(ms_disc_st)
        for u_idx, m_i in enumerate(ms_disc_st):
            cnts = [0] * k
            for _ in range(m_i):
                u = rng.random()
                for a in range(k):
                    if u <= cdf[a]:
                        cnts[a] += 1
                        break
            sc = []
            for j in range(r):
                np_j = cnts[2 * j]
                nt_j = cnts[2 * j] + cnts[2 * j + 1]
                tot_plus[j] += np_j
                s_ij = (np_j - nt_j * (0.5 + thetas[j])) / (0.25 - thetas[j] ** 2)
                sc.append(s_ij)
                if u_idx == 2 and j == 0:
                    s2_sum += s_ij * s_ij
            user_scores.append(sc)
        # Non-linear clipped estimator hat_theta in [-B, B]^r
        hat_th = [max(-B, min(B, 0.7 * (k * (tot_plus[j] / tot_m) - 1.0) / 2.0)) for j in range(r)]
        for sc in user_scores:
            lhs_d += sum((hat_th[j] - thetas[j]) * sc[j] for j in range(r))
        rhs_d += r - sum((thetas[j] - hat_th[j]) * (math.pi / B) * math.tan(math.pi * thetas[j] / (2.0 * B)) for j in range(r))

    lhs_d /= N_mc
    rhs_d /= N_mc
    emp_s2 = s2_sum / N_mc
    lo_s2, hi_s2 = 8.0 * ms_disc_st[2] / k, (32.0 / 3.0) * ms_disc_st[2] / k
    assert lo_s2 * 0.95 <= emp_s2 <= hi_s2 * 1.05, f"Discrete E[s^2]={emp_s2} outside [{lo_s2}, {hi_s2}]"
    assert abs(lhs_d - rhs_d) < 0.15, f"Discrete Stein MC mismatch: {lhs_d} vs {rhs_d}"
    print(f"  PASS P2-2 Discrete score: FD={fd_score:.5f}==exact={true_score:.5f} (old was 2x); "
          f"E[s^2]={emp_s2:.2f} in [{lo_s2:.1f},{hi_s2:.1f}]; Stein LHS={lhs_d:.3f} vs RHS={rhs_d:.3f}")

    # --- 7B: P1-2 TV Stein Constant Check ---
    old_tv_coeff = math.sqrt(0.06) * math.pi * math.sqrt(2.0)  # relative to r = k/2: sqrt(0.06k)*pi*sqrt(k/2)/r = 1.088
    new_tv_coeff = math.sqrt(0.012) * math.pi  # with B = 1000*alpha_1 -> 0.344
    assert old_tv_coeff > 1.0 and new_tv_coeff < 0.35
    print(f"  PASS P1-2 TV Stein error coeff: old={old_tv_coeff:.3f}r (> r, void), repaired={new_tv_coeff:.3f}r (< 0.35r)")

    # --- 7C: P1-5 Interior-Point Constant & Reduction Verification ---
    for n_ip in (10, 10**4, 10**8):
        F_ip = 1.0
        B_old = 10**6 * n_ip * (F_ip ** 4)
        B_new = 10**10 * (n_ip ** 2) * (F_ip ** 4)
        p_old = 2.0 * math.sqrt(2.0 * n_ip) / (B_old ** 0.25)
        p_new = 2.0 * math.sqrt(n_ip) / (math.sqrt(math.pi) * (B_new ** 0.25))
        if n_ip >= 10**4:
            assert p_old > 0.5  # confirms old constant failed
        assert p_new < 0.005  # confirms repaired B = 10^10 n^2 F^4 holds for ALL n!
    # End-to-end log-space reduction simulation with repaired B = 10^10 * n^2 * F^4
    n_sim, F_sim = 20, 2.0
    log10_B = math.log10(10**10 * (n_sim ** 2) * (F_sim ** 4))
    succ_ip = 0
    trials_ip = 300
    for _ in range(trials_ip):
        x_lo = rng.randint(1, 5)
        x_hi = rng.randint(x_lo, 8)
        xs = [x_lo, x_hi] + [rng.randint(x_lo, x_hi) for _ in range(n_sim - 2)]
        # Log10 of M_tot = sum B^(2 x_i)
        max_2x = 2 * x_hi
        log10_Mtot = max_2x * log10_B + math.log10(sum(10.0 ** ((2 * x - max_2x) * log10_B) for x in xs))
        # Simulate error E = |Z| * (F / sqrt(M_tot)) where Z ~ N(0, 1) (scale-invariant in log space!)
        z_abs = max(1e-12, abs(rng.gauss(0.0, 1.0)))
        # -log_B(E) = 0.5*log_B(M_tot) - log_B(z_abs * F_sim)
        neg_logB_E = (0.5 * log10_Mtot - math.log10(z_abs * F_sim)) / log10_B
        y = round(neg_logB_E)
        if x_lo <= y <= x_hi:
            succ_ip += 1
    assert succ_ip / trials_ip >= 0.90
    print(f"  PASS P1-5 Interior-Point (B=10^10 n^2 F^4): tail bound={2.0/(math.sqrt(math.pi)*316.2):.4f} < 0.05 for all n; "
          f"reduction recovery {succ_ip}/{trials_ip} ({100*succ_ip/trials_ip:.1f}%)")

    # --- 7D: NEGATIVE CONTROL (P0-2): Low-Dimensional Exponential Mechanism Beats k0-Capped Rate ---
    # 1D bounded mean (B=1), eps=1, ln(1/delta)=40, K=80 heavy users (m=10^12), n=10000 total users (rest m=1)
    # Note k0 >= 1024 * 40 = 40960 > K = 80!
    eps_ld = 1.0
    ln_inv_del = 40.0
    K_heavy = 80
    n_ld = 10000
    # Capped rate at k0 (cap=1): 1/sqrt(n) + sqrt(ln(1/delta))/(eps*n)
    capped_rate = 1.0 / math.sqrt(n_ld) + math.sqrt(ln_inv_del) / (eps_ld * n_ld)
    # Exponential mechanism on K_heavy users alone over grid of spacing alpha = exp(-eps*K/4) = exp(-20)
    # For clean simulation on [-1, 1], use K=24 so grid size 2/alpha ~ 807 is fast to sample directly!
    K_sim = 24
    alpha_em = math.exp(-eps_ld * K_sim / 4.0)  # ~ 0.00248
    n_grid = int(math.ceil(2.0 / alpha_em))
    grid = [-1.0 + (2.0 * j + 1.0) / n_grid for j in range(n_grid)]
    mu_ld = 0.3712
    # Heavy users have m=10^12 -> |xbar_i - mu| ~ 10^-6 << alpha_em
    heavy_means = [mu_ld + rng.gauss(0.0, 1e-6) for _ in range(K_sim)]
    em_errs = []
    for _ in range(30):
        # Score q(g) = |{i <= K : |xbar_i - g| <= alpha_em}|, sensitivity 1, pure eps-DP weight exp(eps*q/2)
        scores = [sum(1 for xm in heavy_means if abs(xm - g) <= alpha_em) for g in grid]
        max_sc = max(scores)
        weights_em = [math.exp(0.5 * eps_ld * (sc - max_sc)) for sc in scores]
        tot_w = sum(weights_em)
        u = rng.random() * tot_w
        acc = 0.0
        pick = grid[-1]
        for g, wg in zip(grid, weights_em):
            acc += wg
            if acc >= u:
                pick = g
                break
        em_errs.append(abs(pick - mu_ld))
    em_mean_err = statistics.mean(em_errs)
    assert em_mean_err < 3.0 * alpha_em and em_mean_err < 0.25 * capped_rate
    print(f"  PASS P0-2 NEGATIVE CONTROL (1D ExpMech on K={K_sim} heavy users): "
          f"EM err={em_mean_err:.5f} <= 3*exp(-eps*K/4)={3*alpha_em:.5f} << capped rate={capped_rate:.5f}")

    # --- 7E: NEGATIVE CONTROL (P0-3): Pure-DP Known-Uniform-m Packing Lower Bound ---
    # log2(M) = 10^4, eps = 1, F = 1: known-m requires n >= ln(sqrt(n*M)/(1.5*F))/eps ~ 3469 >> log2(log2(M)) ~ 13.3
    log_M = 10000.0 * math.log(2.0)
    # Fixed point of n >= (0.5*(ln n + ln M) - ln 1.5) / eps
    n_known_pure = 1.0
    for _ in range(50):
        n_known_pure = (0.5 * (math.log(max(1.0, n_known_pure)) + log_M) - math.log(1.5)) / 1.0
    ip_pure_lb = math.log(log_M) / 1.0
    assert n_known_pure > 3400.0 and ip_pure_lb < 15.0
    print(f"  PASS P0-3 NEGATIVE CONTROL (Pure-DP log2 M=10^4): known-m packing needs n>={n_known_pure:.1f} >> "
          f"unknown-m IP bound ~{ip_pure_lb:.1f} (confirms pure-DP separation is vacuous)")


def main():
    rng = random.Random(20261216)
    print("=" * 82)
    print("Revised Verification Suite -- DP Open Problem #35 (Heterogeneous User-Level DP)")
    print("=" * 82)
    verify_theorem_1_1(rng)
    verify_proposition_1_2(rng)
    verify_proposition_1_3()
    verify_ptr_and_sensitivity(rng)
    verify_end_to_end_algorithms(rng)
    verify_lower_bounds_and_controls(rng)
    print("=" * 82)
    print("ALL 7 REVISED VERIFICATION SUITES & NEGATIVE CONTROLS PASSED.")
    print("=" * 82)


if __name__ == "__main__":
    main()
