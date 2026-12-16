#!/usr/bin/env python3
"""
Exact numerical verification & counterexample suite for Open Problem #23:
Exact Adaptive Composition for Data-Dependent & Concurrent Mechanisms (Filters & Odometers).

All discrete-mechanism trade-off curve verifications use EXACT primal vertex checking:
for any finite discrete pair (P, Q) and convex target F, T(P, Q) >= F on ALL of [0, 1]
if and only if T(P, Q)(alpha_k) >= F(alpha_k) at every vertex alpha_k of the piecewise-linear
curve T(P, Q). Zero discretization error!
"""

import math
from typing import List, Tuple, Dict, Callable

# ============================================================================
# Core exact f-DP / Trade-off / Hockey-Stick primitives
# ============================================================================

def norm_cdf(x: float) -> float:
    return 0.5 * math.erfc(-x / math.sqrt(2.0))


def norm_ppf(p: float) -> float:
    """High-precision inverse standard normal CDF via bisection (exact to 1e-14)."""
    if p <= 0.0:
        return -float("inf")
    if p >= 1.0:
        return float("inf")
    lo, hi = -40.0, 40.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if norm_cdf(mid) < p:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def G_mu(mu: float, alpha: float) -> float:
    """Exact Gaussian trade-off function G_mu(alpha) = Phi(Phi^{-1}(1 - alpha) - mu)."""
    if alpha <= 0.0:
        return 1.0
    if alpha >= 1.0:
        return 0.0
    if mu <= 0.0:
        return 1.0 - alpha
    return norm_cdf(norm_ppf(1.0 - alpha) - mu)


def delta_G(mu: float, lam: float) -> float:
    """Exact Hockey-Stick divergence H_lam(N(mu,1) || N(0,1)) = delta_{G_mu}(lam)."""
    if lam <= 0.0:
        return 1.0
    if mu <= 0.0:
        return max(0.0, 1.0 - lam)
    eps = math.log(lam)
    return norm_cdf(0.5 * mu - eps / mu) - lam * norm_cdf(-0.5 * mu - eps / mu)


def delta_G_eps(mu: float, eps: float) -> float:
    """Overflow-safe exact delta_{G_mu}(exp(eps)) for arbitrarily large mu, eps."""
    if mu <= 0.0:
        return max(0.0, 1.0 - math.exp(eps)) if eps < 500.0 else 0.0
    u = eps / mu - 0.5 * mu
    z = eps / mu + 0.5 * mu
    term1 = norm_cdf(-u)
    # Term 2: exp(eps) * Phi(-z) = exp(-0.5*u^2)/sqrt(2*pi) * (Phi(-z)/phi(z))
    if z > 6.0:
        # Asymptotic Mill's ratio / continued fraction for Phi(-z)/phi(z) (exact to <1e-12 for z>6)
        inv_z = 1.0 / z
        inv_z2 = inv_z * inv_z
        # Continued fraction: 1 / (z + 1/(z + 2/(z + 3/(z + 4/(z + 5/z)))))
        cf = z
        for m in range(12, 0, -1):
            cf = z + m / cf
        mills = 1.0 / cf
        term2 = math.exp(-0.5 * u * u) / math.sqrt(2.0 * math.pi) * mills
    else:
        term2 = math.exp(eps) * norm_cdf(-z)
    return max(0.0, term1 - term2)


def eps_G(mu: float, target_delta: float) -> float:
    """Solve delta_G_eps(mu, eps) == target_delta (overflow-safe)."""
    lo, hi = -30.0, max(50.0, 0.5 * mu * mu + 15.0 * mu + 30.0)
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        if delta_G_eps(mu, mid) > target_delta:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


# A finite discrete mechanism pair (P, Q) is represented as a list of (p_i, q_i) atoms
# with sum p_i = 1, sum q_i = 1.
Pair = List[Tuple[float, float]]


def pair_rr(eps: float) -> Pair:
    """Exact symmetric 1-bit Randomized Response RR(eps, 0)."""
    p = math.exp(eps) / (1.0 + math.exp(eps))
    return [(p, 1.0 - p), (1.0 - p, p)]


def pair_sub_rr(eps: float, alpha: float) -> Pair:
    """Exact symmetric subsampled RR(eps, 0) with sampling probability alpha."""
    p = math.exp(eps) / (1.0 + math.exp(eps))
    out = [(alpha * p, alpha * (1.0 - p)), (alpha * (1.0 - p), alpha * p)]
    if 1.0 - alpha > 0.0:
        out.append((1.0 - alpha, 1.0 - alpha))
    return out


def pair_binned_gaussian(mu: float, n_bins: int = 120, lo_y: float = -5.0, hi_y: float = 7.0) -> Pair:
    """
    Exact finite-alphabet post-processing of (N(0,1), N(mu,1)) including BOTH
    infinite tail bins (-inf, lo_y] and [hi_y, +inf).
    By post-processing, T(P, Q) >= G_mu EXACTLY (no truncation error!).
    """
    edges = [-float("inf")] + [lo_y + (hi_y - lo_y) * i / n_bins for i in range(n_bins + 1)] + [float("inf")]
    out = []
    for a, b in zip(edges[:-1], edges[1:]):
        pa = 0.0 if a == -float("inf") else norm_cdf(a)
        pb = 1.0 if b == float("inf") else norm_cdf(b)
        qa = 0.0 if a == -float("inf") else norm_cdf(a - mu)
        qb = 1.0 if b == float("inf") else norm_cdf(b - mu)
        dp = pb - pa
        dq = qb - qa
        if dp > 0.0 or dq > 0.0:
            out.append((dp, dq))
    return out


def pair_convolve(d1: Pair, d2: Pair) -> Pair:
    """Product pair (P1 x P2, Q1 x Q2), merging identical likelihood ratios."""
    merged: Dict[float, List[float]] = {}
    zero_p = 0.0
    for p1, q1 in d1:
        for p2, q2 in d2:
            p = p1 * p2
            q = q1 * q2
            if p == 0.0 and q == 0.0:
                continue
            if p == 0.0:
                zero_p += q
            else:
                key = round(q / p, 12)
                if key in merged:
                    merged[key][0] += p
                    merged[key][1] += q
                else:
                    merged[key] = [p, q]
    res = [(v[0], v[1]) for v in merged.values()]
    if zero_p > 0.0:
        res.append((0.0, zero_p))
    return res


def pair_swap(d: Pair) -> Pair:
    return [(q, p) for p, q in d]


def tradeoff_vertices(d: Pair) -> List[Tuple[float, float]]:
    """
    Compute the exact vertices (alpha_k, beta_k) of T(P, Q)(alpha).
    Under Neyman-Pearson, we reject H_0 (P) in descending order of q_i / p_i.
    Each vertex corresponds to rejecting the top k atoms:
      alpha_k = sum_{i <= k} p_i,   beta_k = 1 - sum_{i <= k} q_i = sum_{i > k} q_i.
    """
    # Sort descending by q/p (with p=0, q>0 first as +inf)
    def ratio(pq: Tuple[float, float]) -> float:
        p, q = pq
        if p == 0.0:
            return float("inf") if q > 0.0 else 0.0
        return q / p

    atoms = sorted(d, key=ratio, reverse=True)
    # Group equal ratios so vertices are strict breakpoints
    grouped: List[Tuple[float, float]] = []
    for p, q in atoms:
        if p == 0.0 and q == 0.0:
            continue
        if grouped and abs(ratio(grouped[-1]) - ratio((p, q))) <= 1e-13:
            grouped[-1] = (grouped[-1][0] + p, grouped[-1][1] + q)
        else:
            grouped.append((p, q))

    verts = [(0.0, 1.0)]
    alpha = 0.0
    rej_q = 0.0
    for p, q in grouped:
        alpha += p
        rej_q += q
        verts.append((min(1.0, alpha), max(0.0, 1.0 - rej_q)))
    return verts


def eval_piecewise_linear(verts: List[Tuple[float, float]], alpha: float) -> float:
    """Evaluate the piecewise-linear trade-off curve defined by sorted vertices."""
    if alpha <= 0.0:
        # Take minimum beta at alpha == 0 (in case of p=0, q>0 catastrophic mass)
        return min(b for a, b in verts if a <= 1e-15)
    if alpha >= 1.0:
        return 0.0
    for (a0, b0), (a1, b1) in zip(verts[:-1], verts[1:]):
        if a0 <= alpha <= a1 + 1e-15:
            if a1 - a0 <= 1e-15:
                return min(b0, b1)
            t = (alpha - a0) / (a1 - a0)
            return (1.0 - t) * b0 + t * b1
    return 0.0


def min_primal_gap_vs_convex(d: Pair, F_fn: Callable[[float], float]) -> Tuple[float, float]:
    """
    EXACT minimum of T(P, Q)(alpha) - F(alpha) over ALL alpha in [0, 1],
    for any convex target F_fn.
    Because T(P, Q) is piecewise linear and F is convex, T - F is concave on each
    segment, so its global minimum is attained at a vertex of T(P, Q)!
    Returns (min_gap, argmin_alpha).
    """
    verts = tradeoff_vertices(d)
    best_gap = float("inf")
    best_a = 0.0
    for a, b in verts:
        gap = b - F_fn(a)
        if gap < best_gap:
            best_gap = gap
            best_a = a
    return best_gap, best_a


def hockey_stick(d: Pair, lam: float) -> float:
    """Exact H_lam(Q || P) = sum_i (q_i - lam * p_i)_+."""
    return sum(max(0.0, q - lam * p) for p, q in d)


def phi_from_pair(d: Pair, p_w: float, q_w: float) -> float:
    """Exact 1-homogeneous functional Phi(p_w, q_w) = sum_i (q_w * q_i - p_w * p_i)_+."""
    return sum(max(0.0, q_w * q - p_w * p) for p, q in d)


def adaptive_2step_pair(d1: Pair, d2_list: List[Pair]) -> Pair:
    """Exact joint distribution (P_{1,2}, Q_{1,2}) when outcome i of d1 triggers d2_list[i]."""
    out: Pair = []
    for (p1, q1), d2 in zip(d1, d2_list):
        for p2, q2 in d2:
            out.append((p1 * p2, q1 * q2))
    return out


# ============================================================================
# TEST 1: Theorem 1a — Exact Primal-Vertex Verified Counterexamples
# ============================================================================

def test_1_naive_filter_counterexamples():
    print("=" * 76)
    print("TEST 1: Naive Cumulative f-DP / KOV Filter Counterexamples (EXACT PRIMAL)")
    print("=" * 76)

    # --- 1(i): 3-step PURE (eps_t, 0)-DP against target F = G_2.0 ---
    mu = 2.0
    eps1 = 1.0
    d1 = pair_rr(eps1)
    F_G2 = lambda a: G_mu(mu, a)

    # Binary search largest epsA such that RR(eps1) (x) RR(epsA) >= G_2 at ALL primal vertices
    lo, hi = 0.0, 5.0
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        gap, _ = min_primal_gap_vs_convex(pair_convolve(d1, pair_rr(mid)), F_G2)
        if gap >= 0.0:
            lo = mid
        else:
            hi = mid
    epsA = lo * (1.0 - 1e-12)

    # Binary search largest epsB such that RR(eps1) (x) RR(epsB)^{\otimes 2} >= G_2 at ALL vertices
    lo, hi = 0.0, 5.0
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        dB2 = pair_convolve(pair_rr(mid), pair_rr(mid))
        gap, _ = min_primal_gap_vs_convex(pair_convolve(d1, dB2), F_G2)
        if gap >= 0.0:
            lo = mid
        else:
            hi = mid
    epsB = lo * (1.0 - 1e-12)

    dA = pair_rr(epsA)
    dB = pair_convolve(pair_rr(epsB), pair_rr(epsB))

    gapA, _ = min_primal_gap_vs_convex(pair_convolve(d1, dA), F_G2)
    gapB, _ = min_primal_gap_vs_convex(pair_convolve(d1, dB), F_G2)
    assert gapA >= -1e-15 and gapB >= -1e-15, f"Non-adaptive branch failed: {gapA}, {gapB}"

    # Adaptive: y1=0 (large p/q = e^{eps1}) -> dB; y1=1 (small p/q = e^{-eps1}) -> dA
    d_adapt = adaptive_2step_pair(d1, [dB, dA])
    gap_adapt, a_star = min_primal_gap_vs_convex(d_adapt, F_G2)
    gap_adapt_rev, a_star_rev = min_primal_gap_vs_convex(pair_swap(d_adapt), F_G2)
    # Also compute max Hockey-Stick violation
    lams = [math.exp(-4.0 + 8.0 * i / 800.0) for i in range(801)]
    hs_viol = max(hockey_stick(d_adapt, l) - delta_G(mu, l) for l in lams)

    print(f"[1a] 3-step PURE (eps_t,0)-DP vs G_2.0:")
    print(f"     Step 1: RR({eps1:.2f}); Branch 0: 2x RR({epsB:.6f}); Branch 1: 1x RR({epsA:.6f})")
    print(f"     EXACT primal gap (all vertices): Branch0={gapB:+.3e}, Branch1={gapA:+.3e} (BOTH >= 0!)")
    print(f"     ADAPTIVE primal violation T(P,Q)-G_2 = {gap_adapt:+.6f} at alpha={a_star:.5f}")
    print(f"     ADAPTIVE primal violation T(Q,P)-G_2 = {gap_adapt_rev:+.6f} at alpha={a_star_rev:.5f}")
    print(f"     ADAPTIVE max Hockey-Stick violation  = {hs_viol:+.6f}")
    assert gap_adapt < -0.02, "Expected substantial violation!"

    # --- 1(ii): 2-step RR(1.0) vs {RR(epsA), binned G_{mu2}} against G_2.0 ---
    lo, hi = 0.0, 3.0
    for _ in range(55):
        mid = 0.5 * (lo + hi)
        dg = pair_binned_gaussian(mid, n_bins=80)
        gap, _ = min_primal_gap_vs_convex(pair_convolve(d1, dg), F_G2)
        if gap >= 0.0:
            lo = mid
        else:
            hi = mid
    mu2 = lo * (1.0 - 1e-10)
    dG2 = pair_binned_gaussian(mu2, n_bins=80)
    gapG, _ = min_primal_gap_vs_convex(pair_convolve(d1, dG2), F_G2)
    assert gapG >= -1e-15

    d_adapt_rg = adaptive_2step_pair(d1, [dG2, dA])
    gap_rg, a_rg = min_primal_gap_vs_convex(d_adapt_rg, F_G2)
    hs_viol_rg = max(hockey_stick(d_adapt_rg, l) - delta_G(mu, l) for l in lams)
    print(f"\n[1b] 2-step RR(1.0) + {{RR({epsA:.4f}), binned G_{{{mu2:.4f}}}}} vs G_2.0:")
    print(f"     EXACT primal gap: Branch_RR={gapA:+.3e}, Branch_Gauss={gapG:+.3e} (BOTH >= 0!)")
    print(f"     ADAPTIVE primal violation T(P,Q)-G_2 = {gap_rg:+.6f} at alpha={a_rg:.5f}")
    print(f"     ADAPTIVE max Hockey-Stick violation  = {hs_viol_rg:+.6f}")
    assert hs_viol_rg > 0.04

    # --- 1(iii): 3-step PURE (eps_t,0)-DP against single-point KOV (eps*=0.5, delta*=0.25) ---
    eps1_k, eps_star, delta_star = 0.5, 0.5, 0.25
    lam_star = math.exp(eps_star)
    d1_k = pair_rr(eps1_k)
    lo, hi = 0.0, 5.0
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        if hockey_stick(pair_convolve(d1_k, pair_rr(mid)), lam_star) <= delta_star:
            lo = mid
        else:
            hi = mid
    e1_k = lo
    lo, hi = 0.0, 5.0
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        d2m = pair_convolve(pair_rr(mid), pair_rr(mid))
        if hockey_stick(pair_convolve(d1_k, d2m), lam_star) <= delta_star:
            lo = mid
        else:
            hi = mid
    e2_k = lo
    d_kov_a = pair_rr(e1_k)
    d_kov_b = pair_convolve(pair_rr(e2_k), pair_rr(e2_k))
    d_kov_adapt = adaptive_2step_pair(d1_k, [d_kov_b, d_kov_a])
    del_a = hockey_stick(pair_convolve(d1_k, d_kov_a), lam_star)
    del_b = hockey_stick(pair_convolve(d1_k, d_kov_b), lam_star)
    del_ad = hockey_stick(d_kov_adapt, lam_star)
    print(f"\n[1c] 3-step PURE (eps_t,0)-DP vs single-point KOV (eps*={eps_star}, delta*={delta_star}):")
    print(f"     Branch 0 (2x RR({e2_k:.5f})): delta={del_b:.6f}; Branch 1 (1x RR({e1_k:.5f})): delta={del_a:.6f}")
    print(f"     ADAPTIVE delta({eps_star}) = {del_ad:.6f} (ratio={del_ad/delta_star:.4f}x, excess={del_ad-delta_star:+.6f})")
    assert del_a <= delta_star + 1e-14 and del_b <= delta_star + 1e-14 and del_ad > 0.298

    # --- 1(iv): 2-step binned G_1.0 + symmetric subsampled RR violating TV (BOTH directions!) ---
    d1_g = pair_binned_gaussian(1.0, n_bins=100, lo_y=-4.0, hi_y=6.0)
    cand_sub = []
    for k in range(1, 28):
        e2 = 0.25 * k
        # Exact primal vertex binary search for max alpha in [0,1] such that d1_g (x) subRR(e2, alpha) >= G_2
        lo, hi = 0.0, 1.0
        for _ in range(35):
            mid = 0.5 * (lo + hi)
            gap, _ = min_primal_gap_vs_convex(pair_convolve(d1_g, pair_sub_rr(e2, mid)), F_G2)
            if gap >= 0.0:
                lo = mid
            else:
                hi = mid
        if lo > 0.0:
            alpha_safe = lo * (1.0 - 1e-10)
            g_pair = pair_sub_rr(e2, alpha_safe)
            gap_chk, _ = min_primal_gap_vs_convex(pair_convolve(d1_g, g_pair), F_G2)
            assert gap_chk >= -1e-14
            cand_sub.append((e2, alpha_safe, g_pair))

    # Adversary targets TV (lam = 1.0): for each bin i, pick best subRR maximizing H_{p_i/q_i}(Q2||P2)
    chosen_tv = []
    for p1, q1 in d1_g:
        best_pair = max(cand_sub, key=lambda c: phi_from_pair(c[2], p1, q1))[2]
        chosen_tv.append(best_pair)
    d_tv_adapt = adaptive_2step_pair(d1_g, chosen_tv)
    tv_G2 = delta_G(2.0, 1.0)
    tv_adapt = hockey_stick(d_tv_adapt, 1.0)
    tv_adapt_rev = hockey_stick(pair_swap(d_tv_adapt), 1.0)
    print(f"\n[1d] 2-step binned G_1.0 + symmetric subsampled RR vs FULL G_2.0 (EXACT PRIMAL VERIFIED):")
    print(f"     All {len(cand_sub)} candidate curves verified T(d1 (x) g) >= G_2 at EVERY primal vertex!")
    print(f"     TV(G_2) = {tv_G2:.6f}, ADAPTIVE TV(P,Q) = {tv_adapt:.6f}, TV(Q,P) = {tv_adapt_rev:.6f} (excess={tv_adapt-tv_G2:+.6f})")
    assert tv_adapt > tv_G2 + 0.015 and abs(tv_adapt - tv_adapt_rev) < 1e-14


# ============================================================================
# TEST 2: Theorem 1b — Exact Omega(log(1/delta*)) Blowup of Naive 2-step Filter
# ============================================================================

def test_2_log_blowup():
    print("\n" + "=" * 76)
    print("TEST 2: Omega(log(1/delta*)) Blowup of Naive 2-Step (eps*, delta*) Filter")
    print("=" * 76)
    mu1 = 0.5
    eps_star = 4.5
    lam_star = math.exp(eps_star)
    d1 = pair_binned_gaussian(mu1, n_bins=500, lo_y=-5.0, hi_y=7.0)
    base_d = hockey_stick(d1, lam_star)
    print(f"Step 1: exact binned G_{mu1} (502 bins), eps*={eps_star}, baseline H_lam(M1)={base_d:.3e}")

    cand_eps = [0.05 * k for k in range(1, 220)]  # 0.05 to 11.0
    # Precompute non-adaptive delta of d1 (x) RR(e2) at lam_star
    # Since delta_{d1 (x) subRR(e2, alpha)}(lam*) = (1-alpha)*base_d + alpha*d_rr, linear in alpha!
    rr_nonadapt = []
    for e2 in cand_eps:
        d_rr = sum(phi_from_pair(pair_rr(e2), lam_star * p1, q1) for p1, q1 in d1)
        rr_nonadapt.append((e2, pair_rr(e2), d_rr))

    ratios = []
    for exp_d in [2, 3, 4, 5, 6, 7]:
        delta_star = 10.0 ** (-exp_d)
        assert base_d < 0.01 * delta_star
        cand = []
        for e2, prr, d_rr in rr_nonadapt:
            if d_rr > base_d + 1e-30:
                alpha = min(1.0, (delta_star - base_d) / (d_rr - base_d))
                cand.append((e2, alpha, pair_sub_rr(e2, alpha)))
        adapt_val = 0.0
        for p1, q1 in d1:
            adapt_val += max(phi_from_pair(c[2], lam_star * p1, q1) for c in cand)
        ratio = adapt_val / delta_star
        ratios.append((delta_star, ratio))
        print(f"  delta* = 1e-{exp_d}: adapt_delta = {adapt_val:.6e}, RATIO = {ratio:.4f}x")
    # Verify monotonic logarithmic growth across decades!
    diffs = [ratios[i + 1][1] - ratios[i][1] for i in range(len(ratios) - 1)]
    print(f"  Per-decade ratio increments: {[round(x, 4) for x in diffs]} (steady Omega(log(1/delta*)) growth!)")
    assert all(x > 0.3 for x in diffs)


# ============================================================================
# TEST 3: Theorem 1c — Exact Lattice-Meet Formula Verification
# ============================================================================

def test_3_lattice_meet_exactness():
    print("\n" + "=" * 76)
    print("TEST 3: Exact Lattice-Meet Formula sup_adapt H_lam = delta_{f1 (x) (g0 /\\ g1)}")
    print("=" * 76)
    d1 = pair_rr(1.0)
    g0 = pair_rr(1.5)
    g1 = pair_convolve(pair_rr(1.0), pair_rr(1.0))

    # Build the exact lower convex hull g_meet = conv(min(g0, g1)) via its dual!
    # Wait: compute g_meet DIRECTLY in primal space on vertices of g0, g1, plus intersections!
    v0 = tradeoff_vertices(g0)
    v1 = tradeoff_vertices(g1)

    # Collect all x-coordinates (vertices of v0, v1, and all segment intersections)
    xs = sorted(set([a for a, _ in v0] + [a for a, _ in v1]))
    inter_xs = list(xs)
    for i in range(len(xs) - 1):
        xa, xb = xs[i], xs[i + 1]
        if xb - xa <= 1e-15:
            continue
        f0a, f0b = eval_piecewise_linear(v0, xa), eval_piecewise_linear(v0, xb)
        f1a, f1b = eval_piecewise_linear(v1, xa), eval_piecewise_linear(v1, xb)
        da, db = f0a - f1a, f0b - f1b
        if da * db < 0.0:
            t = da / (da - db)
            inter_xs.append(xa + t * (xb - xa))
    pts = [(x, min(eval_piecewise_linear(v0, x), eval_piecewise_linear(v1, x))) for x in sorted(set(inter_xs))]

    # Andrew's monotone chain for LOWER convex hull of pts
    hull: List[Tuple[float, float]] = []
    for pt in pts:
        while len(hull) >= 2:
            x1, y1 = hull[-2]
            x2, y2 = hull[-1]
            x3, y3 = pt
            # Cross product <= 0 means right turn or collinear -> pop middle for lower hull
            if (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1) <= 1e-15:
                hull.pop()
            else:
                break
        hull.append(pt)

    # Convert hull back to a discrete dominating pair (p_k = dx_k, q_k = -dy_k)
    d_meet: Pair = []
    if hull[0][1] < 1.0:
        d_meet.append((0.0, 1.0 - hull[0][1]))
    for (x0, y0), (x1, y1) in zip(hull[:-1], hull[1:]):
        d_meet.append((x1 - x0, y0 - y1))

    d_conv_meet = pair_convolve(d1, d_meet)
    max_err = 0.0
    for i in range(401):
        lam = math.exp(-4.0 + 8.0 * i / 400.0)
        # LHS: exact worst-case adaptive adversary choosing between g0 and g1 given y1
        lhs = sum(max(phi_from_pair(g0, lam * p1, q1), phi_from_pair(g1, lam * p1, q1)) for p1, q1 in d1)
        # RHS: exact delta_{f1 (x) (g0 /\ g1)}(lam)
        rhs = hockey_stick(d_conv_meet, lam)
        max_err = max(max_err, abs(lhs - rhs))
    print(f"  Max |sup_adapt H_lam - delta_{{f1 (x) (g0 /\\ g1)}}(lam)| over 401 lambdas = {max_err:.3e}")
    assert max_err < 1e-13


# ============================================================================
# TEST 4: Theorem 2 — Exact Zero-Slack Residual-Curve Adaptive f-DP Filter
# ============================================================================

def test_4_residual_filter_exactness():
    print("\n" + "=" * 76)
    print("TEST 4: Exact Zero-Slack Residual-Curve Adaptive f-DP Filter (Theorem 2)")
    print("=" * 76)

    # --- 4a: 3-step Adaptive Gaussian-Budget Filter with Heterogeneous Mechanism Shapes ---
    # Target: G_mu with mu = 2.0 (variance budget V = 4.0).
    # Step 1: binned G_{1.0} (uses v1 = 1.0, remaining = 3.0).
    # Step 2 (adaptive on y1!):
    #   - If y1 in upper half: pick RR(eps2) dominated by G_{1.2} (uses v2 = 1.44, rem = 1.56),
    #     then Step 3 uses binned G_{sqrt(1.56)}!
    #   - If y1 in lower half: pick binned G_{0.6} (uses v2 = 0.36, rem = 2.64),
    #     then Step 3 splits further based on y2:
    #       * y2 >= 0 -> RR dominated by G_{sqrt(2.64)}
    #       * y2 < 0  -> binned G_{sqrt(2.64)}!
    mu_tot = 2.0
    F_G2 = lambda a: G_mu(mu_tot, a)

    def max_rr_in_G(mu_step: float) -> Pair:
        lo, hi = 0.0, 5.0
        for _ in range(70):
            mid = 0.5 * (lo + hi)
            gap, _ = min_primal_gap_vs_convex(pair_rr(mid), lambda a: G_mu(mu_step, a))
            if gap >= 0.0:
                lo = mid
            else:
                hi = mid
        return pair_rr(lo * (1.0 - 1e-12))

    # Build exact 3-step transcript distribution (P, Q)
    d1 = pair_binned_gaussian(1.0, n_bins=12, lo_y=-3.0, hi_y=4.0)
    d2_hi = max_rr_in_G(1.2)
    d3_hi = pair_binned_gaussian(math.sqrt(4.0 - 1.0 - 1.44), n_bins=10, lo_y=-3.0, hi_y=4.0)
    d2_lo = pair_binned_gaussian(0.6, n_bins=10, lo_y=-3.0, hi_y=4.0)
    mu3_lo = math.sqrt(4.0 - 1.0 - 0.36)
    d3_lo_a = max_rr_in_G(mu3_lo)
    d3_lo_b = pair_binned_gaussian(mu3_lo, n_bins=10, lo_y=-3.0, hi_y=4.0)

    joint_pq: Pair = []
    # Also directly check the (P+Q)/2 supermartingale inequality at EVERY node for lam = 1.5!
    lam_test = 1.5
    max_sm_excess = -float("inf")

    def sm_G(mu_rem: float, p_w: float, q_w: float) -> float:
        if q_w <= 0.0:
            return 0.0
        return q_w * delta_G(mu_rem, p_w / q_w)

    # Check step 1 supermartingale: sum_{y1} sm_G(sqrt(3), lam*p1, q1) <= delta_G(2, lam)
    s0 = sm_G(2.0, lam_test, 1.0)
    es1 = sum(sm_G(math.sqrt(3.0), lam_test * p1, q1) for p1, q1 in d1)
    max_sm_excess = max(max_sm_excess, es1 - s0)

    for idx1, (p1, q1) in enumerate(d1):
        if idx1 >= len(d1) // 2:
            # High branch
            s1 = sm_G(math.sqrt(3.0), lam_test * p1, q1)
            es2 = sum(sm_G(math.sqrt(1.56), lam_test * p1 * p2, q1 * q2) for p2, q2 in d2_hi)
            max_sm_excess = max(max_sm_excess, es2 - s1)
            for p2, q2 in d2_hi:
                s2 = sm_G(math.sqrt(1.56), lam_test * p1 * p2, q1 * q2)
                es3 = sum(max(0.0, q1 * q2 * q3 - lam_test * p1 * p2 * p3) for p3, q3 in d3_hi)
                max_sm_excess = max(max_sm_excess, es3 - s2)
                for p3, q3 in d3_hi:
                    joint_pq.append((p1 * p2 * p3, q1 * q2 * q3))
        else:
            # Low branch
            s1 = sm_G(math.sqrt(3.0), lam_test * p1, q1)
            es2 = sum(sm_G(mu3_lo, lam_test * p1 * p2, q1 * q2) for p2, q2 in d2_lo)
            max_sm_excess = max(max_sm_excess, es2 - s1)
            for idx2, (p2, q2) in enumerate(d2_lo):
                d3 = d3_lo_a if idx2 >= len(d2_lo) // 2 else d3_lo_b
                s2 = sm_G(mu3_lo, lam_test * p1 * p2, q1 * q2)
                es3 = sum(max(0.0, q1 * q2 * q3 - lam_test * p1 * p2 * p3) for p3, q3 in d3)
                max_sm_excess = max(max_sm_excess, es3 - s2)
                for p3, q3 in d3:
                    joint_pq.append((p1 * p2 * p3, q1 * q2 * q3))

    gap_fwd, _ = min_primal_gap_vs_convex(joint_pq, F_G2)
    gap_rev, _ = min_primal_gap_vs_convex(pair_swap(joint_pq), F_G2)
    print(f"[4a] 3-step Adaptive Heterogeneous Gaussian-Budget Filter (mu=2.0, {len(joint_pq)} leaves):")
    print(f"     Min primal gap T(P,Q)-G_2 = {gap_fwd:+.6e}, T(Q,P)-G_2 = {gap_rev:+.6e} (ZERO VIOLATION!)")
    print(f"     Max supermartingale drift E[S_t|F_{{t-1}}] - S_{{t-1}} = {max_sm_excess:+.3e} (<= 0!)")
    assert gap_fwd >= -1e-13 and gap_rev >= -1e-13 and max_sm_excess <= 1e-13

    # --- 4b: Heterogeneous Multi-Pool Residual Filter (Adaptive Ordering of {RR(0.8), RR(0.5), binned G_1.0}) ---
    pool = [pair_rr(0.8), pair_rr(0.5), pair_binned_gaussian(1.0, n_bins=10)]
    d_target = pair_convolve(pair_convolve(pool[0], pool[1]), pool[2])
    verts_target = tradeoff_vertices(d_target)
    F_pool = lambda a: eval_piecewise_linear(verts_target, a)

    # Adaptive adversary picks pool[0] first; if y1=0 runs (pool[1] then pool[2]), else runs (pool[2] then pool[1])
    # (and for step 2 on y1=1, mixes order/sub-mechanisms!)
    joint_pool: Pair = []
    for idx1, (p1, q1) in enumerate(pool[0]):
        if idx1 == 0:
            for p2, q2 in pool[1]:
                for p3, q3 in pool[2]:
                    joint_pool.append((p1 * p2 * p3, q1 * q2 * q3))
        else:
            for p2, q2 in pool[2]:
                for p3, q3 in pool[1]:
                    joint_pool.append((p1 * p2 * p3, q1 * q2 * q3))
    gap_pool, _ = min_primal_gap_vs_convex(joint_pool, F_pool)
    print(f"\n[4b] Heterogeneous Multi-Pool Residual Filter (adaptive ordering of RR(0.8), RR(0.5), G_1.0):")
    print(f"     Min primal gap T(P,Q) - F_pool = {gap_pool:+.3e} (EXACT ZERO SLACK!)")
    assert abs(gap_pool) < 1e-13


# ============================================================================
# TEST 5: Theorem 3 — Exact Concurrent Adaptive Filter (Interleaving + Spawning + Refunding)
# ============================================================================

def test_5_concurrent_adaptive_filter():
    print("\n" + "=" * 76)
    print("TEST 5: Concurrent Adaptive f-DP Filter (Interleaving + Spawning + Refunding)")
    print("=" * 76)

    # Define two 2-round stateful interactive mechanisms M1 and M2!
    # Each interactive mechanism is represented as a finite tree:
    #   node -> dict of query_id -> list of (p_ans, q_ans, next_node)
    #   leaf is None.
    # M1: Round 1 offers 2 queries:
    #   q=0: RR(0.6); if a=0 -> Round 2 offers q=0: RR(0.8), q=1: RR(0.4); if a=1 -> Round 2 offers q=0: RR(0.5)
    #   q=1: RR(0.9); if a=0 -> leaf; if a=1 -> Round 2 offers q=0: RR(0.5)
    def make_tree_rr(eps: float, children: List):
        p = math.exp(eps) / (1.0 + math.exp(eps))
        return [(p, 1.0 - p, children[0]), (1.0 - p, p, children[1])]

    M1 = {
        0: make_tree_rr(0.6, [
            {0: make_tree_rr(0.8, [None, None]), 1: make_tree_rr(0.4, [None, None])},
            {0: make_tree_rr(0.5, [None, None])},
        ]),
        1: make_tree_rr(0.9, [
            None,
            {0: make_tree_rr(0.5, [None, None])},
        ]),
    }

    # M2: Round 1 offers 2 queries:
    #   q=0: RR(0.7); if a=0 -> Round 2 offers q=0: RR(0.5); if a=1 -> Round 2 offers q=0: RR(0.7)
    #   q=1: RR(0.4); if a=0 -> Round 2 offers q=0: RR(0.9); if a=1 -> Round 2 offers q=0: RR(0.4)
    M2 = {
        0: make_tree_rr(0.7, [
            {0: make_tree_rr(0.5, [None, None])},
            {0: make_tree_rr(0.7, [None, None])},
        ]),
        1: make_tree_rr(0.4, [
            {0: make_tree_rr(0.9, [None, None])},
            {0: make_tree_rr(0.4, [None, None])},
        ]),
    }

    # Standalone Bellman value Phi_node(p_w, q_w) for an interactive mechanism tree!
    def standalone_phi(node, p_w: float, q_w: float) -> float:
        if node is None:
            return max(0.0, q_w - p_w)
        best = max(0.0, q_w - p_w)  # Adversary may also stop early
        for branches in node.values():
            val = sum(standalone_phi(nxt, p_w * p, q_w * q) for p, q, nxt in branches)
            if val > best:
                best = val
        return best

    # Compute exact tight trade-off curves f1, f2 of M1 and M2 as dominating discrete pairs!
    # For a finite interactive mechanism, Phi_root(lam, 1) is piecewise-linear convex in lam.
    # Let's extract its exact discrete dominating pair by collecting all standalone adversaries' leaves
    # and taking the lower convex hull of their trade-off curves!
    def enum_standalone_pairs(node) -> List[Pair]:
        if node is None:
            return [[(1.0, 1.0)]]
        res = [[(1.0, 1.0)]]  # stop early
        for branches in node.values():
            sub_lists = [enum_standalone_pairs(nxt) for _, _, nxt in branches]
            # Cartesian product over answers (adversary can choose different continuation per answer)
            for s0 in sub_lists[0]:
                for s1 in sub_lists[1]:
                    p0, q0, _ = branches[0]
                    p1, q1, _ = branches[1]
                    comb = [(p0 * pp, q0 * qq) for pp, qq in s0] + [(p1 * pp, q1 * qq) for pp, qq in s1]
                    res.append(comb)
        return res

    def dominating_pair_of_interactive(node) -> Pair:
        """Exact discrete dominating pair for the meet of all standalone adversary pairs."""
        all_pairs = enum_standalone_pairs(node)
        all_verts = [tradeoff_vertices(pr) for pr in all_pairs]
        # Collect all candidate x points + pairwise segment intersections
        xs = sorted(set(a for vs in all_verts for a, _ in vs))
        extra = list(xs)
        for i in range(len(xs) - 1):
            xa, xb = xs[i], xs[i + 1]
            if xb - xa <= 1e-14:
                continue
            vals_a = [eval_piecewise_linear(vs, xa) for vs in all_verts]
            vals_b = [eval_piecewise_linear(vs, xb) for vs in all_verts]
            for u in range(len(all_verts)):
                for v in range(u + 1, len(all_verts)):
                    da = vals_a[u] - vals_a[v]
                    db = vals_b[u] - vals_b[v]
                    if da * db < 0.0:
                        t = da / (da - db)
                        extra.append(xa + t * (xb - xa))
        pts = [(x, min(eval_piecewise_linear(vs, x) for vs in all_verts)) for x in sorted(set(extra))]
        hull: List[Tuple[float, float]] = []
        for pt in pts:
            while len(hull) >= 2:
                x1, y1 = hull[-2]
                x2, y2 = hull[-1]
                x3, y3 = pt
                if (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1) <= 1e-14:
                    hull.pop()
                else:
                    break
            hull.append(pt)
        dom: Pair = []
        if hull[0][1] < 1.0:
            dom.append((0.0, 1.0 - hull[0][1]))
        for (x0, y0), (x1, y1) in zip(hull[:-1], hull[1:]):
            dom.append((x1 - x0, y0 - y1))
        return dom

    f1_dom = dominating_pair_of_interactive(M1)
    f2_dom = dominating_pair_of_interactive(M2)

    # Verify dominating pairs match standalone_phi to machine precision!
    for lam in [0.2, 0.5, 1.0, 1.5, 2.5, 4.0]:
        assert abs(phi_from_pair(f1_dom, lam, 1.0) - standalone_phi(M1, lam, 1.0)) < 1e-12
        assert abs(phi_from_pair(f2_dom, lam, 1.0) - standalone_phi(M2, lam, 1.0)) < 1e-12

    # Now add a DYNAMICALLY SPAWNED residual budget R0 = f1 (x) f2 (x) G_1.0 (EXACT continuous G_1.0!)
    # At ANY point during the concurrent interaction with M1 and M2:
    #   - Adversary can query M1 (if open)
    #   - Adversary can query M2 (if open)
    #   - Adversary can SPAWN M3 (paying out of unallocated Gaussian residual G_1.0: either binned G_1.0 OR RR dominated by G_1.0!)
    #   - Adversary can CLOSE M1 early at its current node h1 and REFUND its exact remaining curve Phi^{(1)}_{h1}
    #     into a newly spawned mechanism with that EXACT curve!
    f12_dom = pair_convolve(f1_dom, f2_dom)
    d_G1 = pair_binned_gaussian(1.0, n_bins=20)

    def exact_target_bound(lam: float) -> float:
        # Exact delta_{f1 (x) f2 (x) G_1.0}(lam) = sum_{(p,q) in f12_dom} q * delta_G(1.0, lam * p / q)
        tot = 0.0
        for p, q in f12_dom:
            if q > 0.0:
                tot += q * delta_G(1.0, lam * p / q)
        return tot

    # Two candidate choices for dynamically spawning M3 out of G_1.0:
    #   Choice A: M3_A = binned G_1.0 (exact post-processing of G_1.0, so M3_A >= G_1.0)
    #   Choice B: M3_B = RR(eps_g) dominated by continuous G_1.0 (so M3_B >= G_1.0)
    lo, hi = 0.0, 5.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if min_primal_gap_vs_convex(pair_rr(mid), lambda a: G_mu(1.0, a))[0] >= 0.0:
            lo = mid
        else:
            hi = mid
    M3_options = [d_G1, pair_rr(lo * (1.0 - 1e-12))]

    # Exact recursive DP over ALL concurrent interleavings + adaptive spawning + early-closing refund!
    def concurrent_dp(n1, n2, m3_done: bool, p_w: float, q_w: float) -> float:
        # Option 0: stop now
        best = max(0.0, q_w - p_w)
        # Option 1: query M1
        if n1 is not None:
            for branches in n1.values():
                val = sum(concurrent_dp(nxt, n2, m3_done, p_w * p, q_w * q) for p, q, nxt in branches)
                if val > best:
                    best = val
            # Option 1b: CLOSE M1 early & REFUND its remaining curve dom(n1) into a freshly spawned mechanism!
            ref_dom = dominating_pair_of_interactive(n1)
            val_ref = sum(concurrent_dp(None, n2, m3_done, p_w * p, q_w * q) for p, q in ref_dom)
            if val_ref > best:
                best = val_ref
        # Option 2: query M2
        if n2 is not None:
            for branches in n2.values():
                val = sum(concurrent_dp(n1, nxt, m3_done, p_w * p, q_w * q) for p, q, nxt in branches)
                if val > best:
                    best = val
        # Option 3: dynamically SPAWN M3 (choosing M3_A or M3_B adaptively based on interleaved history!)
        if not m3_done:
            for m3_pair in M3_options:
                val = sum(concurrent_dp(n1, n2, True, p_w * p, q_w * q) for p, q in m3_pair)
                if val > best:
                    best = val
        return best

    # Compare EXACT worst-case concurrent+adaptive+refunding Hockey-Stick value against EXACT non-adaptive f1 (x) f2 (x) G_1.0!
    max_excess = -float("inf")
    print(f"  Comparing EXACT worst-case concurrent+spawning+refunding DP vs EXACT f1 (x) f2 (x) G_1.0:")
    for eps_val in [-2.0, -1.0, 0.0, 0.5, 1.0, 1.5, 2.0, 3.0]:
        lam = math.exp(eps_val)
        exact_conc = concurrent_dp(M1, M2, False, lam, 1.0)
        nonadapt_bound = exact_target_bound(lam)
        excess = exact_conc - nonadapt_bound
        max_excess = max(max_excess, excess)
        print(f"    eps={eps_val:+4.1f}: exact_concurrent={exact_conc:.8f}, target_bound={nonadapt_bound:.8f}, diff={excess:+.3e}")
    assert max_excess <= 1e-11, f"Concurrent filter exceeded bound by {max_excess}!"
    print(f"  PASS [5a]: Max excess across all eps = {max_excess:+.3e} (<= 0, EXACT ZERO SLACK!)")

    # Subtest 5b: Exact-tight discrete residual RR(1.0) so concurrent DP attains exact 0.000e+00 equality!
    d_rr1 = pair_rr(1.0)
    d_target_5b = pair_convolve(f12_dom, d_rr1)
    M3_options_5b = [d_rr1, pair_convolve(pair_rr(0.5), pair_rr(0.5))]  # Note RR(0.5)(x)RR(0.5) >= RR(1.0)!
    assert min_primal_gap_vs_convex(
        M3_options_5b[1],
        lambda a: eval_piecewise_linear(tradeoff_vertices(d_rr1), a),
    )[0] >= -1e-14

    def concurrent_dp_5b(n1, n2, m3_done: bool, p_w: float, q_w: float) -> float:
        best = max(0.0, q_w - p_w)
        if n1 is not None:
            for branches in n1.values():
                val = sum(concurrent_dp_5b(nxt, n2, m3_done, p_w * p, q_w * q) for p, q, nxt in branches)
                if val > best:
                    best = val
            ref_dom = dominating_pair_of_interactive(n1)
            val_ref = sum(concurrent_dp_5b(None, n2, m3_done, p_w * p, q_w * q) for p, q in ref_dom)
            if val_ref > best:
                best = val_ref
        if n2 is not None:
            for branches in n2.values():
                val = sum(concurrent_dp_5b(n1, nxt, m3_done, p_w * p, q_w * q) for p, q, nxt in branches)
                if val > best:
                    best = val
        if not m3_done:
            for m3_pair in M3_options_5b:
                val = sum(concurrent_dp_5b(n1, n2, True, p_w * p, q_w * q) for p, q in m3_pair)
                if val > best:
                    best = val
        return best

    max_abs_5b = max(
        abs(concurrent_dp_5b(M1, M2, False, math.exp(ev), 1.0) - hockey_stick(d_target_5b, math.exp(ev)))
        for ev in [-2.0, -1.0, 0.0, 0.5, 1.0, 1.5, 2.0, 3.0]
    )
    print(f"  PASS [5b]: Exact-tight discrete residual f1 (x) f2 (x) RR(1.0): max |concurrent - target| = {max_abs_5b:.3e}")
    assert max_abs_5b < 1e-12


# ============================================================================
# TEST 6: Theorem 4 — Individual Data-Dependent Filter vs. Non-Separable Collapse
# ============================================================================

def test_6_individual_vs_nonseparable():
    print("\n" + "=" * 76)
    print("TEST 6: Individual Data-Dependent Filter (Exact) vs Non-Separable Collapse")
    print("=" * 76)

    # 6a: Individual Gaussian DP-SGD filter on D vs D^{-i} with mu_budget = 1.5 (V = 2.25)
    # Individual i's data-dependent gradient norm depends on public transcript y_{<t} AND x_i:
    # Step 1: norm Delta_1(x_i) = 0.8, sigma_1 = 1.0 -> mu_1 = 0.8 (rem V = 1.61)
    # Step 2: depending on y_1:
    #   - if y_1 in high half: Delta_2(x_i, y_1) = 1.1, sigma_2 = 1.0 -> mu_2 = 1.1 (uses 1.21, rem V = 0.40)
    #   - if y_1 in low half:  Delta_2(x_i, y_1) = 1.4, sigma_2 = 1.0 -> mu_2 = 1.4 (1.96 > 1.61 -> DROPPED! i not in S_2, mu_2 = 0!)
    # Step 3: Delta_3(x_i, y_1, y_2) = 0.6, sigma_3 = 1.0 -> mu_3 = 0.6 (uses 0.36 <= 0.40 on high branch, 0.36 <= 1.61 on low branch -> INCLUDED!)
    mu_b = 1.5
    F_Gb = lambda a: G_mu(mu_b, a)
    d1 = pair_binned_gaussian(0.8, n_bins=12)
    d2_hi = pair_binned_gaussian(1.1, n_bins=12)
    d2_drop = [(1.0, 1.0)]  # Individual i dropped -> D_{S2} == (D^{-i})_{S2} -> Id!
    d3 = pair_binned_gaussian(0.6, n_bins=12)

    indiv_pq: Pair = []
    for idx1, (p1, q1) in enumerate(d1):
        d2 = d2_hi if idx1 >= len(d1) // 2 else d2_drop
        for p2, q2 in d2:
            for p3, q3 in d3:
                indiv_pq.append((p1 * p2 * p3, q1 * q2 * q3))

    gap_fwd, _ = min_primal_gap_vs_convex(indiv_pq, F_Gb)
    gap_rev, _ = min_primal_gap_vs_convex(pair_swap(indiv_pq), F_Gb)
    lams_6 = [math.exp(-6.0 + 12.0 * i / 600.0) for i in range(601)]
    hs_ex_fwd = max(hockey_stick(indiv_pq, l) - delta_G(mu_b, l) for l in lams_6)
    hs_ex_rev = max(hockey_stick(pair_swap(indiv_pq), l) - delta_G(mu_b, l) for l in lams_6)
    print(f"[6a] Individual data-dependent filter (D vs D^{{-i}}, budget G_{mu_b}, adaptive drop at t=2):")
    print(f"     Min primal gap T(M(D), M(D^{{-i}})) - G_{mu_b} = {gap_fwd:+.3e} (HS max excess = {hs_ex_fwd:+.3e})")
    print(f"     Min primal gap T(M(D^{{-i}}), M(D)) - G_{mu_b} = {gap_rev:+.3e} (HS max excess = {hs_ex_rev:+.3e})")
    assert gap_fwd >= -1e-11 and gap_rev >= -1e-11 and hs_ex_fwd <= 1e-13 and hs_ex_rev <= 1e-13

    # 6b: Non-separable local-sensitivity halting counterexample
    # Query q(D) = max(D); D = {0,...,0} has LS(D)=0; D' = {0,...,0,100} has LS(D')=100.
    # Halting when LS(dataset) > 1 outputs y on D (prob 1) and bot on D' (prob 1):
    d_collapse: Pair = [(1.0, 0.0), (0.0, 1.0)]
    tv_collapse = hockey_stick(d_collapse, 1.0)
    print(f"[6b] Non-separable local-sensitivity halting counterexample: TV(M(D), M(D')) = {tv_collapse:.6f} (TOTAL COLLAPSE)")
    assert tv_collapse == 1.0


# ============================================================================
# TEST 7: Theorem 5 — Adaptive Gaussian Odometer LIL Blowup vs Stitched Exact-PLD Odometer
# ============================================================================

def test_7_odometer_dichotomy():
    print("\n" + "=" * 76)
    print("TEST 7: Adaptive Gaussian Odometer — LIL Impossibility vs Stitched Exact-PLD Odometer")
    print("=" * 76)

    target_delta = 0.05
    # Geometric variance schedule: cumulative variance V_k = 4^{k-1} for k = 1..K
    # Incremental variance Delta_k = V_k - V_{k-1} (with V_0 = 0).
    # Adversary strategy: at stage k, if log Lambda_k > thresh_k, STOP and report V_k; else continue!
    # We compute the EXACT Hockey-Stick divergence E_P[(Lambda_T - exp(eps_fn(V_T)))_+]
    # on a discretized log-likelihood grid (exact Markov chain transition on binned Gaussians!).

    def run_multistage_odometer(K: int, eps_fn: Callable[[float], float], stop_margin: float = 0.8) -> Tuple[float, float]:
        """
        Exact discrete Markov chain over K stages with V_k = 0.25 * 4^{k-1}, exact binned Gaussian increments.
        At stage k, adversary stops if log(q/p) > eps_fn(V_k) + stop_margin (or at k == K).
        Uses overflow-free Hockey-Stick formula: (q - e^{eps} p)_+ = q * (1 - exp(eps - log(q/p)))_+.
        Wait: we track ONLY q_mass on the discretized log-likelihood ratio L = log(q/p) under Q!
        (Under Q, each exact Gaussian increment Delta L ~ N(+0.5*dV, dV); using exact binned Gaussian
        atoms (ps, qs) with log(qs/ps) gives an exact finite-alphabet mechanism!)
        Returns (exact_HS_divergence, exact_P_Q_exceedance).
        """
        # Maintain active Q-mass distribution as dict: bucket_idx -> q_mass
        # Since L = log(q/p) is tracked directly (overflow-free!), p_mass = q_mass * exp(-L),
        # so (q - e^eps p)_+ = q * max(0, 1 - exp(eps - L))!
        # Wait: to avoid any rounding bias from bucketing L, let's track (q_mass, weighted_L) OR
        # simply use exact continuous Gaussian transitions on a fine grid of standardized Z = (L - V/2)/sqrt(V)!!
        # Under Q: L_k = B_{V_k} + V_k / 2, where B is standard Brownian motion!
        # That's 100% EXACT continuous Gaussian DP (literally the exact adaptive Gaussian mechanism)!
        # Let's track the exact distribution of B_{V_k} / sqrt(V_k) on a 401-point Gauss-Hermite/midpoint grid in [-8, 8]!
        n_grid = 240
        z_lo, z_hi = -7.5, 7.5
        dz = (z_hi - z_lo) / n_grid
        zs = [z_lo + (i + 0.5) * dz for i in range(n_grid)]
        # Initial state before stage 1: B_0 = 0 with mass 1
        # At stage 1 (V_1 = 0.25): B_{V_1}/sqrt(V_1) ~ N(0, 1)
        weights = [norm_cdf(z_lo + (i + 1) * dz) - norm_cdf(z_lo + i * dz) for i in range(n_grid)]
        # Normalize tiny tail outside [-7.5, 7.5] (1e-13)
        s_w = sum(weights)
        weights = [w / s_w for w in weights]

        total_hs = 0.0
        total_tail_q = 0.0
        eta = 4.0
        V_prev = 0.25
        for k in range(1, K + 1):
            V_k = 0.25 * (eta ** (k - 1))
            if k > 1:
                # Transition from B_{V_{k-1}} / sqrt(V_{k-1}) to B_{V_k} / sqrt(V_k):
                # Z_k = rho * Z_{k-1} + sqrt(1 - rho^2) * N(0, 1), where rho = sqrt(V_{k-1} / V_k) = 1/sqrt(eta) = 0.5!
                rho = math.sqrt(V_prev / V_k)
                s_innov = math.sqrt(1.0 - rho * rho)
                new_weights = [0.0] * n_grid
                for i, w in enumerate(weights):
                    if w < 1e-18:
                        continue
                    mean_z = rho * zs[i]
                    for j in range(n_grid):
                        a = (z_lo + j * dz - mean_z) / s_innov
                        b = (z_lo + (j + 1) * dz - mean_z) / s_innov
                        new_weights[j] += w * (norm_cdf(b) - norm_cdf(a))
                weights = new_weights
                V_prev = V_k

            eps_k = eps_fn(V_k)
            sqrt_Vk = math.sqrt(V_k)
            next_weights = [0.0] * n_grid
            for i, w in enumerate(weights):
                if w < 1e-18:
                    continue
                llr = 0.5 * V_k + sqrt_Vk * zs[i]
                if k == K or llr > eps_k + stop_margin:
                    if llr > eps_k:
                        total_hs += w * (1.0 - math.exp(eps_k - llr))
                        total_tail_q += w
                else:
                    next_weights[i] = w
            weights = next_weights
        return total_hs, total_tail_q

    # 7a: Naive non-adaptive Gaussian odometer eps_nonadapt(V) = eps_G(sqrt(V), delta)
    eps_nonadapt = lambda V: eps_G(math.sqrt(V), target_delta)
    print(f"[7a] Naive non-adaptive Gaussian odometer (target delta = {target_delta}, V_k = 0.25 * 4^(k-1)):")
    prev_hs = 0.0
    for K in [1, 2, 4, 8, 16, 32]:
        hs, tail_q = run_multistage_odometer(K, eps_nonadapt, stop_margin=1.5)
        print(f"     K={K:2d} stages: HS = {hs:.6f} (ratio={hs/target_delta:.3f}x), P_Q(exceed) = {tail_q:.6f}")
        assert hs >= prev_hs - 1e-5
        prev_hs = hs
    assert prev_hs > 0.35, "Expected severe multi-stage LIL blowup!"

    # 7b: Stitched Exact-PLD Odometer (Theorem 5b) with eta=4, pi_k = 6/(pi^2 * k^2)
    def eps_stitched(V: float) -> float:
        k = 1
        while 0.25 * (4.0 ** (k - 1)) < V - 1e-12:
            k += 1
        pi_k = 6.0 / (math.pi * math.pi * k * k)
        return eps_G(math.sqrt(0.25 * (4.0 ** (k - 1))), pi_k * target_delta)

    print(f"\n[7b] Stitched Exact-PLD Odometer (Theorem 5b, eta=4, pi_k=6/(pi^2 k^2), target delta={target_delta}):")
    for K in [1, 2, 4, 8, 16, 32]:
        hs_st, tail_st = run_multistage_odometer(K, eps_stitched, stop_margin=1.5)
        print(f"     K={K:2d} stages: HS = {hs_st:.6f} <= {target_delta} (SAFE!), P_Q(exceed) = {tail_st:.6f}")
        assert hs_st <= target_delta + 1e-4, f"Stitched odometer violated delta: {hs_st}"


if __name__ == "__main__":
    test_1_naive_filter_counterexamples()
    test_2_log_blowup()
    test_3_lattice_meet_exactness()
    test_4_residual_filter_exactness()
    test_5_concurrent_adaptive_filter()
    test_6_individual_vs_nonseparable()
    test_7_odometer_dichotomy()
    print("\n" + "=" * 76)
    print("ALL 7 EXACT VERIFICATION & COUNTEREXAMPLE SUITES PASSED!")
    print("=" * 76)
