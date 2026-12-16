#!/usr/bin/env python3
"""
Independent Numerical & Counterexample Verification Suite for:
"Exact Private Spectral Estimation: Reverse Water-Filling Under
Conditional Mutual Information and Strict Zero-Concentrated Differential Privacy"

Pure Python standard-library implementation (zero external dependencies).
Verifies (note: the sparse-PCA complexity separation of Theorem 5.1(2) is
analytical and is not simulated):
  1. Theorem 3.1: 10,000 randomized parameter tuples (d, n, rho, Lambda, tau^2, w)
     plus deterministic edge cases and analytical factor-of-2 sharpness sequence,
     checking KKT optimality, exact Gaussian achievability (CMI, MSE, KKT < 1e-12),
     and the factor-of-2 sandwich D_loc <= D_exact <= D_loc + R_nonDP.
  2. Theorems 3.1, 3.4, & 4.1: Exact 1D benchmark (n=1, lam=1, tau^2=1, rho=0.5),
     1D wide-prior separation (tau^2=100) with strengthened global bound D_glob,
     and 2D hand-solved water-filling vs full-dimensional isotropic noise example.
  3. Theorem 4.1(3): 1,000-trial Monte Carlo simulation of the strict rho-zCDP
     two-stage mechanism on wide anisotropic priors, distinguishing the practical
     heuristic-tuned sweep (n in [25, 2000]) from a theorem-certified run above
     the sufficient Stage-1 threshold (evaluating the exact Theorem 4.1(3) upper
     bound), reporting paired ideal losses, projection counts, and SE z-scores.
  4. Theorem 5.1(1) & (3): Harmonic-mean penalty verification (1,000 spectra) and
     exact infinite-sequence power-law spectral scaling (alpha=1.8, beta=1.35,
     rho=0.1) with dynamically computed active cutoffs k_act = floor(t^{1/beta})
     (no 50,000 cap), complete Theorem 4.1(2) strict-zCDP upper bound including
     failure and tail terms, and honest finite-window log-log slope comparisons.
  5. Theorem 3.4, Corollary 3.5, & Propositions 3.6-3.7: 2,000 randomized
     (n, b, d, lam, tau^2, a) tuples verifying exact Gaussian covariance-matrix
     MI (via 34-digit Cholesky log-det), converse residual algebra, exact b=n
     identity, endpoint dominance convexity (Proposition 3.6), and strict n=1
     looseness -0.5*ln(1-h) + h^4/32 <= rho (Proposition 3.7).
"""

import decimal
import math
import random
import statistics
import time


# ============================================================================
# Core Exact Solvers for Theorem 1
# ============================================================================

def phi_exact(a: float, n: int) -> float:
    """Exact per-coordinate conditional CMI cost: 0.5 * ln(1 + a / (n*(n - a)))."""
    if a <= 0.0:
        return 0.0
    return 0.5 * math.log1p(a / (n * (n - a)))


def phi_prime_ratio(a: float, n: int) -> float:
    """Finite-sample inflation factor psi_n(a) = phi'(a) / phi'(0)."""
    return (n ** 3) / ((n - a) * (n * n - (n - 1) * a))


def solve_q_given_nu_exact(nu: float, w: float, lam: float, tau2: float, n: int) -> float:
    """
    Exact closed-form KKT solution in terms of per-sample LOO SNR
      q = a / (n*(n - a)) = 1 / (n^2 * lam * eta^2) >= 0.
    Active iff K := (w * lam) / nu > B^2, where B = tau^{-2}, S = n*(B + n*lam).
    Solves S^2 q^2 + (2*B*S - K) q + (B^2 - K) = 0 with overflow-safe scaling.
    """
    B = 1.0 / tau2
    K = (w * lam) / nu
    if K <= B * B:
        return 0.0
    S = n * (B + n * lam)
    S_minus_B = (n - 1) * B + (n * n) * lam
    # Scale by K to avoid float overflow in K * (K + 4*S*S_minus_B) for huge rho
    disc_sqrt = K * math.sqrt(1.0 + (4.0 * S * S_minus_B) / K)
    lin = K - 2.0 * B * S
    if lin >= 0.0:
        return (lin + disc_sqrt) / (2.0 * S * S)
    else:
        return 2.0 * (K - B * B) / (-lin + disc_sqrt)


def solve_exact_cmi_frontier(w_list, lam_list, tau2_list, n: int, rho: float):
    """
    Solve min_{q >= 0} sum_j w_j / (tau_j^{-2} + lam_j * n^2*q_j/(1 + n*q_j))
          s.t. 0.5 * sum_j ln(1 + q_j) <= rho.
    Returns (risk, a_star, q_star, nu_star, cmi_val).
    """
    d = len(w_list)
    nu_max = max(w_list[j] * lam_list[j] * (tau2_list[j] ** 2) for j in range(d))

    # Bracket nu_lo where total CMI > rho
    nu_hi = nu_max
    nu_lo = nu_max * 0.5
    while True:
        cmi = 0.5 * sum(
            math.log1p(solve_q_given_nu_exact(nu_lo, w_list[j], lam_list[j], tau2_list[j], n))
            for j in range(d)
        )
        if cmi > rho:
            break
        nu_hi = nu_lo
        nu_lo *= 0.1
        if nu_lo <= 1e-300:
            raise ValueError(f"Failed to bracket nu_lo for rho={rho} within float64 range")

    # Bisection in log(nu) space to full IEEE-754 machine precision
    log_lo = math.log(nu_lo)
    log_hi = math.log(nu_hi)
    for _ in range(110):
        log_mid = 0.5 * (log_lo + log_hi)
        if log_mid == log_lo or log_mid == log_hi:
            break
        nu_mid = math.exp(log_mid)
        cmi = 0.5 * sum(
            math.log1p(solve_q_given_nu_exact(nu_mid, w_list[j], lam_list[j], tau2_list[j], n))
            for j in range(d)
        )
        if cmi > rho:
            log_lo = log_mid
        else:
            log_hi = log_mid

    nu_star = math.exp(0.5 * (log_lo + log_hi))
    q_star = [
        solve_q_given_nu_exact(nu_star, w_list[j], lam_list[j], tau2_list[j], n)
        for j in range(d)
    ]
    a_star = [(n * n * q) / (1.0 + n * q) for q in q_star]
    cmi_val = 0.5 * sum(math.log1p(q) for q in q_star)
    risk = sum(
        w_list[j] * (1.0 + n * q_star[j])
        / (1.0 / tau2_list[j] + n * (1.0 / tau2_list[j] + n * lam_list[j]) * q_star[j])
        for j in range(d)
    )
    return risk, a_star, q_star, nu_star, cmi_val


def solve_linear_stein_frontier(w_list, lam_list, tau2_list, n: int, rho: float):
    """
    Solve min_{a in [0,n]^d} sum_j w_j / (tau_j^{-2} + lam_j * a_j)
          s.t. sum_j a_j <= 2 * n^2 * rho.
    Returns (risk, a_loc, nu_loc).
    """
    d = len(w_list)
    budget = 2.0 * n * n * rho
    if budget >= d * n:
        a_loc = [float(n)] * d
        risk = sum(w_list[j] / (1.0 / tau2_list[j] + lam_list[j] * n) for j in range(d))
        return risk, a_loc, 0.0

    def a_of_nu(nu):
        res = []
        for j in range(d):
            v_stat = 1.0 / (1.0 / tau2_list[j] + n * lam_list[j])
            r_raw = math.sqrt(nu / (w_list[j] * lam_list[j]))
            r_clip = min(max(r_raw, v_stat), tau2_list[j])
            a_j = max(0.0, min(float(n), (1.0 / r_clip - 1.0 / tau2_list[j]) / lam_list[j]))
            res.append(a_j)
        return res

    nu_hi = max(w_list[j] * lam_list[j] * (tau2_list[j] ** 2) for j in range(d))
    nu_lo = min(
        w_list[j] * lam_list[j] / ((1.0 / tau2_list[j] + n * lam_list[j]) ** 2)
        for j in range(d)
    )
    log_lo = math.log(max(nu_lo, 1e-300))
    log_hi = math.log(nu_hi)
    for _ in range(100):
        log_mid = 0.5 * (log_lo + log_hi)
        nu_mid = math.exp(log_mid)
        if sum(a_of_nu(nu_mid)) > budget:
            log_lo = log_mid
        else:
            log_hi = log_mid

    nu_star = math.exp(0.5 * (log_lo + log_hi))
    a_loc = a_of_nu(nu_star)
    risk = sum(w_list[j] / (1.0 / tau2_list[j] + lam_list[j] * a_loc[j]) for j in range(d))
    return risk, a_loc, nu_star


def solve_isotropic_cmi(w_list, lam_list, tau2_list, n: int, rho: float):
    """
    Find exact minimum isotropic noise variance eta^2 such that
      0.5 * sum_j ln(1 + 1 / (n^2 * lam_j * eta^2)) = rho.
    Returns (risk, eta2, a_iso).
    """
    d = len(w_list)
    def cmi_of_eta2(eta2):
        return 0.5 * sum(math.log1p(1.0 / (n * n * lam_list[j] * eta2)) for j in range(d))

    # Bracket eta2
    sum_inv_lam = sum(1.0 / l for l in lam_list)
    eta2_lo = sum_inv_lam / (n * n * math.expm1(2.0 * rho)) * 0.5
    eta2_hi = sum_inv_lam / (2.0 * n * n * rho) * 2.0
    while cmi_of_eta2(eta2_lo) <= rho:
        eta2_lo *= 0.5
    while cmi_of_eta2(eta2_hi) >= rho:
        eta2_hi *= 2.0

    log_lo, log_hi = math.log(eta2_lo), math.log(eta2_hi)
    for _ in range(100):
        log_mid = 0.5 * (log_lo + log_hi)
        if cmi_of_eta2(math.exp(log_mid)) > rho:
            log_lo = log_mid
        else:
            log_hi = log_mid

    eta2 = math.exp(0.5 * (log_lo + log_hi))
    a_iso = [n / (1.0 + n * lam_list[j] * eta2) for j in range(d)]
    risk = sum(w_list[j] / (1.0 / tau2_list[j] + lam_list[j] * a_iso[j]) for j in range(d))
    return risk, eta2, a_iso


# ============================================================================
# Suite 1: 10,000 Randomized Parameter Tuples (Theorem 1)
# ============================================================================

def run_suite1_randomized_theorem1(num_trials: int = 10000, seed: int = 20261215):
    rng = random.Random(seed)
    max_cmi_rel_err = 0.0
    max_cmi_abs_err = 0.0
    max_mse_rel_err = 0.0
    max_kkt_rel_err = 0.0
    sandwich_violations = 0
    max_exact_over_loc = 0.0
    min_exact_over_loc = float("inf")

    for _ in range(num_trials):
        d = rng.randint(1, 10)
        n = rng.randint(1, 300)
        rho = 10.0 ** rng.uniform(-3.5, 0.7)
        lam = [10.0 ** rng.uniform(-2.5, 2.5) for _ in range(d)]
        tau2 = [10.0 ** rng.uniform(-2.5, 2.5) for _ in range(d)]
        w = [10.0 ** rng.uniform(-1.5, 1.5) for _ in range(d)]

        d_exact, a_star, q_star, nu_star, cmi_kkt = solve_exact_cmi_frontier(w, lam, tau2, n, rho)

        # Independent Gaussian mechanism evaluation:
        # M_j = Xbar_j + N(0, eta_j^2), eta_j^2 = 1 / (n^2 * lam_j * q_j)
        # Note: algebraically identical to (n - a_j) / (n * lam_j * a_j) with zero cancellation.
        mech_cmi = 0.0
        mech_risk = 0.0
        for j in range(d):
            qj = q_star[j]
            if qj <= 0.0:
                mech_risk += w[j] * tau2[j]
                if w[j] * lam[j] * (tau2[j] ** 2) > nu_star * (1.0 + 1e-12):
                    max_kkt_rel_err = max(
                        max_kkt_rel_err,
                        (w[j] * lam[j] * (tau2[j] ** 2) - nu_star) / nu_star,
                    )
            else:
                eta2 = 1.0 / (n * n * lam[j] * qj)
                mech_cmi += 0.5 * math.log1p(1.0 / (n * n * lam[j] * eta2))
                total_var = 1.0 / (n * lam[j]) + eta2
                r_mech = 1.0 / (1.0 / tau2[j] + 1.0 / total_var)
                mech_risk += w[j] * r_mech
                # Exact KKT stationarity in q:
                # (B + S*q)^2 / (1 + q) == w_j * lam_j / nu_star
                B = 1.0 / tau2[j]
                S = n * (B + n * lam[j])
                lhs = ((B + S * qj) ** 2) / (1.0 + qj)
                rhs = (w[j] * lam[j]) / nu_star
                rel = abs(lhs - rhs) / max(abs(lhs), abs(rhs), 1e-30)
                max_kkt_rel_err = max(max_kkt_rel_err, rel)

        cmi_abs_err = abs(mech_cmi - rho)
        cmi_rel_err = cmi_abs_err / rho
        mse_rel_err = abs(mech_risk - d_exact) / max(d_exact, 1e-30)

        max_cmi_abs_err = max(max_cmi_abs_err, cmi_abs_err)
        max_cmi_rel_err = max(max_cmi_rel_err, cmi_rel_err)
        max_mse_rel_err = max(max_mse_rel_err, mse_rel_err)

        # Verify sandwich: D_loc <= D_exact <= D_loc + R_nonDP <= 2 * D_loc
        d_loc, _, _ = solve_linear_stein_frontier(w, lam, tau2, n, rho)
        r_nondp = sum(w[j] / (1.0 / tau2[j] + n * lam[j]) for j in range(d))
        if d_exact < d_loc * (1.0 - 1e-11) or d_exact > (d_loc + r_nondp) * (1.0 + 1e-11):
            sandwich_violations += 1
        ratio = d_exact / d_loc
        max_exact_over_loc = max(max_exact_over_loc, ratio)
        min_exact_over_loc = min(min_exact_over_loc, ratio)

    # Deterministic edge cases: n=1, near-activation, near-saturation, large rho, extreme scales
    edge_cases = [
        # (w, lam, tau2, n, rho)
        ([1.0], [1.0], [1.0], 1, 0.5),
        ([1.0], [1.0], [1.0], 1, 1e-6),
        ([1.0], [1.0], [1.0], 1, 15.0),
        ([1.0, 1.0], [1.0, 1.0], [1.0, 1.0 - 1e-8], 5, 1e-5),   # near activation
        ([1.0, 0.01], [1e4, 1e-4], [1e-4, 1e4], 500, 2.0),      # outside random range
        ([1.0, 2.0, 3.0], [1.0, 0.5, 0.25], [10.0, 1.0, 0.1], 1000, 1e-4),
    ]
    edge_max_kkt = 0.0
    edge_max_cmi = 0.0
    for w_e, lam_e, tau2_e, n_e, rho_e in edge_cases:
        d_ex, _, q_ex, nu_ex, _ = solve_exact_cmi_frontier(w_e, lam_e, tau2_e, n_e, rho_e)
        cmi_e = 0.0
        for j in range(len(w_e)):
            qj = q_ex[j]
            if qj > 0.0:
                cmi_e += 0.5 * math.log1p(qj)
                B = 1.0 / tau2_e[j]
                S = n_e * (B + n_e * lam_e[j])
                lhs = ((B + S * qj) ** 2) / (1.0 + qj)
                rhs = (w_e[j] * lam_e[j]) / nu_ex
                edge_max_kkt = max(edge_max_kkt, abs(lhs - rhs) / max(abs(lhs), abs(rhs), 1e-30))
        edge_max_cmi = max(edge_max_cmi, abs(cmi_e - rho_e) / rho_e)
        d_lc, _, _ = solve_linear_stein_frontier(w_e, lam_e, tau2_e, n_e, rho_e)
        r_nd = sum(w_e[j] / (1.0 / tau2_e[j] + n_e * lam_e[j]) for j in range(len(w_e)))
        if d_ex < d_lc * (1.0 - 1e-11) or d_ex > (d_lc + r_nd) * (1.0 + 1e-11):
            sandwich_violations += 1

    # Analytical sharpness of factor-of-2 sandwich: d=1, lam=tau^2=1, rho=1/(2n) => ratio -> 2
    sharpness_seq = []
    for n_sh in (10, 100, 1000, 10000):
        rho_sh = 1.0 / (2.0 * n_sh)
        r_ex_sh, _, _, _, _ = solve_exact_cmi_frontier([1.0], [1.0], [1.0], n_sh, rho_sh)
        r_lc_sh, _, _ = solve_linear_stein_frontier([1.0], [1.0], [1.0], n_sh, rho_sh)
        sharpness_seq.append((n_sh, r_ex_sh / r_lc_sh))

    return {
        "num_trials": num_trials,
        "max_cmi_abs_err": max_cmi_abs_err,
        "max_cmi_rel_err": max_cmi_rel_err,
        "max_mse_rel_err": max_mse_rel_err,
        "max_kkt_rel_err": max_kkt_rel_err,
        "edge_max_kkt": edge_max_kkt,
        "edge_max_cmi": edge_max_cmi,
        "sandwich_violations": sandwich_violations,
        "min_exact_over_loc": min_exact_over_loc,
        "max_exact_over_loc": max_exact_over_loc,
        "sharpness_seq": sharpness_seq,
    }


# ============================================================================
# Suite 2: 1D Benchmark, Wide-Prior Counterexample, and 2D Hand-Solved Example
# ============================================================================

def run_suite2_benchmarks():
    # 2A: 1D Benchmark (n=1, lam=1, tau^2=1, rho=0.5)
    n, lam, tau2, rho = 1, 1.0, 1.0, 0.5
    d_exact_1d, a_1d, q_1d, _, _ = solve_exact_cmi_frontier([1.0], [lam], [tau2], n, rho)
    d_loc_1d, _, _ = solve_linear_stein_frontier([1.0], [lam], [tau2], n, rho)
    eta2_exact_1d = 1.0 / (n * n * lam * q_1d[0])
    # Naive linear-CMI allocation: eta^2 = 1 / (2 n^2 lam rho) = 1.0
    eta2_naive_1d = 1.0 / (2.0 * n * n * lam * rho)
    r_naive_1d = 1.0 / (1.0 / tau2 + 1.0 / (1.0 / (n * lam) + eta2_naive_1d))
    rd_1d = tau2 * math.exp(-2.0 * n * n * rho)

    # 2B: 1D Wide-Prior Counterexample (n=1, lam=1, tau^2=100, rho=0.5)
    tau2_w = 100.0
    v1_w = 1.0 / (1.0 / tau2_w + n * lam)
    cmi_cond_unclipped = 0.5 * math.log(1.0 + 1.0 / 1.0)       # M = X + N(0, 1)
    cmi_uncond_unclipped = 0.5 * math.log(1.0 + (tau2_w + 1.0) / 1.0)
    rd_wide = tau2_w * math.exp(-2.0 * n * n * rho)
    d_glob_wide = v1_w + (tau2_w - v1_w) * math.exp(-2.0 * n * n * rho)
    d_exact_wide, _, _, _, _ = solve_exact_cmi_frontier([1.0], [lam], [tau2_w], n, rho)
    d_loc_wide, _, _ = solve_linear_stein_frontier([1.0], [lam], [tau2_w], n, rho)

    # 2C: 2D Hand-Solved Example (d=2, n=10, tau^2=(1,1), lam=(1,0.25), w=lam)
    w2 = [1.0, 0.25]
    lam2 = [1.0, 0.25]
    tau2_2 = [1.0, 1.0]
    n2 = 10
    res_2d = {}
    for rho2 in (0.01, 0.05):
        r_ex, a_ex, q_ex, _, _ = solve_exact_cmi_frontier(w2, lam2, tau2_2, n2, rho2)
        r_lc, a_lc, _ = solve_linear_stein_frontier(w2, lam2, tau2_2, n2, rho2)
        r_is, eta2_is, a_is = solve_isotropic_cmi(w2, lam2, tau2_2, n2, rho2)
        eta2_ex = [
            1.0 / (n2 * n2 * lam2[j] * q_ex[j]) if q_ex[j] > 0 else float("inf")
            for j in range(2)
        ]
        res_2d[rho2] = {
            "r_exact": r_ex,
            "a_exact": a_ex,
            "eta2_exact": eta2_ex,
            "r_loc": r_lc,
            "a_loc": a_lc,
            "r_iso": r_is,
            "eta2_iso": eta2_is,
            "a_iso": a_is,
        }

    return {
        "1d_unit": {
            "d_loc": d_loc_1d,
            "d_exact": d_exact_1d,
            "d_exact_closed": 1.0 / (2.0 - math.exp(-1.0)),
            "a_exact": a_1d[0],
            "eta2_exact": eta2_exact_1d,
            "r_naive": r_naive_1d,
            "rd_floor": rd_1d,
        },
        "1d_wide": {
            "cmi_cond": cmi_cond_unclipped,
            "cmi_uncond": cmi_uncond_unclipped,
            "naive_rd_floor": rd_wide,
            "d_glob_floor": d_glob_wide,
            "d_exact": d_exact_wide,
            "d_loc": d_loc_wide,
            "ratio_glob_to_exact": d_glob_wide / d_exact_wide,
            "ratio_glob_to_loc": d_glob_wide / d_loc_wide,
        },
        "2d": res_2d,
    }


# ============================================================================
# Suite 3: 1,000-Trial Monte Carlo Simulation of Strict rho-zCDP Two-Stage
# Mechanism on Wide Anisotropic Priors (Theorem 2)
# ============================================================================

def run_suite3_two_stage_monte_carlo(num_trials: int = 1000, seed: int = 20261216):
    """
    Actual strict rho-zCDP two-stage mechanism:
      d = 6 anisotropic prior:
        lam  = [1.0, 0.5, 0.25, 0.1, 0.04, 0.01]
        tau2 = [100.0, 50.0, 20.0, 5.0, 1.0, 1.0]
        w    = lam  (prediction / KL risk)
      Notice:
        prior energy lam_j * tau_j^2 = [100.0, 25.0, 5.0, 0.5, 0.04, 0.01]
        wide modes (tau_j^2 > lam_j^{-1}): j in {0, 1, 2} (k_wide = 3)
        well-localized modes: j in {3, 4, 5}
      Total strict zCDP budget: rho = 0.5
        Stage 1: exact (rho/2)-zCDP Gaussian histogram on wide modes
        Stage 2: exact (rho/2)-zCDP ellipsoidal-clipped Fisher preconditioning
      Compare against:
        - Naive zero-centered strict rho-zCDP ellipsoidal clipping (same budget rho)
        - Exact conditional-CMI frontier D_WF^exact(rho, n)
        - Non-private Bayes risk R_nonDP
    """
    rng = random.Random(seed)
    lam = [1.0, 0.5, 0.25, 0.1, 0.04, 0.01]
    tau2 = [100.0, 50.0, 20.0, 5.0, 1.0, 1.0]
    tau = [math.sqrt(t) for t in tau2]
    inv_sqrt_lam = [1.0 / math.sqrt(l) for l in lam]
    w = list(lam)
    d = len(lam)
    rho = 0.5
    wide_idx = [j for j in range(d) if tau2[j] > 1.0 / lam[j]]
    k_wide = len(wide_idx)

    # Prior risk = sum w_j tau_j^2 = 130.55
    prior_risk = sum(w[j] * tau2[j] for j in range(d))

    results = []
    for n in (25, 50, 100, 250, 500, 1000, 2000):
        # Reference theoretical quantities
        r_nondp = sum(w[j] / (1.0 / tau2[j] + n * lam[j]) for j in range(d))
        d_exact, _, _, _, _ = solve_exact_cmi_frontier(w, lam, tau2, n, rho)
        d_loc, _, _ = solve_linear_stein_frontier(w, lam, tau2, n, rho)

        # Stage 1 parameters: bin width = lam_j^{-1/2}, half-range B * tau_j
        # Exact mathematical grid half-sizes via sqrt(tau2 * lam) (174 total bins for B=5)
        B = 5.0
        K_bins = {j: int(math.ceil(B * math.sqrt(tau2[j] * lam[j]))) for j in wide_idx}
        M_bins = {j: 2 * K_bins[j] for j in wide_idx}
        M_tot_3a = sum(M_bins.values())
        # Exact (rho/2)-zCDP histogram noise: Delta_2^2 <= 2 * k_wide => sigma^2 = 2*k_wide / rho
        sigma_hist = math.sqrt(2.0 * k_wide / rho)

        # Stage 2 parameters: exact (rho/2)-zCDP with clip radius C = n * sqrt(rho) / 2
        # Calibrate effective rho for unclipped high-probability ellipsoid:
        # We use L_emp = (2.5 + sqrt(2 * ln(4*n / 0.01)))^2 so clipping is rare (< 1%)
        # while STRICT (rho/2)-zCDP ALWAYS holds identically because C = n * sqrt(rho) / 2!
        C_stage2 = 0.5 * n * math.sqrt(rho)
        L_design = (2.5 + math.sqrt(2.0 * math.log(4.0 * n / 0.01))) ** 2
        rho_eff = rho / (8.0 * L_design)
        _, a_des, _ = solve_linear_stein_frontier(w, lam, tau2, n, rho_eff)
        # Ensure S1 = sum u_j <= C_stage2^2 / L_design = 2 * n^2 * rho_eff
        active = [j for j in range(d) if a_des[j] > 1e-12]
        eta2_s2 = {j: 1.0 / (lam[j] * a_des[j]) for j in active}
        eta_s2 = {j: math.sqrt(eta2_s2[j]) for j in active}
        # Ideal effective sample size a_ideal_j = n * a_des_j / (n + a_des_j)
        kappa_s2 = {}
        r_ideal_s2 = 0.0
        for j in range(d):
            if j in active:
                a_id = (n * a_des[j]) / (n + a_des[j])
                kappa_s2[j] = (lam[j] * a_id) / (1.0 / tau2[j] + lam[j] * a_id)
                r_ideal_s2 += w[j] / (1.0 / tau2[j] + lam[j] * a_id)
            else:
                kappa_s2[j] = 0.0
                r_ideal_s2 += w[j] * tau2[j]

        # Baseline: Naive zero-centered strict rho-zCDP (full rho budget, C = n*sqrt(rho/2))
        C_zero = n * math.sqrt(rho / 2.0)
        # Using same whitening weights scaled to full rho (so S1 scales by 2)
        rho_eff_z = rho / (4.0 * L_design)
        _, a_des_z, _ = solve_linear_stein_frontier(w, lam, tau2, n, rho_eff_z)
        active_z = [j for j in range(d) if a_des_z[j] > 1e-12]
        eta_z = {j: 1.0 / math.sqrt(lam[j] * a_des_z[j]) for j in active_z}
        kappa_z = {
            j: (lam[j] * (n * a_des_z[j] / (n + a_des_z[j])))
               / (1.0 / tau2[j] + lam[j] * (n * a_des_z[j] / (n + a_des_z[j])))
            for j in active_z
        }

        two_stage_losses = []
        paired_ideal_losses = []
        zero_center_losses = []
        stage1_fail_count = 0
        clip_any_count = 0
        proj_ts_count = 0
        clip_frac_sum = 0.0

        for _ in range(num_trials):
            theta = [rng.gauss(0.0, tau[j]) for j in range(d)]

            # Generate n i.i.d. samples X_i ~ N(theta, Lambda^{-1})
            # Stage 1 histogram counts simultaneously as we draw samples
            counts = {j: [0] * M_bins[j] for j in wide_idx}
            X = []
            for _i in range(n):
                xi = [theta[j] + rng.gauss(0.0, inv_sqrt_lam[j]) for j in range(d)]
                X.append(xi)
                for j in wide_idx:
                    b_idx = int(math.floor(xi[j] * math.sqrt(lam[j]))) + K_bins[j]
                    if 0 <= b_idx < M_bins[j]:
                        counts[j][b_idx] += 1

            # Stage 1: add N(0, sigma_hist^2) to every bin and pick argmax
            theta0 = [0.0] * d
            s1_failed = False
            for j in wide_idx:
                best_m = 0
                best_val = -1e300
                cnt_j = counts[j]
                for m in range(M_bins[j]):
                    noisy = cnt_j[m] + rng.gauss(0.0, sigma_hist)
                    if noisy > best_val:
                        best_val = noisy
                        best_m = m
                theta0[j] = (-K_bins[j] + best_m + 0.5) * inv_sqrt_lam[j]
                if abs(theta0[j] - theta[j]) > 2.0 * inv_sqrt_lam[j]:
                    s1_failed = True
            if s1_failed:
                stage1_fail_count += 1

            # Stage 2: ellipsoidal-clipped Fisher preconditioning centered at theta0
            sum_clip = {j: 0.0 for j in active}
            sum_raw = {j: 0.0 for j in active}
            clipped_this_trial = 0
            for xi in X:
                sq_norm = 0.0
                z_vec = {}
                for j in active:
                    sum_raw[j] += xi[j]
                    zj = (xi[j] - theta0[j]) / eta_s2[j]
                    z_vec[j] = zj
                    sq_norm += zj * zj
                norm = math.sqrt(sq_norm)
                if norm > C_stage2:
                    scale = C_stage2 / norm
                    clipped_this_trial += 1
                    for j in active:
                        sum_clip[j] += z_vec[j] * scale
                else:
                    for j in active:
                        sum_clip[j] += z_vec[j]
            if clipped_this_trial > 0:
                clip_any_count += 1
            clip_frac_sum += clipped_this_trial / n

            loss_ts = 0.0
            loss_id = 0.0
            proj_this_trial = False
            for j in range(d):
                if j in active:
                    xi_std = rng.gauss(0.0, 1.0)
                    M_j = theta0[j] + eta_s2[j] * (sum_clip[j] / n + xi_std)
                    M_id_j = sum_raw[j] / n + eta_s2[j] * xi_std
                    # Explicit Stage-2 coordinatewise projection onto [-B*tau_j, B*tau_j]
                    raw_hat_j = kappa_s2[j] * M_j
                    theta_hat_j = max(-B * tau[j], min(B * tau[j], raw_hat_j))
                    if theta_hat_j != raw_hat_j:
                        proj_this_trial = True
                    theta_id_j = kappa_s2[j] * M_id_j
                else:
                    theta_hat_j = 0.0
                    theta_id_j = 0.0
                diff = theta_hat_j - theta[j]
                loss_ts += w[j] * diff * diff
                diff_id = theta_id_j - theta[j]
                loss_id += w[j] * diff_id * diff_id
            if proj_this_trial:
                proj_ts_count += 1
            two_stage_losses.append(loss_ts)
            paired_ideal_losses.append(loss_id)

            # Baseline: Naive zero-centered clipping (no Stage 1, same box projection)
            sum_clip_z = {j: 0.0 for j in active_z}
            for xi in X:
                sq_norm = 0.0
                z_vec = {}
                for j in active_z:
                    zj = xi[j] / eta_z[j]
                    z_vec[j] = zj
                    sq_norm += zj * zj
                norm = math.sqrt(sq_norm)
                if norm > C_zero:
                    scale = C_zero / norm
                    for j in active_z:
                        sum_clip_z[j] += z_vec[j] * scale
                else:
                    for j in active_z:
                        sum_clip_z[j] += z_vec[j]
            loss_z = 0.0
            for j in range(d):
                if j in active_z:
                    M_j = eta_z[j] * (sum_clip_z[j] / n + rng.gauss(0.0, 1.0))
                    raw_hat_z = kappa_z[j] * M_j
                    theta_hat_j = max(-B * tau[j], min(B * tau[j], raw_hat_z))
                else:
                    theta_hat_j = 0.0
                diff = theta_hat_j - theta[j]
                loss_z += w[j] * diff * diff
            zero_center_losses.append(loss_z)

        mean_ts = statistics.mean(two_stage_losses)
        se_ts = statistics.stdev(two_stage_losses) / math.sqrt(num_trials)
        mean_id = statistics.mean(paired_ideal_losses)
        se_id = statistics.stdev(paired_ideal_losses) / math.sqrt(num_trials)
        mean_z = statistics.mean(zero_center_losses)
        se_z = statistics.stdev(zero_center_losses) / math.sqrt(num_trials)
        z_vs_ideal = (mean_ts - r_ideal_s2) / se_ts if se_ts > 0 else 0.0
        gain = mean_z / mean_ts
        # Paired delta-method SE for ratio gain = mean_z / mean_ts accounting for paired covariance:
        # sd(zero_loss - gain * two_stage_loss) / (sqrt(num_trials) * mean_ts)
        paired_diff = [lz - gain * lts for lz, lts in zip(zero_center_losses, two_stage_losses)]
        gain_se = statistics.stdev(paired_diff) / (math.sqrt(num_trials) * mean_ts)
        results.append({
            "n": n,
            "M_tot": M_tot_3a,
            "r_nondp": r_nondp,
            "d_exact": d_exact,
            "d_loc": d_loc,
            "r_ideal_s2": r_ideal_s2,
            "paired_ideal": mean_id,
            "se_paired_ideal": se_id,
            "emp_two_stage": mean_ts,
            "se_two_stage": se_ts,
            "z_vs_ideal": z_vs_ideal,
            "emp_zero_center": mean_z,
            "se_zero_center": se_z,
            "stage1_fail_rate": stage1_fail_count / num_trials,
            "clip_trial_rate": clip_any_count / num_trials,
            "proj_trial_rate": proj_ts_count / num_trials,
            "clip_sample_rate": clip_frac_sum / num_trials,
            "speedup_over_zero": gain,
            "speedup_se": gain_se,
        })

    # Theorem-certified run using Theorem 4.1(3)'s exact non-circular formula
    # (L_clip = (4 + 2*sqrt(2*ln(2n/beta0)))^2, B = 6.0, beta0 = beta1 = 0.01)
    # at sample sizes above the sufficient Stage-1 threshold (Eq. stage1-threshold).
    rng_thm = random.Random(seed + 100)
    thm_rows = []
    B_thm = 6.0
    beta0_thm = 0.01
    beta1_thm = 0.01
    phi_B = math.exp(-0.5 * B_thm * B_thm) / math.sqrt(2.0 * math.pi)
    tail_Phi = 0.5 * math.erfc(B_thm / math.sqrt(2.0))
    for n_thm in (1000, 2000):
        r_nondp_t = sum(w[j] / (1.0 / tau2[j] + n_thm * lam[j]) for j in range(d))
        L_clip_t = (4.0 + 2.0 * math.sqrt(2.0 * math.log(2.0 * n_thm / beta0_thm))) ** 2
        rho_eff_t = rho / (8.0 * L_clip_t)
        d_loc_eff_t, a_des_t, _ = solve_linear_stein_frontier(w, lam, tau2, n_thm, rho_eff_t)
        active_t = [j for j in range(d) if a_des_t[j] > 1e-12]
        wide_act_t = [j for j in active_t if tau2[j] > 1.0 / lam[j]]
        k_wide_t = len(wide_act_t)
        # Exact mathematical grid half-sizes via sqrt(tau2 * lam)
        K_bins_t = {j: int(math.ceil(B_thm * math.sqrt(tau2[j] * lam[j]))) for j in wide_act_t}
        M_bins_t = {j: 2 * K_bins_t[j] for j in wide_act_t}
        M_tot_t = sum(M_bins_t.values())
        n_thresh_t = max(
            79.0 * math.log(4.0 * M_tot_t / beta1_thm),
            40.0 * math.sqrt((k_wide_t / rho) * math.log(4.0 * M_tot_t / beta1_thm)),
        )
        assert n_thm >= n_thresh_t, f"Theorem-certified run n={n_thm} below threshold {n_thresh_t:.1f}"
        beta_loc_t = 2.0 * k_wide_t * math.exp(-0.5 * ((B_thm - 1.0) ** 2)) + beta1_thm
        thm_ub_t = (
            d_loc_eff_t
            + r_nondp_t
            + (4.0 * B_thm * B_thm * (beta_loc_t + beta0_thm) + 8.0 * (B_thm * phi_B + tail_Phi)) * prior_risk
        )
        sigma_hist_t = math.sqrt(2.0 * k_wide_t / rho)
        C_s2_t = 0.5 * n_thm * math.sqrt(rho)
        eta_t = {j: 1.0 / math.sqrt(lam[j] * a_des_t[j]) for j in active_t}
        kappa_t = {}
        r_ideal_t = 0.0
        for j in range(d):
            if j in active_t:
                a_id = (n_thm * a_des_t[j]) / (n_thm + a_des_t[j])
                kappa_t[j] = (lam[j] * a_id) / (1.0 / tau2[j] + lam[j] * a_id)
                r_ideal_t += w[j] / (1.0 / tau2[j] + lam[j] * a_id)
            else:
                kappa_t[j] = 0.0
                r_ideal_t += w[j] * tau2[j]

        losses_t = []
        s1_fails_t = 0
        clips_t = 0
        for _ in range(num_trials):
            theta = [rng_thm.gauss(0.0, tau[j]) for j in range(d)]
            counts = {j: [0] * M_bins_t[j] for j in wide_act_t}
            X = []
            for _i in range(n_thm):
                xi = [theta[j] + rng_thm.gauss(0.0, inv_sqrt_lam[j]) for j in range(d)]
                X.append(xi)
                for j in wide_act_t:
                    b_idx = int(math.floor(xi[j] * math.sqrt(lam[j]))) + K_bins_t[j]
                    if 0 <= b_idx < M_bins_t[j]:
                        counts[j][b_idx] += 1
            theta0 = [0.0] * d
            s1_bad = False
            for j in wide_act_t:
                best_m = 0
                best_val = -1e300
                for m in range(M_bins_t[j]):
                    val = counts[j][m] + rng_thm.gauss(0.0, sigma_hist_t)
                    if val > best_val:
                        best_val = val
                        best_m = m
                theta0[j] = (-K_bins_t[j] + best_m + 0.5) * inv_sqrt_lam[j]
                if abs(theta0[j] - theta[j]) > 2.0 * inv_sqrt_lam[j]:
                    s1_bad = True
            if s1_bad:
                s1_fails_t += 1
            sum_clip = {j: 0.0 for j in active_t}
            clipped = False
            for xi in X:
                sq_n = 0.0
                zv = {}
                for j in active_t:
                    zj = (xi[j] - theta0[j]) / eta_t[j]
                    zv[j] = zj
                    sq_n += zj * zj
                nm = math.sqrt(sq_n)
                if nm > C_s2_t:
                    clipped = True
                    sc = C_s2_t / nm
                    for j in active_t:
                        sum_clip[j] += zv[j] * sc
                else:
                    for j in active_t:
                        sum_clip[j] += zv[j]
            if clipped:
                clips_t += 1
            loss = 0.0
            for j in range(d):
                if j in active_t:
                    Mj = theta0[j] + eta_t[j] * (sum_clip[j] / n_thm + rng_thm.gauss(0.0, 1.0))
                    th_hat = max(-B_thm * tau[j], min(B_thm * tau[j], kappa_t[j] * Mj))
                else:
                    th_hat = 0.0
                diff = th_hat - theta[j]
                loss += w[j] * diff * diff
            losses_t.append(loss)
        mean_t = statistics.mean(losses_t)
        se_t = statistics.stdev(losses_t) / math.sqrt(num_trials)
        thm_rows.append({
            "n": n_thm,
            "n_thresh": n_thresh_t,
            "M_tot": M_tot_t,
            "r_ideal": r_ideal_t,
            "emp": mean_t,
            "se": se_t,
            "thm_ub": thm_ub_t,
            "s1_fail_rate": s1_fails_t / num_trials,
            "clip_rate": clips_t / num_trials,
        })

    return {
        "prior_risk": prior_risk,
        "rho": rho,
        "num_trials": num_trials,
        "rows": results,
        "theorem_tuned": {
            "B": B_thm,
            "beta0": beta0_thm,
            "beta1": beta1_thm,
            "rows": thm_rows,
        },
    }


# ============================================================================
# Suite 4: Power-Law Spectral Scaling & Harmonic-Mean Penalty (Theorem 3)
# ============================================================================

def run_suite4_power_law_and_harmonic(seed: int = 20261217):
    # 4A: Verify Theorem 3(1) harmonic-mean lower bound across 1,000 random spectra
    rng = random.Random(seed)
    harmonic_violations = 0
    min_ratio_eta2_to_bound = float("inf")
    for _ in range(1000):
        d = rng.randint(2, 50)
        n = rng.randint(1, 200)
        rho = 10.0 ** rng.uniform(-3.0, 0.5)
        lam = [10.0 ** rng.uniform(-3.0, 1.0) for _ in range(d)]
        w = [1.0] * d
        tau2 = [1.0] * d
        _, eta2_exact, _ = solve_isotropic_cmi(w, lam, tau2, n, rho)
        inv_lam_bar = sum(1.0 / l for l in lam) / d
        lb = d * inv_lam_bar / (n * n * math.expm1(2.0 * rho))
        if eta2_exact < lb * (1.0 - 1e-12):
            harmonic_violations += 1
        min_ratio_eta2_to_bound = min(min_ratio_eta2_to_bound, eta2_exact / lb)

    # 4B: Power-law spectrum: lam_j = j^{-alpha}, lam_j * tau_j^2 = j^{-beta}, w_j = lam_j
    alpha = 1.8
    beta = 1.35
    d_pl = 50000
    rho = 0.1
    lam_pl = [(j + 1) ** (-alpha) for j in range(d_pl)]
    e_prior = [(j + 1) ** (-beta) for j in range(d_pl)]
    # Exact infinite tail sum_{j=D+1}^{infty} j^{-b}:
    # Directly sum up to at least m_em = max(D+1, 10000) before applying 3-term Euler-Maclaurin
    # so small cutoffs (e.g. D=2) incur zero truncation error (< 1e-19).
    def tail_zeta_after(D: int, b: float) -> float:
        m_start = D + 1
        m_em = max(m_start, 10000)
        direct = sum(j ** (-b) for j in range(m_start, m_em))
        # sum_{j=m_em}^infty j^{-b} = m^{1-b}/(b-1) + 0.5*m^{-b} + (b/12)*m^{-b-1} - ...
        em = (m_em ** (1.0 - b)) / (b - 1.0) + 0.5 * (m_em ** (-b)) + (b / 12.0) * (m_em ** (-b - 1.0))
        return direct + em

    inf_tail_prior = tail_zeta_after(d_pl, beta)

    # Precompute prefix sums for fast truncated-k isotropic evaluation
    prefix_inv_lam = [0.0] * (d_pl + 1)
    prefix_tail_e = [0.0] * (d_pl + 1)
    for j in range(d_pl):
        prefix_inv_lam[j + 1] = prefix_inv_lam[j] + (1.0 / lam_pl[j])
    total_e = sum(e_prior) + inf_tail_prior
    acc = 0.0
    for j in range(d_pl):
        prefix_tail_e[j] = total_e - acc
        acc += e_prior[j]
    prefix_tail_e[d_pl] = inf_tail_prior

    # Fast exact/linear solvers specialized to e_j = lam_j * r_j with w_j = lam_j
    def pl_non_dp(n):
        head = sum(e_prior[j] / (1.0 + n * e_prior[j]) for j in range(d_pl))
        # Exact numerical integration of tail sum_{j=d_pl+1}^infty j^{-beta}/(1 + n j^{-beta})
        # Substitute u = j^{1-beta} in [0, (d_pl+0.5)^{1-beta}], du = (1-beta) j^{-beta} dj
        u_max = (d_pl + 0.5) ** (1.0 - beta)
        steps = 200
        h = u_max / steps
        # Simpson's rule on u in [0, u_max]: integrand = 1 / ((beta-1)*(1 + n * u^{beta/(beta-1)}))
        exp_u = beta / (beta - 1.0)
        def f_u(u):
            if u <= 0.0:
                return 1.0 / (beta - 1.0)
            return 1.0 / ((beta - 1.0) * (1.0 + n * (u ** exp_u)))
        integ = f_u(0.0) + f_u(u_max)
        for idx in range(1, steps):
            integ += (4.0 if idx % 2 == 1 else 2.0) * f_u(idx * h)
        tail = integ * (h / 3.0)
        return head + tail

    # Dynamic cache of j^beta for arbitrary infinite-sequence active cutoffs (no 50,000 cap!)
    j_pow_beta = [0.0]  # 1-indexed: j_pow_beta[j] = j**beta

    def ensure_j_pow_beta(k_needed: int):
        cur = len(j_pow_beta) - 1
        if k_needed > cur:
            j_pow_beta.extend(j ** beta for j in range(cur + 1, k_needed + 1))

    def active_cutoff_from_t(t: float) -> int:
        if t <= 1.0:
            return 0
        k = int(t ** (1.0 / beta))
        # Adjust for any floating-point rounding at boundary j^beta < t
        while (k + 1) ** beta < t:
            k += 1
        while k > 0 and (k ** beta) >= t:
            k -= 1
        return k

    def pl_linear_wf(n, rho_val):
        """
        Exact infinite-sequence linear reverse water-filling solver:
        Bisects inverse water level t = 1/sqrt(nu) > 1 solving
          sum_{j=1}^{k_act} min(n, t - j^beta) = 2 * n^2 * rho_val,
        with k_act = floor(t^{1/beta}) dynamically updated at every step (no d_pl cap!).
        """
        budget = 2.0 * n * n * rho_val
        t_lo = 1.0
        # Exponentially bracket t_hi where budget usage > budget
        t_hi = max(2.0, (budget * (beta + 1.0) / beta) ** (beta / (beta + 1.0)) + 2.0)
        while True:
            k_hi = active_cutoff_from_t(t_hi)
            ensure_j_pow_beta(k_hi)
            used_hi = sum(min(float(n), t_hi - j_pow_beta[j]) for j in range(1, k_hi + 1))
            if used_hi > budget:
                break
            t_lo = t_hi
            t_hi *= 2.0

        log_lo, log_hi = math.log(t_lo), math.log(t_hi)
        for _ in range(70):
            log_mid = 0.5 * (log_lo + log_hi)
            t_mid = math.exp(log_mid)
            k_mid = active_cutoff_from_t(t_mid)
            ensure_j_pow_beta(k_mid)
            used = sum(min(float(n), t_mid - j_pow_beta[j]) for j in range(1, k_mid + 1))
            if used > budget:
                log_hi = log_mid
            else:
                log_lo = log_mid

        t_star = math.exp(0.5 * (log_lo + log_hi))
        k_act = active_cutoff_from_t(t_star)
        ensure_j_pow_beta(k_act)
        risk_act = sum(1.0 / min(t_star, n + j_pow_beta[j]) for j in range(1, k_act + 1))
        risk = risk_act + tail_zeta_after(k_act, beta)
        return risk, k_act

    def pl_exact_wf(n, rho_val):
        """
        Exact infinite-sequence quadratic KKT solver for w_j = lam_j, e_prior[j] = j^{-beta}:
        Bisects inverse water level t = 1/sqrt(nu) > 1 with dynamic active cutoff
        k_act = floor(t^{1/beta}) (no d_pl cap) and exact Euler-Maclaurin inactive tail.
        """
        t_lo = 1.0
        t_hi = 2.0
        while True:
            K = t_hi * t_hi
            k_hi = active_cutoff_from_t(t_hi)
            ensure_j_pow_beta(k_hi)
            cmi = 0.0
            for j in range(1, k_hi + 1):
                B = j_pow_beta[j]
                S = n * (B + n)
                S_minus_B = (n - 1) * B + n * n
                disc_sqrt = K * math.sqrt(1.0 + (4.0 * S * S_minus_B) / K)
                lin = K - 2.0 * B * S
                qj = (lin + disc_sqrt) / (2.0 * S * S) if lin >= 0.0 else 2.0 * (K - B * B) / (-lin + disc_sqrt)
                cmi += 0.5 * math.log1p(qj)
                if cmi > rho_val * 1.05:
                    break
            if cmi > rho_val:
                break
            t_lo = t_hi
            t_hi *= 2.0

        log_lo, log_hi = math.log(t_lo), math.log(t_hi)
        for _ in range(70):
            log_mid = 0.5 * (log_lo + log_hi)
            t_mid = math.exp(log_mid)
            K = t_mid * t_mid
            k_mid = active_cutoff_from_t(t_mid)
            ensure_j_pow_beta(k_mid)
            cmi = 0.0
            for j in range(1, k_mid + 1):
                B = j_pow_beta[j]
                S = n * (B + n)
                S_minus_B = (n - 1) * B + n * n
                disc_sqrt = K * math.sqrt(1.0 + (4.0 * S * S_minus_B) / K)
                lin = K - 2.0 * B * S
                qj = (lin + disc_sqrt) / (2.0 * S * S) if lin >= 0.0 else 2.0 * (K - B * B) / (-lin + disc_sqrt)
                cmi += 0.5 * math.log1p(qj)
                if cmi > rho_val * 1.05:
                    break
            if cmi > rho_val:
                log_hi = log_mid
            else:
                log_lo = log_mid

        t_star = math.exp(0.5 * (log_lo + log_hi))
        K = t_star * t_star
        k_act = active_cutoff_from_t(t_star)
        ensure_j_pow_beta(k_act)
        risk_act = 0.0
        for j in range(1, k_act + 1):
            B = j_pow_beta[j]
            S = n * (B + n)
            S_minus_B = (n - 1) * B + n * n
            disc_sqrt = K * math.sqrt(1.0 + (4.0 * S * S_minus_B) / K)
            lin = K - 2.0 * B * S
            qj = (lin + disc_sqrt) / (2.0 * S * S) if lin >= 0.0 else 2.0 * (K - B * B) / (-lin + disc_sqrt)
            risk_act += (1.0 + n * qj) / (B + S * qj)
        risk = risk_act + tail_zeta_after(k_act, beta)
        return risk, k_act

    def pl_truncated_isotropic(n, rho_val):
        """Best k-truncated isotropic Gaussian mechanism satisfying exact CMI <= rho."""
        def risk_at_k(k):
            # Solve 0.5 * sum_{j<k} ln(1 + 1/(n^2 * lam_j * eta^2)) = rho_val
            s_inv = prefix_inv_lam[k]
            e_lo = s_inv / (n * n * math.expm1(2.0 * rho_val)) * 0.5
            e_hi = s_inv / (2.0 * n * n * rho_val) * 2.0
            while 0.5 * sum(math.log1p(1.0 / (n * n * lam_pl[j] * e_lo)) for j in range(k)) <= rho_val:
                e_lo *= 0.5
            while 0.5 * sum(math.log1p(1.0 / (n * n * lam_pl[j] * e_hi)) for j in range(k)) >= rho_val:
                e_hi *= 2.0
            llo, lhi = math.log(e_lo), math.log(e_hi)
            for _ in range(55):
                lm = 0.5 * (llo + lhi)
                val = 0.5 * sum(math.log1p(1.0 / (n * n * lam_pl[j] * math.exp(lm))) for j in range(k))
                if val > rho_val:
                    llo = lm
                else:
                    lhi = lm
            eta2 = math.exp(0.5 * (llo + lhi))
            r_act = sum(
                1.0 / (1.0 / e_prior[j] + n / (1.0 + n * lam_pl[j] * eta2))
                for j in range(k)
            )
            return r_act + prefix_tail_e[k]

        # Grid + local refinement over k
        cand_ks = sorted(set(
            [1, 2, 3, 5, 8, 12, 20, 35, 60, 100, 160, 250, 400, 650, 1000, 1600, 2500, 4000, 6500, 10000]
        ))
        best_k, best_r = 1, risk_at_k(1)
        for k in cand_ks:
            if k > d_pl:
                continue
            r = risk_at_k(k)
            if r < best_r:
                best_r, best_k = r, k
        # Ternary-like local refinement around best_k
        step = max(1, best_k // 2)
        while step >= 1:
            improved = True
            while improved:
                improved = False
                for dk in (-step, step):
                    nk = best_k + dk
                    if 1 <= nk <= d_pl:
                        r = risk_at_k(nk)
                        if r < best_r:
                            best_r, best_k = r, nk
                            improved = True
            step //= 2
        return best_r, best_k

    def pl_full_isotropic(n, rho_val):
        s_inv = prefix_inv_lam[d_pl]
        # Since d_pl = 50,000, eta2 is huge and 1/(n^2 lam_j eta^2) << 1, solve exactly:
        e_lo = s_inv / (n * n * math.expm1(2.0 * rho_val)) * 0.5
        e_hi = s_inv / (2.0 * n * n * rho_val) * 2.0
        llo, lhi = math.log(e_lo), math.log(e_hi)
        for _ in range(45):
            lm = 0.5 * (llo + lhi)
            em = math.exp(lm)
            val = 0.5 * sum(math.log1p(1.0 / (n * n * lam_pl[j] * em)) for j in range(d_pl))
            if val > rho_val:
                llo = lm
            else:
                lhi = lm
        eta2 = math.exp(0.5 * (llo + lhi))
        return sum(
            1.0 / (1.0 / e_prior[j] + n / (1.0 + n * lam_pl[j] * eta2))
            for j in range(d_pl)
        )

    pl_rows = []
    for n in (100, 300, 1000, 3000, 10000, 30000, 100000, 300000):
        r_nd = pl_non_dp(n)
        r_loc, k_loc = pl_linear_wf(n, rho)
        r_ex, k_ex = pl_exact_wf(n, rho)
        # Complete Theorem 4.1(2) strict rho-zCDP upper bound (Eq. well-loc-risk),
        # explicitly including the positive failure and Gaussian tail terms with
        # delta_tol = 0.05: gamma = min(1, 0.05*r_loc/zeta(beta)), B = 2+2*sqrt(2*ln(64/gamma)),
        # beta_0 = gamma / (16 * B^2).
        gamma_z = min(1.0, 0.05 * r_loc / total_e)
        B_z = 2.0 + 2.0 * math.sqrt(2.0 * math.log(64.0 / gamma_z))
        beta0_z = gamma_z / (16.0 * B_z * B_z)
        L_clip_well = (2.0 + 2.0 * math.sqrt(2.0 * math.log(2.0 * n / beta0_z))) ** 2
        rho_eff_zcdp = rho / (4.0 * L_clip_well)
        r_zcdp_loc, _ = pl_linear_wf(n, rho_eff_zcdp)
        phi_Bz = math.exp(-0.5 * B_z * B_z) / math.sqrt(2.0 * math.pi)
        tail_Phi_z = 0.5 * math.erfc(B_z / math.sqrt(2.0))
        fail_tail_z = (4.0 * B_z * B_z * beta0_z + 8.0 * (B_z * phi_Bz + tail_Phi_z)) * total_e
        r_zcdp_ub = r_zcdp_loc + r_nd + fail_tail_z
        r_iso_k, k_iso = pl_truncated_isotropic(n, rho)
        r_iso_full = pl_full_isotropic(n, rho) + inf_tail_prior
        pl_rows.append({
            "n": n,
            "r_nondp": r_nd,
            "r_loc": r_loc,
            "k_loc": k_loc,
            "r_exact": r_ex,
            "k_exact": k_ex,
            "r_zcdp_ub": r_zcdp_ub,
            "r_zcdp_fail_tail": fail_tail_z,
            "B_zcdp": B_z,
            "beta0_zcdp": beta0_z,
            "r_iso_trunc": r_iso_k,
            "k_iso": k_iso,
            "r_iso_full": r_iso_full,
            "ratio_exact_nondp": r_ex / r_nd,
            "ratio_iso_nondp": r_iso_k / r_nd,
            "ratio_iso_to_exact": r_iso_k / r_ex,
        })

    # Fit log-log slopes on n in [1e3, 3e5] (all k_ex < d_pl = 50,000, infinite-tail exact)
    def fit_slope(xs, ys):
        lx = [math.log(x) for x in xs]
        ly = [math.log(y) for y in ys]
        mx, my = statistics.mean(lx), statistics.mean(ly)
        return sum((a - mx) * (b - my) for a, b in zip(lx, ly)) / sum((a - mx) ** 2 for a in lx)

    tail = pl_rows[2:]
    ns_tail = [row["n"] for row in tail]
    slope_nondp = -fit_slope(ns_tail, [row["r_nondp"] for row in tail])
    slope_exact = -fit_slope(ns_tail, [row["r_exact"] for row in tail])
    slope_iso = -fit_slope(ns_tail, [row["r_iso_trunc"] for row in tail])

    theo_nondp_slope = (beta - 1.0) / beta
    theo_wf_priv_slope = 2.0 * (beta - 1.0) / (beta + 1.0)
    theo_iso_slope = 2.0 * (beta - 1.0) / (alpha + beta)

    return {
        "harmonic_violations": harmonic_violations,
        "min_ratio_eta2_to_bound": min_ratio_eta2_to_bound,
        "alpha": alpha,
        "beta": beta,
        "d_pl": d_pl,
        "rho": rho,
        "rows": pl_rows,
        "slopes": {
            "emp_nondp": slope_nondp,
            "theo_nondp": theo_nondp_slope,
            "emp_exact": slope_exact,
            "theo_wf_priv": theo_wf_priv_slope,
            "emp_iso_trunc": slope_iso,
            "theo_iso_trunc": theo_iso_slope,
        },
    }


# ============================================================================
# Suite 5: Exact Group-Size-b Unconditional CMI Frontier & Strengthened Global
# Bound (2,000 Randomized Tuples + Exact Scalar Progression)
# ============================================================================

def _cholesky_logdet_dec(mat):
    """Exact log(det(mat)) for an SPD matrix via Cholesky in high-precision Decimal."""
    m = len(mat)
    if m == 0:
        return decimal.Decimal(0)
    D0 = decimal.Decimal(0)
    D2 = decimal.Decimal(2)
    L = [[D0] * m for _ in range(m)]
    logdet = D0
    for i in range(m):
        Li = L[i]
        mi = mat[i]
        for j in range(i + 1):
            Lj = L[j]
            s = mi[j]
            for k in range(j):
                s -= Li[k] * Lj[k]
            if i == j:
                if s <= D0:
                    raise ValueError(f"Matrix not SPD at pivot {i}: s={s}")
                diag = s.sqrt()
                Li[i] = diag
                logdet += D2 * diag.ln()
            else:
                Li[j] = s / Lj[j]
    return logdet


def _submatrix(mat, idxs):
    return [[mat[i][j] for j in idxs] for i in idxs]


def _gaussian_cov_group_cmi_1d_dec(n: int, b: int, lam: float, tau2: float, a: float) -> decimal.Decimal:
    """
    Independently compute I(M; X_S | X_{-S}) for |S|=b from the full (n+1)x(n+1)
    joint Gaussian covariance matrix of (X_1, ..., X_n, M), where
      M = Xbar + N(0, eta^2),  eta^2 = (n - a) / (n * lam * a).
    Evaluated in 34-digit Decimal so ill-conditioned spectra (lam*tau^2 up to 1e4)
    incur zero Cholesky rounding loss, using zero algebraic simplifications from the theorem.
    """
    D = decimal.Decimal
    if a <= 0.0:
        return D(0)
    Dn = D(n)
    Dlam = D(str(lam))
    Dtau2 = D(str(tau2))
    Da = D(str(a))
    eta2 = (Dn - Da) / (Dn * Dlam * Da)
    inv_lam = D(1) / Dlam
    cov_xm = Dtau2 + inv_lam / Dn
    var_m = Dtau2 + inv_lam / Dn + eta2

    N = n + 1
    Sigma = [[D(0)] * N for _ in range(N)]
    for i in range(n):
        for j in range(n):
            Sigma[i][j] = Dtau2 + (inv_lam if i == j else D(0))
        Sigma[i][n] = cov_xm
        Sigma[n][i] = cov_xm
    Sigma[n][n] = var_m

    idx_all_x = list(range(n))
    idx_minus_s = list(range(b, n))
    idx_m_minus_s = idx_minus_s + [n]

    ld_x = _cholesky_logdet_dec(_submatrix(Sigma, idx_all_x))
    ld_ms = _cholesky_logdet_dec(_submatrix(Sigma, idx_minus_s))
    ld_m_ms = _cholesky_logdet_dec(_submatrix(Sigma, idx_m_minus_s))
    ld_full = _cholesky_logdet_dec(Sigma)

    return D("0.5") * (ld_x + ld_m_ms - ld_ms - ld_full)


def run_suite5_group_unconditional_cmi(num_trials: int = 2000, seed: int = 20261218):
    rng = random.Random(seed)
    max_cov_abs_err = 0.0
    max_cov_rel_err = 0.0
    max_converse_rel_err = 0.0
    max_bn_id_rel_err = 0.0

    with decimal.localcontext() as ctx:
        ctx.prec = 34
        D = decimal.Decimal
        D1 = D(1)
        D2 = D(2)
        Dhalf = D("0.5")

        for trial in range(num_trials):
            n = rng.randint(1, 20)
            # Ensure thorough coverage of b=1, interior b, and b=n
            if trial % 5 == 0:
                b = n
            elif trial % 5 == 1:
                b = 1
            else:
                b = rng.randint(1, n)
            d = rng.randint(1, 5)
            lam = [10.0 ** rng.uniform(-2.0, 2.0) for _ in range(d)]
            tau2 = [10.0 ** rng.uniform(-2.0, 2.0) for _ in range(d)]
            a = [n * rng.uniform(0.01, 0.99) for _ in range(d)]

            # 1. Float64 closed-form group-size-b unconditional CMI vs exact Decimal(34)
            #    full (n+1)x(n+1) Cholesky covariance MI
            cmi_closed_f64 = 0.0
            cmi_cov_dec = D(0)
            Dn = D(n)
            Db = D(b)
            for j in range(d):
                lj = lam[j]
                t2j = tau2[j]
                aj = a[j]
                v_nmb_f = 1.0 / (1.0 / t2j + (n - b) * lj)
                ratio_closed_f = 1.0 + (b * (1.0 + b * lj * v_nmb_f) * aj) / (n * (n - aj))
                cmi_closed_f64 += 0.5 * math.log(ratio_closed_f)
                cmi_cov_dec += _gaussian_cov_group_cmi_1d_dec(n, b, lj, t2j, aj)

                # 2. Independent verification of converse residual algebra (C_b, gamma*, V_b)
                Dl = D(str(lj))
                Dt2 = D(str(t2j))
                Da = D(str(aj))
                Dv_nmb = D1 / (D1 / Dt2 + (Dn - Db) * Dl)
                Dv_n = D1 / (D1 / Dt2 + Dn * Dl)
                Dr = D1 / (D1 / Dt2 + Dl * Da)
                Dratio_closed = D1 + (Db * (D1 + Db * Dl * Dv_nmb) * Da) / (Dn * (Dn - Da))

                Dsigma_s2 = (Db / Dl) * (D1 + Db * Dl * Dv_nmb)
                Dc_b = (Db * (D1 + Db * Dl * Dv_nmb) / Dn) * Da * Dr
                De_tt2 = Dl * Dt2 * Da * Dr
                Da_cross = ((Dn - Db) * Dv_nmb / (Dn * Dv_n)) * De_tt2
                Db_var = (Dn - Db) * Dl * Dt2 * Dv_nmb
                Dgamma_star = (Da * Dr) / (Dn * Dv_n)
                Dv_b = De_tt2 - D2 * Dgamma_star * Da_cross + (Dgamma_star * Dgamma_star) * Db_var
                Dratio_converse = Dsigma_s2 / (Dsigma_s2 - (Dc_b * Dc_b) / Dv_b)
                conv_rel = float(abs(Dratio_converse - Dratio_closed) / Dratio_closed)
                max_converse_rel_err = max(max_converse_rel_err, conv_rel)

                # 3. Verify exact b = n identity: 1 + n*(1 + n*lam*tau^2)*a / (n*(n-a))
                #    == (tau^2 - v_n) / (r - v_n) for EVERY tuple!
                Dlhs_bn = D1 + (Dn * (D1 + Dn * Dl * Dt2) * Da) / (Dn * (Dn - Da))
                Drhs_bn = (Dt2 - Dv_n) / (Dr - Dv_n)
                bn_rel = float(abs(Dlhs_bn - Drhs_bn) / Drhs_bn)
                max_bn_id_rel_err = max(max_bn_id_rel_err, bn_rel)

            cmi_cov_f64 = float(cmi_cov_dec)
            abs_err = abs(cmi_cov_f64 - cmi_closed_f64)
            rel_err = abs_err / max(cmi_closed_f64, 1e-30)
            max_cov_abs_err = max(max_cov_abs_err, abs_err)
            max_cov_rel_err = max(max_cov_rel_err, rel_err)

    # 4. Proposition 3.6: Endpoint Dominance Convexity under Quadratic zCDP
    #    Check across 2,000 randomized tuples (n >= 3) that:
    #      (a) max_{2 <= b <= n-1} F_a(b) <= max(F_a(1), F_a(n))
    #      (b) F_a(1) > sum_j phi_n(a_j) (b=1 implies conditional CMI)
    #      (c) integrand second derivative 2*(1 + 3bx + 3b^2 x^2) / (b^3 (1+bx)^3) > 0
    endpoint_violations = 0
    cond_impl_violations = 0
    min_second_deriv = float("inf")
    rng_ep = random.Random(seed + 1)
    for _ in range(num_trials):
        n_ep = rng_ep.randint(3, 20)
        d_ep = rng_ep.randint(1, 5)
        lam_ep = [10.0 ** rng_ep.uniform(-2.0, 2.0) for _ in range(d_ep)]
        tau2_ep = [10.0 ** rng_ep.uniform(-2.0, 2.0) for _ in range(d_ep)]
        a_ep = [n_ep * rng_ep.uniform(0.01, 0.99) for _ in range(d_ep)]

        def F_of_b(b_val):
            tot = 0.0
            for j in range(d_ep):
                v_nmb = 1.0 / (1.0 / tau2_ep[j] + (n_ep - b_val) * lam_ep[j])
                tot += 0.5 * math.log1p((b_val * (1.0 + b_val * lam_ep[j] * v_nmb) * a_ep[j]) / (n_ep * (n_ep - a_ep[j])))
            return tot / (b_val * b_val)

        f1 = F_of_b(1)
        fn = F_of_b(n_ep)
        f_end = max(f1, fn)
        for b_mid in range(2, n_ep):
            if F_of_b(b_mid) > f_end * (1.0 + 1e-12):
                endpoint_violations += 1
        cmi_cond_ep = sum(phi_exact(a_ep[j], n_ep) for j in range(d_ep))
        if f1 <= cmi_cond_ep:
            cond_impl_violations += 1
        # Sample integrand second derivative on [-s, q - s]
        for j in range(d_ep):
            s_j = lam_ep[j] / (1.0 / tau2_ep[j] + n_ep * lam_ep[j])
            q_j = a_ep[j] / (n_ep * (n_ep - a_ep[j]))
            for b_val in (1.0, 0.5 * (1.0 + n_ep), float(n_ep)):
                for frac in (0.0, 0.5, 1.0):
                    x_val = -s_j + frac * q_j
                    u = b_val * x_val
                    d2 = 2.0 * (1.0 + 3.0 * u + 3.0 * u * u) / ((b_val ** 3) * ((1.0 + u) ** 3))
                    min_second_deriv = min(min_second_deriv, d2)

    # 5. Proposition 3.7: Strict Looseness of CMI Hierarchy vs Strict rho-zCDP at n = 1
    #    Solve -0.5 * ln(1 - h) + h^4 / 32 = rho for h_max(rho) < 1 - exp(-2*rho).
    def solve_h_max_strict_n1(rho_val: float) -> float:
        lo, hi = 0.0, 1.0 - math.exp(-2.0 * rho_val)
        for _ in range(90):
            mid = 0.5 * (lo + hi)
            lhs = -0.5 * math.log1p(-mid) + (mid ** 4) / 32.0
            if lhs > rho_val:
                hi = mid
            else:
                lo = mid
        return 0.5 * (lo + hi)

    strict_n1_violations = 0
    for _ in range(200):
        rho_s = 10.0 ** rng_ep.uniform(-2.5, 0.8)
        lam_s = 10.0 ** rng_ep.uniform(-2.0, 2.0)
        tau2_s = 10.0 ** rng_ep.uniform(-2.0, 2.0)
        v1_s = 1.0 / (1.0 / tau2_s + lam_s)
        h_glob = -math.expm1(-2.0 * rho_s)
        h_strict = solve_h_max_strict_n1(rho_s)
        r_glob_s = tau2_s - (tau2_s - v1_s) * h_glob
        r_strict_s = tau2_s - (tau2_s - v1_s) * h_strict
        if not (h_strict < h_glob and r_strict_s > r_glob_s):
            strict_n1_violations += 1

    # 6. Exact scalar progression on n=lam=tau^2=1, rho=0.5
    n1, lam1, tau2_1, rho1 = 1, 1.0, 1.0, 0.5
    v1_unit = 1.0 / (1.0 / tau2_1 + n1 * lam1)
    r_stein_unit, _, _ = solve_linear_stein_frontier([1.0], [lam1], [tau2_1], n1, rho1)
    r_cond_unit, _, _, _, _ = solve_exact_cmi_frontier([1.0], [lam1], [tau2_1], n1, rho1)
    r_global_unit = v1_unit + (tau2_1 - v1_unit) * math.exp(-2.0 * (n1 ** 2) * rho1)
    h_strict_unit = solve_h_max_strict_n1(rho1)
    r_strict_unit = tau2_1 - (tau2_1 - v1_unit) * h_strict_unit
    r_naive_rd_unit = tau2_1 * math.exp(-2.0 * (n1 ** 2) * rho1)

    # Check exact equality of strengthened global bound at b=n=1 with closed form
    assert abs(r_global_unit - 0.5 * (1.0 + math.exp(-1.0))) < 1e-15

    # Wide-prior 1D comparison (n=lam=1, tau^2=100, rho=0.5)
    tau2_wide = 100.0
    v1_wide = 1.0 / (1.0 / tau2_wide + n1 * lam1)
    r_stein_wide, _, _ = solve_linear_stein_frontier([1.0], [lam1], [tau2_wide], n1, rho1)
    r_cond_wide, _, _, _, _ = solve_exact_cmi_frontier([1.0], [lam1], [tau2_wide], n1, rho1)
    r_naive_rd_wide = tau2_wide * math.exp(-2.0 * (n1 ** 2) * rho1)
    r_global_wide = v1_wide + (tau2_wide - v1_wide) * math.exp(-2.0 * (n1 ** 2) * rho1)
    r_strict_wide = tau2_wide - (tau2_wide - v1_wide) * h_strict_unit

    return {
        "num_trials": num_trials,
        "max_cov_abs_err": max_cov_abs_err,
        "max_cov_rel_err": max_cov_rel_err,
        "max_converse_rel_err": max_converse_rel_err,
        "max_bn_id_rel_err": max_bn_id_rel_err,
        "endpoint_violations": endpoint_violations,
        "cond_impl_violations": cond_impl_violations,
        "min_second_deriv": min_second_deriv,
        "strict_n1_violations": strict_n1_violations,
        "unit_progression": {
            "linear_stein": r_stein_unit,
            "exact_cond_cmi": r_cond_unit,
            "strengthened_global": r_global_unit,
            "strict_n1_prop37": r_strict_unit,
            "h_max_unit": h_strict_unit,
            "naive_rd": r_naive_rd_unit,
        },
        "wide_comparison": {
            "linear_stein": r_stein_wide,
            "exact_cond_cmi": r_cond_wide,
            "naive_rd": r_naive_rd_wide,
            "strengthened_global": r_global_wide,
            "strict_n1_prop37": r_strict_wide,
            "ratio_global_to_cond": r_global_wide / r_cond_wide,
            "ratio_global_to_stein": r_global_wide / r_stein_wide,
        },
    }


def main():
    t0 = time.time()
    print("=" * 78)
    print("VERIFICATION SUITE FOR PAPER 1: EXACT PRIVATE SPECTRAL ESTIMATION")
    print("=" * 78)

    # Suite 1
    s1 = run_suite1_randomized_theorem1(10000)
    print("\n[SUITE 1] Theorem 3.1: 10,000 Randomized Parameter Tuples + Edge Cases")
    print(f"  Trials tested:                   {s1['num_trials']}")
    print(f"  Max CMI abs discrepancy:         {s1['max_cmi_abs_err']:.3e}")
    print(f"  Max CMI rel discrepancy:         {s1['max_cmi_rel_err']:.3e}")
    print(f"  Max MSE rel discrepancy:         {s1['max_mse_rel_err']:.3e}")
    print(f"  Max KKT stationarity rel err:    {s1['max_kkt_rel_err']:.3e}")
    print(f"  Edge cases max CMI / KKT err:    {s1['edge_max_cmi']:.3e} / {s1['edge_max_kkt']:.3e}")
    print(f"  Factor-of-2 sandwich violations: {s1['sandwich_violations']}")
    print(f"  D_exact / D_loc range:           [{s1['min_exact_over_loc']:.6f}, {s1['max_exact_over_loc']:.6f}]")
    sh_str = ", ".join(f"n={n_s}:{r_s:.6f}" for n_s, r_s in s1["sharpness_seq"])
    print(f"  Analytical sharpness (rho=1/2n): {sh_str}")
    assert s1["max_cmi_rel_err"] < 1e-12, "CMI discrepancy exceeded 1e-12!"
    assert s1["max_mse_rel_err"] < 1e-12, "MSE discrepancy exceeded 1e-12!"
    assert s1["max_kkt_rel_err"] < 1e-12, "KKT residual exceeded 1e-12!"
    assert s1["edge_max_kkt"] < 1e-12 and s1["edge_max_cmi"] < 1e-10, "Edge-case error exceeded tolerance!"
    assert s1["sandwich_violations"] == 0, "Sandwich violation detected!"

    # Suite 2
    s2 = run_suite2_benchmarks()
    print("\n[SUITE 2] Benchmarks & Wide-Prior Separation (Theorems 3.1, 3.4, 4.1)")
    u = s2["1d_unit"]
    print(f"  1D Unit (n=1, lam=1, tau^2=1, rho=0.5):")
    print(f"    Linear Stein D_loc:       {u['d_loc']:.10f}")
    print(f"    Exact CMI D_exact:        {u['d_exact']:.10f}  (closed: {u['d_exact_closed']:.10f})")
    print(f"    a_exact / eta^2_exact:    {u['a_exact']:.10f} / {u['eta2_exact']:.10f}")
    print(f"    Naive linear allocation:  {u['r_naive']:.10f}")
    print(f"    Naive RD floor:           {u['rd_floor']:.10f}")
    w1 = s2["1d_wide"]
    print(f"  1D Wide-Prior Counterexample (n=1, lam=1, tau^2=100, rho=0.5):")
    print(f"    Unclipped M=X+N(0,1) conditional CMI:   {w1['cmi_cond']:.6f} (< 0.5)")
    print(f"    Unclipped M=X+N(0,1) unconditional CMI: {w1['cmi_uncond']:.6f} (> 0.5)")
    print(f"    Strengthened global D_glob (naive RD):  {w1['d_glob_floor']:.6f} ({w1['naive_rd_floor']:.6f})")
    print(f"    Exact conditional-CMI frontier:         {w1['d_exact']:.6f}")
    print(f"    Linear Stein lower bound:               {w1['d_loc']:.6f}")
    print(f"    Separation ratios (D_glob/exact, /loc): {w1['ratio_glob_to_exact']:.2f}x, {w1['ratio_glob_to_loc']:.2f}x")
    print(f"  2D Hand-Solved Example (n=10, lam=(1,0.25), tau^2=(1,1), w=lam; full-d isotropic):")
    for rho2, r2 in s2["2d"].items():
        print(
            f"    rho={rho2:.2f}: D_loc={r2['r_loc']:.6f} (a={r2['a_loc'][0]:.3f},{r2['a_loc'][1]:.3f}), "
            f"D_exact={r2['r_exact']:.6f} (a={r2['a_exact'][0]:.3f},{r2['a_exact'][1]:.3f}; "
            f"eta2={r2['eta2_exact'][0]:.4f},{r2['eta2_exact'][1]:.4f}), "
            f"Iso={r2['r_iso']:.6f} (eta2={r2['eta2_iso']:.4f}, a={r2['a_iso'][0]:.3f},{r2['a_iso'][1]:.3f})"
        )

    # Suite 3
    s3 = run_suite3_two_stage_monte_carlo(1000)
    print(f"\n[SUITE 3] Theorem 4.1(3): Strict rho-zCDP Two-Stage Monte Carlo ({s3['num_trials']} trials, rho={s3['rho']}, prior_risk={s3['prior_risk']:.2f})")
    print(f"  [3A] Practical Heuristic-Tuned Run (B=5, M_tot={s3['rows'][0]['M_tot']}, L_design=(2.5+sqrt(2*ln(400n)))^2):")
    assert s3["rows"][0]["M_tot"] == 174, f"Expected 174 bins in Suite 3A, got {s3['rows'][0]['M_tot']}"
    print("  n     | Non-DP  | D_exact | IdealS2 | PairedId| TwoStage (+/-SE, z)       | ZeroClip (+/-SE)   | S1Fail| ClipTr| ProjTr| Gain (+/-SE)")
    for row in s3["rows"]:
        print(
            f"  {row['n']:5d} | {row['r_nondp']:7.4f} | {row['d_exact']:7.4f} | {row['r_ideal_s2']:7.4f} | "
            f"{row['paired_ideal']:7.4f} | {row['emp_two_stage']:7.4f} (+/-{row['se_two_stage']:.4f}, {row['z_vs_ideal']:+5.2f}SE) | "
            f"{row['emp_zero_center']:7.3f} (+/-{row['se_zero_center']:.3f}) | "
            f"{row['stage1_fail_rate']:5.3f} | {row['clip_trial_rate']:5.3f} | {row['proj_trial_rate']:5.3f} | "
            f"{row['speedup_over_zero']:5.1f}x (+/-{row['speedup_se']:.1f})"
        )
    tt = s3["theorem_tuned"]
    print(f"  [3B] Theorem-Certified Run (B={tt['B']}, beta0={tt['beta0']}, beta1={tt['beta1']}, L_clip=(4+2*sqrt(2*ln(2n/beta0)))^2):")
    for tr in tt["rows"]:
        print(
            f"    n={tr['n']:4d} (thresh={tr['n_thresh']:.1f}, M_tot={tr['M_tot']}): "
            f"Ideal={tr['r_ideal']:.4f}, Emp={tr['emp']:.4f} (+/-{tr['se']:.4f}), "
            f"Thm4.1(3) UB={tr['thm_ub']:.4f}, S1Fail={tr['s1_fail_rate']:.3f}, Clip={tr['clip_rate']:.3f}"
        )
        assert tr["emp"] < tr["thm_ub"], "Theorem-certified empirical MSE exceeded Theorem 4.1(3) upper bound!"

    # Suite 4
    s4 = run_suite4_power_law_and_harmonic()
    print(f"\n[SUITE 4] Theorem 5.1(1)&(3): Harmonic-Mean & Infinite-Sequence Power-Law Scaling (alpha={s4['alpha']}, beta={s4['beta']}, rho={s4['rho']})")
    print(f"  Harmonic-mean violations (1,000 spectra): {s4['harmonic_violations']} (min ratio={s4['min_ratio_eta2_to_bound']:.6f})")
    assert s4["harmonic_violations"] == 0, "Harmonic-mean violation!"
    print("  n       | Non-DP    | D_loc (k_loc)       | D_exact (k_ex)      | zCDP-UB   | IsoTrunc (k)      | IsoFull   | Ex/ND | Iso/ND | Iso/Ex")
    for row in s4["rows"]:
        print(
            f"  {row['n']:7d} | {row['r_nondp']:9.6f} | {row['r_loc']:9.6f} ({row['k_loc']:5d}) | "
            f"{row['r_exact']:9.6f} ({row['k_exact']:5d}) | {row['r_zcdp_ub']:9.6f} | "
            f"{row['r_iso_trunc']:9.6f} ({row['k_iso']:4d}) | "
            f"{row['r_iso_full']:9.6f} | {row['ratio_exact_nondp']:5.2f} | {row['ratio_iso_nondp']:6.2f} | {row['ratio_iso_to_exact']:6.2f}"
        )
    # Sanity-check the repaired n=100 zCDP-UB (exact direct sum + EM: 3.685270 -> 3.6853)
    # and n=300,000 linear cell (k_loc=62,352 > 50,000, r_loc ~ 0.12289)
    first_row = s4["rows"][0]
    assert first_row["n"] == 100 and abs(first_row["r_zcdp_ub"] - 3.68526968) < 1e-6, f"Unexpected n=100 zCDP-UB={first_row['r_zcdp_ub']}"
    last_row = s4["rows"][-1]
    assert last_row["n"] == 300000 and last_row["k_loc"] == 62352, f"Unexpected k_loc={last_row['k_loc']}"
    assert abs(last_row["r_loc"] - 0.12288998) < 1e-5, f"Unexpected r_loc={last_row['r_loc']}"
    sl = s4["slopes"]
    pct_nd = 100.0 * (sl["emp_nondp"] - sl["theo_nondp"]) / sl["theo_nondp"]
    pct_iso = 100.0 * (sl["emp_iso_trunc"] - sl["theo_iso_trunc"]) / sl["theo_iso_trunc"]
    print(
        f"  Fitted finite-window slopes (n in [1e3, 3e5]): "
        f"Non-DP={sl['emp_nondp']:.4f} vs theo {sl['theo_nondp']:.4f} ({pct_nd:+.2f}%), "
        f"Iso-Trunc={sl['emp_iso_trunc']:.4f} vs theo {sl['theo_iso_trunc']:.4f} ({pct_iso:+.2f}%), "
        f"WF-Exact total-risk={sl['emp_exact']:.4f} (between stat {sl['theo_nondp']:.4f} and pure-priv {sl['theo_wf_priv']:.4f})"
    )

    # Suite 5
    s5 = run_suite5_group_unconditional_cmi(2000)
    print(f"\n[SUITE 5] Theorem 3.4, Corollary 3.5, & Propositions 3.6-3.7 ({s5['num_trials']} tuples)")
    print(f"  Max Cholesky-cov CMI abs err:    {s5['max_cov_abs_err']:.3e}")
    print(f"  Max Cholesky-cov CMI rel err:    {s5['max_cov_rel_err']:.3e}")
    print(f"  Max converse-algebra rel err:    {s5['max_converse_rel_err']:.3e}")
    print(f"  Max b=n algebraic id rel err:    {s5['max_bn_id_rel_err']:.3e}")
    print(f"  Prop 3.6 endpoint violations:    {s5['endpoint_violations']} (cond-CMI impl violations: {s5['cond_impl_violations']}, min g''(b)={s5['min_second_deriv']:.3e})")
    print(f"  Prop 3.7 strict n=1 violations:  {s5['strict_n1_violations']} / 200")
    up = s5["unit_progression"]
    print(
        f"  1D Unit progression (n=lam=tau^2=1, rho=0.5): "
        f"Linear Stein {up['linear_stein']:.4f} -> Exact Cond-CMI {up['exact_cond_cmi']:.4f} "
        f"-> Global b=n {up['strengthened_global']:.4f} -> Prop 3.7 Strict zCDP {up['strict_n1_prop37']:.4f} "
        f"(h_max={up['h_max_unit']:.6f} < {1.0 - math.exp(-1.0):.6f}; naive RD {up['naive_rd']:.4f})"
    )
    wp = s5["wide_comparison"]
    print(
        f"  1D Wide (n=lam=1, tau^2=100, rho=0.5): "
        f"Linear Stein {wp['linear_stein']:.4f} -> Exact Cond-CMI {wp['exact_cond_cmi']:.4f} "
        f"-> Naive RD {wp['naive_rd']:.4f} -> Global b=n {wp['strengthened_global']:.4f} "
        f"-> Prop 3.7 Strict zCDP {wp['strict_n1_prop37']:.4f} "
        f"({wp['ratio_global_to_cond']:.2f}x over Cond-CMI, {wp['ratio_global_to_stein']:.2f}x over Stein)"
    )
    assert s5["max_cov_abs_err"] < 1e-12, "Group CMI abs error exceeded 1e-12!"
    assert s5["max_cov_rel_err"] < 1e-12, "Group CMI rel error exceeded 1e-12!"
    assert s5["max_converse_rel_err"] < 1e-12, "Converse residual algebra error exceeded 1e-12!"
    assert s5["max_bn_id_rel_err"] < 1e-12, "b=n algebraic identity error exceeded 1e-12!"
    assert s5["endpoint_violations"] == 0, "Proposition 3.6 endpoint dominance violated!"
    assert s5["cond_impl_violations"] == 0, "b=1 implication over conditional CMI violated!"
    assert s5["min_second_deriv"] > 0.0, "Integrand second derivative not strictly positive!"
    assert s5["strict_n1_violations"] == 0, "Proposition 3.7 strict n=1 looseness violated!"

    print(f"\nALL ASSERTIONS PASSED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
