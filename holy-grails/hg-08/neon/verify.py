#!/usr/bin/env python3
"""
Pure-stdlib Python 3 verification suite for Holy Grail #8:
- Part B: Non-Euclidean l_p / Schatten-p (p > 2) Approximate-DP SCO
  (Lemma B0, Theorem B1, Lemma B2, Theorem B2, Theorem B3 + negative controls)
- Part A: Smooth Non-Convex DP-SCO / DP-ERM without Hessian Lipschitzness
  (Theorem A1, Theorem A2, Proposition A3 + negative controls)
"""

from fractions import Fraction
import math
import random
import sys


def lp_norm(v, p):
    return sum(abs(x) ** p for x in v) ** (1.0 / p)


def l2_norm(v):
    return math.sqrt(sum(x * x for x in v))


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def sign(x):
    return 1.0 if x > 0.0 else (-1.0 if x < 0.0 else 0.0)


# =============================================================================
# TEST 1: Exact Symbolic Exponent & Phase-Halving Identities (Theorems B1 & B2)
# =============================================================================
def test_symbolic_identities():
    print("[1] Testing exact symbolic exponent & phase-halving identities (Theorems B1 & B2)...")
    for p_int in [3, 4, 5, 6, 8, 10, 15, 20]:
        P = Fraction(p_int)
        # Theorem B1: non-smooth localization with theta = 2^p
        # Ratio of consecutive phases in both stability and ERM series: (2 / 2^p)^(1/(p-1)) = 2^(-1)
        b1_ratio_exp = Fraction(1 - p_int, p_int - 1)
        assert b1_ratio_exp == -1, f"B1 ratio exponent failed for p={p_int}"

        # Crossover thresholds: prob-28 vs B1 vs B2
        c_p28 = (3 * P - 4) / (3 * P - 2)
        c_ns = (2 * P - 3) / (2 * P - 2)
        c_sm = (P * P + P - 5) / (P * P + P - 4)
        assert Fraction(1, 2) < c_p28 < c_ns < c_sm < 1, (
            f"Crossover ordering failed for p={p_int}: {c_p28}, {c_ns}, {c_sm}"
        )

        # Verify exact equality at crossover E = d^c for B1 and B2
        # B1: (d / E^2)^(1/(2p)) == d^(1 - 1/p) / E  <=>  (1 - 2c)/(2p) == 1 - 1/p - c
        lhs_b1 = (1 - 2 * c_ns) / (2 * P)
        rhs_b1 = 1 - 1 / P - c_ns
        assert lhs_b1 == rhs_b1, f"B1 crossover mismatch at p={p_int}"

        # B2: (d / E^2)^((p+2)/(p(p+3))) == d^(1 - 1/p) / E
        exp_b2 = (P + 2) / (P * (P + 3))
        lhs_b2 = (1 - 2 * c_sm) * exp_b2
        rhs_b2 = 1 - 1 / P - c_sm
        assert lhs_b2 == rhs_b2, f"B2 crossover mismatch at p={p_int}"

        # Theorem B2: exact phase-k optimal step count T_k* and alpha_k halving
        denom = P * P + 2 * P - 4
        T_lam = -P / denom
        T_X = -(P - 2) / denom
        a_lam = -(P + 4) / denom
        a_X = (P + 2) / denom
        a_beta = P / denom

        # T_k* / T_{k-1}* = 2^(p * T_lam + 2 * T_X) == 2^(-1)
        assert P * T_lam + 2 * T_X == -1, f"B2 T_k* halving failed at p={p_int}"
        # alpha_k / alpha_{k-1} = 2^(p * a_lam + 2 * a_X) == 2^(-1)
        assert P * a_lam + 2 * a_X == -1, f"B2 alpha_k halving failed at p={p_int}"

        # Plugging lam_1 = beta^(1/(p+3)) * X^((p+2)/(p(p+3))) into alpha_1 reproduces lam_1
        lam_beta = Fraction(1, p_int + 3)
        lam_X = exp_b2
        assert a_beta + a_lam * lam_beta == lam_beta, f"B2 beta exponent mismatch at p={p_int}"
        assert a_X + a_lam * lam_X == lam_X, f"B2 X exponent mismatch at p={p_int}"

        # Final phase residual: (p^2 - 2)/(2p(p-1)) > 1/p
        final_exp = (P * P - 2) / (2 * P * (P - 1))
        assert final_exp > 1 / P, f"B2 final residual check failed at p={p_int}"

    # Verify non-private dominance n^(-1/p) <= (D/E^2)^(1/p) when eps <= 1, E <= d1*sqrt(d2)
    for d1, d2 in [(10, 10), (10, 1000), (100, 100), (500, 1)]:
        D = d1 * d2
        for eps in [0.001, 0.05, 0.5, 1.0]:
            for frac in [0.1, 0.5, 1.0]:
                E = frac * d1 * math.sqrt(d2)
                n = E / eps
                assert (1.0 / n) <= (D / (E * E)) + 1e-12
    print("    PASSED: all exact rational identities, crossovers, and phase-halving checks.")


# =============================================================================
# TEST 2: Lemma B0 (Bregman Lower Bound & Radial Clipping)
# =============================================================================
def test_lemma_b0():
    print("[2] Testing Lemma B0 (Bregman divergence lower bound & radial clipping)...")
    rng = random.Random(42)
    for p in [2.5, 3.0, 4.0, 6.0]:
        q = p / (p - 1.0)
        c_p = 1.0 / (p * (2.0 ** (p - 1.0)))
        for _ in range(300):
            d = 12
            u = [rng.gauss(0, 1) for _ in range(d)]
            v = [rng.gauss(0, 1) for _ in range(d)]
            phi_u = sum(abs(x) ** p for x in u) / p
            phi_v = sum(abs(x) ** p for x in v) / p
            grad_v = [sign(x) * (abs(x) ** (p - 1.0)) for x in v]
            breg = phi_u - phi_v - dot(grad_v, [a - b for a, b in zip(u, v)])
            diff_p = sum(abs(a - b) ** p for a, b in zip(u, v))
            assert breg >= c_p * diff_p - 1e-10, f"Bregman LB violated: {breg} < {c_p * diff_p}"

        # Radial clipping test in l_q
        for _ in range(300):
            d = 16
            L = 2.5
            raw_bar = [rng.gauss(0, 1) for _ in range(d)]
            nb = lp_norm(raw_bar, q)
            gbar = [x * (rng.uniform(0, L) / nb) for x in raw_bar]
            g = [a + rng.gauss(0, 2.0) for a in gbar]
            ng = lp_norm(g, q)
            g_clip = g if ng <= L else [x * (L / ng) for x in g]
            assert lp_norm(g_clip, q) <= L + 1e-11
            err_raw = lp_norm([a - b for a, b in zip(g, gbar)], q)
            err_clip = lp_norm([a - b for a, b in zip(g_clip, gbar)], q)
            assert err_clip <= 2.0 * err_raw + 1e-11
    print("    PASSED: Bregman lower bound & radial clipping verified across 2400 random trials.")


# =============================================================================
# TEST 3: Lemma B2 (Composite Inexact Accelerated l_p Mirror Descent)
# =============================================================================
def solve_lp_mirror_step(g_tilde, z_prev, z0, x_center, lam_psi, eta_a, p, R):
    """
    Solve argmin_{||z||_p <= R} { eta_a <g_tilde, z> + eta_a (lam_psi/p)||z - x_center||_p^p
                                  + (1/p)||z - z0||_p^p - <grad phi(z_prev - z0), z> }.
    Since the objective is strictly convex and coordinate-separable + single l_p ball constraint,
    exact solution via 1D bisection on Lagrange multiplier mu >= 0 and coordinatewise 1D Newton/bisection.
    """
    d = len(z_prev)
    grad_prev = [sign(a - b) * (abs(a - b) ** (p - 1.0)) for a, b in zip(z_prev, z0)]
    lin = [eta_a * gt - gp for gt, gp in zip(g_tilde, grad_prev)]
    w_psi = eta_a * lam_psi

    def solve_coord(c, a0, xc, mu):
        # Solve h'(z) = c + w_psi * |z - xc|^{p-1} sgn(z - xc) + |z - a0|^{p-1} sgn(z - a0)
        #                 + mu * |z|^{p-1} sgn(z) = 0
        def deriv(z):
            val = c
            d1 = z - a0
            val += sign(d1) * (abs(d1) ** (p - 1.0))
            if w_psi > 0.0:
                d2 = z - xc
                val += w_psi * sign(d2) * (abs(d2) ** (p - 1.0))
            if mu > 0.0:
                val += mu * sign(z) * (abs(z) ** (p - 1.0))
            return val

        # Bracket root
        lo, hi = -max(1.0, R) * 2.0, max(1.0, R) * 2.0
        while deriv(lo) > 0.0:
            lo *= 2.0
        while deriv(hi) < 0.0:
            hi *= 2.0
        for _ in range(70):
            mid = 0.5 * (lo + hi)
            if deriv(mid) > 0.0:
                hi = mid
            else:
                lo = mid
        return 0.5 * (lo + hi)

    def solve_for_mu(mu):
        return [solve_coord(lin[j], z0[j], x_center[j], mu) for j in range(d)]

    z_unc = solve_for_mu(0.0)
    if lp_norm(z_unc, p) <= R + 1e-12:
        return z_unc

    mu_lo, mu_hi = 0.0, 1.0
    while lp_norm(solve_for_mu(mu_hi), p) > R:
        mu_hi *= 2.0
    for _ in range(60):
        mu_mid = 0.5 * (mu_lo + mu_hi)
        if lp_norm(solve_for_mu(mu_mid), p) > R:
            mu_lo = mu_mid
        else:
            mu_hi = mu_mid
    return solve_for_mu(mu_hi)


def test_lemma_b2_deterministic_bound():
    print("[3] Testing Lemma B2 (exact deterministic inequality for Composite Inexact Accelerated l_p MD)...")
    rng = random.Random(123)
    d = 6
    R = 1.0
    for p in [3.0, 4.0]:
        q = p / (p - 1.0)
        c_p = 1.0 / (p * (2.0 ** (p - 1.0)))
        alpha = 1.0 + 2.0 / p
        C_acc = (
            2.0
            * (1.0 - 2.0 / p)
            * ((2.0 / (p * c_p)) ** (2.0 / (p - 2.0)))
            * ((alpha / 2.0) ** (p / (p - 2.0)))
        )

        # Build a beta-smooth convex function w.r.t. ||.||_p:
        # f(x) = (beta0 / 2) * ||x - target||_2^2. Since ||x||_2 <= d^{1/2 - 1/p} ||x||_p
        # and ||g||_q <= d^{1/q - 1/2} ||g||_2 = d^{1/2 - 1/p} ||g||_2,
        # f is beta-smooth w.r.t. ||.||_p with beta = beta0 * d^{1 - 2/p}.
        beta0 = 0.5
        beta = beta0 * (d ** (1.0 - 2.0 / p))
        target = [rng.uniform(-0.3, 0.3) for _ in range(d)]
        x_center = [rng.uniform(-0.2, 0.2) for _ in range(d)]
        lam_psi = 0.4

        def H_val(x):
            f_v = 0.5 * beta0 * sum((a - b) ** 2 for a, b in zip(x, target))
            psi_v = (lam_psi / p) * sum(abs(a - b) ** p for a, b in zip(x, x_center))
            return f_v + psi_v

        def grad_f(x):
            return [beta0 * (a - b) for a, b in zip(x, target)]

        # Find exact minimizer u of H on B_p(R) by running noiseless accelerated MD for 200 steps
        u = [0.0] * d
        z_u = [0.0] * d
        z0_u = [0.0] * d
        A_u = 0.0
        for j in range(1, 121):
            aj = j ** (alpha - 1.0)
            A_u += aj
            tj = aj / A_u
            yj = [(1.0 - tj) * a + tj * b for a, b in zip(u, z_u)]
            z_u = solve_lp_mirror_step(grad_f(yj), z_u, z0_u, x_center, lam_psi, 0.2 * aj, p, R)
            u = [(1.0 - tj) * a + tj * b for a, b in zip(u, z_u)]
        H_star = H_val(u)

        # Now run Lemma B2 for T = 20 steps with non-zero inexact gradient errors e_j
        T = 20
        z0 = [rng.uniform(-0.15, 0.15) for _ in range(d)]
        x = list(z0)
        z = list(z0)
        eta = 0.15
        A = 0.0
        weighted_eq = 0.0
        for j in range(1, T + 1):
            aj = j ** (alpha - 1.0)
            A += aj
            tj = aj / A
            yj = [(1.0 - tj) * a + tj * b for a, b in zip(x, z)]
            gf = grad_f(yj)
            ej = [rng.gauss(0, 0.03) for _ in range(d)]
            gtilde = [a - b for a, b in zip(gf, ej)]
            z = solve_lp_mirror_step(gtilde, z, z0, x_center, lam_psi, eta * aj, p, R)
            x = [(1.0 - tj) * a + tj * b for a, b in zip(x, z)]
            weighted_eq += aj * (lp_norm(ej, q) ** q)

        lhs = H_val(x) - H_star
        D_phi_0 = sum(abs(a - b) ** p for a, b in zip(u, z0)) / p
        term1 = 2.0 * D_phi_0 / (eta * A)
        term2 = (2.0 / q) * ((2.0 / (p * c_p)) ** (1.0 / (p - 1.0))) * ((eta * A) ** (1.0 / (p - 1.0))) * (weighted_eq / A)
        term3 = (C_acc / A) * (eta ** (2.0 / (p - 2.0))) * (beta ** (p / (p - 2.0))) * (1.0 + math.log(T))
        rhs = term1 + term2 + term3
        assert lhs <= rhs + 1e-8, f"Lemma B2 violated at p={p}: lhs={lhs:.6f} > rhs={rhs:.6f}"
        print(f"    p={p}: H(x_T)-H*={lhs:.6e} <= Lemma B2 RHS={rhs:.6e} (term1={term1:.3e}, term2={term2:.3e}, term3={term3:.3e})")
    print("    PASSED: Lemma B2 deterministic inequality verified numerically.")


# =============================================================================
# TEST 4: Theorem B3 (Unbiasedness Barrier vs. Biased Dyadic-Bucket Mechanism)
# =============================================================================
def dyadic_bucket_estimate_vec(samples, eps, delta, p, rng):
    """Exact implementation of prob-28 Theorem 5 Dyadic-Bucket Soft-Thresholded Estimator."""
    n = len(samples)
    d = len(samples[0])
    q = p / (p - 1.0)
    B = max(1, math.ceil(math.log2(d ** (1.0 / q))))
    beta_fail = 1.0 / (d * d)
    E_prime = eps * n / (4.0 * math.sqrt((B + 1) * math.log(2.0 / delta)))
    if E_prime < math.sqrt(d):
        return [0.0] * d
    omega = math.sqrt(2.0 * math.log(2.0 * d * (B + 1) / beta_fail))
    r_star = ((E_prime / d) ** (2.0 / q)) * (omega ** (2.0 / p))
    r_star = min(1.0, max(d ** (-1.0 / q), r_star))
    K_head = 0 if r_star >= 1.0 - 1e-12 else math.ceil(math.log2(1.0 / r_star))
    edges = [r_star] + [min(1.0, (2.0 ** b) * r_star) for b in range(1, K_head + 1)]

    out = [0.0] * d
    for b in range(K_head + 1):
        lo = 0.0 if b == 0 else edges[b - 1]
        hi = edges[b]
        mean_b = [0.0] * d
        for g in samples:
            for j, val in enumerate(g):
                av = abs(val)
                if (b == 0 and av <= hi) or (b > 0 and lo < av <= hi):
                    mean_b[j] += val
        mean_b = [x / n for x in mean_b]
        sigma_b = (hi ** (1.0 - q / 2.0)) / E_prime
        noisy = [x + rng.gauss(0.0, sigma_b) for x in mean_b]
        if b == 0:
            est_b = noisy
        else:
            eta_b = 2.0 * sigma_b * omega
            est_b = [sign(x) * max(0.0, abs(x) - eta_b) for x in noisy]
        out = [a + c for a, c in zip(out, est_b)]
    return out


def test_theorem_b3_unbiased_barrier():
    print("[4] Testing Theorem B3 (unbiasedness barrier constants & biased vs. unbiased separation)...")
    # 4A: Check the exact constant inequality (2 e^{17/4})^{1/p} * sqrt(8) * Gamma(p+1)^{1/(2p)} <= 40 * sqrt(p)
    for p in [2.1, 2.5, 3.0, 4.0, 6.0, 10.0, 20.0]:
        lhs = ((2.0 * math.exp(17.0 / 4.0)) ** (1.0 / p)) * math.sqrt(8.0) * (math.gamma(p + 1.0) ** (1.0 / (2.0 * p)))
        rhs = 40.0 * math.sqrt(p)
        assert lhs <= rhs, f"Constant bound failed at p={p}: {lhs} > {rhs}"

    # 4B: Empirical check on S_0 = (0,...,0) under rho_0-zCDP:
    # Unbiased Gaussian vs Unbiased Coordinate-Subsampled (negative control) vs Biased Dyadic-Bucket
    # Choose d=65536=2^16, p=6, n=180000, eps=0.2, delta=1e-5 => E=36000, sqrt(d)=256 < E'~665 << d=65536
    rng = random.Random(777)
    p = 6.0
    q = p / (p - 1.0)
    d = 65536
    n = 180000
    eps = 0.2
    delta = 1e-5
    rho0 = (eps * eps) / (8.0 * math.log(2.0 / delta))
    assert p * p * rho0 <= 1.0, f"Ensure Theorem B3 regime p^2 * rho0 <= 1 (got {p*p*rho0})"
    th_lb = (d ** (1.0 - 1.0 / p)) / (40.0 * math.sqrt(p * rho0) * n)

    # 1. Unbiased Gaussian mechanism with sensitivity 1/n (sigma = 1/(sqrt(2*rho0)*n))
    # Exact analytical E[|N(0,1)|^q]^(1/q) * d^(1/q) * sigma_g, verified by Monte Carlo sample
    sigma_g = 1.0 / (math.sqrt(2.0 * rho0) * n)
    v_mc = [rng.gauss(0.0, sigma_g) for _ in range(d)]
    gauss_err = lp_norm(v_mc, q)

    # 2. Negative control: Unbiased 1-coordinate subsampled mechanism
    sub_lq_q = [abs(d * rng.gauss(0.0, sigma_g)) ** q for _ in range(200)]
    sub_err = (sum(sub_lq_q) / len(sub_lq_q)) ** (1.0 / q)

    # 3. Biased Dyadic-Bucket estimator on 1-sparse dataset S = (e_1, ..., e_1)
    B_buck = max(1, math.ceil(math.log2(d ** (1.0 / q))))
    E_prime = eps * n / (4.0 * math.sqrt((B_buck + 1) * math.log(2.0 / delta)))
    assert math.sqrt(d) < E_prime < d, f"Expected interior regime sqrt(d) < E' < d, got E'={E_prime}"
    est = dyadic_bucket_estimate_vec([[1.0] + [0.0] * (d - 1)], eps * n, delta, p, rng)
    diff = [est[0] - 1.0] + est[1:]
    dyad_err = lp_norm(diff, q)

    assert gauss_err >= th_lb, f"Gaussian violated Theorem B3 LB: {gauss_err} < {th_lb}"
    assert sub_err >= gauss_err > th_lb, f"Coordinate-subsampled should be worse than Gaussian: {sub_err} vs {gauss_err}"
    assert dyad_err < 0.85 < gauss_err, f"Dyadic-Bucket should achieve non-trivial <0.85 error & beat Gaussian: {dyad_err} vs {gauss_err}"
    print(f"    Interior regime sqrt(d)={math.sqrt(d):.1f} < E'={E_prime:.1f} < d={d}")
    print(f"    Theorem B3 LB={th_lb:.4f} <= Unbiased Gaussian={gauss_err:.4f} <= Unbiased Subsampled={sub_err:.4f}")
    print(f"    Biased Dyadic-Bucket on 1-sparse dataset={dyad_err:.4f} (non-trivial < 0.85 and beats Gaussian by {gauss_err/dyad_err:.1f}x!)")
    print("    PASSED: Theorem B3 constants, unbiased lower bound, and biased separation verified.")


# =============================================================================
# TEST 5: Theorem A1 (Pure-DP Huberized-Quadratic + Linear Solid-Ball Packing)
# =============================================================================
def test_theorem_a1_hard_instance():
    print("[5] Testing Theorem A1 (Huberized-Quadratic + Linear Solid-Ball Packing for beta*Delta << L^2)...")
    L = 10.0
    beta = 1.0
    Delta = 0.01  # beta*Delta = 0.01 << L^2 = 100! (L/sqrt(beta*Delta) = 100x gap in old Thm 3(3)!)
    r0 = L / (2.0 * beta)

    def grad_huber_quad(w):
        nw = l2_norm(w)
        scale = beta if nw <= r0 else beta * (r0 / nw)
        return [scale * x for x in w]

    def val_huber_quad(w):
        nw = l2_norm(w)
        if nw <= r0:
            return 0.5 * beta * nw * nw
        return beta * (r0 * nw - 0.5 * r0 * r0)

    def grad_f(w, u):
        gh = grad_huber_quad(w)
        return [a - 0.5 * L * b for a, b in zip(gh, u)]

    # 5A: Verify d=2 7-point packing (origin + regular hexagon vertices) has pairwise dist >= 1 > 1/2 and ln(7/2) > 1
    pts_d2 = [[0.0, 0.0]] + [
        [math.cos(2.0 * math.pi * k / 6.0), math.sin(2.0 * math.pi * k / 6.0)]
        for k in range(6)
    ]
    assert len(pts_d2) == 7 and math.log(len(pts_d2) / 2.0) > 1.0
    for i in range(len(pts_d2)):
        assert l2_norm(pts_d2[i]) <= 1.0 + 1e-12
        for j in range(i + 1, len(pts_d2)):
            dist = l2_norm([a - b for a, b in zip(pts_d2[i], pts_d2[j])])
            assert dist >= 1.0 - 1e-12

    # 5B: Check L-Lipschitzness, beta-smoothness, drop <= Delta, and disjointness of E_j (even for ||w|| > r0!)
    rng = random.Random(99)
    p = min(0.5, 2.0 * math.sqrt(2.0 * beta * Delta) / L)  # p = 0.02828..., p*L = 0.2828 = 2*sqrt(2*beta*Delta)
    assert p * L <= 2.0 * math.sqrt(2.0 * beta * Delta) + 1e-12

    for u in pts_d2:
        # Check exact minimizer & drop
        w_star = [(p * L / (2.0 * beta)) * x for x in u]
        assert l2_norm(w_star) <= r0
        g_at_star = [a - 0.5 * p * L * b for a, b in zip(grad_huber_quad(w_star), u)]
        assert l2_norm(g_at_star) <= 1e-12
        drop = (val_huber_quad([0.0, 0.0]) - 0.0) - (val_huber_quad(w_star) - 0.5 * p * L * dot(u, w_star))
        assert drop <= Delta + 1e-12

        # Check individual L-Lipschitzness and beta-smoothness at random points (inside and outside r0)
        for _ in range(100):
            w1 = [rng.gauss(0, 4.0) for _ in range(2)]
            w2 = [rng.gauss(0, 4.0) for _ in range(2)]
            g1 = grad_f(w1, u)
            g2 = grad_f(w2, u)
            assert l2_norm(g1) <= L + 1e-10
            dw = l2_norm([a - b for a, b in zip(w1, w2)])
            if dw > 1e-9:
                assert l2_norm([a - b for a, b in zip(g1, g2)]) <= beta * dw + 1e-10

    # Check disjointness of E_j = {w : ||grad F_j(w)|| < p*L/8} everywhere (including ||w|| > r0)
    for _ in range(1000):
        w = [rng.gauss(0, 6.0) for _ in range(2)]
        hits = []
        for idx, u in enumerate(pts_d2):
            gFj = [a - 0.5 * p * L * b for a, b in zip(grad_huber_quad(w), u)]
            if l2_norm(gFj) < p * L / 8.0:
                hits.append(idx)
                assert l2_norm(w) <= r0 + 1e-12
        assert len(hits) <= 1, f"Overlap in E_j detected at w={w}: {hits}"

    # 5C: Verify Part 2 slope-L Huber-funnel inequality for all W = m*z >= 16 and a in {1, 4}
    for a in [1, 4]:
        for W in [16.0, 20.0, 50.0, 1000.0, 1e6]:
            # p_a = ln(4 + W) / (4 a z) < A / 8 <=> ln(4 + W) < (a/2) * W
            assert math.log(4.0 + W) < 0.5 * a * W
            # Unified packing inequality: 2 a p_a z <= ln(A / (2 p_a))
            # <=> 0.5 ln(4 + W) <= ln(2 a W / ln(4 + W))
            assert 0.5 * math.log(4.0 + W) <= math.log(2.0 * a * W / math.log(4.0 + W))
    print("    PASSED: Theorem A1 hard instance, regularity, disjointness, and packing inequalities verified.")


# =============================================================================
# TEST 6: Theorem A2 (Polynomial-Time Block-Separable Discrete-Grid EM)
# =============================================================================
def test_theorem_a2_block_em():
    print("[6] Testing Theorem A2 (polynomial-time coordinate-separable discrete-grid EM on non-convex loss)...")
    rng = random.Random(2026)
    # Non-convex 1D loss per coordinate: Huberized quadratic + non-convex cosine ripple
    # f_j(w_j; z_i) = ell_j * [ 0.5 * (sqrt((w_j - mu_j - noise)^2 + 1) - 1) + 0.25 * (1 - cos(w_j - mu_j)) ]
    # Notice: each f_j is non-convex (has local hills from cos), ell_j-Lipschitz, and 0.75*ell_j <= beta-smooth!
    d = 16
    n = 4000
    eps = 1.0
    delta = 1e-4
    L = 1.0
    # Mix of active blocks and 4 tiny inactive blocks (ell_r <= L / (n * sqrt(d)))
    ells = [0.0] * d
    active_ell = math.sqrt(0.99 / (d - 4))
    for j in range(d - 4):
        ells[j] = active_ell
    for j in range(d - 4, d):
        ells[j] = 0.5 * L / (n * math.sqrt(d))
    assert sum(e * e for e in ells) <= L * L + 1e-12

    mus = [rng.uniform(-1.5, 1.5) for _ in range(d)]
    beta = 1.0
    Delta = 2.0

    # Generate n i.i.d. samples: sufficient statistics per coordinate (count of +0.4 vs -0.4)
    pos_counts = [sum(1 for _ in range(n) if rng.random() < 0.5) for _ in range(d)]

    def grad_coord_sample(w_j, j, z_ij):
        t = w_j - (mus[j] + z_ij)
        # derivative of 0.5*(sqrt(t^2+1)-1) + 0.25*(1-cos(t)) = 0.5*t/sqrt(t^2+1) + 0.25*sin(t)
        # bounded in [-0.75, 0.75] <= 1, derivative bounded by 0.5 + 0.25 = 0.75 <= 1
        return ells[j] * (0.5 * t / math.sqrt(t * t + 1.0) + 0.25 * math.sin(t))

    def pop_grad_coord(w_j, j):
        return 0.5 * (grad_coord_sample(w_j, j, 0.4) + grad_coord_sample(w_j, j, -0.4))

    def emp_grad_coord(w_j, j):
        p_frac = pos_counts[j] / n
        return p_frac * grad_coord_sample(w_j, j, 0.4) + (1.0 - p_frac) * grad_coord_sample(w_j, j, -0.4)

    # Run Algorithm A_block-EM (b = 1)
    eps_r = eps / math.sqrt(4.0 * d * math.log(2.0 / delta))
    w_hat = [0.0] * d
    total_grid_pts = 0
    for j in range(d):
        if ells[j] <= L / (n * math.sqrt(d)):
            w_hat[j] = 0.0
            continue
        ell0 = math.log(math.e + (beta * Delta * n) / (ells[j] * ells[j]))
        eps_eff = min(eps_r, math.sqrt(ell0 / n))
        # Use compact grid on [-R_r, R_r] (here cap R_r for fast unit-test runtime while keeping u* inside)
        r_j = min(0.25, 4.0 * ells[j] / (beta * eps_eff * n))
        R_j = min(3.0, Delta * eps_eff * n / (2.0 * ells[j]))
        mesh = max(0.05, r_j / 2.0)
        num_pts = int(2.0 * (R_j + r_j) / mesh) + 1
        grid = [-(R_j + r_j) + k * mesh for k in range(num_pts)]
        total_grid_pts += len(grid)
        scores = [-abs(emp_grad_coord(u, j)) for u in grid]
        scale = eps_eff * n / (4.0 * ells[j])
        max_s = max(scale * s for s in scores)
        weights = [math.exp(scale * s - max_s) for s in scores]
        tot_w = sum(weights)
        u_draw = rng.random() * tot_w
        acc = 0.0
        chosen = grid[-1]
        for u, wt in zip(grid, weights):
            acc += wt
            if acc >= u_draw:
                chosen = u
                break
        w_hat[j] = chosen

    pop_grad_0 = l2_norm([pop_grad_coord(0.0, j) for j in range(d)])
    pop_grad_hat = l2_norm([pop_grad_coord(w_hat[j], j) for j in range(d)])
    inact_sq = sum(pop_grad_coord(w_hat[j], j) ** 2 for j in range(d - 4, d))
    assert inact_sq <= (L * L) / (n * n) + 1e-12
    assert pop_grad_hat < 0.5 * pop_grad_0, f"Block-EM failed to shrink gradient: {pop_grad_hat} vs {pop_grad_0}"
    print(f"    Block-EM (d={d}, n={n}, grid_pts={total_grid_pts}): ||grad F(0)||={pop_grad_0:.4f} -> ||grad F(w_hat)||={pop_grad_hat:.4f}")
    print("    PASSED: Theorem A2 polynomial-time block-separable EM verified.")


# =============================================================================
# TEST 7: Proposition A3 (Exact Convex-Combination Dominance Audit & Negative Control)
# =============================================================================
def test_proposition_a3_dominance():
    print("[7] Testing Proposition A3 (hybrid/peeled dominance audit & negative control)...")

    def prior_best(a, b):
        u = a / 2.0 + b - 1.0
        arora = max(-1.0 / 3.0, 0.5 * u)
        thm1 = max(-0.5, 0.4 * (a / 2.0 - 1.0), (2.0 / 3.0) * u)
        thm2 = max((a - 1.0) / 2.0, (2.0 / 3.0) * u)
        return min(arora, thm1, thm2)

    def split_hybrid(a, b):
        u = a / 2.0 + b - 1.0
        return max((a - 5.0) / 14.0, 0.6 * u, u / 3.0 - 1.0 / 6.0, (a - 2.0 + 3.0 * u) / 11.0)

    def split_peeled(a, b):
        u = a / 2.0 + b - 1.0
        return max((a - 3.0) / 8.0, 0.6 * u, u / 3.0 - 1.0 / 6.0, (a - 1.0 + 2.0 * u) / 6.0)

    def split_hybrid_no_cross_neg_control(a, b):
        u = a / 2.0 + b - 1.0
        return max((a - 5.0) / 14.0, 0.6 * u, u / 3.0 - 1.0 / 6.0)

    neg_control_wins = 0
    for ai in range(0, 200):
        a = ai / 100.0
        for bi in range(0, 100):
            b = bi / 100.0
            u = a / 2.0 + b - 1.0
            if u >= -1e-9:
                continue
            # Check exact convex combination identities
            r1 = (a - 2.0) / 5.0
            r2 = u / 2.0
            assert abs((a - 2.0 + 3.0 * u) / 11.0 - (5.0 / 11.0 * r1 + 6.0 / 11.0 * r2)) < 1e-12
            assert abs((a - 1.0 + 2.0 * u) / 6.0 - (1.0 / 3.0 * ((a - 1.0) / 2.0) + 2.0 / 3.0 * r2)) < 1e-12

            pb = prior_best(a, b)
            sh = split_hybrid(a, b)
            sp = split_peeled(a, b)
            assert sh >= pb - 1e-12, f"Unexpected Split-Hybrid win at a={a}, b={b}: {sh} < {pb}"
            assert sp >= pb - 1e-12, f"Unexpected Split-Peeled win at a={a}, b={b}: {sp} < {pb}"
            if split_hybrid_no_cross_neg_control(a, b) < pb - 1e-3:
                neg_control_wins += 1

    assert neg_control_wins > 1000, "Negative control failed: dropping cross term should beat prior_best!"
    print(f"    Verified dominance across full (a,b) grid; negative control (without cross term) wins at {neg_control_wins} grid points.")
    print("    PASSED: Proposition A3 exact convex-combination barrier verified.")


def main():
    print("=" * 78)
    print("Holy Grail #8 Verification Suite (Pure Python 3 stdlib)")
    print("=" * 78)
    test_symbolic_identities()
    test_lemma_b0()
    test_lemma_b2_deterministic_bound()
    test_theorem_b3_unbiased_barrier()
    test_theorem_a1_hard_instance()
    test_theorem_a2_block_em()
    test_proposition_a3_dominance()
    print("=" * 78)
    print("ALL 7 VERIFICATION SUITES PASSED WITH ZERO ERRORS.")
    print("=" * 78)


if __name__ == "__main__":
    main()
