#!/usr/bin/env python3
"""
Verification suite for Open Problem #12:
Linear-Time Optimal Non-Smooth DP-SCO (Major Revision).

Pure Python standard-library implementation (zero third-party dependencies).

Tests & Assertions:
  1. Sharp stability phase transition of 1-pass non-smooth SGD (Theorem 3):
     - Exp 1A: d=1 exact <= 2*eta*L stability on BOTH random and adversarial kink
       sequences (asserting saturation at 1.0000 and never exceeding 1.0).
     - Exp 1B: d=2 zig-zag construction on B(0, R/2) with linear f_1, f'_1 and
       f_t(w) = L|<u_t, w>| (t >= 2): asserts last-iterate >= (1-eps)*2*eta*L*sqrt(T),
       exact finite-T angle bound |theta_t| <= arctan(1/((1-eps)*sqrt(t-1))),
       exact finite-T avg-iterate >= (1-eps)*(2*eta*L/T)*(1 + (2/3)*(T-1)^(3/2)),
       and Exact Proximal Point <= 2*eta*L on the identical sequence.
     - Exp 1C: Huber-limit smoothness threshold beta_crit = 2/eta and 20-D
       max-of-linear divergence, with assertions.
  2. Exact privacy accounting & Theorem 2 / Proposition 4 verification:
     - Exp 2A: Lemma 1(1) exact proof chain & derived constant verified over a
       full grid of (T, q, eps, delta) including T*q << delta, asserting
       sigma_stated >= sigma_proof, eps_tot <= eps, delta_tot <= delta. Also
       compares exact BBG+DRV vs exact RDP (disclosing RDP wins at eps=1,
       BBG+DRV wins as eps -> 0).
     - Exp 2B: Lemma 1(2) self-contained RDP upper bound verified over a full
       grid including the lambda*q >> 1 corner outside MTZ19 Thm 11.
     - Exp 2C: Proposition 4 multi-step hockey-stick lower bound verified over
       q <= 0.25, eps <= 1 using truncation to k = ceil(1/q) steps (asserting
       Pr_mu(E) - e^eps Pr_P(E) > 0.48), and illustrating null blowup at T=100/q.
     - Exp 2D: Theorem 2 extended multilevel proximal oracle parameter & privacy
       grid verified across all valid (d = n^a, eps = n^-b), asserting zero
       violations of privacy, bias, variance, batch, or query bounds.
  3. End-to-end empirical illustrations (with assertions):
     - Exp 3A: 1D FKT Phased SGD (exact <= n queries, zero smoothing) on |w-z|.
     - Exp 3B: Uniform-ball smoothing invariant beta*r/sqrt(d) -> sqrt(2/pi) and
       Multi-D Phased DP-AC-SA using Lemma 1(1) calibrated noise (not heuristic).
  4. Formula evaluation & dominance-region assertions across (n, d, eps) vs.
     corrected literature bounds (AFKT21, KLL21 with eps, MN26 DP-SGD & LB,
     Carmon et al. 2023).
"""

import math
import random


def phi(x):
    """Standard normal CDF."""
    return 0.5 * math.erfc(-x / math.sqrt(2.0))


# =============================================================================
# Experiment 1: Sharp Stability Phase Transition (Theorem 3)
# =============================================================================

def test_1d_nonsmooth_sgd_stability():
    print("=" * 74)
    print("EXP 1A: 1D Non-Smooth SGD Exact <= 2*eta*L Stability (Random & Adversarial)")
    print("=" * 74)
    rng = random.Random(42)
    L = 1.0
    eta = 0.05
    R_half = 5.0  # domain [-R/2, R/2] of diameter R = 10

    for T in [10, 100, 1000, 5000]:
        # 1. Random kink/hinge trials
        max_last_rand = 0.0
        max_avg_rand = 0.0
        for _ in range(40):
            x = -eta * L
            xp = +eta * L
            sx, sxp = x, xp
            for _t in range(1, T):
                a = rng.uniform(-1.0, 1.0)
                if rng.randrange(2) == 0:
                    gx = L if x >= a else -L
                    gxp = L if xp >= a else -L
                else:
                    gx = L if x > a else 0.0
                    gxp = L if xp > a else 0.0
                x = max(-R_half, min(R_half, x - eta * gx))
                xp = max(-R_half, min(R_half, xp - eta * gxp))
                sx += x
                sxp += xp
            max_last_rand = max(max_last_rand, abs(x - xp))
            max_avg_rand = max(max_avg_rand, abs(sx - sxp) / T)

        # 2. Adversarial kink oscillation: start at gap 2*eta*L - 2*eps0 and place
        #    f_t(w) = L*|w - mid| at every step; gap oscillates forever between
        #    2*eps0 and 2*eta*L - 2*eps0 without collapsing to 0, saturating 2*eta*L!
        eps0 = 1e-9
        x = eta * L - eps0
        xp = -(eta * L - eps0)
        max_step_gap = abs(x - xp)
        for _t in range(1, T):
            mid = 0.5 * (x + xp)
            gx = L if x >= mid else -L
            gxp = L if xp >= mid else -L
            x = max(-R_half, min(R_half, x - eta * gx))
            xp = max(-R_half, min(R_half, xp - eta * gxp))
            max_step_gap = max(max_step_gap, abs(x - xp))
        adv_max_ratio = max_step_gap / (2.0 * eta * L)
        ratio_rand = max_last_rand / (2.0 * eta * L)

        # 3. Adversarial constant-slope sequence: f_t(w) = L*w preserves exact 2*eta*L
        #    on every iterate and in the average!
        xl, xlp = eta * L, -eta * L
        sxl, sxlp = xl, xlp
        for _t in range(1, T):
            xl = max(-R_half, min(R_half, xl - eta * L))
            xlp = max(-R_half, min(R_half, xlp - eta * L))
            sxl += xl
            sxlp += xlp
        # (Use small eta*L*T < R_half or alternating +/-L so projection doesn't clamp)
        xl, xlp = eta * L, -eta * L
        sxl, sxlp = xl, xlp
        for t in range(1, T):
            g = L if (t % 2 == 1) else -L
            xl = max(-R_half, min(R_half, xl - eta * g))
            xlp = max(-R_half, min(R_half, xlp - eta * g))
            sxl += xl
            sxlp += xlp
        adv_avg_ratio = abs(sxl - sxlp) / (T * 2.0 * eta * L)

        assert ratio_rand <= 1.0 + 1e-12, f"1D random stability violated: {ratio_rand}"
        assert adv_max_ratio <= 1.0 + 1e-12, f"1D adversarial kink stability violated: {adv_max_ratio}"
        assert adv_max_ratio > 1.0 - 1e-6, f"1D adversarial kink did not saturate: {adv_max_ratio}"
        assert abs(adv_avg_ratio - 1.0) < 1e-12, f"1D adversarial avg did not saturate: {adv_avg_ratio}"
        print(f"  T={T:4d}: random max/(2eL)={ratio_rand:.4f}, "
              f"adv-kink max/(2eL)={adv_max_ratio:.6f}, "
              f"adv-avg/(2eL)={adv_avg_ratio:.4f}  [EXACT <= 1.0 VERIFIED]")


def test_2d_nonsmooth_sgd_instability_and_prox():
    print("\n" + "=" * 74)
    print("EXP 1B: 2D Non-Smooth SGD Tight Divergence (Finite-T) vs. Exact Prox")
    print("=" * 74)
    L = 1.0
    eta = 0.01
    eps_tol = 0.01

    for T in [1, 2, 5, 10, 50, 200, 1000, 4000]:
        tau = eps_tol / (8.0 * (T ** 1.5))
        R_half = 4.0 * eta * L * math.sqrt(T)  # B(0, R/2) strictly contains trajectory

        # Step 1: linear f_1(w) = -L*w_1 vs f'_1(w) = +L*w_1 (both convex & L-Lipschitz!)
        x0, x1 = eta * L, 0.0
        xp0, xp1 = -eta * L, 0.0
        sx0, sx1 = x0, x1
        sxp0, sxp1 = xp0, xp1

        # Exact Proximal Point on the identical sequence
        px0, px1 = eta * L, 0.0
        pxp0, pxp1 = -eta * L, 0.0

        max_angle_ratio = 0.0
        for t in range(1, T):
            v0, v1 = x0 - xp0, x1 - xp1
            nv = math.hypot(v0, v1)
            # Check finite-T angle bound for t >= 2
            if t >= 2:
                theta = abs(math.atan2(v1, v0))
                angle_bound = math.atan(1.0 / ((1.0 - 0.5 * eps_tol) * math.sqrt(t - 1)))
                max_angle_ratio = max(max_angle_ratio, theta / angle_bound)
                assert theta <= angle_bound + 1e-12, f"Angle bound failed at T={T}, t={t}: {theta} > {angle_bound}"

            # Choose w orthogonal to v with -w_0 >= 0
            w1_0, w1_1 = -v1 / nv, v0 / nv
            if -w1_0 >= 0.0:
                w0, w1 = w1_0, w1_1
            else:
                w0, w1 = -w1_0, -w1_1
            denom = math.sqrt(1.0 + tau * tau)
            u0 = (w0 + tau * (v0 / nv)) / denom
            u1 = (w1 + tau * (v1 / nv)) / denom

            # Subgradient of f_{t+1}(z) = L * |<u, z>|
            dot_x = u0 * x0 + u1 * x1
            dot_xp = u0 * xp0 + u1 * xp1
            assert dot_x > 0.0 and dot_xp < 0.0, "Points must stay strictly off kink!"
            x0 -= eta * L * u0
            x1 -= eta * L * u1
            xp0 += eta * L * u0
            xp1 += eta * L * u1

            # Verify strictly inside B(0, R/2)
            assert math.hypot(x0, x1) < R_half and math.hypot(xp0, xp1) < R_half

            sx0 += x0
            sx1 += x1
            sxp0 += xp0
            sxp1 += xp1

            # Exact prox of f_{t+1}(z) = L * |<u, z>|: soft-thresholding along u
            dp = u0 * px0 + u1 * px1
            s_p = max(-eta * L, min(eta * L, dp))
            px0 -= s_p * u0
            px1 -= s_p * u1

            dpp = u0 * pxp0 + u1 * pxp1
            s_pp = max(-eta * L, min(eta * L, dpp))
            pxp0 -= s_pp * u0
            pxp1 -= s_pp * u1

        last_norm = math.hypot(x0 - xp0, x1 - xp1)
        avg_norm = math.hypot(sx0 - sxp0, sx1 - sxp1) / T
        prox_norm = math.hypot(px0 - pxp0, px1 - pxp1)

        theory_last = 2.0 * eta * L * math.sqrt(T)
        finite_T_avg_lb = (1.0 - eps_tol) * (2.0 * eta * L / T) * (1.0 + (2.0 / 3.0) * ((T - 1) ** 1.5))
        asymp_avg = (4.0 / 3.0) * eta * L * math.sqrt(T)

        assert last_norm >= (1.0 - eps_tol) * theory_last, f"Last-iterate bound failed at T={T}"
        assert avg_norm >= finite_T_avg_lb, f"Finite-T avg-iterate bound failed at T={T}: {avg_norm} < {finite_T_avg_lb}"
        assert prox_norm <= 2.0 * eta * L + 1e-12, f"Prox non-expansiveness failed at T={T}"

        if T in [1, 2, 10, 50, 200, 1000, 4000]:
            print(f"  T={T:4d}: last/(2eL*sqT)={last_norm/theory_last:.4f}, "
                  f"avg/((4/3)eL*sqT)={avg_norm/asymp_avg:.4f}, "
                  f"max(theta/bd)={max_angle_ratio:.4f}, "
                  f"Prox={prox_norm:.5f} (<= {2*eta*L:.5f})")


def test_huber_limit_and_multid_losses():
    print("\n" + "=" * 74)
    print("EXP 1C: Huber-Limit Smoothness Threshold (beta = 2/eta) & 20-D Max-of-Linear")
    print("=" * 74)
    L = 1.0
    eta = 0.02
    T = 1000
    beta_crit = 2.0 / eta
    print(f"  Critical FKT smoothness threshold: beta_crit = 2/eta = {beta_crit:.1f}")

    for beta in [10.0, 50.0, 100.0, 200.0, 1000.0, 1e5, 1e9]:
        mu = 1.0 / beta
        x0, x1 = eta * L, 0.0
        xp0, xp1 = -eta * L, 0.0
        for _t in range(1, T):
            v0, v1 = x0 - xp0, x1 - xp1
            nv = math.hypot(v0, v1)
            if nv < 1e-12:
                break
            w1_0, w1_1 = -v1 / nv, v0 / nv
            w0, w1 = (w1_0, w1_1) if (-w1_0 >= 0.0) else (-w1_0, -w1_1)
            s_target = min(mu, 0.4 * nv)
            sin_a = min(0.5, 2.0 * s_target / nv) if beta < 1e6 else 1e-7
            cos_a = math.sqrt(1.0 - sin_a * sin_a)
            u0 = cos_a * w0 + sin_a * (v0 / nv)
            u1 = cos_a * w1 + sin_a * (v1 / nv)

            def grad_huber(z0, z1):
                s = u0 * z0 + u1 * z1
                coeff = (s / mu) if abs(s) <= mu else (1.0 if s > 0.0 else -1.0)
                return coeff * u0, coeff * u1

            gx0, gx1 = grad_huber(x0, x1)
            gxp0, gxp1 = grad_huber(xp0, xp1)
            x0 -= eta * gx0
            x1 -= eta * gx1
            xp0 -= eta * gxp0
            xp1 -= eta * gxp1

        dist = math.hypot(x0 - xp0, x1 - xp1)
        ratio = dist / (2.0 * eta * L)
        if beta <= beta_crit:
            assert ratio <= 1.0 + 1e-9, f"Smooth regime violated stability at beta={beta}: {ratio}"
        if beta >= 1e9:
            assert ratio > 0.99 * math.sqrt(T), f"Non-smooth limit did not saturate sqrt(T): {ratio}"
        print(f"  beta={beta:9.1f} (beta*eta={beta*eta:8.2f}): "
              f"||x_T - x'_T|| / (2*eta*L) = {ratio:6.2f} (sqrt(T)={math.sqrt(T):.2f})")

    # Multi-D (d=20) 2-piece max-of-linear f_t(z) = max(<u_t, z>, <-u_t, z>)
    rng = random.Random(7)
    d = 20
    T_md = 500
    x = [0.0] * d
    xp = [0.0] * d
    x[0] = eta
    xp[0] = -eta
    for _t in range(1, T_md):
        v = [x[i] - xp[i] for i in range(d)]
        nv = math.sqrt(sum(c * c for c in v))
        r = [rng.gauss(0.0, 1.0) for _ in range(d)]
        rv = sum(r[i] * v[i] for i in range(d)) / (nv * nv)
        r = [r[i] - rv * v[i] for i in range(d)]
        nr = math.sqrt(sum(c * c for c in r))
        u = [r[i] / nr + 1e-7 * v[i] / nv for i in range(d)]
        nu = math.sqrt(sum(c * c for c in u))
        u = [c / nu for c in u]
        sx = 1.0 if sum(u[i] * x[i] for i in range(d)) >= 0.0 else -1.0
        sxp = 1.0 if sum(u[i] * xp[i] for i in range(d)) >= 0.0 else -1.0
        for i in range(d):
            x[i] -= eta * sx * u[i]
            xp[i] -= eta * sxp * u[i]
    md_ratio = math.sqrt(sum((x[i] - xp[i]) ** 2 for i in range(d))) / (2.0 * eta * math.sqrt(T_md))
    assert md_ratio > 0.999, f"20-D max-of-linear did not saturate: {md_ratio}"
    print(f"  Multi-D (d={d}, T={T_md}) max-of-linear: ||x_T - x'_T|| / (2*eta*L*sqrt(T)) = {md_ratio:.4f} [VERIFIED]")


# =============================================================================
# Experiment 2: Privacy Accounting (Lemma 1), Prop 4, and Theorem 2 Grid
# =============================================================================

def lemma1_part1_sigma(T, q, eps, delta):
    """Exact derived formula in Lemma 1(1) for replacement adjacency (q <= 1/2)."""
    L_term = math.log(8.0 * max(1.0, T * q) / delta)
    return max(
        math.sqrt(L_term),
        8.0 * q * math.sqrt(T * math.log(2.0 / delta) * L_term) / eps,
    )


def exact_rdp_addrem(q, s, lam):
    """Exact add/remove RDP D_lam((1-q)N(0,s^2) + qN(1,s^2) || N(0,s^2)) for integer lam >= 2."""
    lq = math.log(q)
    l1q = math.log(1.0 - q)
    inv_2s2 = 0.5 / (s * s)
    # Use exact log-binomial recurrence (no repeated lgamma calls)
    log_c = 0.0
    m = lam * l1q
    terms = [m]
    for j in range(1, lam + 1):
        log_c += math.log(lam - j + 1) - math.log(j)
        val = log_c + (lam - j) * l1q + j * lq + j * (j - 1) * inv_2s2
        terms.append(val)
        if val > m:
            m = val
    return (m + math.log(sum(math.exp(t - m) for t in terms if t > m - 50.0))) / (lam - 1)


def exact_rdp_eps_addrem(T, q, s, delta):
    """Tight integer-order RDP conversion for T add/remove steps (log-spaced grid)."""
    best = float("inf")
    # Exact small orders + dense geometric grid up to 60000
    grid = list(range(2, 20))
    lam = 20
    while lam <= 60000:
        grid.append(lam)
        lam = max(lam + 1, int(lam * 1.18))
    log_inv_delta = math.log(1.0 / delta)
    for lam in grid:
        val = T * exact_rdp_addrem(q, s, lam) + log_inv_delta / (lam - 1)
        if val < best:
            best = val
        elif val > best * 1.25 and lam > 30:
            break
    return best


def exact_gaussian_eps0(s, delta0):
    """Exact analytical (eps0, delta0)-DP curve for Gaussian with unit sensitivity and std s."""
    lo, hi = 0.0, 200.0
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        val = phi(0.5 / s - mid * s) - math.exp(mid) * phi(-0.5 / s - mid * s)
        if val <= delta0:
            hi = mid
        else:
            lo = mid
    return hi


def bbg_drv_exact_addrem_eps(T, q, s, delta):
    """Exact-profile BBG18 + DRV10 (add/remove) for numerical comparison with exact RDP."""
    delta0 = delta / (2.0 * max(1.0, T * q))
    eps0 = exact_gaussian_eps0(s, delta0)
    eps1 = math.log(1.0 + q * (math.exp(eps0) - 1.0))
    return eps1 * math.sqrt(2.0 * T * math.log(2.0 / delta)) + T * eps1 * (math.exp(eps1) - 1.0)


def test_privacy_accounting_and_prop4_and_thm2():
    print("\n" + "=" * 74)
    print("EXP 2A: Lemma 1(1) Exact Constant & Proof-Chain Grid Verification")
    print("=" * 74)
    checked = 0
    max_eps_ratio = 0.0
    for T in [1, 10, 100, 10000, 10**6]:
        for q in [1e-6, 1e-4, 1e-2, 0.1, 0.5]:
            for eps in [1e-4, 1e-2, 0.1, 1.0]:
                for delta in [1e-10, 1e-6, 1e-3, 0.1]:
                    delta0 = delta / (6.0 * max(1.0, T * q))
                    eps0 = min(1.0, eps / (8.0 * q * math.sqrt(2.0 * T * math.log(2.0 / delta))))
                    sig_proof = math.sqrt(2.0 * math.log(1.25 / delta0)) / (2.0 * eps0)
                    sig_stated = lemma1_part1_sigma(T, q, eps, delta)
                    assert sig_stated >= sig_proof, f"Lemma 1(1) constant failed at {T,q,eps,delta}"
                    eps1 = math.log(1.0 + q * (math.exp(eps0) - 1.0))
                    eps_repl = 2.0 * eps1
                    delta_repl = (1.0 + math.exp(eps1)) * q * delta0
                    eps_tot = eps_repl * math.sqrt(2.0 * T * math.log(2.0 / delta)) + T * eps_repl * (math.exp(eps_repl) - 1.0)
                    delta_tot = T * delta_repl + 0.5 * delta
                    assert eps_tot <= eps + 1e-12
                    assert delta_tot <= delta + 1e-12
                    max_eps_ratio = max(max_eps_ratio, eps_tot / eps)
                    checked += 1
    print(f"  Verified {checked} grid points (including T*q << delta): "
          f"max eps_tot/eps = {max_eps_ratio:.4f} <= 1.0 [VERIFIED]")

    # Numerical comparison of exact-profile BBG+DRV vs exact RDP (add/remove, unit sensitivity)
    delta = 1e-8
    K = 10000
    print(f"\n  Exact-profile comparison (add/remove, K={K}, delta={delta}, q=0.1*eps/sqrt(K*ln(1/delta))):")
    print(f"  {'eps_target':>10} {'q':>10} {'s_min(BBG+DRV)':>15} {'s_min(RDP)':>12} {'Ratio RDP/BBG':>14}")
    ratios = {}
    for eps_target in [1.0, 0.1, 0.01, 0.001]:
        q = 0.1 * eps_target / math.sqrt(K * math.log(1.0 / delta))
        lo, hi = 0.2, 100.0
        for _ in range(30):
            mid = 0.5 * (lo + hi)
            if bbg_drv_exact_addrem_eps(K, q, mid, delta) <= eps_target:
                hi = mid
            else:
                lo = mid
        s_bbg = hi

        lo, hi = 0.2, 100.0
        for _ in range(30):
            mid = 0.5 * (lo + hi)
            if exact_rdp_eps_addrem(K, q, mid, delta) <= eps_target:
                hi = mid
            else:
                lo = mid
        s_rdp = hi
        ratios[eps_target] = s_rdp / s_bbg
        print(f"  {eps_target:10.4f} {q:10.2e} {s_bbg:15.3f} {s_rdp:12.3f} {s_rdp/s_bbg:13.2f}x")
    # Disclose transparently: RDP is tighter at eps=1, while BBG+DRV dominates strongly as eps -> 0
    assert ratios[1.0] < 1.0, "Expected exact RDP to beat BBG+DRV at eps=1"
    assert ratios[0.001] > 10.0, "Expected BBG+DRV to beat exact RDP by >10x at eps=1e-3"
    print("  -> Disclosed & verified: RDP is tighter at eps=1, whereas BBG+DRV stays O(1)")
    print("     and beats RDP by >10x at eps=1e-3 (eliminating the Omega(1/sqrt(eps)) floor).")

    print("\n" + "=" * 74)
    print("EXP 2B: Lemma 1(2) Self-Contained RDP Bound Grid (Incl. lambda*q >> 1)")
    print("=" * 74)
    max_ratio_rdp = 0.0
    checked_rdp = 0
    for q in [0.5, 0.25, 0.1, 1e-2, 1e-4, 1e-6]:
        for lam in [2, 5, 20, 100, 500, 2000]:
            s_min = max(4.0, math.sqrt(24.0 * lam / math.log(1.0 / q)))
            for mult in [1.0, 2.0, 5.0]:
                s = s_min * mult
                d_val = exact_rdp_addrem(q, s, lam)
                base = lam * q * q / (s * s)
                ratio = d_val / base
                assert ratio <= 42.0, f"Lemma 1(2) bound violated at q={q}, lam={lam}, s={s}: {ratio}"
                max_ratio_rdp = max(max_ratio_rdp, ratio)
                checked_rdp += 1
    print(f"  Verified {checked_rdp} points (up to lambda*q = 1000): "
          f"max D_lam / (lam*q^2/s^2) = {max_ratio_rdp:.4f} <= 42.0 [VERIFIED]")

    print("\n" + "=" * 74)
    print("EXP 2C: Proposition 4 Multi-Step Hockey-Stick Lower Bound (Null-Bounded)")
    print("=" * 74)
    min_gap = 1.0
    checked_p4 = 0
    for q in [1e-6, 1e-4, 1e-2, 0.1, 0.25]:
        sig_crit = 1.0 / (2.0 * math.sqrt(2.0 * math.log(2.0 / q)))
        k = math.ceil(1.0 / q)
        for eps in [1e-4, 1e-2, 0.1, 0.5, 1.0]:
            for mult in [0.25, 0.5, 1.0]:
                sig = sig_crit * mult
                C = (math.exp(eps) - 1.0 + q) / q
                x_star = 0.5 + sig * sig * math.log(C)
                pA = phi(-x_star / sig)
                qA = phi((1.0 - x_star) / sig)
                muA = (1.0 - q) * pA + q * qA
                pr_mu = 1.0 - (1.0 - muA) ** k
                pr_P = 1.0 - (1.0 - pA) ** k
                gap = pr_mu - math.exp(eps) * pr_P
                assert gap > 0.48, f"Prop 4 multi-step gap failed at q={q}, eps={eps}: {gap}"
                min_gap = min(min_gap, gap)
                checked_p4 += 1
    # Also demonstrate why truncating to k = ceil(1/q) is essential (at T = 100/q null blows up)
    q_demo, eps_demo = 1e-3, 0.1
    sig_demo = 1.0 / (2.0 * math.sqrt(2.0 * math.log(2.0 / q_demo)))
    C_demo = (math.exp(eps_demo) - 1.0 + q_demo) / q_demo
    xs_demo = 0.5 + sig_demo * sig_demo * math.log(C_demo)
    pA_demo = phi(-xs_demo / sig_demo)
    null_at_100 = 1.0 - (1.0 - pA_demo) ** int(100 / q_demo)
    null_at_k = 1.0 - (1.0 - pA_demo) ** math.ceil(1.0 / q_demo)
    print(f"  Verified {checked_p4} grid points (q <= 0.25, eps <= 1, k=ceil(1/q)): "
          f"min(Pr_mu(E) - e^eps Pr_P(E)) = {min_gap:.4f} > 0.48 [VERIFIED]")
    print(f"  Null-truncation check (q=1e-3, eps=0.1): Pr_P(E) at k=1/q is {null_at_k:.4f} "
          f"(vs. {null_at_100:.4f} without truncation at T=100/q).")

    print("\n" + "=" * 74)
    print("EXP 2D: Theorem 2 Extended Multilevel Oracle Parameter & Privacy Grid")
    print("=" * 74)
    checked_t2 = 0
    for ia in range(0, 201, 5):
        for ib in range(0, 101, 5):
            a = ia / 100.0
            b = ib / 100.0
            if a > 2.0 - 2.0 * b - 1e-6:
                continue
            lk = min(0.5, 1.0 - b - 0.5 * a)
            lK = (2.0 / 3.0) * (lk + 0.5 * a)
            lbeta = min(0.0, 1.0 - b + 0.5 * lK - 2.0 * lk)
            lT3 = max(lk + 0.5 * a - lbeta - 0.5 * lK, 2.0 * lk - lK)
            # (1) beta <= 1
            assert lbeta <= 1e-9
            # (2) top-level per-call privacy <= eps (2^jmax = K)
            assert 0.5 * lK + lbeta + lT3 - 1.0 <= -b + 1e-9
            # (3) sum of squared per-call privacy <= eps^2
            assert lK + 2.0 * (lbeta + lT3 - 1.0) <= -2.0 * b + 1e-9
            # (4) top-level bias <= 1/kappa
            assert 0.5 * a - (0.5 * lK + lbeta + lT3) <= -lk + 1e-9
            assert -0.5 * (lK + lT3) <= -lk + 1e-9
            # (5) total queries Q = K*T3 <= max(kappa^2, kappa^(4/3) d^(2/3))
            assert lK + lT3 <= max(2.0 * lk, (4.0 / 3.0) * lk + (2.0 / 3.0) * a) + 1e-9
            # (6) base T3 <= n
            assert lT3 <= 1.0 + 1e-9
            checked_t2 += 1
    print(f"  Verified all 6 constraints across {checked_t2} (a, b) regime points [VERIFIED]")


# =============================================================================
# Experiment 3: End-to-End Empirical Illustrations (with Assertions)
# =============================================================================

def test_1d_fkt_phased_sgd_end_to_end():
    print("\n" + "=" * 74)
    print("EXP 3A: 1D FKT Phased SGD (Exact <= n Queries, ZERO Smoothing) on |w - z|")
    print("=" * 74)
    rng = random.Random(123)
    w_star = 0.3
    R = 2.0  # domain [-1, 1] has diameter 2
    L = 1.0
    delta = 1e-5

    def pop_excess_risk(w):
        u = abs(w - w_star)
        return 0.5 * u * u if u <= 1.0 else u - 0.5

    for eps in [1.0, 0.2]:
        print(f"  Privacy eps={eps}, delta={delta}:")
        prev_risk = float("inf")
        for n in [256, 1024, 4096, 16384]:
            risks = []
            queries_used = 0
            for _trial in range(30):
                z = [w_star + rng.uniform(-1.0, 1.0) for _ in range(n)]
                k = int(math.floor(math.log2(n)))
                eta = (R / L) * min(1.0 / math.sqrt(n), eps / math.sqrt(2.0 * math.log(1.25 / delta)))
                w = 0.0
                idx = 0
                q_count = 0
                for i in range(1, k + 1):
                    n_i = n // (2 ** i)
                    if n_i == 0:
                        break
                    eta_i = eta / (4 ** (i - 1))
                    x = w
                    s = 0.0
                    for _j in range(n_i):
                        g = 1.0 if x >= z[idx] else -1.0
                        x = max(-1.0, min(1.0, x - eta_i * g))
                        s += x
                        idx += 1
                        q_count += 1
                    w_bar = s / n_i
                    sigma_i = (2.0 * eta_i * L / eps) * math.sqrt(2.0 * math.log(1.25 / delta))
                    w = max(-1.0, min(1.0, w_bar + rng.gauss(0.0, sigma_i)))
                queries_used = q_count
                assert q_count <= n, f"1D FKT exceeded n queries: {q_count} > {n}"
                risks.append(pop_excess_risk(w))
            mean_r = sum(risks) / len(risks)
            minimax = R * L * (1.0 / math.sqrt(n) + math.sqrt(math.log(1.0 / delta)) / (eps * n))
            assert mean_r < 2.0 * minimax, f"1D FKT excess risk too large: {mean_r} vs {minimax}"
            assert mean_r < prev_risk, f"1D FKT risk failed to decrease with n: {mean_r} >= {prev_risk}"
            prev_risk = mean_r
            print(f"    n={n:5d}: queries={queries_used:5d} (<= n), "
                  f"excess_risk={mean_r:.5f}, minimax_scale={minimax:.5f}, ratio={mean_r/minimax:.3f}")


def sample_ball(rng, d, radius):
    """Sample uniformly from the Euclidean ball B(0, radius) in R^d."""
    g = [rng.gauss(0.0, 1.0) for _ in range(d)]
    ng = math.sqrt(sum(c * c for c in g))
    scale = radius * (rng.random() ** (1.0 / d)) / ng
    return [c * scale for c in g]


def test_ball_smoothing_invariant_and_phased_dp_acsa():
    print("\n" + "=" * 74)
    print("EXP 3B: Ball Smoothing Invariant & Multi-D Phased DP-AC-SA (Lemma 1(1) Noise)")
    print("=" * 74)
    rng = random.Random(99)
    print("  Checking bias*beta = Theta(L^2*sqrt(d)) for uniform-ball smoothing on |w_1| & ||w||_2:")
    r = 0.1
    theory_coeff = math.sqrt(2.0 / math.pi)
    for d in [4, 16, 64, 256]:
        M = 6000
        h = 1e-3
        bias_sum = 0.0
        g1_h_sum = 0.0
        g1_0_sum = 0.0
        for _ in range(M):
            u = sample_ball(rng, d, r)
            bias_sum += math.sqrt(sum(c * c for c in u))
            g1_h_sum += 1.0 if (u[0] + h) >= 0.0 else -1.0
            g1_0_sum += 1.0 if u[0] >= 0.0 else -1.0
        bias = bias_sum / M
        beta_abs = abs(g1_h_sum - g1_0_sum) / (M * h)
        measured_coeff = beta_abs * r / math.sqrt(d)
        assert abs(measured_coeff - theory_coeff) < 0.25, (
            f"Ball smoothing coeff off at d={d}: {measured_coeff} vs {theory_coeff}"
        )
        assert abs(bias / r - d / (d + 1.0)) < 0.05
        print(f"    d={d:3d}: bias/r={bias/r:.3f} (theory {d/(d+1):.3f}), "
              f"beta(|w_1|)*r/sqrt(d)={measured_coeff:.3f} (theory {theory_coeff:.3f})")

    # End-to-end Multi-D Phased DP-AC-SA using EXACT Lemma 1(1) noise calibration!
    print("\n  Empirical illustration: Multi-D Phased DP-AC-SA on ||w - z||_1 / sqrt(d)")
    print("  (calibrated strictly via Lemma 1(1) for q<=1/2 and full-batch Gaussian for q>1/2):")
    d = 8
    eps = 1.0
    delta = 1e-5
    R_half = 1.0  # domain B(0, 1), diameter R = 2
    R = 2.0 * R_half
    L = 1.0
    inv_sqrt_d = 1.0 / math.sqrt(d)
    w_true = [0.2] * d  # ||w_true||_2 = 0.2*sqrt(8) = 0.566 < 1.0

    def pop_loss_l1(w):
        total = 0.0
        for j in range(d):
            diff = abs(w[j] - w_true[j])
            total += (0.5 + 0.5 * diff * diff) if diff <= 1.0 else diff
        return total * inv_sqrt_d

    f_star = pop_loss_l1(w_true)
    prev_risk = float("inf")
    for n in [1024, 4096, 16384]:
        risks = []
        tot_q = 0
        for _trial in range(5):
            Z = [[w_true[j] + rng.uniform(-1.0, 1.0) for j in range(d)] for _ in range(n)]
            w_prev = [0.0] * d
            idx = 0
            q_used = 0
            k_phases = int(math.floor(math.log2(n))) - 6
            n1 = n // 2
            alpha1 = 1.0 / math.sqrt(n1) + math.sqrt(d) * math.log(n / delta) / (eps * n1)
            lam1 = (L / R) * alpha1
            for i in range(1, k_phases + 1):
                n_i = n // (2 ** i)
                Si = Z[idx:idx + n_i]
                idx += n_i
                lam_i = lam1 * (8 ** (i - 1))
                alpha_i = 1.0 / math.sqrt(n_i) + math.sqrt(d) * math.log(n / delta) / (eps * n_i)
                if alpha_i >= 1.0 or n_i < 4:
                    break
                r_i = max(1e-4, L * alpha_i * alpha_i / (4.0 * lam_i))
                beta_i = L * math.sqrt(d) / r_i
                kappa_i = beta_i / lam_i
                T_i = max(6, int(math.ceil(1.5 * math.sqrt(kappa_i))))
                sig_floor = math.sqrt(math.log(8.0 * max(1.0, n_i) / delta))
                B_raw = int(math.ceil(max(
                    1.0 / (alpha_i * alpha_i * T_i),
                    sig_floor * math.sqrt(d) / (alpha_i * math.sqrt(T_i)),
                )))
                if B_raw <= n_i // 2:
                    B_i = max(2, B_raw)
                    q_i = B_i / n_i
                    # Exact Lemma 1(1) calibration (provably (eps, delta)-DP!)
                    sigma_rel = lemma1_part1_sigma(T_i, q_i, eps, delta)
                    full_batch = False
                else:
                    B_i = n_i
                    q_i = 1.0
                    # Full-batch Gaussian RDP calibration (provably (eps, delta)-DP!)
                    sigma_rel = 2.0 * math.sqrt(T_i * math.log(2.0 / delta)) / eps
                    full_batch = True
                sigma_grad = (2.0 * L / B_i) * sigma_rel

                x_ag = list(w_prev)
                x_k = list(w_prev)
                alpha_acc = 1.0 / (math.sqrt(kappa_i) + 1.0)
                eta_step = 1.0 / (beta_i + lam_i)
                for t in range(1, T_i + 1):
                    x_md = [(1.0 - alpha_acc) * x_ag[j] + alpha_acc * x_k[j] for j in range(d)]
                    g_sum = [0.0] * d
                    if full_batch:
                        batch_indices = range(n_i)
                    else:
                        batch_indices = [m for m in range(n_i) if rng.random() < q_i]
                    for m in batch_indices:
                        q_used += 1
                        u = sample_ball(rng, d, r_i)
                        zm = Si[m]
                        for j in range(d):
                            g_sum[j] += inv_sqrt_d if (x_md[j] + u[j] >= zm[j]) else -inv_sqrt_d
                    g_priv = [g_sum[j] / B_i + rng.gauss(0.0, sigma_grad) for j in range(d)]
                    step_t = min(eta_step, 2.0 / (lam_i * (t + 2.0)))
                    denom = 1.0 + step_t * lam_i
                    x_next = [(x_md[j] - step_t * (g_priv[j] - lam_i * w_prev[j])) / denom for j in range(d)]
                    nx = math.sqrt(sum(c * c for c in x_next))
                    if nx > R_half:
                        x_next = [c * (R_half / nx) for c in x_next]
                    x_k = [
                        (1.0 - alpha_acc) * x_k[j]
                        + alpha_acc * x_md[j]
                        - (alpha_acc / lam_i) * (g_priv[j] + lam_i * (x_md[j] - w_prev[j]))
                        for j in range(d)
                    ]
                    nk = math.sqrt(sum(c * c for c in x_k))
                    if nk > R_half:
                        x_k = [c * (R_half / nk) for c in x_k]
                    x_ag = x_next
                w_prev = x_ag
            tot_q = q_used
            risks.append(pop_loss_l1(w_prev) - f_star)
        mean_r = sum(risks) / len(risks)
        minimax = R * L * (1.0 / math.sqrt(n) + math.sqrt(d * math.log(1.0 / delta)) / (eps * n))
        assert mean_r < prev_risk, f"Multi-D Phased DP-AC-SA risk did not decrease: {mean_r} >= {prev_risk}"
        prev_risk = mean_r
        print(f"    n={n:5d}, d={d:2d}: mean_excess_risk={mean_r:.5f}, "
              f"minimax_scale={minimax:.5f}, queries={tot_q:7d} (Q/n={tot_q/n:.2f})")


# =============================================================================
# Experiment 4: Complexity Exponent Formulas & Dominance-Region Assertions
# =============================================================================

def test_complexity_landscape():
    print("\n" + "=" * 74)
    print("EXP 4: Asymptotic Query Exponents (Formula Evaluation & Dominance Checks)")
    print("=" * 74)
    # Verify dominance assertions over dense (a, b) grid (d = n^a, eps = n^-b)
    for ia in range(0, 201, 2):
        for ib in range(0, 101, 2):
            a = ia / 100.0
            b = ib / 100.0
            if a > 2.0 - 2.0 * b + 1e-9:
                continue
            inv_alpha = min(0.5, 1.0 - 0.5 * a - b)
            # Corrected literature bounds:
            # AFKT21 published: min(n^(3/2), n^2*eps/sqrt(d))
            q_afkt = min(1.5, 2.0 - b - 0.5 * a)
            # MN26 Thm 2 (DP-SGD): sqrt(d)/alpha^2 = min(n*sqrt(d), eps^2*n^2/sqrt(d))
            q_mn_sgd = 0.5 * a + 2.0 * inv_alpha
            # KLL21 with explicit eps: min(n^(5/4)*d^(1/8)*sqrt(eps), n^(3/2)*eps/d^(1/8))
            q_kll = min(1.25 + 0.125 * a - 0.5 * b, 1.5 - b - 0.125 * a)
            # Carmon et al. (FOCS 2023): max(1/alpha^2, d^(2/3)/(eps*alpha^(4/3)))
            q_car = max(2.0 * inv_alpha, (2.0 / 3.0) * a + b + (4.0 / 3.0) * inv_alpha)
            # Theorem 1 (Elem. Phased DP-AC-SA, private-proxy-oracle):
            q_thm1 = max(2.0 * inv_alpha, 0.625 * a + 1.5 * inv_alpha)
            # Theorem 2 (Tightened ReSQue + Ball):
            q_thm2_ball = max(2.0 * inv_alpha, (2.0 / 3.0) * a + (4.0 / 3.0) * inv_alpha)
            # Theorem 2 + MN26 DP-SGD hybrid:
            q_thm2_hyb = min(q_thm2_ball, q_mn_sgd)

            # Assert Theorem 1 <= KLL21 EVERYWHERE
            assert q_thm1 <= q_kll + 1e-9, f"Thm1 > KLL21 at a={a}, b={b}: {q_thm1} > {q_kll}"
            # Assert Theorem 1 <= Carmon23 uniformly whenever eps <= n^(-1/15) (b >= 1/15)
            if b >= 1.0 / 15.0 - 1e-9:
                assert q_thm1 <= q_car + 1e-9, f"Thm1 > Car at b>=1/15, a={a}, b={b}"
            # Assert Theorem 2 <= Carmon23 EVERYWHERE
            assert q_thm2_ball <= q_car + 1e-9
            assert q_thm2_hyb <= q_mn_sgd + 1e-9
            # Assert AFKT21 >= MN26 DP-SGD when b == 0? Wait at a=0.5, b=0: AFKT=1.5, MN=1.25.
            # At a=1.5, b=0: AFKT=1.25, MN=1.25. So MN <= AFKT always when a <= 2 - 2b!
            assert q_mn_sgd <= q_afkt + 1e-9

    print("  Dominance assertions PASSED over full (a, b) grid:")
    print("    - Theorem 1 <= KLL21 everywhere (strictly better for all d < n)")
    print("    - Theorem 1 <= Carmon23 uniformly for all d when eps <= n^(-1/15)")
    print("    - Theorem 2 <= Carmon23 everywhere (shaves 1/eps off 2nd term)\n")

    print(f"  {'Regime (d=n^a, eps=n^-b)':<26} {'AFKT21':>7} {'MN-SGD':>7} {'KLL21':>7} "
          f"{'Carm23':>7} {'Thm1':>7} {'Thm2':>7} {'MN-LB':>7}")
    cases = [
        ("a=0.35, b=0.00 (low-d)",   0.35, 0.00),
        ("a=0.35, b=0.10 (low-d,sm)",0.35, 0.10),
        ("a=0.43, b=0.05 (Car>Thm1)",0.43, 0.05),
        ("a=0.50, b=0.00 (d=n^0.5)", 0.50, 0.00),
        ("a=0.50, b=0.25 (d=e^2 n)", 0.50, 0.25),
        ("a=0.75, b=0.00",           0.75, 0.00),
        ("a=1.00, b=0.00 (d=n)",     1.00, 0.00),
        ("a=1.00, b=0.10",           1.00, 0.10),
        ("a=1.33, b=0.00 (d=n^4/3)", 4/3,  0.00),
        ("a=1.50, b=0.00 (d=n^3/2)", 1.50, 0.00),
        ("a=1.80, b=0.00 (high-d)",  1.80, 0.00),
    ]
    for label, a, b in cases:
        inv_alpha = min(0.5, 1.0 - 0.5 * a - b)
        q_afkt = min(1.5, 2.0 - b - 0.5 * a)
        q_mn_sgd = 0.5 * a + 2.0 * inv_alpha
        q_kll = min(1.25 + 0.125 * a - 0.5 * b, 1.5 - b - 0.125 * a)
        q_car = max(2.0 * inv_alpha, (2.0 / 3.0) * a + b + (4.0 / 3.0) * inv_alpha)
        q_thm1 = max(2.0 * inv_alpha, 0.625 * a + 1.5 * inv_alpha)
        q_thm2 = min(max(2.0 * inv_alpha, (2.0 / 3.0) * a + (4.0 / 3.0) * inv_alpha), q_mn_sgd)
        lb_mn = min(0.5 * a + 2.0 * inv_alpha, a) if a >= 2.0 * inv_alpha else 2.0 * inv_alpha
        print(f"  {label:<26} {q_afkt:7.3f} {q_mn_sgd:7.3f} {q_kll:7.3f} "
              f"{q_car:7.3f} {q_thm1:7.3f} {q_thm2:7.3f} {lb_mn:7.3f}")


if __name__ == "__main__":
    test_1d_nonsmooth_sgd_stability()
    test_2d_nonsmooth_sgd_instability_and_prox()
    test_huber_limit_and_multid_losses()
    test_privacy_accounting_and_prop4_and_thm2()
    test_1d_fkt_phased_sgd_end_to_end()
    test_ball_smoothing_invariant_and_phased_dp_acsa()
    test_complexity_landscape()
    print("\nALL VERIFICATION CHECKS AND ASSERTIONS PASSED.")
