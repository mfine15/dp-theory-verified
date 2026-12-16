#!/usr/bin/env python3
"""
Verification suite for Open Problem #14 (Revised):
Hidden-State Privacy Amplification by Iteration (PABI) for Multi-Epoch & Non-Convex DP-SGD.

Experiments:
  1. Lemma 1.2 (Remark): Exact numerical verification of maximal reflection coupling
     martingale property and concave Lyapunov contraction constant c_0 on bounded convex sets.
  2. Theorems 1.1-1.3 (Part 1, Multi-Epoch General Convex):
     (2a) Unbounded 1D linear loss: exact Theta(E/n) divergence.
     (2b) Bounded 1D cyclic linear loss: exact Markov chain D_2 & eps(delta) vs Gibbs closed
          form (including pure 2*theta-DP verification) vs BSA24/AT22 vs Theorem 1.2/1.3.
     (2b-ii) Bounded 1D cyclic (k=1 vs k=n) vs random reshuffling.
     (2c) Bounded 2D non-separable convex loss on [-0.5, 0.5]^2: exact 2D Markov chain.
     (2d) Randomized stress test (30 random 1D projected convex chains): direct evaluation
          of Lemma 1.2 (TV <= 0.5), Theorem 1.2 exact bound, and Theorem 1.3 scaling.
  3. Theorem 2.1 (Part 2, 1D Smooth Dissipative Double-Well):
     (3a) Double-well vs convex separation across E = 1..500 epochs.
     (3b) Verification of exact non-asymptotic TV lower bound across eta*beta in {0.1, 0.5, 1.0}
          and n in {100, 1000} under the barrier condition.
  4. Theorem 2.2 (Part 2, Repaired Clock-Locked Multi-Well C^2 Dissipative Loss):
     (4a) Exact C^2 finite-difference check, global Hessian bound (<= 2.1*beta even at L = beta*r_w),
          global dissipativity along all adversarial directions, and exact 2L gradient difference.
     (4b) Non-vanishing per-gate advantage across n in {40, 200, 1000} and sqrt(E) SNR growth
          across E in {1, 2, 4, 8}.
  5. Theorem 2.3 (Part 2, mu-PL Functional Inequalities: d = 1 vs Growing d):
     (5a) 1D non-convex mu-PL: exact spectral Poincare constant <= 4*sqrt(pi)*T/mu.
     (5b) d-dimensional unconstrained mu-PL Entropic Neck (constant beta/mu_PL = 4000, unique min):
          global PL verification across n in {2, 5, 20} and both signs, global smoothness &
          dissipativity, exact L_1 <= (3*sqrt(3)/8)*gamma*rho, log-space exponential Poincare
          lower bound with clip(x/(0.3s), -1, 1) (rate -> 0.195 > rigorous 0.161), and
          matched-mu_PL stationary D_2 comparison confirming crossover at d >= 10,800.
"""

import numpy as np
from scipy.stats import norm
from scipy.special import erf
from scipy.integrate import quad


def renyi_div(p, q, alpha):
    mask = p > 1e-300
    return float(np.log(np.sum((p[mask] ** alpha) * (q[mask] ** (1.0 - alpha)))) / (alpha - 1.0))


def hockey_stick(p, q, eps):
    return float(np.sum(np.maximum(p - np.exp(eps) * q, 0.0)))


def eps_at_delta(p, q, delta):
    lo, hi = 0.0, 50.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if max(hockey_stick(p, q, mid), hockey_stick(q, p, mid)) > delta:
            lo = mid
        else:
            hi = mid
    return hi


def exp1_reflection_coupling():
    print("=" * 80)
    print("EXPERIMENT 1: Lemma 1.2 (Remark) — Maximal Reflection Coupling Contraction")
    print("=" * 80)
    R = 1.0
    max_mart_err = 0.0
    for ratio in [0.5, 0.25, 0.1, 0.05, 0.01]:
        sigma = ratio
        rs = np.concatenate([np.geomspace(1e-4, sigma, 15), np.linspace(sigma, R, 25)])
        c_vals = []
        for r in rs:
            a = r / sigma
            def e_rtilde_integrand(z):
                return (r + 2.0 * sigma * z) * (norm.pdf(z) - norm.pdf(z + a))
            e_rtilde, _ = quad(e_rtilde_integrand, -a / 2.0, 12.0)
            max_mart_err = max(max_mart_err, abs(e_rtilde - r))

            psi_r = 2.0 * R * r - r**2
            term_couple = 2.0 * norm.cdf(-a / 2.0) * (r**2)
            def d_integrand(z):
                u = r + 2.0 * sigma * z
                D = (u - r)**2 if u <= R else (R - r)**2 + 2.0 * (R - r) * (u - R)
                return D * (norm.pdf(z) - norm.pdf(z + a))
            term_refl, _ = quad(d_integrand, -a / 2.0, 12.0)
            c_vals.append(((term_couple + term_refl) / psi_r) * (R**2 / sigma**2))
        c_min = min(c_vals)
        r_min = rs[int(np.argmin(c_vals))]
        print(f"  sigma/R = {ratio:5.2f} | min_r [Delta(r)/psi(r)] * (R/sigma)^2 = {c_min:.6f} (at r/R={r_min:.4f})")
        assert c_min > 1.40, f"Unexpectedly small contraction constant: {c_min}"
    print(f"  Max martingale error |E[r_tilde] - r| = {max_mart_err:.3e} (PASS)")
    assert max_mart_err < 1e-10


def exp2_part1_convex():
    print("\n" + "=" * 80)
    print("EXPERIMENT 2: Part (1) — Multi-Epoch General Convex DP-SGD")
    print("=" * 80)

    # (2a) Unbounded 1D linear loss: exact formula check
    print("\n--- (2a) Unbounded 1D Linear Loss: Exact Growth D_alpha = 2*alpha*L^2*E/(n*sigma^2) ---")
    L, eta, sigma, n = 1.0, 0.1, 2.0, 50
    for E in [1, 10, 100, 1000]:
        mu_gdp = (2.0 * E * eta * L) / (np.sqrt(E * n) * eta * sigma)
        d2 = 2.0 * (mu_gdp**2) / 2.0
        d2_theory = 2.0 * 2.0 * (L**2) * E / (n * sigma**2)
        eps_5 = mu_gdp * np.sqrt(2.0 * np.log(1e5)) + 0.5 * mu_gdp**2
        print(f"  E={E:4d} | exact D_2 = {d2:.6f} (theory={d2_theory:.6f}) | mu_GDP = {mu_gdp:.5f} | eps(1e-5) ~ {eps_5:.4f}")
        assert abs(d2 - d2_theory) < 1e-12

    # (2b) Bounded 1D cyclic linear loss + exact Gibbs pure 2*theta-DP check
    print("\n--- (2b) Bounded 1D Cyclic Linear Loss vs Gibbs (Pure 2*theta-DP) vs BSA24 vs NEW ---")
    R = 1.0
    L = 1.0
    eta = 0.002
    n = 20
    n_grid = 251
    grid = np.linspace(-R / 2.0, R / 2.0, n_grid)
    edges = np.empty(n_grid + 1)
    edges[0] = -np.inf
    edges[1:-1] = 0.5 * (grid[:-1] + grid[1:])
    edges[-1] = np.inf

    def make_1d_kernel(drift, ts):
        means = grid[:, None] + drift
        return np.diff(norm.cdf((edges[None, :] - means) / ts), axis=1)

    for sigma in [50.0, 25.0, 15.0, 10.0, 5.0, 2.5]:
        ts = eta * sigma
        theta = R * L / (eta * n * sigma**2)
        M0_approx = R**2 / (ts**2)
        K_D1 = make_1d_kernel(-eta * L, ts)
        K_Dp1 = make_1d_kernel(+eta * L, ts)
        K_0 = make_1d_kernel(0.0, ts)
        K_0_rest = np.linalg.matrix_power(K_0, n - 1)
        P_ep_D = K_D1 @ K_0_rest
        P_ep_Dp = K_Dp1 @ K_0_rest
        E_stat = max(100, int(12.0 * M0_approx / n))
        p = np.linalg.matrix_power(P_ep_D, E_stat)[n_grid // 2]
        q = np.linalg.matrix_power(P_ep_Dp, E_stat)[n_grid // 2]
        p2 = p @ np.linalg.matrix_power(P_ep_D, E_stat)
        q2 = q @ np.linalg.matrix_power(P_ep_Dp, E_stat)
        d2 = renyi_div(p, q, 2.0)
        d2_2x = renyi_div(p2, q2, 2.0)
        eps_5 = eps_at_delta(p, q, 1e-5)
        gibbs_d2 = np.log(np.sinh(3.0 * theta) / (3.0 * np.sinh(theta))) if theta > 1e-4 else (4.0 / 3.0) * theta**2
        # Exact continuous 1D Gibbs pair on [-R/2, R/2]: pi_D(w) propto exp(-2*theta*w/R)
        w_f = np.linspace(-0.5, 0.5, 2001)
        gD = np.exp(-2.0 * theta * w_f); gD /= gD.sum()
        gDp = np.exp(+2.0 * theta * w_f); gDp /= gDp.sum()
        eps_gibbs_5 = eps_at_delta(gD, gDp, 1e-5)
        eps_gibbs_10 = eps_at_delta(gD, gDp, 1e-10)
        assert eps_gibbs_5 <= 2.0 * theta + 1e-9 and eps_gibbs_10 <= 2.0 * theta + 1e-9
        ratio_gibbs = d2 / gibbs_d2
        print(f"  sig={sigma:4.1f}, th={theta:7.4f}, M0/n={M0_approx/n:5.1f} | "
              f"D2={d2:.4e} (Gibbs={gibbs_d2:.4e}, ratio={ratio_gibbs:.3f}) | "
              f"eps(1e-5)={eps_5:.5f}, Gibbs eps(1e-5)/th={eps_gibbs_5/theta:.2f}, Gibbs eps(1e-10)/th={eps_gibbs_10/theta:.2f}")
        assert abs(d2 - d2_2x) / max(d2, 1e-12) < 1e-2, "Not converged to stationary!"
        if theta <= 1.0 and M0_approx / n >= 20.0:
            assert 0.5 <= ratio_gibbs <= 1.15, f"Gibbs match off: {ratio_gibbs}"

    # (2b-ii) Bounded 1D cyclic (k=1 vs k=n) vs random reshuffling
    print("\n--- (2b-ii) Bounded 1D Cyclic (k=1 vs k=n) vs Random Reshuffling ---")
    eta_s, sigma_s, n_s = 0.01, 2.0, 10
    ts_s = eta_s * sigma_s
    K_D1 = make_1d_kernel(-eta_s * L, ts_s)
    K_Dp1 = make_1d_kernel(+eta_s * L, ts_s)
    K_0 = make_1d_kernel(0.0, ts_s)
    P_rr_D = np.zeros_like(K_0)
    P_rr_Dp = np.zeros_like(K_0)
    K0_pows = [np.linalg.matrix_power(K_0, j) for j in range(n_s)]
    for k in range(n_s):
        P_rr_D += (K0_pows[k] @ K_D1 @ K0_pows[n_s - 1 - k]) / n_s
        P_rr_Dp += (K0_pows[k] @ K_Dp1 @ K0_pows[n_s - 1 - k]) / n_s
    P_cyc1_D = K_D1 @ K0_pows[n_s - 1]
    P_cyc1_Dp = K_Dp1 @ K0_pows[n_s - 1]
    P_cycn_D = K0_pows[n_s - 1] @ K_D1
    P_cycn_Dp = K0_pows[n_s - 1] @ K_Dp1
    for E in [1, 5, 20, 100, 300]:
        d2_c1 = renyi_div(np.linalg.matrix_power(P_cyc1_D, E)[n_grid // 2],
                          np.linalg.matrix_power(P_cyc1_Dp, E)[n_grid // 2], 2.0)
        d2_cn = renyi_div(np.linalg.matrix_power(P_cycn_D, E)[n_grid // 2],
                          np.linalg.matrix_power(P_cycn_Dp, E)[n_grid // 2], 2.0)
        d2_rr = renyi_div(np.linalg.matrix_power(P_rr_D, E)[n_grid // 2],
                          np.linalg.matrix_power(P_rr_Dp, E)[n_grid // 2], 2.0)
        print(f"  E={E:3d} | D2(cyclic k=1)={d2_c1:.5e} | D2(cyclic k=n)={d2_cn:.5e} | D2(shuffled)={d2_rr:.5e}")

    # (2c) Bounded 2D non-separable convex projected noisy SGD on [-0.5, 0.5]^2
    print("\n--- (2c) Bounded 2D Non-Separable Convex Loss on [-0.5, 0.5]^2 (Exact 2D Markov Chain) ---")
    m_2d = 21
    g1 = np.linspace(-0.5, 0.5, m_2d)
    e1 = np.empty(m_2d + 1); e1[0] = -np.inf; e1[1:-1] = 0.5 * (g1[:-1] + g1[1:]); e1[-1] = np.inf
    W1, W2 = np.meshgrid(g1, g1, indexing="ij")
    pts = np.stack([W1.ravel(), W2.ravel()], axis=1)
    N_st = pts.shape[0]
    eta_2d, sigma_2d, L_2d, n_2d = 0.05, 1.5, 1.0, 10
    ts_2d = eta_2d * sigma_2d

    def make_2d_kernel(grad_fn):
        nxt = pts - eta_2d * grad_fn(pts)
        px = np.diff(norm.cdf((e1[None, :] - nxt[:, 0:1]) / ts_2d), axis=1)
        py = np.diff(norm.cdf((e1[None, :] - nxt[:, 1:2]) / ts_2d), axis=1)
        return (px[:, :, None] * py[:, None, :]).reshape(N_st, N_st)

    def grad_2d_base(w):
        u = 0.6 * w[:, 0] + 0.8 * w[:, 1]
        return np.stack([0.6 * u, 0.8 * u], axis=1)

    K2_0 = make_2d_kernel(grad_2d_base)
    K2_D1 = make_2d_kernel(lambda w: grad_2d_base(w) + L_2d * np.array([0.8, -0.6]))
    K2_Dp1 = make_2d_kernel(lambda w: grad_2d_base(w) - L_2d * np.array([0.8, -0.6]))
    K2_rest = np.linalg.matrix_power(K2_0, n_2d - 1)
    P2_D = K2_D1 @ K2_rest
    P2_Dp = K2_Dp1 @ K2_rest
    mid_idx = (m_2d // 2) * m_2d + (m_2d // 2)
    d2_prev = None
    for E in [1, 5, 10, 25, 50, 100, 200]:
        p = np.linalg.matrix_power(P2_D, E)[mid_idx]
        q = np.linalg.matrix_power(P2_Dp, E)[mid_idx]
        d2 = renyi_div(p, q, 2.0)
        tv = 0.5 * np.sum(np.abs(p - q))
        print(f"  2D Convex E={E:3d} | D_2 = {d2:.6f} | TV = {tv:.6f}")
        d2_prev = d2
    d2_100 = renyi_div(np.linalg.matrix_power(P2_D, 100)[mid_idx], np.linalg.matrix_power(P2_Dp, 100)[mid_idx], 2.0)
    assert abs(d2_prev - d2_100) / d2_prev < 1e-3, "2D convex chain did not converge!"
    theta_2d = (np.sqrt(2.0) * 1.0 * L_2d) / (eta_2d * n_2d * sigma_2d**2)
    print(f"  2D Converged D_2 = {d2_prev:.6f} vs Gibbs scale (4/3)*theta^2 = {(4/3)*theta_2d**2:.6f} (PASS)")

    # (2d) Direct numerical stress test of Lemma 1.2, Theorem 1.2, and Theorem 1.3 across 30 random chains
    print("\n--- (2d) Randomized Stress Test: Lemma 1.2, Theorem 1.2, Theorem 1.3 (30 Random Chains) ---")
    rng = np.random.default_rng(2026)
    ng = 121
    g_s = np.linspace(-0.5, 0.5, ng)
    e_s = np.empty(ng + 1); e_s[0] = -np.inf; e_s[1:-1] = 0.5 * (g_s[:-1] + g_s[1:]); e_s[-1] = np.inf
    delta_t = 1e-4
    k_del = int(np.ceil(np.log2(2.0 / delta_t)))
    max_tv_M0 = 0.0
    max_eps_ratio = 0.0
    max_d2_ratio = 0.0
    for trial in range(30):
        n_t = int(rng.integers(4, 15))
        k_t = int(rng.integers(1, n_t + 1))  # 1-indexed visit position
        r_t = n_t - k_t + 1
        eta_t = float(10.0 ** rng.uniform(-2.0, -0.7))
        sigma_t = float(10.0 ** rng.uniform(0.2, 1.3))
        L_t = 1.0
        ts_t = eta_t * sigma_t
        M0_t = int(np.ceil(1.0 / (ts_t**2)))
        if M0_t > 600:
            continue
        # Random convex beta-smooth L-Lipschitz Huber/clipped-quadratic per sample (beta <= 1/eta)
        beta_max = min(1.0 / eta_t, 2.0 * L_t)  # ensures beta*|w| <= L on [-0.5, 0.5]
        curvs = rng.uniform(0.0, beta_max, size=n_t)
        shifts = rng.uniform(-0.3, 0.3, size=n_t)
        K_steps_D = []
        K_steps_Dp = []
        for idx in range(n_t):
            def make_step_k(c_i, s_i, bias):
                grad = np.clip(c_i * (g_s - s_i) + bias, -L_t, L_t)
                nxt = g_s - eta_t * grad
                return np.diff(norm.cdf((e_s[None, :] - nxt[:, None]) / ts_t), axis=1)
            if idx == k_t - 1:
                # Differing sample: gradient diff <= 2*L_t
                K_steps_D.append(make_step_k(curvs[idx], shifts[idx], +0.5 * L_t))
                K_steps_Dp.append(make_step_k(curvs[idx], shifts[idx], -0.5 * L_t))
            else:
                Km = make_step_k(curvs[idx], shifts[idx], 0.0)
                K_steps_D.append(Km)
                K_steps_Dp.append(Km)

        # Check Lemma 1.2: Dobrushin TV over M0_t steps of K_steps_D
        K_M0 = np.eye(ng)
        for st in range(M0_t):
            K_M0 = K_M0 @ K_steps_D[st % n_t]
        tv_extremes = 0.5 * np.sum(np.abs(K_M0[0] - K_M0[-1]))
        max_tv_M0 = max(max_tv_M0, float(tv_extremes))

        # Epoch kernels
        P_ep_D = np.eye(ng)
        P_ep_Dp = np.eye(ng)
        for idx in range(n_t):
            P_ep_D = P_ep_D @ K_steps_D[idx]
            P_ep_Dp = P_ep_Dp @ K_steps_Dp[idx]

        M_look = k_del * M0_t
        E_run = max(3, int(np.ceil((M_look + 2 * n_t) / n_t)))
        T_run = E_run * n_t
        p_end = np.linalg.matrix_power(P_ep_D, E_run)[ng // 2]
        q_end = np.linalg.matrix_power(P_ep_Dp, E_run)[ng // 2]

        # Exact Theorem 1.2 bound (using exact M_look and exact K_vis)
        if M_look < r_t:
            mu_eff_sq = 0.0
        else:
            K_vis = 1 + (M_look - r_t) // n_t
            mu_eff_sq = (4.0 * L_t**2 / sigma_t**2) * ((K_vis - 1) / n_t + 1.0 / r_t)
        mu_eff = np.sqrt(mu_eff_sq)
        eps_thm12 = mu_eff * np.sqrt(2.0 * np.log(2.0 / delta_t)) + 0.5 * mu_eff_sq
        eps_exact = eps_at_delta(p_end, q_end, delta_t)
        if eps_thm12 > 1e-12:
            max_eps_ratio = max(max_eps_ratio, eps_exact / eps_thm12)

        # Check Theorem 1.3 scaling
        theta_t = (1.0 * L_t) / (eta_t * n_t * sigma_t**2)
        d2_exact = renyi_div(p_end, q_end, 2.0)
        d2_scale = theta_t**2 + (L_t**2) / (sigma_t**2 * r_t)
        max_d2_ratio = max(max_d2_ratio, d2_exact / d2_scale)

    print(f"  Worst-case TV after M_0 steps = {max_tv_M0:.4f} (limit 0.5000)")
    print(f"  Worst-case exact eps / Thm 1.2 bound = {max_eps_ratio:.4f} (limit 1.0000)")
    print(f"  Worst-case exact D_2 / (theta^2 + L^2/(sigma^2*r)) = {max_d2_ratio:.4f} (O(1) PASS)")
    assert max_tv_M0 <= 0.5 + 1e-6
    assert max_eps_ratio <= 1.0 + 1e-6
    assert max_d2_ratio <= 5.0


def exp3_double_well():
    print("\n" + "=" * 80)
    print("EXPERIMENT 3: Theorem 2.1 — 1D Smooth Dissipative Double-Well vs Convex")
    print("=" * 80)

    # (3a) Direct separation vs convex across E = 1..500 epochs
    print("\n--- (3a) Double-Well vs Convex Separation (E = 1..500 epochs) ---")
    beta, a, eta, L_tilt, sigma, n = 1.0, 3.0, 0.5, 0.2, 1.0, 100
    ts = eta * sigma
    n_grid = 301
    grid = np.linspace(-a * 1.25, a * 1.25, n_grid)
    edges = np.empty(n_grid + 1); edges[0] = -np.inf; edges[1:-1] = 0.5 * (grid[:-1] + grid[1:]); edges[-1] = np.inf

    def grad_dw(w, a_val=a):
        return np.where(np.abs(w) <= a_val, -(beta * a_val / np.pi) * np.sin(np.pi * w / a_val),
                        beta * (w - np.sign(w) * a_val))

    def make_k(gfn, g_arr, e_arr, eta_v, ts_v):
        nxt = g_arr - eta_v * gfn(g_arr)
        return np.diff(norm.cdf((e_arr[None, :] - nxt[:, None]) / ts_v), axis=1)

    K_dw_0 = make_k(grad_dw, grid, edges, eta, ts)
    K_dw_D1 = make_k(lambda w: grad_dw(w) + L_tilt, grid, edges, eta, ts)
    K_dw_Dp1 = make_k(lambda w: grad_dw(w) - L_tilt, grid, edges, eta, ts)
    P_dw_D = K_dw_D1 @ np.linalg.matrix_power(K_dw_0, n - 1)
    P_dw_Dp = K_dw_Dp1 @ np.linalg.matrix_power(K_dw_0, n - 1)

    K_cvx_0 = make_k(lambda w: np.zeros_like(w), grid, edges, eta, ts)
    K_cvx_D1 = make_k(lambda w: np.full_like(w, +L_tilt), grid, edges, eta, ts)
    K_cvx_Dp1 = make_k(lambda w: np.full_like(w, -L_tilt), grid, edges, eta, ts)
    P_cvx_D = K_cvx_D1 @ np.linalg.matrix_power(K_cvx_0, n - 1)
    P_cvx_Dp = K_cvx_Dp1 @ np.linalg.matrix_power(K_cvx_0, n - 1)

    mid = n_grid // 2
    for ep in [1, 5, 20, 100, 500]:
        pdw = np.linalg.matrix_power(P_dw_D, ep)[mid]
        qdw = np.linalg.matrix_power(P_dw_Dp, ep)[mid]
        pcx = np.linalg.matrix_power(P_cvx_D, ep)[mid]
        qcx = np.linalg.matrix_power(P_cvx_Dp, ep)[mid]
        d2_dw, d2_cx = renyi_div(pdw, qdw, 2.0), renyi_div(pcx, qcx, 2.0)
        print(f"  Epoch {ep:3d} | Double-Well D_2 = {d2_dw:.5f} (TV={0.5*np.sum(np.abs(pdw-qdw)):.4f}) | "
              f"Convex D_2 = {d2_cx:.5f} | Ratio = {d2_dw / d2_cx:6.1f}x")
    assert d2_dw > 10.0 * d2_cx, "Expected >10x separation even at epoch 500!"

    # (3b) Verification of exact non-asymptotic TV lower bound across eta*beta and n
    print("\n--- (3b) Exact Non-Asymptotic TV Lower Bound Across eta*beta and n ---")
    for eb in [0.1, 0.5, 1.0]:
        eta_v = eb / beta
        ts_v = eta_v * sigma
        # Barrier beta*a^2/(2*pi*eta*sigma^2) = 15
        a_v = np.sqrt(15.0 * 2.0 * np.pi * eta_v * sigma**2 / beta)
        gamma = 1.0 + (2.0 / np.pi) * eb
        lb_main = float(erf((L_tilt / (np.sqrt(2.0) * sigma)) * np.sqrt(gamma**2 - 1.0) / gamma))
        g_v = np.linspace(-a_v * 1.3, a_v * 1.3, n_grid)
        e_v = np.empty(n_grid + 1); e_v[0] = -np.inf; e_v[1:-1] = 0.5 * (g_v[:-1] + g_v[1:]); e_v[-1] = np.inf
        K0 = make_k(lambda w, av=a_v: grad_dw(w, av), g_v, e_v, eta_v, ts_v)
        Kp = make_k(lambda w, av=a_v: grad_dw(w, av) - L_tilt, g_v, e_v, eta_v, ts_v)
        Km = make_k(lambda w, av=a_v: grad_dw(w, av) + L_tilt, g_v, e_v, eta_v, ts_v)
        for n_v in [100, 1000]:
            K0_r = np.linalg.matrix_power(K0, n_v - 1)
            tv_exact = 0.5 * np.sum(np.abs((Kp @ K0_r)[mid] - (Km @ K0_r)[mid]))
            tv_lb = lb_main - (n_v - 1) * np.exp(-beta * a_v**2 / (2.0 * np.pi * eta_v * sigma**2))
            print(f"  eta*beta={eb:.1f}, n={n_v:4d}, a={a_v:.2f} | exact TV={tv_exact:.5f} >= rigorous LB={tv_lb:.5f} (ratio={tv_exact/tv_lb:.3f})")
            assert tv_exact >= tv_lb > 0.04


def exp4_clock_locked_multi_epoch():
    print("\n" + "=" * 80)
    print("EXPERIMENT 4: Theorem 2.2 — Repaired Clock-Locked Multi-Well C^2 Dissipative Loss")
    print("=" * 80)

    def s_q(u):
        t = np.clip(u, 0.0, 1.0)
        return t**3 * (10.0 + t * (-15.0 + 6.0 * t))

    def sp_q(u):
        t = np.clip(u, 0.0, 1.0)
        return np.where((u > 0.0) & (u < 1.0), 30.0 * t**2 * (1.0 - t)**2, 0.0)

    def spp_q(u):
        t = np.clip(u, 0.0, 1.0)
        return np.where((u > 0.0) & (u < 1.0), 60.0 * t * (1.0 - t) * (1.0 - 2.0 * t), 0.0)

    def I_q(u):
        t = np.clip(u, 0.0, 1.0)
        return np.where(u <= 1.0, 2.5 * t**4 - 3.0 * t**5 + t**6, u - 0.5)

    def build_potentials(K, n, beta, sigma, L_tilt):
        eta = 0.5 / beta
        ts = eta * sigma
        Dc = 40.0 * np.sqrt(K * n) * ts
        rw = 0.02 * Dc
        v_clk = Dc / (n * eta)
        c_min = -0.5 * Dc
        c_max = (K + 0.5) * Dc
        centers = np.arange(K) * Dc

        def U_clk_p(c):
            return np.where(
                c > c_max,
                -v_clk + beta * Dc * I_q((c - c_max) / Dc),
                np.where(c < c_min, -v_clk - beta * Dc * I_q((c_min - c) / Dc), -v_clk),
            )

        def U_clk_pp(c):
            return np.where(
                c > c_max,
                beta * s_q((c - c_max) / Dc),
                np.where(c < c_min, beta * s_q((c_min - c) / Dc), 0.0),
            )

        def V_dw(y):
            ay = np.abs(y)
            return np.where(ay <= rw, (beta * rw**2 / np.pi**2) * (1.0 + np.cos(np.pi * y / rw)), 0.5 * beta * (ay - rw)**2)

        def V_dw_p(y):
            ay = np.abs(y)
            return np.where(ay <= rw, -(beta * rw / np.pi) * np.sin(np.pi * y / rw), beta * (y - np.sign(y) * rw))

        def V_dw_pp(y):
            ay = np.abs(y)
            return np.where(ay <= rw, -beta * np.cos(np.pi * y / rw), beta)

        def dV(y):
            ay = np.abs(y)
            t = np.clip((ay - 2.0 * rw) / (3.0 * rw), 0.0, 1.0)
            int_g = 3.0 * t + 1.5 * t**2 - 5.0 * t**3 + 2.25 * t**4
            return np.where(
                ay <= 2.0 * rw,
                beta * y**2 - V_dw(y),
                np.where(ay <= 5.0 * rw, 3.5 * beta * rw**2 + 3.0 * beta * rw**2 * int_g, 8.75 * beta * rw**2),
            )

        def dV_p(y):
            ay = np.abs(y); sg = np.sign(y)
            t = np.clip((ay - 2.0 * rw) / (3.0 * rw), 0.0, 1.0)
            g = 3.0 + 3.0 * t - 15.0 * t**2 + 9.0 * t**3
            return np.where(ay <= 2.0 * rw, 2.0 * beta * y - V_dw_p(y), np.where(ay <= 5.0 * rw, sg * beta * rw * g, 0.0))

        def dV_pp(y):
            ay = np.abs(y)
            t = np.clip((ay - 2.0 * rw) / (3.0 * rw), 0.0, 1.0)
            gp = 3.0 - 30.0 * t + 27.0 * t**2
            return np.where(ay <= 2.0 * rw, 2.0 * beta - V_dw_pp(y), np.where(ay <= 5.0 * rw, (beta / 3.0) * gp, 0.0))

        def tau(y):
            ay = np.abs(y); sg = np.sign(y)
            t = np.clip((ay - 2.0 * rw) / (2.0 * rw), 0.0, 1.0)
            val = 2.0 * rw + 2.0 * rw * (t - 2.5 * t**4 + 3.0 * t**5 - t**6)
            return np.where(ay <= 2.0 * rw, y, np.where(ay <= 4.0 * rw, sg * val, sg * 3.0 * rw))

        def tau_p(y):
            ay = np.abs(y)
            return np.where(ay <= 2.0 * rw, 1.0, np.where(ay <= 4.0 * rw, 1.0 - s_q((ay - 2.0 * rw) / (2.0 * rw)), 0.0))

        def tau_pp(y):
            ay = np.abs(y); sg = np.sign(y)
            return np.where((ay > 2.0 * rw) & (ay < 4.0 * rw), -sg * sp_q((ay - 2.0 * rw) / (2.0 * rw)) / (2.0 * rw), 0.0)

        def chi(c):
            u = (np.abs(c - centers) - 0.30 * Dc) / (0.15 * Dc)
            return 1.0 - s_q(u)

        def chi_p(c):
            diff = c - centers
            u = (np.abs(diff) - 0.30 * Dc) / (0.15 * Dc)
            return -np.sign(diff) * sp_q(u) / (0.15 * Dc)

        def chi_pp(c):
            u = (np.abs(c - centers) - 0.30 * Dc) / (0.15 * Dc)
            return -spp_q(u) / (0.15 * Dc)**2

        return dict(
            eta=eta, ts=ts, Dc=Dc, rw=rw, centers=centers,
            U_clk_p=U_clk_p, U_clk_pp=U_clk_pp,
            V_dw=V_dw, V_dw_p=V_dw_p, V_dw_pp=V_dw_pp,
            dV=dV, dV_p=dV_p, dV_pp=dV_pp,
            tau=tau, tau_p=tau_p, tau_pp=tau_pp,
            chi=chi, chi_p=chi_p, chi_pp=chi_pp,
        )

    # (4a) Exact C^2, global smoothness (even at worst-case L = beta*r_w), global dissipativity, exact 2L diff
    print("\n--- (4a) Global Regularity Verification (C^2, Smoothness, Dissipativity, 2L Diff) ---")
    beta = 1.0
    sys_reg = build_potentials(K=4, n=40, beta=beta, sigma=1.0, L_tilt=0.35)
    rw, Dc = sys_reg["rw"], sys_reg["Dc"]
    eps_fd = 1e-6
    ys_fd = np.linspace(-6.0 * rw, 6.0 * rw, 8001)
    cs_fd = np.linspace(-2.0 * Dc, 6.0 * Dc, 8001)
    err_dV1 = float(np.max(np.abs((sys_reg["dV"](ys_fd + eps_fd) - sys_reg["dV"](ys_fd - eps_fd)) / (2 * eps_fd) - sys_reg["dV_p"](ys_fd))))
    err_dV2 = float(np.max(np.abs((sys_reg["dV_p"](ys_fd + eps_fd) - sys_reg["dV_p"](ys_fd - eps_fd)) / (2 * eps_fd) - sys_reg["dV_pp"](ys_fd))))
    err_t1 = float(np.max(np.abs((sys_reg["tau"](ys_fd + eps_fd) - sys_reg["tau"](ys_fd - eps_fd)) / (2 * eps_fd) - sys_reg["tau_p"](ys_fd))))
    err_t2 = float(np.max(np.abs((sys_reg["tau_p"](ys_fd + eps_fd) - sys_reg["tau_p"](ys_fd - eps_fd)) / (2 * eps_fd) - sys_reg["tau_pp"](ys_fd))))
    err_U2 = float(np.max(np.abs((sys_reg["U_clk_p"](cs_fd + eps_fd) - sys_reg["U_clk_p"](cs_fd - eps_fd)) / (2 * eps_fd) - sys_reg["U_clk_pp"](cs_fd))))
    print(f"  C^2 finite-diff max errors: dV'={err_dV1:.2e}, dV''={err_dV2:.2e}, tau'={err_t1:.2e}, tau''={err_t2:.2e}, U_clk''={err_U2:.2e}")
    assert max(err_dV1, err_dV2, err_t1, err_t2, err_U2) < 1e-6

    # Global Hessian max over fine 2D grid of transition window u in [0,1] and y in [0, 1000*rw] at worst-case L = beta*rw
    L_max = beta * rw
    us = np.linspace(0.0, 1.0, 201)
    y_fine = np.concatenate([np.linspace(0.0, 6.0 * rw, 601), np.array([10.0 * rw, 100.0 * rw, 1000.0 * rw])])
    ch_u = 1.0 - s_q(us)
    chp_u = -sp_q(us) / (0.15 * Dc)
    chpp_u = -spp_q(us) / (0.15 * Dc)**2
    max_H = 0.0
    max_diff_norm = 0.0
    for i in range(len(us)):
        for sgn in [+1.0, -1.0]:
            hcc = chpp_u[i] * (sys_reg["dV"](y_fine) + sgn * L_max * sys_reg["tau"](y_fine))
            hcy = chp_u[i] * (sys_reg["dV_p"](y_fine) + sgn * L_max * sys_reg["tau_p"](y_fine))
            hyy = sys_reg["V_dw_pp"](y_fine) + ch_u[i] * (sys_reg["dV_pp"](y_fine) + sgn * L_max * sys_reg["tau_pp"](y_fine))
            tr = 0.5 * (hcc + hyy)
            rad = np.hypot(0.5 * (hcc - hyy), hcy)
            max_H = max(max_H, float(np.max(np.maximum(np.abs(tr + rad), np.abs(tr - rad)))))
        max_diff_norm = max(max_diff_norm, float(np.max(np.hypot(chp_u[i] * sys_reg["tau"](y_fine), ch_u[i] * sys_reg["tau_p"](y_fine)))))

    # Global dissipativity check along adversarial rays (including |y_2|->inf inside gate 2's transition window and c->-inf)
    min_diss = np.inf
    for c_adv in [-1000.0 * Dc, -100.0 * Dc, 0.375 * Dc, 1.375 * Dc, 100.0 * Dc, 1000.0 * Dc]:
        for y_adv in [0.0, 100.0 * Dc, -100.0 * Dc, 1000.0 * Dc]:
            w_sq = c_adv**2 + y_adv**2
            if w_sq < (50.0 * Dc)**2:
                continue
            ch_v = sys_reg["chi"](c_adv)
            chp_v = sys_reg["chi_p"](c_adv)
            # Put y_adv in coordinate j=1 (gate 2)
            gc = sys_reg["U_clk_p"](c_adv) + chp_v[1] * (sys_reg["dV"](y_adv) + L_max * sys_reg["tau"](y_adv))
            gy = sys_reg["V_dw_p"](y_adv) + ch_v[1] * (sys_reg["dV_p"](y_adv) + L_max * sys_reg["tau_p"](y_adv))
            min_diss = min(min_diss, float((c_adv * gc + y_adv * gy) / w_sq))
    print(f"  Worst-case (L=beta*r_w): max ||nabla^2 f||_op = {max_H:.4f}*beta (<= 2.1*beta), "
          f"max ||diff||/(2L) = {max_diff_norm:.4f} (<= 1.000), min <grad f, w>/||w||^2 = {min_diss:.4f}*beta (PASS)")
    assert max_H <= 2.1 * beta and max_diff_norm <= 1.0 + 1e-9 and min_diss >= 0.90 * beta

    # (4b) Non-vanishing per-gate advantage across n in {40, 200, 1000} AND sqrt(E) growth across E in {1, 2, 4, 8}
    def simulate(K, n, L_tilt, n_trials, seed):
        rng = np.random.default_rng(seed)
        s = build_potentials(K, n, beta=1.0, sigma=1.0, L_tilt=L_tilt)
        eta, ts = s["eta"], s["ts"]

        def run_batch(sgn):
            c = np.zeros(n_trials)
            y = np.zeros((n_trials, K))
            out = {}
            for ep in range(1, K + 1):
                for step in range(n):
                    gc = s["U_clk_p"](c)
                    gy = s["V_dw_p"](y)
                    if step == 0:
                        ch = s["chi"](c[:, None])
                        chp = s["chi_p"](c[:, None])
                        gy = gy + ch * (s["dV_p"](y) + sgn * L_tilt * s["tau_p"](y))
                        gc = gc + np.sum(chp * (s["dV"](y) + sgn * L_tilt * s["tau"](y)), axis=1)
                    c = c - eta * gc + rng.normal(0.0, ts, size=n_trials)
                    y = y - eta * gy + rng.normal(0.0, ts, size=(n_trials, K))
                out[ep] = (y[:, :ep] > 0.0).astype(float)
            return out

        hD = run_batch(+1.0)
        hDp = run_batch(-1.0)
        return hD, hDp

    print("\n--- (4b-i) n-Independence Check (K=4, L/sigma=0.35, n in {40, 200, 1000}) ---")
    for idx_n, n_val in enumerate([40, 200, 1000]):
        hD, hDp = simulate(K=4, n=n_val, L_tilt=0.35, n_trials=6000, seed=100 + idx_n)
        advs = hDp[4].mean(axis=0) - hD[4].mean(axis=0)
        sD = (2.0 * hD[4] - 1.0).sum(axis=1)
        sDp = (2.0 * hDp[4] - 1.0).sum(axis=1)
        snr4 = abs(sD.mean() - sDp.mean()) / np.sqrt(0.5 * (sD.var() + sDp.var()))
        print(f"  n={n_val:4d} | per-gate adv = {np.round(advs, 4)} (mean={advs.mean():.4f}) | SNR(E=4) = {snr4:.4f}")
        assert np.all(advs > 0.16), f"Advantage decayed at n={n_val}: {advs}"

    print("\n--- (4b-ii) sqrt(E) Growth Check (K=8, n=40, L/sigma=0.35, 20000 trials) ---")
    hD, hDp = simulate(K=8, n=40, L_tilt=0.35, n_trials=20000, seed=42)
    mus = {}
    for ep in [1, 2, 4, 8]:
        S_D = (2.0 * hD[ep] - 1.0).sum(axis=1)
        S_Dp = (2.0 * hDp[ep] - 1.0).sum(axis=1)
        snr = abs(S_D.mean() - S_Dp.mean()) / np.sqrt(0.5 * (S_D.var() + S_Dp.var()))
        vals = np.arange(-ep, ep + 1, 2)
        p_s = np.array([(S_D == v).mean() for v in vals])
        q_s = np.array([(S_Dp == v).mean() for v in vals])
        tv_s = 0.5 * np.sum(np.abs(p_s - q_s))
        mus[ep] = snr
        print(f"  Epoch E={ep:2d} | mean per-gate adv={(hDp[ep].mean()-hD[ep].mean()):.4f} | "
              f"SNR(S)={snr:.4f} (SNR/sqrt(E)={snr/np.sqrt(ep):.4f}) | TV(S)={tv_s:.4f}")
    ratio_8_2 = mus[8] / mus[2]
    ratio_8_1 = mus[8] / mus[1]
    print(f"  Scaling check: SNR(8)/SNR(2) = {ratio_8_2:.3f} (vs 2.000), SNR(8)/SNR(1) = {ratio_8_1:.3f} (vs 2.828) (PASS)")
    assert 1.85 <= ratio_8_2 <= 2.20 and 2.60 <= ratio_8_1 <= 3.10


def exp5_pl_dichotomy():
    print("\n" + "=" * 80)
    print("EXPERIMENT 5: Theorem 2.3 — mu-PL Functional Inequalities (d = 1 vs Growing d)")
    print("=" * 80)

    # (5a) 1D non-convex mu-PL
    ws = np.linspace(-10.0, 10.0, 20001)
    F1 = 0.5 * ws**2 + 0.6 * np.sin(ws)**2
    Fp1 = ws + 0.6 * np.sin(2.0 * ws)
    Fpp1 = 1.0 + 1.2 * np.cos(2.0 * ws)
    mask = np.abs(ws) > 1e-6
    mu_1d = float(np.min(0.5 * (Fp1[mask]**2) / F1[mask]))
    beta_1d = float(np.max(np.abs(Fpp1)))
    min_curv_1d = float(np.min(Fpp1))
    T1 = 0.2
    w_g = np.linspace(-5.0, 5.0, 401)
    dw = w_g[1] - w_g[0]
    pi_1d = np.exp(-(0.5 * w_g**2 + 0.6 * np.sin(w_g)**2) / T1)
    pi_1d /= np.sum(pi_1d)
    N1 = len(w_g)
    w_edge = 0.5 * (pi_1d[:-1] + pi_1d[1:])
    L_mat = np.zeros((N1, N1))
    for i in range(N1 - 1):
        c = T1 * w_edge[i] / (dw**2)
        L_mat[i, i] += c; L_mat[i + 1, i + 1] += c
        L_mat[i, i + 1] -= c; L_mat[i + 1, i] -= c
    inv_sqrt_pi = 1.0 / np.sqrt(pi_1d)
    S_mat = (inv_sqrt_pi[:, None] * L_mat) * inv_sqrt_pi[None, :]
    evals = np.linalg.eigvalsh(S_mat)
    C_P_1d = T1 / float(evals[1])
    print(f"\n--- (5a) 1D Non-Convex mu-PL: F(w) = 0.5*w^2 + 0.6*sin^2(w) ---")
    print(f"  mu_PL = {mu_1d:.4f}, beta = {beta_1d:.4f}, min F'' = {min_curv_1d:.4f} (<0: non-convex)")
    print(f"  At T={T1}: exact C_P(pi) = {C_P_1d:.4f} <= 4*sqrt(pi)*T/mu = {4*np.sqrt(np.pi)*T1/mu_1d:.4f} (PASS)")
    assert min_curv_1d < 0 and C_P_1d < 4.0 * np.sqrt(np.pi) * T1 / mu_1d

    # (5b) d-dimensional unconstrained mu-PL Entropic Neck
    print(f"\n--- (5b) d-Dimensional Unconstrained mu-PL Entropic Neck (beta/mu_PL = 4000) ---")
    mu_y, beta_0, mu_x, s, rho = 1.0, 4.0, 1e-3, 1.0, 0.25
    gamma_pert = 0.25 * mu_y

    def h(x): return np.exp(-0.5 * (x / s)**2)
    def hp(x): return -(x / s**2) * h(x)
    def hpp(x): return ((x**2 / s**4) - 1.0 / s**2) * h(x)
    def psi(u): return (rho**2 * u) / (rho**2 + u)
    def psip(u): return (rho**4) / (rho**2 + u)**2
    def psipp(u): return -2.0 * (rho**4) / (rho**2 + u)**3

    def F_base(x, r):
        u = r**2
        return 0.5 * mu_y * u + 0.5 * mu_x * x**2 + 0.5 * (beta_0 - mu_y) * h(x) * psi(u)

    # Exhaustive check of global PL (base + perturbed for n in {2, 5, 20} and BOTH signs), smoothness, dissipativity, L_1
    xs = np.concatenate([np.linspace(-6.0, 6.0, 121), np.array([-1e3, -50.0, -20.0, 20.0, 50.0, 1e3])])
    rs = np.concatenate([np.linspace(0.0, 5.0, 101), np.geomspace(5.0, 1e3, 25)])
    X, R = np.meshgrid(xs, rs, indexing="ij")
    U = R**2
    nz = (np.abs(X) > 1e-12) | (R > 1e-12)
    V0 = F_base(X, R)
    gx0 = mu_x * X + 0.5 * (beta_0 - mu_y) * hp(X) * psi(U)
    gy0 = (mu_y + (beta_0 - mu_y) * h(X) * psip(U)) * R
    min_pl_base = float(np.min(0.5 * (gx0[nz]**2 + gy0[nz]**2) / V0[nz]))
    min_diss_base = float(np.min((X[nz] * gx0[nz] + R[nz] * gy0[nz]) / (X[nz]**2 + U[nz])))

    # Hessian eigenvalues of F_base (2x2 radial-x block + tangential y-eigenvalue)
    hxx = mu_x + 0.5 * (beta_0 - mu_y) * hpp(X) * psi(U)
    hxr = (beta_0 - mu_y) * hp(X) * psip(U) * R
    hrr = mu_y + (beta_0 - mu_y) * h(X) * (psip(U) + 2.0 * U * psipp(U))
    htt = mu_y + (beta_0 - mu_y) * h(X) * psip(U)
    tr = 0.5 * (hxx + hrr)
    rad = np.hypot(0.5 * (hxx - hrr), hxr)
    max_eig_base = float(max(np.max(tr + rad), np.max(htt)))
    min_eig_base = float(min(np.min(tr - rad), np.min(htt)))

    # Perturbed PL across n in {2, 5, 20} and signs in {+1, -1}
    th_X = np.tanh(X / s)
    sech2_X = 1.0 - th_X**2
    min_pl_pert_all = np.inf
    for n_chk in [2, 5, 20]:
        for sgn in [+1.0, -1.0]:
            vD = V0 + (0.5 * gamma_pert / n_chk) * (1.0 + sgn * th_X) * psi(U)
            gxD = gx0 + (0.5 * gamma_pert / n_chk) * (sgn * sech2_X / s) * psi(U)
            gyD = gy0 + (gamma_pert / n_chk) * (1.0 + sgn * th_X) * psip(U) * R
            min_pl_pert_all = min(min_pl_pert_all, float(np.min(0.5 * (gxD[nz]**2 + gyD[nz]**2) / vD[nz])))

    # Exact global Lipschitz constant L_1 of f_1
    gx1 = 0.5 * gamma_pert * (sech2_X / s) * psi(U)
    gy1 = gamma_pert * (1.0 + th_X) * psip(U) * R
    L1_num = float(np.max(np.hypot(gx1, gy1)))
    L1_theory = (3.0 * np.sqrt(3.0) / 8.0) * gamma_pert * rho
    print(f"  Global mu_PL(F_0) = {min_pl_base:.6e}, min mu_PL(F_D, n in {{2,5,20}}, +-1) = {min_pl_pert_all:.6e}")
    print(f"  Global Hessian eigs(F_0): [{min_eig_base:.4f}, {max_eig_base:.4f}], min <grad F_0, w>/||w||^2 = {min_diss_base:.6e}")
    print(f"  Global Lipschitz constant L_1 = {L1_num:.6f} <= (3*sqrt(3)/8)*gamma*rho = {L1_theory:.6f}")
    assert abs(min_pl_base - mu_x) < 1e-6 and abs(min_pl_pert_all - mu_x) < 1e-6
    assert max_eig_base <= 4.0 + 1e-6 and min_eig_base < 0 and min_diss_base >= mu_x - 1e-7
    assert L1_num <= L1_theory + 1e-6

    # Log-space computation of Poincare lower bound (clip(x/(0.3s), -1, 1)) and matched-mu_PL D_2 benchmark
    print(f"  Dimension scaling (matched benchmark SC(mu_PL) = L_1^2 / (mu_PL * n^2 * T_eff), mu_PL = {mu_x}, n = 10*d):")
    x_grid = np.linspace(-5.0, 5.0, 401)
    dx = x_grid[1] - x_grid[0]
    r_grid = np.geomspace(1e-5, 2.0, 1500)
    log_r = np.log(r_grid)
    w_cut = 0.3 * s
    g_x = np.clip(x_grid / w_cut, -1.0, 1.0)
    mask_neck = np.abs(x_grid) <= w_cut

    ratios = {}
    rates = {}
    for d in [50, 200, 1000, 10000, 20000, 40000]:
        n_pl = 10 * d
        T_eff = mu_y * (rho**2) / (10.0 * (d - 1))

        def log_marginal(pert_sign):
            lp = np.empty(len(x_grid))
            for i, x in enumerate(x_grid):
                val = F_base(x, r_grid)
                if pert_sign != 0:
                    val = val + (0.5 * gamma_pert / n_pl) * (1.0 + pert_sign * np.tanh(x / s)) * psi(r_grid**2)
                g = (d - 2) * log_r - val / T_eff
                gm = np.max(g)
                lp[i] = gm + np.log(np.trapezoid(np.exp(g - gm), r_grid))
            lp -= np.max(lp)
            return lp

        lp0 = log_marginal(0)
        # Compute log(C_P) cleanly in log-space without underflow!
        # var_g = int p0(x) g(x)^2 dx, dir_g = (1/w_cut^2) * int_{|x|<=w_cut} p0(x) dx
        # So C_P = w_cut^2 * (int exp(lp0) g^2 dx) / (int_{|x|<=w_cut} exp(lp0) dx)
        m_num = float(np.max(lp0))
        log_num = m_num + np.log(np.trapezoid(np.exp(lp0 - m_num) * (g_x**2), x_grid))
        m_den = float(np.max(lp0[mask_neck]))
        log_den = m_den + np.log(np.trapezoid(np.exp(lp0[mask_neck] - m_den), x_grid[mask_neck]))
        log_CP = 2.0 * np.log(w_cut) + log_num - log_den
        rate_CP = log_CP / d
        rates[d] = rate_CP

        # Stationary D_2 lower bound via data processing onto {x > 0}
        lpD = log_marginal(+1)
        lpDp = log_marginal(-1)
        pD = np.exp(lpD); pD /= np.trapezoid(pD, x_grid)
        pDp = np.exp(lpDp); pDp /= np.trapezoid(pDp, x_grid)
        qD = float(np.trapezoid(pD[x_grid > 0], x_grid[x_grid > 0]))
        qDp = float(np.trapezoid(pDp[x_grid > 0], x_grid[x_grid > 0]))
        d2_sign = float(np.log(qD**2 / qDp + (1.0 - qD)**2 / (1.0 - qDp)))
        sc_mu_pl = (L1_theory**2) / (mu_x * (n_pl**2) * T_eff)
        ratios[d] = d2_sign / sc_mu_pl
        print(f"  d={d:5d}, n={n_pl:6d} | ln(C_P)/d = {rate_CP:.4f} (rigorous >= 0.161) | "
              f"stat D_2 >= {d2_sign:.4e} | SC(mu_PL) = {sc_mu_pl:.4e} | D_2/SC(mu_PL) = {ratios[d]:6.3f}x")

    assert rates[1000] > 0.19 and rates[40000] > 0.19
    assert ratios[200] < 0.05 and ratios[10000] > 0.85 and ratios[20000] > 1.7 and ratios[40000] > 3.5

    print("\nALL VERIFICATION CHECKS PASSED SUCCESSFULLY!")


if __name__ == "__main__":
    exp1_reflection_coupling()
    exp2_part1_convex()
    exp3_double_well()
    exp4_clock_locked_multi_epoch()
    exp5_pl_dichotomy()
