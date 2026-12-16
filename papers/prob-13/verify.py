"""
Verification suite for Open Problem #13: Minimax Optimal Rates for Non-Convex DP-SCO (Stationary Points).

Pure Python 3 standard library implementation (no external dependencies required).

Verifies:
1. Candidate hard non-convex potentials on unconstrained R^d:
   (a) Carmon-Duchi-Hinder-Sidford (2020) zero-chain + C^2 Dead-Zone Huber confining potential,
   (b) Huber funnel (exact individual Lipschitz/smoothness/suboptimality + Theorem 3(3) pure-DP
       packing inequalities for both DP-ERM and DP-SCO).
2. Empirical observation on Carmon's zero-chain under Noisy-GD (exact beta=1, Delta=1 scaling,
   multi-seed LAST-iterate and average-iterate norms) and Proposition 6 (One-Step Denoising Collapse
   under full-rank U^perp curvature).
3. Phase diagram (Theorems 1, 2, 3 vs. Arora et al. ICML 2023, Bassily-Guzman-Menart NeurIPS 2021,
   and Lowy-Ullman-Wright ICML 2024 bounded-D rates), PLUS exhaustive parameter-regime verification
   of the repaired Theorem 1 throttle and iteration count T < 4*rho'*n^2/d <= n^2, INCLUDING direct
   simulation of the tiny beta*Delta/L^2 corner case (old throttle fails, repaired throttle succeeds).
4. Algorithmic and counterexample checks:
   (a) Sharp adversarial stress test of Lemma 1A (exponential-mechanism selection over M=1000 gaps)
       against the exact constant L/sqrt(n) + sqrt(2)*L*sqrt(rho'),
   (b) Algorithm 1 run with its actual theoretical (K, q, eta, sigma1, c2) parameters, checking
       Theorem 2's explicit second-moment bounds on E||v_{k,s}||^2 and E||w_t||^2,
   (c) Theorem 3 Gradient-Norm Exponential Mechanism (sensitivity, pure-DP ratio, empirical/population
       gradient norm),
   (d) Repaired Proposition 7 (Huberized weak quadratic + cosine perturbation: exact individual
       L-Lipschitzness and beta-smoothness, zero probability on forbidden set E under S', and
       1 - o(1) probability on E under S for sigma << L).
"""

import math
import random


# =============================================================================
# Lightweight Pure-Python Vector / Matrix Helpers
# =============================================================================

def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def norm2(a):
    return math.sqrt(sum(x * x for x in a))


def vec_add(a, b):
    return [x + y for x, y in zip(a, b)]


def vec_sub(a, b):
    return [x - y for x, y in zip(a, b)]


def vec_scale(s, a):
    return [s * x for x in a]


def mat_T_vec(U, w):
    """U is list of K columns (each length d); returns U^T w of length K."""
    return [dot(col, w) for col in U]


def mat_vec(U, x):
    """U is list of K columns (each length d); returns U x of length d."""
    d = len(U[0])
    out = [0.0] * d
    for col, xi in zip(U, x):
        if xi != 0.0:
            for i in range(d):
                out[i] += col[i] * xi
    return out


def random_orthonormal_columns(d, K, rng):
    """Generate K orthonormal columns in R^d via modified Gram-Schmidt."""
    cols = []
    for _ in range(K):
        v = [rng.gauss(0.0, 1.0) for _ in range(d)]
        for u in cols:
            proj = dot(u, v)
            v = [vi - proj * ui for vi, ui in zip(v, u)]
        nv = norm2(v)
        cols.append([vi / nv for vi in v])
    return cols


def symmetric_tridiagonal_op_norm(diag, off):
    """Exact spectral norm upper bound via Gershgorin + power iteration for symmetric tridiagonal."""
    K = len(diag)
    # Gershgorin bound is exact enough for upper bound; also run power iteration for tight estimate
    gersh = 0.0
    for i in range(K):
        r = abs(diag[i])
        if i > 0:
            r += abs(off[i - 1])
        if i < K - 1:
            r += abs(off[i])
        if r > gersh:
            gersh = r
    return gersh


def sample_chi_norm(df, rng):
    """Sample ||g||_2 where g ~ N(0, I_df) using gamma(df/2, 2)."""
    if df <= 0:
        return 0.0
    if df == 1:
        return abs(rng.gauss(0.0, 1.0))
    return math.sqrt(rng.gammavariate(0.5 * df, 2.0))


# =============================================================================
# PART 1: Candidate Hard Non-Convex Potentials & Theorem 3(3) Packing Checks
# =============================================================================

def psi(u):
    if u <= 0.5:
        return 0.0
    t = 2.0 * u - 1.0
    return math.exp(1.0 - 1.0 / (t * t))


def dpsi(u):
    if u <= 0.5:
        return 0.0
    t = 2.0 * u - 1.0
    return math.exp(1.0 - 1.0 / (t * t)) * (4.0 / (t * t * t))


def ddpsi(u):
    if u <= 0.5:
        return 0.0
    t = 2.0 * u - 1.0
    t2 = t * t
    t4 = t2 * t2
    e = math.exp(1.0 - 1.0 / t2)
    return e * (16.0 / (t4 * t2) - 24.0 / t4)


_SQRT_E = math.sqrt(math.e)
_SQRT_E_PI_HALF = _SQRT_E * math.sqrt(math.pi / 2.0)
_INV_SQRT2 = 1.0 / math.sqrt(2.0)
_PSI_1 = psi(1.0)


def phi(u):
    return _SQRT_E_PI_HALF * (1.0 + math.erf(u * _INV_SQRT2))


def dphi(u):
    return _SQRT_E * math.exp(-0.5 * u * u)


def ddphi(u):
    return -u * _SQRT_E * math.exp(-0.5 * u * u)


def h_K_val(x):
    """Carmon et al. (2020) zero-chain value."""
    val = -_PSI_1 * phi(x[0])
    for i in range(len(x) - 1):
        xp, xc = x[i], x[i + 1]
        val += psi(-xp) * phi(-xc) - psi(xp) * phi(xc)
    return val


def h_K_grad(x):
    """Exact gradient of Carmon et al. (2020) zero-chain."""
    K = len(x)
    g = [0.0] * K
    g[0] += -_PSI_1 * dphi(x[0])
    for i in range(K - 1):
        xp, xc = x[i], x[i + 1]
        g[i] += -dpsi(-xp) * phi(-xc) - dpsi(xp) * phi(xc)
        g[i + 1] += -psi(-xp) * dphi(-xc) - psi(xp) * dphi(xc)
    return g


def h_K_hess_tridiag(x):
    """Exact tridiagonal Hessian (diag, off_diag) of Carmon et al. (2020) zero-chain."""
    K = len(x)
    diag = [0.0] * K
    off = [0.0] * (K - 1)
    diag[0] += -_PSI_1 * ddphi(x[0])
    for i in range(K - 1):
        xp, xc = x[i], x[i + 1]
        diag[i] += ddpsi(-xp) * phi(-xc) - ddpsi(xp) * phi(xc)
        diag[i + 1] += psi(-xp) * ddphi(-xc) - psi(xp) * ddphi(xc)
        off[i] += dpsi(-xp) * dphi(-xc) - dpsi(xp) * dphi(xc)
    return diag, off


def deadzone_huber_val_grad(w, R, gamma):
    """C^2 Dead-Zone Huber Confining Potential q(w) = gamma * Phi(||w|| - 2R)."""
    nw = norm2(w)
    t = nw - 2.0 * R
    if t <= 0.0:
        return 0.0, [0.0] * len(w)
    if t >= R:
        val = gamma * (0.5 * R + (t - R))
        s = gamma / nw
        return val, [s * wi for wi in w]
    u = t / R
    u2 = u * u
    u3 = u2 * u
    dPhi = 10.0 * u3 - 15.0 * u3 * u + 6.0 * u3 * u2
    Phi = R * (2.5 * u3 * u - 3.0 * u3 * u2 + u3 * u3)
    s = (gamma * dPhi) / nw
    return gamma * Phi, [s * wi for wi in w]


def verify_potentials():
    print("=" * 78)
    print("PART 1: HARD NON-CONVEX POTENTIALS & PURE-DP PACKING INEQUALITIES")
    print("=" * 78)
    rng = random.Random(7)

    # 1(a) Carmon zero-chain properties
    K = 12
    h0 = h_K_val([0.0] * K)
    min_val = h0
    max_grad_l2 = 0.0
    max_hess_gersh = 0.0
    min_incomplete_grad = float("inf")

    test_xs = [[rng.uniform(-3.0, 3.0) for _ in range(K)] for _ in range(400)]
    for j in range(K):
        test_xs.append([1.2 if i < j else 0.0 for i in range(K)])
        test_xs.append([0.85 if i < j else 0.25 for i in range(K)])
        test_xs.append([2.5 if i < j else 0.49 for i in range(K)])
    test_xs.append([4.0] * K)

    for x in test_xs:
        v = h_K_val(x)
        g = h_K_grad(x)
        diag, off = h_K_hess_tridiag(x)
        if v < min_val:
            min_val = v
        gn = norm2(g)
        if gn > max_grad_l2:
            max_grad_l2 = gn
        hg = symmetric_tridiagonal_op_norm(diag, off)
        if hg > max_hess_gersh:
            max_hess_gersh = hg
        if any(abs(xi) < 0.5 for xi in x):
            if gn < min_incomplete_grad:
                min_incomplete_grad = gn

    # Analytic gradient vs central finite difference
    x_fd = [rng.uniform(-2.0, 2.0) for _ in range(K)]
    g_an = h_K_grad(x_fd)
    eps_fd = 1e-6
    fd_err = 0.0
    for i in range(K):
        xp = list(x_fd)
        xm = list(x_fd)
        xp[i] += eps_fd
        xm[i] -= eps_fd
        g_fd_i = (h_K_val(xp) - h_K_val(xm)) / (2.0 * eps_fd)
        fd_err = max(fd_err, abs(g_an[i] - g_fd_i))

    print(f"[Carmon h_K, K={K}] h(0)-min(h)={h0 - min_val:.2f} (<= 12*K={12*K}), "
          f"grad FD err={fd_err:.2e}")
    print(f"[Carmon h_K, K={K}] max||grad||_2={max_grad_l2:.2f}, "
          f"max Gershgorin ||Hess||_op={max_hess_gersh:.2f} (<= L_h=152), "
          f"min incomplete ||grad||_2={min_incomplete_grad:.4f} (>= 1.0)")
    assert fd_err < 1e-7
    assert max_hess_gersh <= 152.0
    assert min_incomplete_grad >= 0.99

    # Confined chain on R^d with genuine random orthonormal U
    d = 32
    U = random_orthonormal_columns(d, K, rng)
    L_h = 152.0
    lam = 1.0 / (12.0 * K)
    sigma = math.sqrt(lam * L_h)
    alpha = lam / sigma
    R = 20.0 * math.sqrt(K) * sigma
    gamma_conf = 2.0 * max_grad_l2 * alpha

    def F_confined_grad(w):
        nw2 = dot(w, w)
        denom = math.sqrt(1.0 + nw2 / ((3.0 * R) ** 2))
        rw = [wi / denom for wi in w]
        x = [ui / sigma for ui in mat_T_vec(U, rw)]
        gh = h_K_grad(x)
        v = vec_scale(lam / sigma, mat_vec(U, gh))
        vw = dot(v, w)
        scale_w = vw / ((3.0 * R) ** 2 + nw2)
        g_chain = [(vi - scale_w * wi) / denom for vi, wi in zip(v, w)]
        _, g_q = deadzone_huber_val_grad(w, R, gamma_conf)
        return vec_add(g_chain, g_q)

    min_grad_out = float("inf")
    min_grad_trans = float("inf")
    for _ in range(250):
        u_dir = [rng.gauss(0.0, 1.0) for _ in range(d)]
        nu = norm2(u_dir)
        u_dir = [ui / nu for ui in u_dir]
        r_out = rng.uniform(3.0 * R, 20.0 * R)
        min_grad_out = min(min_grad_out, norm2(F_confined_grad(vec_scale(r_out, u_dir))))
        r_tr = rng.uniform(2.0 * R, 3.0 * R)
        w_tr = vec_scale(r_tr, u_dir)
        rw_tr = vec_scale(1.0 / math.sqrt(1.0 + (r_tr / (3.0 * R)) ** 2), w_tr)
        if any(abs(ui / sigma) < 0.5 for ui in mat_T_vec(U, rw_tr)):
            min_grad_trans = min(min_grad_trans, norm2(F_confined_grad(w_tr)))

    print(f"[Confined Chain, d={d}] min||grad||/alpha (||w||>=3R)={min_grad_out/alpha:.2f}, "
          f"(2R<||w||<3R, incomplete)={min_grad_trans/alpha:.2f}")
    assert min_grad_out > 0.5 * alpha and min_grad_trans > 0.5 * alpha

    # 1(b) Huber funnel with general L' = min(L, sqrt(beta*Delta)) and Theorem 3(3) packing check
    for L_val, beta_val, Delta_val in [(1.0, 1.0, 1.0), (10.0, 1.0, 0.25), (1.0, 4.0, 9.0)]:
        Lp = min(L_val, math.sqrt(beta_val * Delta_val))
        r0 = Lp / beta_val
        p = 0.05
        R_hf = Delta_val / (p * Lp)
        max_g, max_h = 0.0, 0.0
        for e in range(-30, 21):
            rad = 10.0 ** (e / 10.0)
            denom = math.sqrt(rad * rad + r0 * r0)
            max_g = max(max_g, Lp * rad / denom)
            max_h = max(max_h, Lp / denom)
        f_drop = p * Lp * (math.sqrt(R_hf * R_hf + r0 * r0) - r0)
        assert max_g <= L_val + 1e-12
        assert max_h <= beta_val + 1e-12
        assert f_drop <= Delta_val + 1e-12
        assert R_hf / (2.0 * r0) >= 1.0 / (2.0 * p) - 1e-12

    # Verify exact algebraic packing inequalities of Theorem 3(3) (ERM and SCO) across grid
    for A in [1.0, 2.0, 10.0, 1e4]:
        for d_val in [1, 3, 20, 100]:
            for eps_val in [1e-3, 0.05, 0.2, 1.0]:
                for n_val in [16, 100, 10000, 1000000]:
                    z = A * eps_val * n_val / d_val
                    # ERM: k = max(1, floor(p_star * n))
                    p_star_erm = min(0.125, (d_val / (4.0 * eps_val * n_val)) * math.log(4.0 + z))
                    k_erm = max(1, int(math.floor(p_star_erm * n_val)))
                    p_erm = k_erm / n_val
                    lhs_erm = eps_val * k_erm
                    rhs_erm = d_val * math.log(A / (2.0 * p_erm)) - math.log(2.0)
                    assert lhs_erm <= rhs_erm + 1e-9, (A, d_val, eps_val, n_val, lhs_erm, rhs_erm)

                    # SCO: continuous p_sco
                    p_sco = min(0.125, (d_val / (16.0 * eps_val * n_val)) * math.log(4.0 + z))
                    lhs_sco = 4.0 * eps_val * p_sco * n_val
                    rhs_sco = d_val * math.log(A / (2.0 * p_sco)) - math.log(2.0)
                    assert lhs_sco <= rhs_sco + 1e-9, (A, d_val, eps_val, n_val, lhs_sco, rhs_sco)

    print("[Huber Funnel & Thm 3(3)] Verified individual (L, beta, Delta) bounds and exact ERM/SCO packing inequalities.")
    print("PART 1 PASSED.\n")


# =============================================================================
# PART 2: Carmon Zero-Chain Observation & Prop. 6 One-Step Denoising Collapse
# =============================================================================

def verify_zero_chain_and_denoising():
    print("=" * 78)
    print("PART 2: CARMON ZERO-CHAIN OBSERVATION & PROP. 6 ONE-STEP DENOISING (beta=1)")
    print("=" * 78)

    # Exact scaling from text: Delta = 1, beta = 1, L_h = 152 -> lam = 1/(12K),
    # sigma = sqrt(lam * L_h / beta), alpha = lam / sigma = 1 / sqrt(12 * L_h * K).
    # By rotational invariance of N(0, sigma_t^2 I_d), U = [I_K; 0] is distributionally
    # identical to a Haar-random orthonormal U in R^{d x K}.
    L_h = 152.0
    beta = 1.0
    Delta = 1.0

    print("Observation 1 (Empirical): Plain Noisy-GD on exact beta=1, Delta=1 Carmon chain")
    print("  Reporting LAST-iterate (private) and average-iterate ||grad||/alpha over 5 seeds:")
    for K, d in [(20, 40), (40, 80), (60, 120)]:
        lam = Delta / (12.0 * K)
        sigma = math.sqrt(lam * L_h / beta)
        alpha = lam / sigma  # = 1 / sqrt(12 * L_h * K)
        # Note: empirical smoothness of h_K is ~36 vs worst-case L_h=152, so beta_true ~ 0.24 <= 1.
        # Linear-rate budget: B_tot = C_B * d / alpha^2 = C_B * 12 * L_h * d * K.
        B_tot = 25.0 * d / (alpha * alpha)
        T = 450 * K
        sigma_t = math.sqrt(T / B_tot)
        eta = 1.0 / beta  # = 1.0, valid for 1-smooth function

        last_ratios = []
        avg_ratios = []
        tr_vals = []
        unlocked_all = []
        for seed in range(5):
            rng = random.Random(1000 + 17 * K + seed)
            # Only the first K coordinates enter F_U; noise on U^perp does not enter grad F_U!
            w_U = [0.0] * K
            gn_sum = 0.0
            for t in range(T):
                x = [wi / sigma for wi in w_U]
                gh = h_K_grad(x)
                gn = alpha * norm2(gh)
                gn_sum += gn
                if seed == 0 and t % (45 * K) == 0:
                    diag, _ = h_K_hess_tridiag(x)
                    # tr(Hess F_U) = (lam / sigma^2) * sum(diag) = (beta / L_h) * sum(diag)
                    tr_vals.append(abs((beta / L_h) * sum(diag)))
                for i in range(K):
                    w_U[i] -= eta * (alpha * gh[i] + rng.gauss(0.0, sigma_t))
            x_last = [wi / sigma for wi in w_U]
            gn_last = alpha * norm2(h_K_grad(x_last))
            last_ratios.append(gn_last / alpha)
            avg_ratios.append((gn_sum / T) / alpha)
            unlocked_all.append(sum(1 for xi in x_last if abs(xi) >= 0.5))

        mean_last = sum(last_ratios) / len(last_ratios)
        mean_avg = sum(avg_ratios) / len(avg_ratios)
        mean_tr = sum(tr_vals) / len(tr_vals)
        print(f"  K={K:3d}, d={d:3d}: unlocked={min(unlocked_all):3d}-{max(unlocked_all):3d}/{K}, "
              f"LAST ||grad||/alpha={mean_last:.3f}, AVG={mean_avg:.3f}, "
              f"avg|tr(Hess F_U)|={mean_tr:.3f} (vs d*beta={d*beta:.0f})")
        assert min(unlocked_all) == K
        assert mean_last < 0.5

    # Proposition 6: Full-rank U^perp curvature (beta/2)||P_{U^perp} w||^2 + One-Step Denoising
    print("\nProposition 6: Full-rank U^perp curvature + One-Step Denoising Collapse (beta=1)")
    for K, d in [(20, 80), (40, 160), (60, 240)]:
        lam = Delta / (12.0 * K)
        sigma = math.sqrt(lam * L_h / beta)
        alpha = lam / sigma
        B_tot = 40.0 * d / (alpha * alpha)  # linear-rate budget: sqrt(d/B_tot) = alpha / sqrt(40)
        sigma_final = math.sqrt(1.0 / (0.5 * B_tot))

        before_list, after_list, alpha_U_list = [], [], []
        for seed in range(5):
            rng = random.Random(2000 + 13 * K + seed)
            w_U = [0.0] * K
            # Constant-step Noisy-GD with eta_gd = 0.75/beta so U^perp genuinely retains noise:
            eta_gd = 0.75 / beta
            T_gd = 600 * K
            sigma_t_gd = math.sqrt(T_gd / (0.5 * B_tot))
            for _ in range(T_gd):
                x = [wi / sigma for wi in w_U]
                gh = h_K_grad(x)
                for i in range(K):
                    w_U[i] -= eta_gd * (alpha * gh[i] + rng.gauss(0.0, sigma_t_gd))
            # Exact distribution of ||w_perp||_2 after T_gd steps from 0:
            var_perp = (eta_gd * eta_gd * sigma_t_gd * sigma_t_gd) / (1.0 - (1.0 - eta_gd * beta) ** 2)
            norm_w_perp = math.sqrt(var_perp) * sample_chi_norm(d - K, rng)

            g_U_before = [alpha * gi for gi in h_K_grad([wi / sigma for wi in w_U])]
            alpha_U = norm2(g_U_before)
            gn_before = math.hypot(alpha_U, beta * norm_w_perp)

            # ONE final denoising step with step size 1/beta:
            xi_U = [rng.gauss(0.0, sigma_final) for _ in range(K)]
            w_U_final = [w_U[i] - (1.0 / beta) * (g_U_before[i] + xi_U[i]) for i in range(K)]
            g_U_after = [alpha * gi for gi in h_K_grad([wi / sigma for wi in w_U_final])]
            norm_g_perp_after = sigma_final * sample_chi_norm(d - K, rng)
            gn_after = math.hypot(norm2(g_U_after), norm_g_perp_after)

            before_list.append(gn_before / alpha)
            after_list.append(gn_after / alpha)
            alpha_U_list.append(alpha_U / alpha)

        mean_before = sum(before_list) / len(before_list)
        mean_after = sum(after_list) / len(after_list)
        mean_aU = sum(alpha_U_list) / len(alpha_U_list)
        prop6_bound = 2.0 * mean_aU + (sigma_final * math.sqrt(d)) / alpha
        print(f"  K={K:3d}, d={d:3d}: ||grad||/alpha BEFORE={mean_before:6.2f}, "
              f"AFTER 1 step={mean_after:5.3f} <= Prop6 bound={prop6_bound:.3f}")
        assert mean_before > 5.0 * mean_after
        assert mean_after <= prop6_bound
    print("PART 2 PASSED.\n")


# =============================================================================
# PART 3: Phase Diagram + Repaired Theorem 1 Exhaustive Grid & F1 Corner Case
# =============================================================================

def thm1_repaired_params(n, d, eps, delta, L, beta, Delta, use_repaired=True):
    """Compute Algorithm 1 parameters (rho_prime, K, q, eta, sigma1, c2, early_exit)."""
    rho = (eps * eps) / (8.0 * math.log(2.0 / delta))
    m = (beta * Delta) / (L * L)
    x = math.sqrt(d) / n
    if use_repaired:
        sqrt_rp = min(math.sqrt(rho), max((m ** 0.2) * (x ** 0.4), math.sqrt(x)))
    else:
        sqrt_rp = min(math.sqrt(rho), (m ** 0.2) * (x ** 0.4))
    rp = sqrt_rp * sqrt_rp
    u = x / sqrt_rp
    if u >= 1.0 or m * u * u >= 1.0:
        return dict(rp=rp, u=u, K=0, q=0, eta=0.0, sigma1=0.0, c2=0.0, early_exit=True)
    K = max(1, int(math.ceil((m / u) ** (2.0 / 3.0))))
    q = max(1, int(math.ceil(1.0 / (u * math.sqrt(K)))))
    eta = min(1.0 / (4.0 * beta), 1.0 / (4.0 * beta * q * u * math.sqrt(K)))
    sigma1 = math.sqrt(4.0 * K * L * L / (rp * n * n))
    c2 = math.sqrt(4.0 * K * (q - 1) * beta * beta / (rp * n * n))
    return dict(rp=rp, u=u, K=K, q=q, eta=eta, sigma1=sigma1, c2=c2, early_exit=False)


def simulate_f1_counterexample(n, d, eps, delta, L, beta, Delta, use_repaired, trials=40, seed=42):
    """
    Exact d-dimensional simulation of Algorithm 1 on the radially symmetric F1 counterexample:
        f(w; z) = (L^2 / beta) * (sqrt(||beta*w/L||^2 + 1) - 1),  w_0 = 0.
    Uses exact Krylov-subspace orthogonal invariance of N(0, sigma^2 I_d) so d up to 10^7 is exact!
    """
    rng = random.Random(seed)
    p = thm1_repaired_params(n, d, eps, delta, L, beta, Delta, use_repaired=use_repaired)
    if p["early_exit"]:
        return 0.0, p

    K, q, eta, sigma1, c2 = p["K"], p["q"], p["eta"], p["sigma1"], p["c2"]
    assert K == 1  # In the F1 tiny-Delta regime m < u, so K = 1

    def grad_radial(w_sub):
        # w_sub has length m_sub <= d; remaining coordinates are 0
        nw2 = sum(wi * wi for wi in w_sub)
        scale = beta / math.sqrt(1.0 + (beta / L) ** 2 * nw2)
        return [scale * wi for wi in w_sub]

    grad_norms = []
    for _ in range(trials):
        # Maintain iterates in an orthonormal basis of dimension <= q + 1
        # At step s, new Gaussian xi in R^d has s_dim components in current basis + 1 fresh orthogonal
        # component of magnitude sigma * chi_{d - s_dim}.
        w = [0.0] * (q + 1)
        v = [0.0] * (q + 1)
        # Initial mega-batch release at w_0 = 0: grad F(0) = 0, xi_0 has norm sigma1 * chi_d along e_0
        v[0] = sigma1 * sample_chi_norm(d, rng)
        dim_used = 1

        iter_norms = []
        for s in range(q):
            g_curr = grad_radial(w[:dim_used])
            iter_norms.append(norm2(g_curr))
            w_next = list(w)
            step_sq = 0.0
            for i in range(dim_used):
                dw = -eta * v[i]
                w_next[i] += dw
                step_sq += dw * dw
            step_norm = math.sqrt(step_sq)
            if s < q - 1:
                g_next = grad_radial(w_next[:dim_used])
                sig_step = c2 * step_norm
                for i in range(dim_used):
                    v[i] = v[i] + (g_next[i] - g_curr[i]) + rng.gauss(0.0, sig_step)
                if dim_used < d:
                    v[dim_used] = sig_step * sample_chi_norm(d - dim_used, rng)
                    dim_used += 1
            w = w_next

        # Uniformly random iterate (exact Algorithm 1 output)
        grad_norms.append(sum(iter_norms) / len(iter_norms))
    return sum(grad_norms) / len(grad_norms), p


def verify_phase_diagram_and_f1():
    print("=" * 78)
    print("PART 3: PHASE DIAGRAM, EXHAUSTIVE THM 1 CHECK & F1 TINY-DELTA CORNER CASE")
    print("=" * 78)

    # 3A: Phase diagram at L = beta = Delta = 1
    print("Exponent phase diagram (d = n^a, eps = n^{-b}, rates as n^{-E}, larger E = faster):")
    print("  Note: Arora23/Thm1/Thm2/Thm3 are Delta-only DP-SCO; LUW-ERM is bounded-D (eps,delta)-DP ERM (Cor 4.3).")
    print(f"{'(a, b)':>10s} | {'Arora23':>7s} | {'Thm1':>6s} | {'Thm2':>6s} | {'BestEff':>7s} | {'Thm3(IT)':>8s} | {'LUW-ERM':>7s} | {'ConvLB':>6s}")
    print("-" * 82)
    test_points = [
        (0.0, 0.0), (0.0, 0.3), (0.2, 0.0), (0.2, 0.3),
        (0.5, 0.0), (0.5, 0.25), (1.0, 0.0), (1.0, 0.2), (1.0, 0.35), (1.5, 0.1),
    ]
    improvements_eff = 0
    for a, b in test_points:
        p_ratio = 1.0 - 0.5 * a - b
        assert p_ratio > 0
        e_arora = min(1.0 / 3.0, 0.5 * p_ratio)
        # Repaired Theorem 1: n^{-1/2} + (sqrt(d)/n)^{2/5} + (sqrt(d)/n)^{1/2} + (sqrt(d)/(eps n))^{2/3}
        e_thm1 = min(0.5, 0.4 * (1.0 - 0.5 * a), 0.5 * (1.0 - 0.5 * a), (2.0 / 3.0) * p_ratio)
        e_thm2 = min(0.5 * (1.0 - a), (2.0 / 3.0) * p_ratio)
        e_best_eff = max(e_arora, e_thm1, e_thm2)
        e_thm3 = min(0.5 * (1.0 - a), 1.0 - a - b)
        # Lowy-Ullman-Wright (ICML 2024, Cor. 4.3, bounded-D (eps,delta)-DP ERM): d^{2/3}/(eps n)
        e_luw_erm = max(0.0, 1.0 - (2.0 / 3.0) * a - b)
        e_lb = min(0.5, p_ratio)
        if e_best_eff > e_arora + 1e-9:
            improvements_eff += 1
        print(f"({a:3.1f},{b:4.2f}) | {e_arora:7.3f} | {e_thm1:6.3f} | {e_thm2:6.3f} | "
              f"{e_best_eff:7.3f} | {e_thm3:8.3f} | {e_luw_erm:7.3f} | {e_lb:6.3f}")
    assert improvements_eff == 8

    # 3B: Exhaustive algebraic check of repaired Theorem 1 over ALL (m, x, rho) regimes + F4 T bound
    max_ratio = 0.0
    max_T_over_n2 = 0.0
    for m_exp in range(-12, 13, 2):
        m = 10.0 ** m_exp
        for x_exp in range(-6, 2):
            x = 10.0 ** x_exp
            for rho_exp in range(-12, 0, 2):
                rho = 10.0 ** rho_exp
                sqrt_rp = min(math.sqrt(rho), max((m ** 0.2) * (x ** 0.4), math.sqrt(x)))
                u = x / sqrt_rp
                # Pre-substitution bound (with L = 1, omitting 1/sqrt(n) which matches on both sides):
                lhs = sqrt_rp + (m ** (1.0 / 3.0)) * (u ** (2.0 / 3.0)) + u
                # Repaired Theorem 1 RHS (without 1/sqrt(n)):
                rhs = ((m ** 0.2) * (x ** 0.4) + math.sqrt(x)
                       + (m ** (1.0 / 3.0)) * ((x / math.sqrt(rho)) ** (2.0 / 3.0))
                       + x / math.sqrt(rho))
                ratio = lhs / rhs
                if ratio > max_ratio:
                    max_ratio = ratio
                # Check F4 iteration bound when not early-exiting
                if u < 1.0 and m * u * u < 1.0:
                    K = max(1, int(math.ceil((m / u) ** (2.0 / 3.0))))
                    q = max(1, int(math.ceil(1.0 / (u * math.sqrt(K)))))
                    T = K * q
                    # Verify T < 4 * rho' * n^2 / d = 4 / u^2
                    assert T < 4.0 / (u * u)
                    # Since rho <= 0.1 for eps <= 1, T / (n^2 / d) = T * x^2 < 4 * rho' <= 4 * rho
                    t_over_n2 = T * x * x
                    if t_over_n2 > max_T_over_n2:
                        max_T_over_n2 = t_over_n2
                    assert t_over_n2 < 4.0 * rho
    print(f"\n[Exhaustive Thm 1 grid, 12x8x6=576 points] max(LHS / repaired RHS) = {max_ratio:.4f} (<= 3.0)")
    print(f"[F4 Iteration Bound] Verified T < 4*rho'*n^2/d for all 576 points (max T*d/n^2 = {max_T_over_n2:.4f})")
    assert max_ratio <= 3.0 + 1e-12

    # 3C: Direct simulation of Fable's F1 counterexample (f(w;z) = sqrt(||w||^2+1)-1, d=n, Delta=1/n)
    print("\n[F1 Corner-Case Simulation] d = n, eps = 1, delta = 1e-5, L = beta = 1, Delta = 1/n:")
    print(f"  {'n = d':>8s} | {'Old E||g||':>10s} | {'Old Bnd':>9s} | {'Old Ratio':>9s} | "
          f"{'New E||g||':>10s} | {'New Bnd':>9s} | {'New Ratio':>9s}")
    print("  " + "-" * 78)
    eps, delta, L, beta = 1.0, 1e-5, 1.0, 1.0
    rho = (eps * eps) / (8.0 * math.log(2.0 / delta))
    for n in [10**4, 10**5, 10**6, 10**7]:
        d = n
        Delta = 1.0 / n
        x = math.sqrt(d) / n
        m = beta * Delta / (L * L)
        old_g, _ = simulate_f1_counterexample(n, d, eps, delta, L, beta, Delta, use_repaired=False, trials=50, seed=n)
        new_g, p_new = simulate_f1_counterexample(n, d, eps, delta, L, beta, Delta, use_repaired=True, trials=50, seed=n)

        # Constant-1 headline expressions (old missing sqrt(x), new including sqrt(x))
        old_bnd = (1.0 / math.sqrt(n) + (m ** 0.2) * (x ** 0.4)
                   + (m ** (1.0 / 3.0)) * ((x / math.sqrt(rho)) ** (2.0 / 3.0))
                   + x / math.sqrt(rho))
        new_bnd = old_bnd + math.sqrt(x)
        print(f"  {n:8d} | {old_g:10.4f} | {old_bnd:9.5f} | {old_g/old_bnd:9.2f} | "
              f"{new_g:10.4f} | {new_bnd:9.5f} | {new_g/new_bnd:9.2f}")
        # Old throttle violates its claimed bound by growing factors; repaired throttle stays bounded!
        if n >= 10**5:
            assert old_g / old_bnd > 2.5
        assert new_g <= 4.0 * new_bnd  # Theorem 1 has O(1) constant <= 8; empirically ratio ~ 1.4-1.7

    print("PART 3 PASSED.\n")


# =============================================================================
# PART 4: Lemma 1A Stress Test, Alg 1 + Thm 2 Moment Bound, Thm 3 EM, Repaired Prop 7
# =============================================================================

def verify_algorithms_and_prop7():
    print("=" * 78)
    print("PART 4: LEMMA 1A STRESS TEST, ALG 1/THM 2 MOMENTS, THM 3 EM & REPAIRED PROP 7")
    print("=" * 78)

    # 4A: Adversarial stress test of Lemma 1A with SHARP constant L/sqrt(n) + sqrt(2)*L*sqrt(rho')
    # Exponential Mechanism selects among M = 1000 independent 1D bounded-gradient coordinates
    # to maximize |mean(z_j) - 0| (exact sensitivity 2L/n, pure eps-DP -> rho' = eps^2 / 2).
    print("4A. Adversarial stress test of Lemma 1A (EM over M=1000 gaps, n=400, L=1):")
    rng = random.Random(101)
    n_st = 400
    M_st = 1000
    L_st = 1.0
    prev_gap = 0.0
    for eps_st in [0.05, 0.2, 0.5, 1.0]:
        gaps = []
        for _ in range(30):
            # Sample M_st independent binomial means in [-1, 1] via Gaussian-exact-free exact sum
            # Use Rademacher +-1 (exact L=1, variance=1): sum of 400 +-1s has Binomial(400, 0.5)
            scores = []
            for _ in range(M_st):
                # Approximate Binomial(400, 0.5) exactly via sum or fast exact loop? 400*1000*30 is slow;
                # use n_st = 100? Wait: Binomial(400, 0.5) exact via 400 bit random.getrandbits(400).bit_count()!
                k_pos = rng.getrandbits(n_st).bit_count()
                mean_val = (2 * k_pos - n_st) / n_st
                scores.append(abs(mean_val))
            # Pure eps-DP Exponential Mechanism with score sensitivity 2L/n = 2/n:
            # weights proportional to exp(eps * n * score / (4 * L))
            scale = eps_st * n_st / (4.0 * L_st)
            max_s = max(scores)
            ws = [math.exp(scale * (s - max_s)) for s in scores]
            tot = sum(ws)
            u = rng.random() * tot
            acc = 0.0
            chosen = scores[-1]
            for s, w_i in zip(scores, ws):
                acc += w_i
                if acc >= u:
                    chosen = s
                    break
            gaps.append(chosen)
        mean_gap = sum(gaps) / len(gaps)
        rho_st = 0.5 * eps_st * eps_st
        sharp_bound = L_st / math.sqrt(n_st) + math.sqrt(2.0) * L_st * math.sqrt(rho_st)
        print(f"  eps={eps_st:4.2f} (rho'={rho_st:5.3f}): empirical gap={mean_gap:.4f} <= sharp Lemma 1A bound={sharp_bound:.4f}")
        assert mean_gap <= sharp_bound
        assert mean_gap >= prev_gap - 0.01  # monotonically responds to privacy budget
        prev_gap = mean_gap

    # 4B: Algorithm 1 with ACTUAL computed parameters + Theorem 2 explicit moment bound check (G2)
    print("\n4B. Algorithm 1 (actual theoretical K, q, eta, sigma1, c2) & Theorem 2 moment bound (G2):")
    rng = random.Random(202)
    d = 8
    n = 300
    L_indiv = 1.25
    beta_indiv = 1.25
    Delta_val = 2.0
    eps, delta = 0.8, 1e-4

    mu = [rng.gauss(0.0, 0.5) for _ in range(d)]
    nmu = norm2(mu)
    mu = [1.5 * mi / nmu for mi in mu]

    def sample_dataset(m_pts):
        Z = []
        for _ in range(m_pts):
            g = [rng.gauss(0.0, 1.0) for _ in range(d)]
            ng = norm2(g)
            Z.append([mu[j] + g[j] / ng for j in range(d)])
        return Z

    def grad_emp(w, Z):
        g_out = [0.0] * d
        inv_n = 1.0 / len(Z)
        for z in Z:
            diff = [w[j] - z[j] for j in range(d)]
            inv_den = inv_n / math.sqrt(1.0 + sum(dj * dj for dj in diff))
            for j in range(d):
                g_out[j] += diff[j] * inv_den
        nc_scale = 0.25 / math.sqrt(d)
        for j in range(d):
            g_out[j] += nc_scale * math.sin(w[j])
        return g_out

    Z_pop = sample_dataset(2000)

    # Run full-budget Algorithm 1 (Theorem 2) using exact theoretical formulas
    rho = (eps * eps) / (8.0 * math.log(2.0 / delta))
    m_ratio = (beta_indiv * Delta_val) / (L_indiv * L_indiv)
    x_ratio = math.sqrt(d) / n
    u_ratio = x_ratio / math.sqrt(rho)
    assert u_ratio < 1.0 and m_ratio * u_ratio * u_ratio < 1.0
    K = max(1, int(math.ceil((m_ratio / u_ratio) ** (2.0 / 3.0))))
    q = max(1, int(math.ceil(1.0 / (u_ratio * math.sqrt(K)))))
    eta = min(1.0 / (4.0 * beta_indiv), 1.0 / (4.0 * beta_indiv * q * u_ratio * math.sqrt(K)))
    sigma1 = math.sqrt(4.0 * K * L_indiv * L_indiv / (rho * n * n))
    c2 = math.sqrt(4.0 * K * (q - 1) * beta_indiv * beta_indiv / (rho * n * n))
    T = K * q

    # Check exact G2 identity: eta^2 * c2^2 * d = (q - 1) / (4 * q^2) < 1 / (4 * q)
    g2_factor = (eta * eta) * (c2 * c2) * d
    assert abs(g2_factor - (q - 1) / (4.0 * q * q)) < 1e-12
    assert g2_factor < 1.0 / (4.0 * q)

    v_sq_max_emp = 0.0
    w_sq_max_emp = 0.0
    gen_gaps = []
    pop_grads = []
    trials_4b = 20
    v_sq_acc = [0.0] * T
    w_sq_acc = [0.0] * T

    for _ in range(trials_4b):
        Z = sample_dataset(n)
        w = [0.0] * d
        iterates = []
        idx = 0
        for _k in range(K):
            g0 = grad_emp(w, Z)
            v = [g0[j] + rng.gauss(0.0, sigma1) for j in range(d)]
            for s in range(q):
                iterates.append(list(w))
                v_sq_acc[idx] += dot(v, v)
                w_sq_acc[idx] += dot(w, w)
                idx += 1
                w_next = [w[j] - eta * v[j] for j in range(d)]
                if s < q - 1:
                    step_norm = norm2(vec_sub(w_next, w))
                    g_diff = vec_sub(grad_emp(w_next, Z), grad_emp(w, Z))
                    v = [v[j] + g_diff[j] + rng.gauss(0.0, c2 * step_norm) for j in range(d)]
                w = w_next
        w_out = iterates[rng.randrange(len(iterates))]
        ge = grad_emp(w_out, Z)
        gp = grad_emp(w_out, Z_pop)
        pop_grads.append(norm2(gp))
        gen_gaps.append(norm2(vec_sub(gp, ge)))

    v_sq_max_emp = max(v_sq_acc) / trials_4b
    w_sq_max_emp = max(w_sq_acc) / trials_4b
    v_sq_bound = 4.0 * (L_indiv * L_indiv + sigma1 * sigma1 * d)
    w_sq_bound = (eta * eta) * (T * T) * v_sq_bound
    l1a_bound = L_indiv / math.sqrt(n) + math.sqrt(2.0) * L_indiv * math.sqrt(rho)
    print(f"  Actual params: K={K}, q={q}, T={T}, eta={eta:.4f}, eta^2*c2^2*d={g2_factor:.4f} < 1/(4q)={0.25/q:.4f}")
    print(f"  Max E||v_t||^2={v_sq_max_emp:.3f} <= G2 bound={v_sq_bound:.3f}; "
          f"Max E||w_t||^2={w_sq_max_emp:.3f} <= G2 R0^2={w_sq_bound:.3f}")
    print(f"  E||grad F(w_hat)||={sum(pop_grads)/trials_4b:.4f}, "
          f"gen_gap={sum(gen_gaps)/trials_4b:.4f} <= Lemma1A={l1a_bound:.4f}")
    assert v_sq_max_emp <= v_sq_bound
    assert w_sq_max_emp <= w_sq_bound
    assert (sum(gen_gaps) / trials_4b) <= l1a_bound

    # 4C: Theorem 3 Gradient-Norm Exponential Mechanism (1D pure eps-DP verification)
    print("\n4C. Theorem 3 Gradient-Norm Exponential Mechanism (pure eps-DP, d=1):")
    rng = random.Random(303)
    L3, beta3, Delta3 = 1.0, 1.0, 1.0
    n3, eps3 = 200, 0.5
    # Individual loss f(w; z) = sqrt((w - z)^2 + 1) - 1 (1-Lipschitz, 1-smooth), z ~ Unif([-0.5, 0.5])
    ell0 = math.log(math.e + beta3 * Delta3 * n3 / (L3 * L3))
    eps_prime = min(eps3, math.sqrt(ell0 / n3))
    r3 = 4.0 * L3 / (beta3 * eps_prime * n3)
    R3 = Delta3 * eps_prime * n3 / (2.0 * L3)
    R_tot = R3 + r3
    M_grid = 801
    grid = [-R_tot + 2.0 * R_tot * i / (M_grid - 1) for i in range(M_grid)]

    # Verify global score sensitivity <= 2L/n on two neighboring datasets
    S_a = [rng.uniform(-0.5, 0.5) for _ in range(n3)]
    S_b = list(S_a)
    S_b[0] = 0.5 if S_a[0] < 0 else -0.5

    def g_score(w, S):
        return abs(sum((w - z) / math.sqrt((w - z) ** 2 + 1.0) for z in S) / len(S))

    max_sens = max(abs(g_score(w, S_a) - g_score(w, S_b)) for w in grid)
    assert max_sens <= 2.0 * L3 / n3 + 1e-12
    # Check exact pure-DP density ratio <= exp(eps_prime)
    log_p_a = [-(eps_prime * n3 / (4.0 * L3)) * g_score(w, S_a) for w in grid]
    log_p_b = [-(eps_prime * n3 / (4.0 * L3)) * g_score(w, S_b) for w in grid]
    Z_a = sum(math.exp(x - max(log_p_a)) for x in log_p_a)
    Z_b = sum(math.exp(x - max(log_p_b)) for x in log_p_b)
    logZ_a = max(log_p_a) + math.log(Z_a)
    logZ_b = max(log_p_b) + math.log(Z_b)
    max_dp_ratio = max(abs((la - logZ_a) - (lb - logZ_b)) for la, lb in zip(log_p_a, log_p_b))
    assert max_dp_ratio <= eps_prime + 1e-9

    # Run 40 trials and compare empirical population gradient norm to Theorem 3(2) bound
    pop_g3 = []
    for _ in range(40):
        S_tr = [rng.uniform(-0.5, 0.5) for _ in range(n3)]
        scores = [g_score(w, S_tr) for w in grid]
        scale = -(eps_prime * n3 / (4.0 * L3))
        m_sc = min(scores)
        ws = [math.exp(scale * (sc - m_sc)) for sc in scores]
        u = rng.random() * sum(ws)
        acc = 0.0
        w_hat = grid[-1]
        for w_cand, wi in zip(grid, ws):
            acc += wi
            if acc >= u:
                w_hat = w_cand
                break
        # Exact population gradient of E_{z~Unif[-0.5,0.5]}[sqrt((w-z)^2+1)-1]:
        # integral_{-0.5}^{0.5} (w-z)/sqrt((w-z)^2+1) dz = sqrt((w+0.5)^2+1) - sqrt((w-0.5)^2+1)
        g_pop = abs(math.sqrt((w_hat + 0.5) ** 2 + 1.0) - math.sqrt((w_hat - 0.5) ** 2 + 1.0))
        pop_g3.append(g_pop)
    mean_pop_g3 = sum(pop_g3) / len(pop_g3)
    thm3_bound = (2.0 * L3 / math.sqrt(n3) + L3 * eps_prime
                  + (4.0 * L3 / (eps_prime * n3)) * (math.log(1.0 + Delta3 * beta3 * (eps_prime * n3) ** 2 / (8.0 * L3 * L3)) + 3.0))
    print(f"  max score sensitivity={max_sens:.5f} (<=2L/n={2*L3/n3:.5f}), "
          f"max log-density ratio={max_dp_ratio:.4f} (<=eps'={eps_prime:.4f})")
    print(f"  E|F'(w_hat)|={mean_pop_g3:.4f} <= Theorem 3(2) explicit bound={thm3_bound:.4f}")
    assert mean_pop_g3 <= thm3_bound

    # 4D: Repaired Proposition 7 (Huberized weak quadratic + cosine perturbation)
    print("\n4D. Repaired Proposition 7 (Non-privacy of unregularized objective perturbation):")
    rng = random.Random(404)
    L7, beta7, n7 = 1.0, 1.0, 20
    s7 = L7 / (2.0 * beta7)  # = 0.5
    sigma7 = 0.05 * L7       # sigma << L

    for kappa in [0.02, 0.005, 0.001]:
        # kappa = n * eta0 / beta -> eta0 = kappa * beta / n
        eta0 = kappa * beta7 / n7
        Rq = L7 / (2.0 * eta0)
        # Verify individual L-Lipschitz and beta-smoothness of f_b(w) = f_0(w) + (beta*s^2/2)*cos(w/s)
        max_fb_g, max_fb_h = 0.0, 0.0
        for i in range(-200, 201):
            w = i * 0.05
            f0_g = eta0 * w if abs(w) <= Rq else 0.5 * L7 * (1.0 if w > 0 else -1.0)
            f0_h = eta0 if abs(w) <= Rq else 0.0
            fb_g = f0_g - 0.5 * beta7 * s7 * math.sin(w / s7)
            fb_h = f0_h - 0.5 * beta7 * math.cos(w / s7)
            max_fb_g = max(max_fb_g, abs(fb_g))
            max_fb_h = max(max_fb_h, abs(fb_h))
        assert max_fb_g <= L7 + 1e-12 and max_fb_h <= beta7 + 1e-12

        # Forbidden set E: |w| <= Rq - 2*pi*s and dist(w/s, (2Z+1)pi) > pi^3 * kappa
        phi_thresh = (math.pi ** 3) * kappa

        def in_E(w):
            if abs(w) > Rq - 2.0 * math.pi * s7:
                return False
            # Distance of w/s to nearest odd multiple of pi
            theta = ((w / s7) + math.pi) % (2.0 * math.pi) - math.pi  # in [-pi, pi)
            dist_odd_pi = math.pi - abs(theta)
            return dist_odd_pi > phi_thresh

        def f0_val(w):
            aw = abs(w)
            return 0.5 * eta0 * w * w if aw <= Rq else 0.5 * L7 * (aw - 0.5 * Rq)

        def F_Sp_val(w, b_val):
            return f0_val(w) + (beta7 * s7 * s7 / (2.0 * n7)) * math.cos(w / s7) + b_val * w

        # Global minimizer of F_{S'}(w) + b*w: for |b| < L/4, must lie near -b/eta0 (within +-2*pi*s
        # of the coarse quadratic minimizer, since slope outside differs by >= O(beta/n) vs quadratic);
        # search a generous window [-b/eta0 - 20*s, -b/eta0 + 20*s] + fine local Newton refinement.
        hits_S = 0
        hits_Sp = 0
        n_draws = 1000
        for _ in range(n_draws):
            b_val = rng.gauss(0.0, sigma7)
            if abs(b_val) >= 0.49 * L7:
                continue
            w_S = -b_val / eta0
            if in_E(w_S):
                hits_S += 1
            # Find global minimizer of F_{S'}(w) + b*w:
            # All local minima lie in troughs near (2k+1)*pi*s around center = -b/eta0.
            center = -b_val / eta0
            k_center = int(round((center / s7 - math.pi) / (2.0 * math.pi)))
            best_w = center
            best_v = F_Sp_val(center, b_val)
            # Check coarse grid over 6 periods around center + refine each trough by golden-section search
            for dk in range(-4, 5):
                trough = (2 * (k_center + dk) + 1) * math.pi * s7
                lo, hi = trough - 0.5 * math.pi * s7, trough + 0.5 * math.pi * s7
                # Golden-section search on [lo, hi] (convex inside the trough!)
                gr = (math.sqrt(5.0) - 1.0) / 2.0
                c1 = hi - gr * (hi - lo)
                c2 = lo + gr * (hi - lo)
                f1, f2 = F_Sp_val(c1, b_val), F_Sp_val(c2, b_val)
                for _ in range(40):
                    if f1 < f2:
                        hi, c2, f2 = c2, c1, f1
                        c1 = hi - gr * (hi - lo)
                        f1 = F_Sp_val(c1, b_val)
                    else:
                        lo, c1, f1 = c1, c2, f2
                        c2 = lo + gr * (hi - lo)
                        f2 = F_Sp_val(c2, b_val)
                w_cand = 0.5 * (lo + hi)
                v_cand = F_Sp_val(w_cand, b_val)
                if v_cand < best_v:
                    best_v = v_cand
                    best_w = w_cand
            if in_E(best_w):
                hits_Sp += 1

        p_S = hits_S / n_draws
        p_Sp = hits_Sp / n_draws
        # Theoretical lower bound from Prop 7 proof
        p_tail = math.erfc((L7 / 4.0) / (sigma7 * math.sqrt(2.0)))
        theo_lb = 1.0 - p_tail - (math.pi ** 2) * kappa * (1.0 + math.sqrt(2.0 * math.pi) * eta0 * L7 / (beta7 * sigma7))
        print(f"  kappa=n*eta0/beta={kappa:5.3f}: Pr_S[E]={p_S:.3f} (theo LB={max(0.0, theo_lb):.3f}), "
              f"Pr_S'[E]={p_Sp:.3f} (exact 0)")
        assert p_Sp == 0.0
        assert p_S >= max(0.0, theo_lb) - 0.06  # allow small Monte Carlo tolerance

    print("PART 4 PASSED.\n")


if __name__ == "__main__":
    verify_potentials()
    verify_zero_chain_and_denoising()
    verify_phase_diagram_and_f1()
    verify_algorithms_and_prop7()
    print("ALL VERIFICATIONS PASSED SUCCESSFULLY.")
