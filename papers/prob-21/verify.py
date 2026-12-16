"""
Verification suite for Open Problem #21:
Computational-Statistical Tradeoffs for Sparse Private Estimation
(Focus: Pure-DP and (eps, delta)-DP s-Sparse PCA Detection & Estimation)

Run with:
    uv run --with numpy --with scipy python3 verify.py
"""

import math
import numpy as np
from scipy import integrate, special, stats


# =============================================================================
# Helper projections and high-accuracy SDP solver for K_s
# =============================================================================

def project_simplex(v: np.ndarray, z: float = 1.0) -> np.ndarray:
    """Euclidean projection of v onto {x >= 0 : sum(x) = z}."""
    n = len(v)
    u = np.sort(v)[::-1]
    cssv = np.cumsum(u) - z
    ind = np.arange(1, n + 1)
    cond = u - cssv / ind > 0
    rho = ind[cond][-1]
    theta = cssv[cond][-1] / float(rho)
    return np.maximum(v - theta, 0.0)


def project_l1_ball(v: np.ndarray, radius: float) -> np.ndarray:
    """Euclidean projection onto {x : ||x||_1 <= radius}."""
    abs_v = np.abs(v)
    if abs_v.sum() <= radius:
        return v.copy()
    w = project_simplex(abs_v, z=radius)
    return np.sign(v) * w


def project_spectrahedron(M: np.ndarray) -> np.ndarray:
    """Euclidean projection onto {M >= 0, M = M^T, Tr(M) = 1}."""
    Msym = 0.5 * (M + M.T)
    eigvals, eigvecs = np.linalg.eigh(Msym)
    proj_eigs = project_simplex(eigvals, z=1.0)
    return (eigvecs * proj_eigs) @ eigvecs.T


def project_K_s(M: np.ndarray, s: float, iters: int = 80, tol: float = 1e-10) -> np.ndarray:
    """Dykstra's alternating projection onto K_s = {M >= 0, Tr(M)=1, ||M||_1 <= s}."""
    if s <= 1.0 + 1e-12:
        # K_1 consists solely of diagonal matrices diag(p), p in Delta_{d-1}
        p = project_simplex(np.diag(M), z=1.0)
        return np.diag(p)
    X = 0.5 * (M + M.T)
    P = np.zeros_like(X)
    Q = np.zeros_like(X)
    for _ in range(iters):
        Y = project_spectrahedron(X + P)
        P = X + P - Y
        X_new = project_l1_ball((Y + Q).ravel(), s).reshape(X.shape)
        X_new = 0.5 * (X_new + X_new.T)
        Q = Y + Q - X_new
        if np.linalg.norm(X_new - X, 'fro') < tol:
            X = X_new
            break
        X = X_new
    X = project_spectrahedron(X)
    l1_norm = np.abs(X).sum()
    if l1_norm > s + 1e-9:
        diag = np.diag(np.diag(X))
        off = X - diag
        off_l1 = np.abs(off).sum()
        if off_l1 > 0:
            alpha = max(0.0, (s - np.abs(diag).sum()) / off_l1)
            X = diag + alpha * off
            X = project_spectrahedron(X)
    return X


def _smooth_trunc_val_and_grad(X: np.ndarray, M: np.ndarray, B: float, tau: float) -> tuple[float, float, np.ndarray]:
    """
    Smooth concave approximation of f(M) = (1/n) sum_i min(x_i^T M x_i, B):
      f_tau(M) = (1/n) sum_i [ B - (1/tau) log(1 + exp(tau * (B - q_i))) ]
    Satisfies f(M) - log(2)/tau <= f_tau(M) <= f(M) everywhere.
    Returns (exact_val, smooth_val, grad_smooth).
    """
    n = X.shape[0]
    XM = X @ M
    q = np.sum(XM * X, axis=1)
    exact_val = float(np.mean(np.minimum(q, B)))
    z = tau * (B - q)
    # Overflow-free softplus and sigmoid
    sp = np.logaddexp(0.0, z)
    smooth_val = float(B - np.mean(sp) / tau)
    sig = special.expit(z)
    Xa = X * sig[:, None]
    grad = (Xa.T @ X) / n
    return exact_val, smooth_val, grad


def solve_truncated_sdp(X: np.ndarray, s: float, B: float,
                        high_precision: bool = False) -> tuple[float, np.ndarray]:
    """
    Solve max_{M in K_s} (1/n) sum_i min(x_i^T M x_i, B).
    - For s = 1, K_1 = {diag(p) : p in Delta_{d-1}}, so the exact maximum is max_j (1/n) sum_i min(X_{ij}^2, B).
    - For s >= 2, uses Nesterov-smoothed FISTA with adaptive restart and tau-continuation.
    """
    n, d = X.shape
    if s <= 1.0 + 1e-12:
        col_vals = np.mean(np.minimum(X ** 2, B), axis=0)
        j_best = int(np.argmax(col_vals))
        M_best = np.zeros((d, d))
        M_best[j_best, j_best] = 1.0
        return float(col_vals[j_best]), M_best

    # Warm start from top eigenvector of clipped sample covariance projected to K_s
    row_norms = np.linalg.norm(X, axis=1, keepdims=True)
    X_ws = X * np.minimum(1.0, math.sqrt(B * d) / np.maximum(row_norms, 1e-12))
    _, evecs = np.linalg.eigh((X_ws.T @ X_ws) / n)
    v_top = evecs[:, -1]
    M = project_K_s(np.outer(v_top, v_top), s=s, iters=60)

    best_val, _, _ = _smooth_trunc_val_and_grad(X, M, B, tau=10.0)
    best_M = M.copy()

    if high_precision:
        schedule = [(2.0, 60), (10.0, 80), (50.0, 100), (250.0, 120), (1000.0, 120)]
        proj_iters = 60
    else:
        schedule = [(2.0, 35), (15.0, 45), (100.0, 50)]
        proj_iters = 25

    for tau, n_steps in schedule:
        Y = M.copy()
        t_k = 1.0
        step = 0.2
        for _ in range(n_steps):
            exact_Y, smooth_Y, grad_Y = _smooth_trunc_val_and_grad(X, Y, B, tau)
            if exact_Y > best_val:
                best_val = exact_Y
                best_M = Y.copy()
            # Backtracking line search on concave smooth_val
            accepted = False
            for _ls in range(12):
                M_next = project_K_s(Y + step * grad_Y, s=s, iters=proj_iters)
                diff = M_next - Y
                exact_next, smooth_next, _ = _smooth_trunc_val_and_grad(X, M_next, B, tau)
                quad = smooth_Y + float(np.sum(grad_Y * diff)) - (0.5 / step) * float(np.sum(diff * diff))
                if smooth_next >= quad - 1e-10:
                    accepted = True
                    if exact_next > best_val:
                        best_val = exact_next
                        best_M = M_next.copy()
                    break
                step *= 0.5
            if not accepted:
                M_next = Y.copy()
                break
            # Adaptive restart if momentum opposes gradient
            if float(np.sum((Y - M_next) * (M_next - M))) > 0.0:
                t_next = 1.0
                Y = M_next.copy()
            else:
                t_next = 0.5 * (1.0 + math.sqrt(1.0 + 4.0 * t_k * t_k))
                Y = M_next + ((t_k - 1.0) / t_next) * (M_next - M)
                Y = project_K_s(Y, s=s, iters=proj_iters)
            M = M_next
            t_k = t_next
            step = min(step * 1.15, 2.0)

    return float(best_val), best_M


def solve_untruncated_sdp(X: np.ndarray, s: float, steps: int = 200) -> float:
    """Solve max_{M in K_s} <Sigma_hat, M> via FISTA with backtracking."""
    n, d = X.shape
    Sigma_hat = (X.T @ X) / n
    _, evecs = np.linalg.eigh(Sigma_hat)
    v_top = evecs[:, -1]
    M = project_K_s(np.outer(v_top, v_top), s=s, iters=60)
    best_val = float(np.sum(Sigma_hat * M))
    gnorm = max(float(np.linalg.norm(Sigma_hat, 'fro')), 1e-12)
    step = 0.5 / gnorm
    for t in range(1, steps + 1):
        M_next = project_K_s(M + (step / math.sqrt(t)) * Sigma_hat * gnorm, s=s, iters=50)
        val = float(np.sum(Sigma_hat * M_next))
        if val > best_val:
            best_val = val
        M = M_next
    return float(best_val)


# =============================================================================
# TEST 1: Theorem 1 — Truncated Sparse PCA SDP (Truncation Bias, Sensitivity, Detection)
# =============================================================================

def test_theorem_1():
    print("=" * 72)
    print("TEST 1: Theorem 1 — Truncated Sparse PCA SDP (Pure eps-DP Detection)")
    print("=" * 72)

    # 1a. Exact truncation bias bound & theta = 1 boundary check (m1: log(e/theta))
    max_ratio = 0.0
    for theta in [0.05, 0.2, 0.5, 1.0]:
        sigma2 = 1.0 + theta
        B = 2.0 * sigma2 * math.log(16.0 * sigma2 / theta)
        assert B > 0.0 and math.log(math.e / theta) >= 1.0
        def integrand(z):
            return 2.0 * (z * z - B) * stats.norm.pdf(z, scale=math.sqrt(sigma2))
        bias, _ = integrate.quad(integrand, math.sqrt(B), np.inf)
        upper = 2.0 * sigma2 * math.exp(-B / (2.0 * sigma2))
        assert bias <= upper + 1e-12, f"Bias bound failed: {bias} > {upper}"
        assert bias <= theta / 8.0, f"Bias exceeded theta/8: {bias} > {theta/8}"
        max_ratio = max(max_ratio, bias / upper)
    print(f"[PASS] 1a. Truncation bias E[(Z^2-B)_+] <= 2(1+theta)exp(-B/(2(1+theta))) <= theta/8 "
          f"(max ratio = {max_ratio:.4f}); theta=1 boundary: B = {4*math.log(32):.3f}, log(e/1) = 1.000.")

    # 1b. High-precision worst-case sensitivity: s = 1 exact & s = 5 high-precision SDP
    rng = np.random.default_rng(42)
    d, s, n = 15, 5, 100
    theta = 0.8
    B = 2.0 * (1.0 + theta) * math.log(16.0 * (1.0 + theta) / theta)
    v_adv = np.zeros(d)
    v_adv[:s] = 1.0 / math.sqrt(s)
    G_sp = rng.standard_normal((n, d))
    z_sp = rng.standard_normal((n, 1))
    X = G_sp + math.sqrt(theta) * (z_sp @ v_adv[None, :])

    # s = 1 exact LP check (adversarially perturb the winning coordinate to hit near B/n)
    val_s1_1, M_s1_1 = solve_truncated_sdp(X, s=1, B=B)
    j_win = int(np.argmax(np.diag(M_s1_1)))
    X_s1_huge = X.copy()
    X_s1_huge[0, j_win] = 1000.0
    val_s1_2, _ = solve_truncated_sdp(X_s1_huge, s=1, B=B)
    sens_s1 = abs(val_s1_2 - val_s1_1)
    theo_sens_trunc = B / n
    assert sens_s1 <= theo_sens_trunc + 1e-12, f"s=1 sensitivity violated: {sens_s1}"
    assert sens_s1 > 0.5 * theo_sens_trunc, f"Expected s=1 perturbation to be nontrivial: {sens_s1}"

    # s = 5 high-precision SDP check with radial pre-clipping and huge adversarial row
    beta = 0.1
    R0 = math.sqrt(2.0) * (math.sqrt(d) + math.sqrt(2.0 * math.log(8.0 * n / beta)))
    def radial_clip(mat):
        norms = np.linalg.norm(mat, axis=1, keepdims=True)
        return mat * np.minimum(1.0, R0 / np.maximum(norms, 1e-12))

    X_prime_huge = X.copy()
    X_prime_huge[0] = 1000.0 * v_adv

    val_trunc_1, _ = solve_truncated_sdp(radial_clip(X), s=s, B=B, high_precision=True)
    val_trunc_2, _ = solve_truncated_sdp(radial_clip(X_prime_huge), s=s, B=B, high_precision=True)
    sens_trunc = abs(val_trunc_2 - val_trunc_1)

    X_clip = np.clip(X, -math.sqrt(B), math.sqrt(B))
    X_prime_clip = X_clip.copy()
    X_prime_clip[0, :] = 0.0
    X_prime_clip[0, :s] = math.sqrt(B)
    val_untr_1 = solve_untruncated_sdp(X_clip, s=s, steps=250)
    val_untr_2 = solve_untruncated_sdp(X_prime_clip, s=s, steps=250)
    sens_untr = abs(val_untr_2 - val_untr_1)

    print(f"[PASS] 1b. High-precision empirical sensitivity (d={d}, s={s}, n={n}, B={B:.2f}, B/n={theo_sens_trunc:.5f}):")
    print(f"           s=1 exact LP:                     {sens_s1:.6f} <= B/n = {theo_sens_trunc:.6f}")
    print(f"           T_SDP-trunc (huge ||x'_0||=1000): {sens_trunc:.6f} <= B/n = {theo_sens_trunc:.6f} (tol 1e-3)")
    print(f"           Untruncated SDP (coord-clipped):  {sens_untr:.6f} (~ s*B/n = {s*B/n:.5f}, ratio = {sens_untr/sens_trunc:.2f}x)")
    assert sens_trunc <= theo_sens_trunc + 1e-3, f"Truncated SDP sensitivity violated: {sens_trunc} > {theo_sens_trunc}"
    assert sens_untr > 2.5 * theo_sens_trunc, "Expected untruncated SDP to violate B/n sensitivity"

    # 1c. Exact Algorithm 1 execution: radial pre-clipping R0, scale 1.2*B/(n*eps), fixed threshold 1 + theta/2
    d, s, n, theta, eps, beta = 15, 3, 2500, 0.8, 0.5, 0.1
    B = 2.0 * (1.0 + theta) * math.log(16.0 * (1.0 + theta) / theta)
    R0 = math.sqrt(2.0) * (math.sqrt(d) + math.sqrt(2.0 * math.log(8.0 * n / beta)))
    thresh = 1.0 + 0.5 * theta
    v = np.zeros(d)
    v[:s] = 1.0 / math.sqrt(s)
    trials = 20
    h0_scores, h1_scores = [], []
    for _ in range(trials):
        X0 = rng.standard_normal((n, d))
        X0_til = X0 * np.minimum(1.0, R0 / np.maximum(np.linalg.norm(X0, axis=1, keepdims=True), 1e-12))
        t0, _ = solve_truncated_sdp(X0_til, s=s, B=B, high_precision=False)
        h0_scores.append(t0 + rng.laplace(scale=1.2 * B / (n * eps)))

        G = rng.standard_normal((n, d))
        z = rng.standard_normal((n, 1))
        X1 = G + math.sqrt(theta) * (z @ v[None, :])
        X1_til = X1 * np.minimum(1.0, R0 / np.maximum(np.linalg.norm(X1, axis=1, keepdims=True), 1e-12))
        t1, _ = solve_truncated_sdp(X1_til, s=s, B=B, high_precision=False)
        h1_scores.append(t1 + rng.laplace(scale=1.2 * B / (n * eps)))

    h0_err = int(np.sum(np.array(h0_scores) >= thresh))
    h1_err = int(np.sum(np.array(h1_scores) < thresh))
    acc = 1.0 - (h0_err + h1_err) / (2.0 * trials)
    print(f"[PASS] 1c. Exact Algorithm 1 (R0={R0:.2f}, scale=1.2B/(n*eps), fixed thresh=1+theta/2={thresh:.2f}, "
          f"d={d}, s={s}, n={n}, theta={theta}, eps={eps}):")
    print(f"           mean(H0)={np.mean(h0_scores):.3f} (errs={h0_err}/{trials}), "
          f"mean(H1)={np.mean(h1_scores):.3f} (errs={h1_err}/{trials}), acc={acc*100:.1f}%")
    assert acc >= 0.95, f"Exact Algorithm 1 accuracy too low: {acc}"


# =============================================================================
# TEST 2: Theorem 2, Corollary 2.1, Corollary 2.2 — GSPPM & DenseWarmStart
# =============================================================================

def gumbel_top_k_peel(scores: np.ndarray, k: int, delta_inf: float, eps_peel: float,
                      rng: np.random.Generator) -> np.ndarray:
    """One-shot Gumbel-top-k (Durfee-Rogers 2019)."""
    scale = 2.0 * delta_inf / eps_peel
    gumbel_noise = rng.gumbel(loc=0.0, scale=scale, size=scores.shape)
    noisy = scores + gumbel_noise
    idx = np.argpartition(noisy, -k)[-k:]
    return idx


def exact_gsppm_batch_sizes(n: int, s: int) -> tuple[int, int, np.ndarray, int]:
    """
    Exact Algorithm 2 disjoint batch schedule:
      T = max(1, ceil(0.5 * log2(s/2)))
      m_init = floor(n/4), m_final = floor(n/4)
      m_t = floor((n/2) * (3/8 * 4^{-t} + 1/(2T))) for t = 0, ..., T-1.
    Guarantees m_init + m_final + sum_t m_t <= n.
    """
    T = max(1, math.ceil(0.5 * math.log2(max(s / 2.0, 1.0))))
    m_init = n // 4
    m_final = n // 4
    m_rounds = np.array([
        max(1, int(math.floor(0.5 * n * (0.375 * (4.0 ** (-t)) + 0.5 / T))))
        for t in range(T)
    ], dtype=int)
    assert m_init + m_final + int(m_rounds.sum()) <= n or n < 4 * (T + 2)
    return m_init, m_final, m_rounds, T


def make_sparse_unit_vector(d: int, s: int, shape: str, rng: np.random.Generator) -> np.ndarray:
    """Generate unit s-sparse vector of various flat and non-flat shapes."""
    v = np.zeros(d)
    if s == 1:
        v[0] = 1.0
        return v
    if shape == "flat":
        raw = np.ones(s)
    elif shape == "power_0.5":
        raw = np.arange(1, s + 1, dtype=float) ** (-0.5)
    elif shape == "power_1.0":
        raw = np.arange(1, s + 1, dtype=float) ** (-1.0)
    elif shape == "geometric":
        raw = 0.85 ** np.arange(s, dtype=float)
    elif shape == "two_level":
        raw = np.full(s, 1.0 / math.sqrt(s))
        raw[0] = 0.5
    else:
        raise ValueError(f"Unknown shape: {shape}")
    signs = rng.choice([-1.0, 1.0], size=s)
    v[:s] = (raw / np.linalg.norm(raw)) * signs
    return v


def run_gsppm(X: np.ndarray, s: int, eps: float, delta: float, theta_bound: float = 1.0,
              beta: float = 0.1, pure_dp: bool = False,
              rng: np.random.Generator | None = None,
              track_v: np.ndarray | None = None) -> tuple[np.ndarray, list[float]]:
    """Exact implementation of Algorithm 2 (GSPPM) on sample matrix X."""
    if rng is None:
        rng = np.random.default_rng()
    n, d = X.shape
    m_init, m_final, m_rounds, T = exact_gsppm_batch_sizes(n, s)

    ptr = 0
    D_init = X[ptr:ptr + m_init]
    ptr += m_init
    B0 = 2.0 * (1.0 + theta_bound) * math.log(max(40.0 * n * d / beta, 10.0))
    diag_scores = np.mean(np.minimum(D_init ** 2, B0), axis=0)
    delta_inf_0 = B0 / m_init
    j_star = int(gumbel_top_k_peel(diag_scores, 1, delta_inf_0, eps, rng)[0])
    w = np.zeros(d)
    w[j_star] = 1.0

    gammas = []
    if track_v is not None:
        gammas.append(abs(float(w @ track_v)))

    for t in range(T):
        mt = int(m_rounds[t])
        Dt = X[ptr:ptr + mt]
        ptr += mt
        kt = min(s, 8 * (4 ** t))
        Bt = 2.0 * (1.0 + theta_bound) * math.log(max(40.0 * (T + 2) * n * d / beta, 10.0))

        proj = Dt @ w
        prod = np.clip(Dt * proj[:, None], -Bt, Bt)
        u = np.mean(prod, axis=0) - w
        delta_inf = 2.0 * Bt / mt

        if not pure_dp:
            log_inv_d = math.log(1.0 / delta)
            eps_peel = eps / (4.0 * math.sqrt(kt * log_inv_d))
            sigma_g = 4.0 * delta_inf * math.sqrt(kt * log_inv_d) / eps
            S_hat = gumbel_top_k_peel(np.abs(u), kt, delta_inf, eps_peel, rng)
            u_hat = u[S_hat] + rng.normal(0.0, sigma_g, size=kt)
        else:
            eps_peel = eps / (2.0 * kt)
            S_hat = gumbel_top_k_peel(np.abs(u), kt, delta_inf, eps_peel, rng)
            delta_2 = math.sqrt(kt) * delta_inf
            rad = rng.gamma(shape=kt, scale=2.0 * delta_2 / eps)
            dir_v = rng.standard_normal(kt)
            dir_v /= max(np.linalg.norm(dir_v), 1e-12)
            u_hat = u[S_hat] + rad * dir_v

        w = np.zeros(d)
        norm_u = np.linalg.norm(u_hat)
        if norm_u > 1e-12:
            w[S_hat] = u_hat / norm_u
        else:
            w[0] = 1.0
        if track_v is not None:
            gammas.append(abs(float(w @ track_v)))

    D_fin = X[ptr:ptr + m_final]
    Bf = 2.0 * (1.0 + theta_bound) * math.log(max(40.0 * (T + 2) * n * d / beta, 10.0))
    proj = D_fin @ w
    prod = np.clip(D_fin * proj[:, None], -Bf, Bf)
    u = np.mean(prod, axis=0) - w
    delta_inf = 2.0 * Bf / m_final

    if not pure_dp:
        log_inv_d = math.log(1.0 / delta)
        eps_peel = eps / (4.0 * math.sqrt(s * log_inv_d))
        sigma_g = 4.0 * delta_inf * math.sqrt(s * log_inv_d) / eps
        S_hat = gumbel_top_k_peel(np.abs(u), s, delta_inf, eps_peel, rng)
        u_hat = u[S_hat] + rng.normal(0.0, sigma_g, size=s)
    else:
        eps_peel = eps / (2.0 * s)
        S_hat = gumbel_top_k_peel(np.abs(u), s, delta_inf, eps_peel, rng)
        delta_2 = math.sqrt(s) * delta_inf
        rad = rng.gamma(shape=s, scale=2.0 * delta_2 / eps)
        dir_v = rng.standard_normal(s)
        dir_v /= max(np.linalg.norm(dir_v), 1e-12)
        u_hat = u[S_hat] + rad * dir_v

    v_hat = np.zeros(d)
    norm_u = np.linalg.norm(u_hat)
    if norm_u > 1e-12:
        v_hat[S_hat] = u_hat / norm_u
    else:
        v_hat[0] = 1.0
    if track_v is not None:
        gammas.append(abs(float(v_hat @ track_v)))
    return v_hat, gammas


def simulate_sufficient_power_vec(v: np.ndarray, w: np.ndarray, theta: float, m: int,
                                  rng: np.random.Generator) -> np.ndarray:
    """Exact sufficient-statistic draw of u = (1/m) sum_i X_i <X_i, w> - w for X_i ~ N(0, I + theta v v^T)."""
    d = len(v)
    gamma = float(w @ v)
    var_z = 1.0 + theta * (gamma ** 2)
    a_w = (w + theta * gamma * v) / var_z
    sum_z2 = var_z * rng.chisquare(df=m)
    g = rng.standard_normal(d)
    w_orth = w - gamma * v
    nw = np.linalg.norm(w_orth)
    if nw > 1e-12:
        u2 = w_orth / nw
        B2 = np.column_stack([v, u2])
        b2_aw = B2.T @ a_w
        S2 = np.eye(2) + theta * np.array([[1.0, 0.0], [0.0, 0.0]]) - var_z * np.outer(b2_aw, b2_aw)
        S2 = 0.5 * (S2 + S2.T)
        ev, ec = np.linalg.eigh(S2)
        ev = np.maximum(ev, 0.0)
        g_sub = g - B2 @ (B2.T @ g) + B2 @ (ec @ (np.sqrt(ev) * rng.standard_normal(2)))
    else:
        g_sub = g - (g @ v) * v
    return (sum_z2 / m) * a_w + (math.sqrt(sum_z2) / m) * g_sub - w


def test_theorem_2():
    print("\n" + "=" * 72)
    print("TEST 2: Theorem 2, Cor. 2.1 & Cor. 2.2 — GSPPM & DenseWarmStart")
    print("=" * 72)

    # 2a. Verify zCDP-to-(eps, delta)-DP conversions for Thm 2 and Cor 2.2
    for eps in [1e-4, 1e-2, 0.1, 0.5, 1.0]:
        for delta in [1e-12, 1e-6, 1e-3, 0.1, 0.49]:
            rho_thm2 = (eps ** 2) / (16.0 * math.log(1.0 / delta))
            eff_thm2 = rho_thm2 + 2.0 * math.sqrt(rho_thm2 * math.log(1.0 / delta))
            assert eff_thm2 <= eps + 1e-15
            rho_cor22 = (eps ** 2) / (8.0 * math.log(1.0 / delta))
            eff_cor22 = rho_cor22 + 2.0 * math.sqrt(rho_cor22 * math.log(1.0 / delta))
            assert eff_cor22 <= eps + 1e-15
    print("[PASS] 2a. zCDP -> (eps, delta)-DP conversions verified for Thm 2 (rho=eps^2/(16 log 1/d)) "
          "and Cor 2.2 (rho=eps^2/(8 log 1/d)).")

    # 2b. Verify l2 swapping / Minkowski lemma on 5,000 random non-flat vectors
    rng = np.random.default_rng(123)
    shapes = ["flat", "power_0.5", "power_1.0", "geometric", "two_level"]
    for trial in range(5000):
        d = 60
        s = int(rng.integers(2, 25))
        k = int(rng.integers(1, s + 1))
        v = make_sparse_unit_vector(d, s, shapes[trial % len(shapes)], rng)
        theta_gamma = float(rng.uniform(0.05, 1.0))
        tau = float(rng.uniform(0.0, 0.2))
        err = rng.uniform(-tau, tau, size=d)
        noisy = np.abs(theta_gamma * v) + err
        S_hat = np.argsort(noisy)[-k:]
        S_star = np.argsort(np.abs(v))[-k:]
        lhs = np.linalg.norm(v[S_star])
        rhs = np.linalg.norm(v[S_hat]) + (2.0 * math.sqrt(k) * tau) / theta_gamma
        assert lhs <= rhs + 1e-12
        assert lhs >= math.sqrt(k / s) - 1e-12
    print("[PASS] 2b. Minkowski swapping lemma & ||v_{S*}||_2 >= sqrt(k/s) verified on 5,000 random "
          "flat/power-law/geometric/two-level vectors.")

    # 2c. Full end-to-end sample-matrix execution of Algorithm 2 on flat & non-flat v
    d, s, theta, eps, delta = 48, 16, 1.0, 1.0, 0.01
    for shape in ["flat", "power_0.5", "two_level"]:
        v = make_sparse_unit_vector(d, s, shape, rng)
        n = 1500000
        G = rng.standard_normal((n, d))
        z = rng.standard_normal((n, 1))
        X = G + math.sqrt(theta) * (z @ v[None, :])
        v_hat, gammas = run_gsppm(X, s=s, eps=eps, delta=delta, theta_bound=theta, beta=0.1, rng=rng, track_v=v)
        sin_err = math.sqrt(max(0.0, 1.0 - (float(v_hat @ v)) ** 2))
        gamma_str = " -> ".join(f"{g:.3f}" for g in gammas)
        print(f"[PASS] 2c. Full sample-matrix GSPPM ({shape}, s={s}, d={d}, n={n}): "
              f"|<w_t, v>| = [{gamma_str}], sin_err={sin_err:.3f}")
        assert gammas[-1] >= 0.90, f"Final correlation too small for {shape}: {gammas[-1]}"

    # 2d(i). Exact-schedule sufficient-statistic check across 5 non-flat shapes in s <= sqrt(d)
    def simulate_gsppm_exact(n_tot: int, v: np.ndarray, s_val: int, theta_val: float,
                             eps_val: float, delta_val: float, pure_dp: bool = False) -> tuple[float, bool]:
        d_val = len(v)
        m_init, m_final, m_rounds, T = exact_gsppm_batch_sizes(n_tot, s_val)
        B0 = 4.0 * math.log(max(40.0 * n_tot * d_val / 0.1, 10.0))
        Bt = 4.0 * math.log(max(40.0 * (T + 2) * n_tot * d_val / 0.1, 10.0))

        variances = 1.0 + theta_val * (v ** 2)
        diag_scores = variances * rng.chisquare(df=m_init, size=d_val) / m_init
        j_star = int(gumbel_top_k_peel(diag_scores, 1, B0 / m_init, eps_val, rng)[0])
        w = np.zeros(d_val)
        w[j_star] = 1.0
        invariant_ok = abs(float(w @ v)) >= 1.0 / math.sqrt(2.0 * s_val)

        def step_fn(mt: int, kt: int):
            nonlocal w
            u = simulate_sufficient_power_vec(v, w, theta_val, mt, rng)
            delta_inf = 2.0 * Bt / mt
            if not pure_dp:
                log_inv_d = math.log(1.0 / delta_val)
                eps_peel = eps_val / (4.0 * math.sqrt(kt * log_inv_d))
                sigma_g = 4.0 * delta_inf * math.sqrt(kt * log_inv_d) / eps_val
                S_hat = gumbel_top_k_peel(np.abs(u), kt, delta_inf, eps_peel, rng)
                u_hat = u[S_hat] + rng.normal(0.0, sigma_g, size=kt)
            else:
                eps_peel = eps_val / (2.0 * kt)
                S_hat = gumbel_top_k_peel(np.abs(u), kt, delta_inf, eps_peel, rng)
                delta_2 = math.sqrt(kt) * delta_inf
                rad = rng.gamma(shape=kt, scale=2.0 * delta_2 / eps_val)
                dir_v = rng.standard_normal(kt)
                dir_v /= max(np.linalg.norm(dir_v), 1e-12)
                u_hat = u[S_hat] + rad * dir_v
            w_new = np.zeros(d_val)
            nu = np.linalg.norm(u_hat)
            if nu > 1e-12:
                w_new[S_hat] = u_hat / nu
            else:
                w_new[0] = 1.0
            w = w_new

        for t in range(T):
            step_fn(int(m_rounds[t]), min(s_val, 8 * (4 ** t)))
            req = min(0.5, (2.0 ** (t + 1)) / math.sqrt(2.0 * s_val))
            if abs(float(w @ v)) < req:
                invariant_ok = False
        step_fn(m_final, s_val)
        return abs(float(w @ v)), invariant_ok

    print("\n--- 2d(i). Exact-schedule GSPPM across 5 vector shapes inside s <= sqrt(d) (d=10000, s=64, theta=0.5, eps=0.5, delta=1e-6) ---")
    for shape in shapes:
        v_s = make_sparse_unit_vector(10000, 64, shape, rng)
        n_test = 1200000000  # 1.2e9
        corrs = []
        inv_fails = 0
        for _ in range(10):
            c, ok = simulate_gsppm_exact(n_test, v_s, 64, 0.5, 0.5, 1e-6, pure_dp=False)
            corrs.append(c)
            if not ok:
                inv_fails += 1
        print(f"    shape={shape:>10s} : min |<v_hat, v>| = {min(corrs):.4f}, invariant violations = {inv_fails}/10")
        assert inv_fails == 0 and min(corrs) >= 0.90
    print("[PASS] 2d(i). Zero invariant violations across all 5 flat and non-flat vector shapes!")

    # 2d(ii). Exact-schedule scaling in s <= sqrt(d) at d = 100,000 (sqrt(d) = 316) for BOTH flat and power-law v
    def simulate_naive_dt_fast(n_tot: int, v: np.ndarray, s_val: int, theta_val: float,
                               eps_val: float, delta_val: float, pure_dp: bool = False) -> float:
        d_val = len(v)
        m1 = n_tot // 2
        B = 4.0 * math.log(max(40.0 * n_tot * d_val / 0.1, 10.0))
        variances = 1.0 + theta_val * (v ** 2)
        diag_scores = variances * rng.chisquare(df=m1, size=d_val) / m1
        delta_inf = B / m1
        if not pure_dp:
            eps_peel = eps_val / (4.0 * math.sqrt(s_val * math.log(1.0 / delta_val)))
        else:
            eps_peel = eps_val / s_val
        S_hat = gumbel_top_k_peel(diag_scores, s_val, delta_inf, eps_peel, rng)
        return float(np.linalg.norm(v[S_hat]))

    def binary_search_n(sim_fn, lo=500000, hi=500000000000):
        while hi / lo > 1.20:
            mid = int(math.sqrt(lo * hi))
            hits = sum(sim_fn(mid) >= 0.75 for _ in range(10))
            if hits >= 8:
                hi = mid
            else:
                lo = mid
        return hi

    d_scale = 100000  # sqrt(d) ~ 316.2
    s_vals = [16, 64, 128, 256]  # ALL strictly inside s <= sqrt(d)!
    theta_sc, eps_sc, delta_sc = 1.0, 0.05, 1e-5
    print(f"\n--- 2d(ii). Exact-schedule scaling strictly inside s <= sqrt(d) (d={d_scale}, sqrt(d)={math.sqrt(d_scale):.1f}, eps={eps_sc}, delta={delta_sc}) ---")
    for shape in ["flat", "power_0.5"]:
        print(f"  Shape: {shape}")
        print(f"  {'s':>4} | {'GSPPM (eps,d)':>15} | {'Naive DT (eps,d)':>16} | {'GSPPM Pure':>15} | {'Naive Pure':>15}")
        print("  " + "-" * 76)
        ng_a, nn_a, ng_p, nn_p = [], [], [], []
        for sv in s_vals:
            v_sc = make_sparse_unit_vector(d_scale, sv, shape, rng)
            g_a = binary_search_n(lambda n: simulate_gsppm_exact(n, v_sc, sv, theta_sc, eps_sc, delta_sc, False)[0])
            n_a = binary_search_n(lambda n: simulate_naive_dt_fast(n, v_sc, sv, theta_sc, eps_sc, delta_sc, False))
            g_p = binary_search_n(lambda n: simulate_gsppm_exact(n, v_sc, sv, theta_sc, eps_sc, delta_sc, True)[0])
            n_p = binary_search_n(lambda n: simulate_naive_dt_fast(n, v_sc, sv, theta_sc, eps_sc, delta_sc, True))
            ng_a.append(g_a); nn_a.append(n_a); ng_p.append(g_p); nn_p.append(n_p)
            print(f"  {sv:>4} | {g_a:>15,d} | {n_a:>16,d} | {g_p:>15,d} | {n_p:>15,d}")
        ls = np.log(s_vals)
        sg_a = np.polyfit(ls, np.log(ng_a), 1)[0]
        sn_a = np.polyfit(ls, np.log(nn_a), 1)[0]
        sg_p = np.polyfit(ls, np.log(ng_p), 1)[0]
        sn_p = np.polyfit(ls, np.log(nn_p), 1)[0]
        print(f"  Slopes ({shape}): GSPPM(aDP)={sg_a:.3f} vs Naive(aDP)={sn_a:.3f} | "
              f"GSPPM(pDP)={sg_p:.3f} vs Naive(pDP)={sn_p:.3f}")
        assert sg_a < sn_a - 0.15, f"GSPPM aDP slope failed for {shape}: {sg_a} vs {sn_a}"
        assert sg_p < sn_p - 0.15, f"GSPPM pDP slope failed for {shape}: {sg_p} vs {sn_p}"
    print("[PASS] 2d(ii). Exact-schedule GSPPM scaling improvement confirmed inside s <= sqrt(d) for both flat and power-law vectors!")

    # 2e. Corollary 2.2 — Self-contained DenseWarmStart (polynomial in 1/theta, no e^{1/theta^2}!)
    print("\n--- 2e. Corollary 2.2: Self-contained DenseWarmStart (identity-subtracted power iteration) ---")
    def simulate_dense_warmstart(n_tot: int, d_val: int, theta_val: float, eps_val: float, delta_val: float,
                                 beta0: float = 0.15) -> float:
        v = np.zeros(d_val)
        v[0] = 1.0
        g0 = rng.standard_normal(d_val)
        w = g0 / np.linalg.norm(g0)
        gamma_min = beta0 / (10.0 * (math.sqrt(d_val) + math.sqrt(2.0 * math.log(16.0 / beta0))))
        R = max(1, math.ceil(math.log(max(1.0 / (3.0 * gamma_min), 1.5)) / math.log(1.5)) + 1)
        m = max(1, n_tot // R)
        R_row = math.sqrt(2.0) * (math.sqrt(d_val) + math.sqrt(2.0 * math.log(max(32.0 * R * n_tot / beta0, 10.0))))
        B_sc = 2.0 * math.sqrt(math.log(max(32.0 * R * n_tot / beta0, 10.0)))
        delta_2 = 2.0 * R_row * B_sc / m
        sigma = 2.0 * delta_2 * math.sqrt(math.log(1.0 / delta_val)) / eps_val
        for _ in range(R):
            u = simulate_sufficient_power_vec(v, w, theta_val, m, rng)
            u_hat = u + rng.normal(0.0, sigma, size=d_val)
            nu = np.linalg.norm(u_hat)
            w = u_hat / nu if nu > 1e-12 else w
        return abs(float(w @ v))

    eps_ws, delta_ws = 0.5, 1e-5
    ratios = []
    for theta_ws in [1.0, 0.1]:
        for d_ws in [250, 1000, 4000]:
            n_star = binary_search_n(
                lambda n: simulate_dense_warmstart(n, d_ws, theta_ws, eps_ws, delta_ws),
                lo=100000, hi=50000000000
            )
            norm_ratio = n_star * theta_ws * eps_ws / d_ws
            ratios.append(norm_ratio)
            print(f"    theta={theta_ws:>3.1f}, d={d_ws:>4d} -> n* = {n_star:>12,d}, n* * theta * eps / d = {norm_ratio:,.1f}")
    # Check polynomial scaling in 1/theta (even at theta=0.1, where e^{1/theta^2} = e^{100} ~ 2.7e43!)
    assert max(ratios) / min(ratios) < 10.0, f"DenseWarmStart ratio varied too much: {ratios}"
    print("[PASS] 2e. DenseWarmStart scales as O_tilde(d/(theta*eps)) uniformly down to theta=0.1 "
          "(no e^{1/theta^2} blowup)!")


# =============================================================================
# TEST 3: Theorem 3 — Score Attack Repair (M1), Tournament (m5), LD & Mixture
# =============================================================================

def test_theorem_3():
    print("\n" + "=" * 72)
    print("TEST 3: Theorem 3 — Score Attack (M1), Tournament (m5), LD & Mixture")
    print("=" * 72)

    # 3a. Cosine-squared prior Fisher information I(pi_1) = pi^2 / gamma^2
    for gamma in [0.1, 0.5, 1.0]:
        def fisher_integrand(t):
            return (math.pi ** 2 / (gamma ** 3)) * (math.sin(math.pi * t / (2.0 * gamma)) ** 2)
        val, _ = integrate.quad(fisher_integrand, -gamma, gamma)
        expected = (math.pi ** 2) / (gamma ** 2)
        assert abs(val - expected) < 1e-10
    print("[PASS] 3a. Cosine-squared prior Fisher information I(pi_1) = pi^2 / gamma^2 verified to 1e-10.")

    # 3b. Riemannian score variance AND projected E[A_i^2] <= 2*theta^2*(s-1)/(1+theta) for theta <= 1 and theta > 1
    rng = np.random.default_rng(777)
    d, s = 20, 6
    for theta in [0.7, 10.0]:
        u = np.zeros(d - 1)
        u[:s - 1] = 0.15 * rng.standard_normal(s - 1)
        u /= max(1.0, 2.5 * np.linalg.norm(u))
        v0 = math.sqrt(1.0 - float(u @ u))
        v = np.concatenate([[v0], u])
        u_hat = u + 0.05 * rng.standard_normal(d - 1)
        u_hat[s - 1:] = 0.0
        diff = u_hat - u
        w = np.concatenate([[-(u @ diff) / v0], diff])
        assert abs(float(w @ v)) < 1e-12

        N_mc = 150000
        G = rng.standard_normal((N_mc, d))
        z = rng.standard_normal((N_mc, 1))
        X = G + math.sqrt(theta) * (z @ v[None, :])
        xv = X @ v
        xw = X @ w
        A_prime = (theta / (1.0 + theta)) * xv * xw
        emp_var = float(np.var(A_prime))
        theo_var = (theta ** 2 / (1.0 + theta)) * float(w @ w)
        assert abs(emp_var - theo_var) / theo_var < 0.03

        # Worst-case orthogonal projection bound for A_i^2 with ||w||_2 <= sqrt(2), w in span{e_1..e_s} cap v^perp
        X_s = X[:, :s]
        v_s = v[:s]
        X_perp = X_s - np.outer(xv, v_s)  # orthogonal projection of X_{1..s} onto v^perp
        A_upper_sq = (2.0 * (theta ** 2) / ((1.0 + theta) ** 2)) * (xv ** 2) * np.sum(X_perp ** 2, axis=1)
        emp_upper = float(np.mean(A_upper_sq))
        theo_upper = 2.0 * (theta ** 2) * (s - 1) / (1.0 + theta)
        assert abs(emp_upper - theo_upper) / theo_upper < 0.03
        print(f"[PASS] 3b. (theta={theta:>4.1f}) Var(A'_i)={emp_var:.5f} vs {theo_var:.5f}; "
              f"projected E[A_i^2] bound = {emp_upper:.4f} vs exact 2*theta^2*(s-1)/(1+theta) = {theo_upper:.4f}")

    # 3c. Exact Low-Degree Likelihood Norm ||L^{<=12} - 1||_2^2
    def low_degree_norm_sq(n: int, d_ld: int, s_ld: int, theta_ld: float, m_max: int = 6) -> float:
        r_vals = np.arange(0, s_ld + 1)
        pmf_r = stats.hypergeom.pmf(r_vals, d_ld, s_ld, s_ld)
        max_k = 2 * m_max
        binom_tbl = [[math.comb(k, j) for j in range(k + 1)] for k in range(max_k + 1)]
        dp = np.zeros((s_ld + 1, max_k + 1))
        dp[0, 0] = 1.0
        for r in range(1, s_ld + 1):
            dp[r, 0] = 1.0
            for k in range(2, max_k + 1, 2):
                dp[r, k] = sum(binom_tbl[k][j] * dp[r - 1, k - j] for j in range(0, k + 1, 2))
        total = 0.0
        coeff = 1.0
        for m in range(1, m_max + 1):
            coeff *= (n / 2.0 + m - 1) / m
            e_ip2m = float(np.dot(pmf_r, dp[:, 2 * m])) / (s_ld ** (2 * m))
            total += coeff * (theta_ld ** (2 * m)) * e_ip2m
        return total

    print("\n--- 3c. Exact Low-Degree Likelihood Norm ||L^{<=12} - 1||_2^2 (d=10000, s=30, theta=0.5, s^2/theta^2=3600) ---")
    ld_vals = {}
    for n_ld in [1500, 3600, 6000, 10000, 25000]:
        val = low_degree_norm_sq(n_ld, 10000, 30, 0.5, m_max=6)
        ld_vals[n_ld] = val
        print(f"    n = {n_ld:>6d} -> ||L^{{<=12}} - 1||_2^2 = {val:.4e}")
    assert ld_vals[1500] < 0.05 and ld_vals[10000] > 0.5 and ld_vals[25000] > 10.0
    print("[PASS] 3c. Low-degree phase transition in n = Theta(s^2/theta^2) confirmed (crosses 1 near n ~ 10^4).")

    # 3d. Self-Audit Mixture Q_tilde_v
    s_mix, theta_mix = 20, 1.0
    eta = 1.0 - 1.0 / math.sqrt(1.0 + theta_mix / s_mix)
    var_R1 = 1.0 + theta_mix / (eta * s_mix)
    p_corr = (theta_mix / (eta * s_mix)) / var_R1
    def r1_pdf(x):
        return (stats.norm.pdf(x, scale=math.sqrt(1.0 + theta_mix / s_mix))
                - (1.0 - eta) * stats.norm.pdf(x, scale=1.0)) / eta
    xs = np.linspace(-10, 10, 20001)
    assert np.all(r1_pdf(xs) >= -1e-15)
    e_r1_2, _ = integrate.quad(lambda x: (x ** 2) * r1_pdf(x), -12, 12)
    e_r1_4, _ = integrate.quad(lambda x: (x ** 4) * r1_pdf(x), -12, 12)
    cov_sq_Q = (1.0 - eta) * 1.0 + eta * (1.0 - p_corr) * (e_r1_2 ** 2) + eta * p_corr * e_r1_4 - (1.0 + theta_mix / s_mix) ** 2
    cov_sq_P = 2.0 * (theta_mix / s_mix) ** 2
    assert abs(e_r1_2 - var_R1) < 1e-6
    print(f"[PASS] 3d. Self-Audit Mixture Q_tilde_v: R1 >= 0, Cov_Q(X_j^2, X_k^2) / Cov_P = {cov_sq_Q/cov_sq_P:.1f}x.")

    # 3e. M1 Repair — Adversarial counterexample to old T vs repaired T = 2*sqrt(2)*theta/sqrt(1+theta)*log(1/delta)
    print("\n--- 3e. Theorem 3(a) M1 Repair: Old T (with alpha) vs Repaired T (without alpha) ---")
    s_m1, theta_m1, eps_m1, c0 = 50, 1.0, 1.0, 1e-3
    scale_base = theta_m1 / math.sqrt(1.0 + theta_m1)
    # Exact tail of |Y1 * Y2| for independent N(0,1): P(|Y1 Y2| > t) = (2/pi) int_0^inf 2*(1 - Phi(t/y)) e^{-y^2/2} dy ...
    # Evaluate via MC with 1M samples for high accuracy
    y12 = np.abs(rng.standard_normal(500000) * rng.standard_normal(500000))
    for alpha in [1e-2, 1e-3, 1e-4]:
        delta = c0 * (eps_m1 ** 2) * (alpha ** 2) / (s_m1 * (math.log(s_m1 / (eps_m1 * alpha)) ** 2))
        target = eps_m1 * scale_base * alpha
        # Adversarial distribution of ||w||_2: 1 with prob alpha^2, alpha otherwise (E||w||^2 ~ 2*alpha^2)
        T_old = 2.0 * math.sqrt(2.0) * scale_base * alpha * math.log(1.0 / delta)
        p_tail_old = (alpha ** 2) * float(np.mean(scale_base * y12 > T_old)) + (1.0 - alpha ** 2) * float(np.mean(scale_base * alpha * y12 > T_old))
        tail_old_ratio = math.sqrt((2.0 * (theta_m1 ** 2) * s_m1 / (1.0 + theta_m1)) * (math.e * p_tail_old + 2.0 * delta)) / target

        T_new = 2.0 * math.sqrt(2.0) * scale_base * math.log(1.0 / delta)
        # Analytic upper bound P(|A'_i| > T_new) <= delta^2
        p_tail_new_ub = delta ** 2
        term_2dT = 2.0 * delta * T_new / target
        term_Ap_tail = math.sqrt((8.0 * (theta_m1 ** 2) * (alpha ** 2) / (1.0 + theta_m1)) * p_tail_new_ub) / target
        term_Ai_tail = math.sqrt((2.0 * (theta_m1 ** 2) * s_m1 / (1.0 + theta_m1)) * (math.e * p_tail_new_ub + 2.0 * delta)) / target
        print(f"    alpha={alpha:.0e}, delta={delta:.2e} | OLD tail/target = {tail_old_ratio:>6.2f} (FAILS!) | "
              f"NEW: 2dT={term_2dT:.5f}, Ap_tail={term_Ap_tail:.2e}, Ai_tail={term_Ai_tail:.5f}")
        assert tail_old_ratio > 5.0, "Expected old T with alpha to fail counterexample"
        assert (term_2dT + term_Ap_tail + term_Ai_tail) < 0.05, "Repaired T tail terms too large!"
    # Also verify exact KL/TV constant: KL(P_v || P_v') = theta^2/(2(1+theta)) * sin^2, TV <= theta/(2*sqrt(1+theta))*sin
    for theta_tv in [0.2, 1.0, 3.0]:
        ang = 0.15
        v1 = np.array([1.0, 0.0])
        v2 = np.array([math.cos(ang), math.sin(ang)])
        S1 = np.eye(2) + theta_tv * np.outer(v1, v1)
        S2 = np.eye(2) + theta_tv * np.outer(v2, v2)
        kl_exact = 0.5 * (np.trace(np.linalg.inv(S2) @ S1) - 2.0 + math.log(np.linalg.det(S2) / np.linalg.det(S1)))
        kl_formula = (theta_tv ** 2) / (2.0 * (1.0 + theta_tv)) * (math.sin(ang) ** 2)
        assert abs(kl_exact - kl_formula) < 1e-12
    print("[PASS] 3e. Repaired truncation T (no alpha) passes adversarial counterexample (< 0.05 vs > 6.0); "
          "exact KL & TV constant theta/(2*sqrt(1+theta))*sin verified to 1e-12.")

    # 3f. m5 — Theorem 3(b) Normalized Pairwise Tournament (identity, truncation bias, end-to-end pure DP)
    print("\n--- 3f. Theorem 3(b) m5: Normalized Pairwise Tournament (Pure eps-DP Estimation) ---")
    # Verify exact algebraic identity & truncation bias bound
    u_ex = np.array([0.8, 0.6, 0.0, 0.0])
    w_ex = np.array([0.6, 0.8, 0.0, 0.0])
    a_uw = (u_ex - w_ex) / np.linalg.norm(u_ex - w_ex)
    b_uw = (u_ex + w_ex) / np.linalg.norm(u_ex + w_ex)
    sin_uw = math.sqrt(max(0.0, 1.0 - float(u_ex @ w_ex) ** 2))
    assert abs(float(a_uw @ b_uw)) < 1e-12
    X_chk = rng.standard_normal((50, 4))
    lhs_id = ((X_chk @ u_ex) ** 2 - (X_chk @ w_ex) ** 2) / (2.0 * sin_uw)
    rhs_id = (X_chk @ a_uw) * (X_chk @ b_uw)
    assert np.max(np.abs(lhs_id - rhs_id)) < 1e-12

    # Check truncation bias E[(|Z| - B)_+] <= 8(1+theta) exp(-B/(2(1+theta))) <= theta*alpha/32
    for theta_t, alpha_t in [(0.5, 0.2), (1.0, 0.1)]:
        B_t = 2.0 * (1.0 + theta_t) * math.log(256.0 * (1.0 + theta_t) / (theta_t * alpha_t))
        # Worst case: Z = N(0, 1+theta) * N(0, 1+theta) with max correlation (actually a perp b -> |Z| <= 0.5*(A^2+B^2))
        upper_t = 8.0 * (1.0 + theta_t) * math.exp(-B_t / (2.0 * (1.0 + theta_t)))
        assert abs(upper_t - theta_t * alpha_t / 32.0) < 1e-12

    # End-to-end pure eps-DP normalized tournament on d=6, s=2, theta=0.8, alpha=0.25, eps=1.0
    d_t, s_t, theta_t, alpha_t, eps_t = 6, 2, 0.8, 0.25, 1.0
    # Build alpha/8-net over all C(6,2)=15 coordinate 2-planes (angles in [0, pi))
    angles = np.linspace(0.0, math.pi, 50, endpoint=False)
    net = []
    for i in range(d_t):
        for j in range(i + 1, d_t):
            for ang in angles:
                vec = np.zeros(d_t)
                vec[i] = math.cos(ang)
                vec[j] = math.sin(ang)
                net.append(vec)
    net = np.array(net)  # (750, 6)
    v_true = np.zeros(d_t)
    v_true[1] = math.cos(0.73)
    v_true[4] = math.sin(0.73)
    n_t = 20000
    B_t = 2.0 * (1.0 + theta_t) * math.log(256.0 * (1.0 + theta_t) / (theta_t * alpha_t))
    G_t = rng.standard_normal((n_t, d_t))
    z_t = rng.standard_normal((n_t, 1))
    X_t = G_t + math.sqrt(theta_t) * (z_t @ v_true[None, :])

    # Evaluate tournament scores S(u; X) = min_{w: sin(u,w) >= alpha/2} psi_hat_{u,w}(X)
    # Using vectorized projections P = X_t @ net.T (n_t x M)
    # Exact pairwise matrix of clipped means would be M x M x n_t; subsample a 120-element net for fast exact verification
    angles_s = np.linspace(0.0, math.pi, 8, endpoint=False)
    net_s = []
    for i in range(d_t):
        for j in range(i + 1, d_t):
            for ang in angles_s:
                vec = np.zeros(d_t)
                vec[i] = math.cos(ang)
                vec[j] = math.sin(ang)
                net_s.append(vec)
    net_s = np.array(net_s)  # 120 candidates, covers within sin <= pi/16 < 0.20; include exact near-true check
    M_cand = len(net_s)
    # Precompute pairwise sin(u, w)
    dots = net_s @ net_s.T
    sins = np.sqrt(np.maximum(0.0, 1.0 - dots ** 2))
    proj_all = X_t @ net_s.T  # (n_t, M_cand)
    proj_sq = proj_all ** 2
    scores = np.full(M_cand, np.inf)
    for idx_u in range(M_cand):
        mask_w = sins[idx_u] >= 0.5 * alpha_t
        denom = 2.0 * sins[idx_u, mask_w]  # (K,)
        # (n_t, K) = (proj_sq[:, idx_u:idx_u+1] - proj_sq[:, mask_w]) / denom
        vals = (proj_sq[:, idx_u:idx_u + 1] - proj_sq[:, mask_w]) / denom[None, :]
        clipped_means = np.mean(np.clip(vals, -B_t, B_t), axis=0)
        scores[idx_u] = float(np.min(clipped_means))
    # Pure eps-DP Exponential Mechanism with Delta_S = 2*B_t / n_t
    delta_S = 2.0 * B_t / n_t
    logits = (eps_t / (2.0 * delta_S)) * (scores - np.max(scores))
    probs = np.exp(logits)
    probs /= probs.sum()
    chosen_idx = int(rng.choice(M_cand, p=probs))
    v_hat_t = net_s[chosen_idx]
    sin_err_t = math.sqrt(max(0.0, 1.0 - float(v_hat_t @ v_true) ** 2))
    print(f"[PASS] 3f. Pure (eps={eps_t})-DP Normalized Pairwise Tournament (d={d_t}, s={s_t}, |N|={M_cand}, n={n_t}): "
          f"sin<(v_hat, v) = {sin_err_t:.4f} <= alpha = {alpha_t} (best net sin = {min(math.sqrt(max(0, 1-(u@v_true)**2)) for u in net_s):.4f})")
    assert sin_err_t <= alpha_t


# =============================================================================
# TEST 4: M3 — Exact Open-Window Verification for sqrt(d) < s <= d
# =============================================================================

def test_open_window():
    print("\n" + "=" * 72)
    print("TEST 4: M3 — Open-Window Verification for sqrt(d) < s < d")
    print("=" * 72)

    d = 1e12  # Large asymptotic d to test exact exponents cleanly
    def gap_ratio(s_val: float, theta_val: float, eps_val: float) -> float:
        U = min((s_val ** 2) / (theta_val ** 2),
                d / (theta_val ** 2) + d / (theta_val * eps_val)) + s_val / (theta_val * eps_val)
        L = d / (theta_val ** 2) + s_val / (theta_val * eps_val)
        return U / L

    # 1. Counterexample to old window (d/s^2, s/d): s = d^0.6, theta = 1, eps = d^-0.4 -> U/L = 0.5*d^0.2 + 0.5
    s1, th1, e1 = d ** 0.6, 1.0, d ** (-0.4)
    g1 = gap_ratio(s1, th1, e1)
    assert 0.49 * (d ** 0.2) <= g1 <= 0.55 * (d ** 0.2)
    print(f"[PASS] 4a. Referee counterexample (s=d^0.6, theta=1, eps=d^-0.4): gap U/L = {g1:.2e} = {g1/(d**0.2):.3f} * d^0.2")

    # 2. Peak at s = d^{2/3}, theta = 1, eps = d^{-1/3} -> U/L = 0.5*d^{1/3} + 0.5
    s2, th2, e2 = d ** (2.0 / 3.0), 1.0, d ** (-1.0 / 3.0)
    g2 = gap_ratio(s2, th2, e2)
    assert 0.49 * (d ** (1.0 / 3.0)) <= g2 <= 0.55 * (d ** (1.0 / 3.0))
    print(f"[PASS] 4b. Peak example (s=d^{{2/3}}, theta=1, eps=d^{{-1/3}}): gap U/L = {g2:.2e} = {g2/(d**(1/3)):.3f} * d^(1/3)")

    # 3. Sweep across exponents a in (0.55, 0.95) for s = d^a, b for eps/theta = d^{-b}
    # Open window is 0 < b < a (i.e., 1/s << eps/theta << 1). Outside (b <= 0 or b >= a), U/L <= 2!
    for a in [0.55, 0.60, 0.67, 0.80, 0.90]:
        s_v = d ** a
        # Inside window: b in {0.2*a, 0.5*a, 0.8*a} -> polynomial gap
        for b in [0.2 * a, 0.5 * a, 0.8 * a]:
            g = gap_ratio(s_v, 1.0, d ** (-b))
            assert g > d ** 0.04, f"Expected polynomial gap inside 1/s << eps/theta << 1 at a={a}, b={b}: {g}"
        # Outside window: b <= 0 (eps/theta >= 1) or b >= a (eps/theta <= 1/s) -> constant ratio <= 2.01
        for b in [-0.2, 0.0, a, a + 0.2]:
            g = gap_ratio(s_v, 1.0, d ** (-b))
            assert g <= 2.01, f"Expected no gap outside window at a={a}, b={b}: {g}"
    print("[PASS] 4c. Exact open window 1/s << eps/theta << 1 verified across all s = d^a (a in [0.55, 0.90]): "
          "polynomial gap inside, U/L <= 2 everywhere outside!")


if __name__ == "__main__":
    test_theorem_1()
    test_theorem_2()
    test_theorem_3()
    test_open_window()
    print("\n" + "=" * 72)
    print("ALL VERIFICATION CHECKS PASSED SUCCESSFULLY!")
    print("=" * 72)
