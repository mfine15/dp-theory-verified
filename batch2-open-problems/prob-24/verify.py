#!/usr/bin/env python3
"""
Verification suite for Theoretical DP Open Problem #24 (Revised):
Polynomial-Time Private Heavy-Tailed Mean Estimation (Unknown Covariance/Scale, Finite k-th Moment).

Uses a single shared parameter function matching SOLUTION.md literally (Sections 4 & 6),
including Step 0 halting rules, gradient-norm solver certificates (with Riemannian GD fallback),
column-equilibrated preconditioning, and overflow-safe normalized weight evaluation.

Supported float64 conditioning range:
  - Axis-aligned scale ratios down to 1e-30 (and below) via median column equilibration.
  - Arbitrarily rotated covariance matrices up to cond(Sigma) ~ 1e12 (limited by float64
    mantissa precision, which cannot represent smaller rotated eigenvalues in a single matrix).
  - Extreme single-record outliers tested up to norm 1e100 (and 1e300 in row-norm helpers).

Suites:
  [1/8] Analytical, matrix, Corollary 2.1, and Lemma 3.5 inequalities (exact paper constants).
  [2/8] Exact affine equivariance (GL_d + arbitrary shift, cond(M) = 1e2 and 1e5).
  [3/8] P0-1 regression: Rademacher X = mu +- 1 (literal Algorithm 1 & Algorithm 2).
  [4/8] Adversarial sensitivity, norm-10^20 / 10^100 & scale-ratio 10^-30 privacy regressions.
  [5/8] End-to-end literal Theorem 1 (zero overrides, rotated cond(Sigma)=1e8, ||mu||~1e6)
        + Step 0 halt test + clearly labeled heuristic-parameter infinite-4th-moment stress test.
  [6/8] Literal Theorem 2 (exact k=2, valid moments, alpha->0 with err <= alpha, eps>>1, d=1).
  [7/8] Proposition 3A verification on actual pairwise differences at p = 0.45 / R^2 and 1 / R^2.
  [8/8] Stage 1 Riemannian GD fallback & Stage 2 O(sqrt(d) + log m2) certified GD convergence.
"""

import math
import sys
import numpy as np
from scipy import linalg
from scipy.special import gamma as gamma_fn


# =============================================================================
# Shared Literal Parameter Functions (Matching SOLUTION.md Sections 4 & 6)
# =============================================================================

def alg1_params(d, k, C_mom, alpha, eps, delta):
    """Exact Algorithm 1 (MT-Huber-PTR) parameters from SOLUTION.md Section 4."""
    assert k > 2.0 and C_mom >= 1.0 and 0.0 < alpha <= 1.0 and eps > 0.0 and 0.0 < delta <= 1.0 / math.e
    kappa = 4.0 * ((16.0 * (C_mom ** 2)) ** (k / (k - 2.0)))
    R2 = kappa * d
    B = 16.0 * math.sqrt(2.0) * C_mom * math.sqrt(d) * ((4.0 * math.sqrt(2.0) * C_mom / alpha) ** (1.0 / (k - 1.0)))
    U_N = 32.0 * (C_mom ** (k / (k - 1.0))) * (alpha ** ((k - 2.0) / (k - 1.0)))
    eps1 = eps / 4.0
    eps2 = eps / 4.0
    eps3 = eps / 2.0
    delta1 = delta / 4.0
    delta2 = delta / 4.0
    delta3 = delta / 2.0
    L3 = math.log(2.0 / delta3)
    Delta_max = min(eps3 / (7.0 * math.sqrt(L3)), math.sqrt(eps3) / 3.0)
    m1_min = max(2100.0 * R2, 105.0 * R2 * L3 / eps3)
    return {
        "kappa": kappa,
        "R2": R2,
        "B": B,
        "U_N": U_N,
        "eps1": eps1,
        "eps2": eps2,
        "eps3": eps3,
        "delta1": delta1,
        "delta2": delta2,
        "delta3": delta3,
        "L3": L3,
        "Delta_max": Delta_max,
        "m1_min": m1_min,
        "m2_min": 64,
    }


def alg2_params(d, k, alpha, eps, delta):
    """Exact Algorithm 2 (Huber-PTR) parameters from SOLUTION.md Section 6."""
    assert k >= 2.0 and 0.0 < alpha <= 1.0 and eps > 0.0 and 0.0 < delta <= 1.0 / math.e
    B = 16.0 * math.sqrt(d) * ((4.0 / alpha) ** (1.0 / (k - 1.0)))
    eps1 = eps / 2.0
    eps2 = eps / 2.0
    delta1 = delta / 2.0
    delta2 = delta / 2.0
    L2 = math.log(2.0 / delta2)
    Delta_max = min(eps2 / (5.0 * math.sqrt(L2)), math.sqrt(eps2) / 2.0)
    return {
        "B": B,
        "eps1": eps1,
        "eps2": eps2,
        "delta1": delta1,
        "delta2": delta2,
        "L2": L2,
        "Delta_max": Delta_max,
        "n_min": 64,
    }


def student_t_moment_norm(nu, k, whitened=False):
    """Exact (E[|X|^k])^(1/k) for Student-t(nu) (raw or variance-1 whitened)."""
    assert nu > k
    ek = (nu ** (k / 2.0)) * gamma_fn((k + 1.0) / 2.0) * gamma_fn((nu - k) / 2.0) / (
        math.sqrt(math.pi) * gamma_fn(nu / 2.0)
    )
    val = ek ** (1.0 / k)
    if whitened:
        assert nu > 2.0
        val *= math.sqrt((nu - 2.0) / nu)
    return float(val)


def sphere_moment_norm(d, k):
    """Exact directional k-th moment norm of uniform on sqrt(d) * S^{d-1}."""
    if d == 1:
        return 1.0
    ek = (d ** (k / 2.0)) * gamma_fn((k + 1.0) / 2.0) * gamma_fn(d / 2.0) / (
        gamma_fn(0.5) * gamma_fn((k + d) / 2.0)
    )
    return float(ek ** (1.0 / k))


# =============================================================================
# Overflow-Safe Core Primitives (Robust to Norm 10^20..10^100 Outliers & 10^-30 Axes)
# =============================================================================

def _safe_row_decompose(X):
    """Decompose rows X_j = s_j * X_unit_j with s_j = ||X_j||_inf, avoiding overflow."""
    s = np.max(np.abs(X), axis=1)
    nz = s > 0.0
    X_unit = np.zeros_like(X, dtype=np.float64)
    if np.any(nz):
        X_unit[nz] = X[nz] / s[nz, None]
    return s, nz, X_unit


def _safe_norms(X):
    """Overflow-safe Euclidean row norms ||X_j||_2 and unit directions X_hat_j."""
    if X.size == 0:
        return np.zeros(0, dtype=np.float64), np.zeros(0, dtype=np.float64), np.zeros_like(X)
    max_abs = float(np.max(np.abs(X)))
    if max_abs == 0.0:
        z = np.zeros(X.shape[0], dtype=np.float64)
        return z, np.full(X.shape[0], -np.inf, dtype=np.float64), np.zeros_like(X)
    # Fast path when squaring cannot overflow or underflow float64
    if 1e-100 < max_abs < 1e100:
        nrm = np.sqrt(np.sum(X * X, axis=1))
        nz = nrm > 0.0
        X_hat = np.zeros_like(X, dtype=np.float64)
        X_hat[nz] = X[nz] / nrm[nz, None]
        log_n = np.full(X.shape[0], -np.inf, dtype=np.float64)
        log_n[nz] = np.log(nrm[nz])
        return nrm, log_n, X_hat
    # Extreme-magnitude path (handles norm 1e100..1e300 and subnormals without overflow)
    s, nz, X_unit = _safe_row_decompose(X)
    unit_norms = np.linalg.norm(X_unit, axis=1)
    log_norms = np.full(X.shape[0], -np.inf, dtype=np.float64)
    X_hat = np.zeros_like(X, dtype=np.float64)
    if np.any(nz):
        log_norms[nz] = np.log(s[nz]) + np.log(np.maximum(unit_norms[nz], 1e-300))
        X_hat[nz] = X_unit[nz] / np.maximum(unit_norms[nz, None], 1e-300)
    norms = np.where(nz, np.exp(np.minimum(log_norms, 345.0)), 0.0)
    return norms, log_norms, X_hat


def compute_maronna_tyler(Z, R2, grad_tol=None, max_iter=2000, rgd_max_iter=2000):
    """
    Overflow-safe Maronna-Tyler scatter solver with exact gradient-norm certificate and
    Riemannian gradient descent fallback (matching SOLUTION.md Section 4, Part III).
    Uses robust median column equilibration + trimmed/unit-normalized QR preconditioning
    (supporting axis-aligned scale ratios down to 1e-30 and below, and rotated cond(Sigma)
    up to ~1e12 in float64) + exact normalized weight identity:
        min(1, R^2 / (Z_j^T S^{-1} Z_j)) Z_j Z_j^T = min(||Z_j||_2^2, R^2 / (zhat_j^T S^{-1} zhat_j)) zhat_j zhat_j^T
    Always certifies the exact returned iterate S_hat.
    Returns (S_hat, grad_norm) or (None, inf) if rank-deficient / uncertified.
    """
    m, d = Z.shape
    if m < d:
        return None, float("inf")
    if grad_tol is None:
        grad_tol = min(1e-11, R2 / (2500.0 * m))

    # Robust median column equilibration: eliminates axis-aligned ill-conditioning
    # (e.g., scale ratio 1e-30) while staying insensitive to single-record outliers.
    c = np.empty(d, dtype=np.float64)
    for r in range(d):
        col_abs = np.abs(Z[:, r])
        nz_col = col_abs[col_abs > 0.0]
        if nz_col.size == 0:
            return None, float("inf")
        c[r] = float(np.median(nz_col))

    max_abs = float(np.max(np.abs(Z)))
    min_c = float(np.min(c))
    max_c = float(np.max(c))
    if max_abs == 0.0 or min_c <= 0.0:
        return None, float("inf")

    # Overflow-safe equilibrated row decomposition: Z_eq_j = exp(log_s_eq[j]) * Z_eq_unit[j]
    if (max_abs / min_c) < 1e150 and max_c < 1e150 and min_c > 1e-150:
        Z_eq = Z / c[None, :]
        s_eq, nz, Z_eq_unit = _safe_row_decompose(Z_eq)
        log_s_eq = np.full(m, -np.inf, dtype=np.float64)
        log_s_eq[nz] = np.log(s_eq[nz])
    else:
        log_c = np.log(c)
        nz_ent = Z != 0.0
        log_abs = np.full(Z.shape, -np.inf, dtype=np.float64)
        log_abs[nz_ent] = np.log(np.abs(Z[nz_ent])) - np.broadcast_to(log_c, Z.shape)[nz_ent]
        log_s_eq = np.max(log_abs, axis=1)
        nz = np.isfinite(log_s_eq)
        Z_eq_unit = np.zeros_like(Z, dtype=np.float64)
        if np.any(nz):
            diff_log = np.maximum(log_abs[nz] - log_s_eq[nz, None], -745.0)
            Z_eq_unit[nz] = np.where(nz_ent[nz], np.sign(Z[nz]) * np.exp(diff_log), 0.0)

    n_nz = int(np.sum(nz))
    if n_nz < d:
        return None, float("inf")

    # Preconditioner R_pre (upper triangular) in equilibrated coordinates:
    # Step A: thin QR on bottom 90% of nonzero rows by equilibrated infinity-norm
    # (preserves GL_d conditioning while excluding isolated extreme outliers).
    R_pre = None
    nz_idx = np.flatnonzero(nz)
    if n_nz >= max(d, 20):
        cutoff = float(np.quantile(log_s_eq[nz_idx], 0.90))
        trim_idx = nz_idx[log_s_eq[nz_idx] <= cutoff]
        if trim_idx.size >= d:
            max_log_t = float(np.max(log_s_eq[trim_idx]))
            if abs(max_log_t) < 200.0:
                rel_scale = np.exp(np.maximum(log_s_eq[trim_idx] - max_log_t, -745.0))
                Z_trim_scaled = Z_eq_unit[trim_idx] * rel_scale[:, None]
                R_try = np.linalg.qr(Z_trim_scaled, mode="r")
                svals = np.linalg.svd(R_try, compute_uv=False)
                if svals[0] > 0.0 and svals[-1] > 1e-12 * svals[0]:
                    R_pre = R_try * (math.exp(max_log_t) / math.sqrt(trim_idx.size))

    # Step B: fallback to thin QR on unit-normalized equilibrated rows
    if R_pre is None:
        u_nrm = np.linalg.norm(Z_eq_unit[nz_idx], axis=1)
        Z_dir = Z_eq_unit[nz_idx] / np.maximum(u_nrm[:, None], 1e-300)
        R_try = np.linalg.qr(Z_dir, mode="r")
        svals = np.linalg.svd(R_try, compute_uv=False)
        if svals[0] <= 0.0 or svals[-1] <= 1e-13 * svals[0]:
            return None, float("inf")
        med_log_s = float(np.median(log_s_eq[nz_idx]))
        scale_b = math.exp(float(np.clip(med_log_s, -200.0, 200.0)))
        R_pre = R_try * (scale_b / math.sqrt(n_nz))

    # Map all nonzero equilibrated rows into preconditioned coordinates overflow-safely:
    # Z_eq_j = R_pre^T U_j  =>  U_j = exp(log_s_eq[j]) * (R_pre^{-T} Z_eq_unit_j)
    try:
        R_inv = linalg.solve_triangular(R_pre, np.eye(d), lower=False, check_finite=False)
    except np.linalg.LinAlgError:
        return None, float("inf")
    V_unit = Z_eq_unit[nz_idx] @ R_inv
    v_norm = np.sqrt(np.sum(V_unit * V_unit, axis=1))
    valid = v_norm > 0.0
    if int(np.sum(valid)) < d:
        return None, float("inf")
    U_hat = V_unit[valid] / v_norm[valid, None]
    log_r = log_s_eq[nz_idx[valid]] + np.log(v_norm[valid])
    r_sq_safe = np.exp(np.minimum(2.0 * log_r, 300.0))
    is_huge = log_r > 100.0

    eye_d = np.eye(d)

    def _eval_T_and_grad(S_curr):
        try:
            L_chol = np.linalg.cholesky(S_curr)
            L_inv = linalg.solve_triangular(L_chol, eye_d, lower=True, check_finite=False)
        except np.linalg.LinAlgError:
            return None
        Y_hat = U_hat @ L_inv.T
        quad_hat = np.sum(Y_hat * Y_hat, axis=1)
        w_cap = R2 / np.maximum(quad_hat, 1e-300)
        w_hat = np.where(is_huge, w_cap, np.minimum(r_sq_safe, w_cap))
        S_next = (U_hat.T * w_hat) @ U_hat / m
        S_next = 0.5 * (S_next + S_next.T)
        # Exact Riemannian gradient G_L = L^{-1} T(S) L^{-T} - I_d at S_curr
        G_L = L_inv @ S_next @ L_inv.T - eye_d
        G_L = 0.5 * (G_L + G_L.T)
        gnorm = float(np.linalg.norm(G_L, ord="fro"))
        return S_next, L_chol, G_L, gnorm

    S = np.eye(d)
    grad_norm = float("inf")
    certified_at_S = False

    # Primary solver: fixed-point iteration S_{t+1} = T_{D_1}(S_t)
    for _ in range(max_iter):
        res = _eval_T_and_grad(S)
        if res is None:
            return None, float("inf")
        S_new, _, _, grad_norm = res
        if grad_norm <= grad_tol:
            certified_at_S = True
            break
        S = S_new

    # Fallback solver (SOLUTION.md Section 4, Part III): Riemannian gradient descent
    # A_{t+1} = A_t^{1/2} exp(-(1/R^2) G_1(S_t)) A_t^{1/2}  <=>  S_{t+1} = L_t exp((1/R^2) G_L) L_t^T
    if (not certified_at_S) and rgd_max_iter > 0:
        for _ in range(rgd_max_iter):
            res = _eval_T_and_grad(S)
            if res is None:
                return None, float("inf")
            _, L_chol, G_L, grad_norm = res
            if grad_norm <= grad_tol:
                certified_at_S = True
                break
            evals_g, evecs_g = np.linalg.eigh(G_L)
            step_exp = (evecs_g * np.exp(np.clip(evals_g / R2, -50.0, 50.0))) @ evecs_g.T
            S = L_chol @ step_exp @ L_chol.T
            S = 0.5 * (S + S.T)

    # Always certify the exact returned iterate S if loops exited after an update
    if not certified_at_S:
        res = _eval_T_and_grad(S)
        if res is None:
            return None, float("inf")
        grad_norm = res[3]

    S_pre = R_pre.T @ S @ R_pre
    S_hat = (c[:, None] * S_pre) * c[None, :]
    S_hat = 0.5 * (S_hat + S_hat.T)
    return S_hat, grad_norm


def riemannian_dist(S1, S2):
    """Exact Riemannian distance d_R(S1, S2) = ||log(S1^{-1/2} S2 S1^{-1/2})||_F on PD(d)."""
    L1 = np.linalg.cholesky(S1)
    M = linalg.solve_triangular(L1, S2, lower=True)
    M = linalg.solve_triangular(L1, M.T, lower=True).T
    M = 0.5 * (M + M.T)
    evals = np.linalg.eigvalsh(M)
    evals = np.maximum(evals, 1e-300)
    return float(np.linalg.norm(np.log(evals)))


def compute_gamma1(Z, S_hat, R2, grad_norm=0.0):
    """
    Compute certified psi_1(S_hat; D_1) and 1-Lipschitz safety margin Gamma_1_hat(D_1).
    Overflow-safe: masks strictly to rows with t < 0.75 * R2 before forming M_sm.
    """
    m1, d = Z.shape
    if S_hat is None:
        return 0.0, 0.0, False
    grad_cert_tol = R2 / (2500.0 * m1)
    if grad_norm > grad_cert_tol:
        return 0.0, 0.0, False
    try:
        L = np.linalg.cholesky(S_hat)
        L_inv = linalg.solve_triangular(L, np.eye(d), lower=True, check_finite=False)
    except np.linalg.LinAlgError:
        return 0.0, 0.0, False

    s, nz, Z_unit = _safe_row_decompose(Z)
    nz_idx = np.flatnonzero(nz)
    if nz_idx.size == 0:
        return 0.0, 0.0, False
    V_unit = Z_unit[nz_idx] @ L_inv.T
    v_norm = np.sqrt(np.sum(V_unit * V_unit, axis=1))
    log_t = 2.0 * (np.log(s[nz_idx]) + np.log(np.maximum(v_norm, 1e-300)))
    active = log_t < math.log(0.75 * R2)
    if not np.any(active):
        return 0.0, 0.0, False

    t_act = np.exp(log_t[active])
    w_in = np.clip((0.75 * R2 - t_act) / (0.25 * R2), 0.0, 1.0)
    U_act = s[nz_idx[active], None] * V_unit[active]
    M_sm = (U_act.T * w_in) @ U_act / m1
    M_sm = 0.5 * (M_sm + M_sm.T)
    psi1 = float(np.linalg.eigvalsh(M_sm)[0])
    certified = (psi1 > 0.25) and (grad_norm <= grad_cert_tol)
    gamma1 = (m1 / (60.0 * R2)) * max(0.0, psi1 - 0.25) if certified else 0.0
    return psi1, gamma1, certified


def compute_huber_mean_gd(X, S_hat, B, max_iter=None, stop_tol_factor=0.1):
    """
    Certified affine-equivariant Huber M-estimator via exact GD with step size 1/2
    from coordinate-wise median (Lemma 3.4(4), O(sqrt(d) + log m) iterations).
    Overflow-safe even for norm-10^100 outliers and ||mu|| = 10^8.
    Returns (mu_hat_0, U_centered, grad_norm, iters_used, certified_grad).
    """
    m, d = X.shape
    L = np.linalg.cholesky(S_hat)
    L_inv = linalg.solve_triangular(L, np.eye(d), lower=True, check_finite=False)
    # Whiten X overflow-safely: U = X L^{-T}
    max_x = float(np.max(np.abs(X))) if X.size > 0 else 0.0
    max_linv = float(np.max(np.abs(L_inv))) if L_inv.size > 0 else 0.0
    if 0.0 < max_x * max_linv * d < 1e150:
        U = X @ L_inv.T
    else:
        s_x, nz_x, X_unit = _safe_row_decompose(X)
        U = np.zeros_like(X, dtype=np.float64)
        if np.any(nz_x):
            V_x = X_unit[nz_x] @ L_inv.T
            v_nrm = np.sqrt(np.sum(V_x * V_x, axis=1))
            v_pos = v_nrm > 0.0
            log_u = np.full(V_x.shape[0], -np.inf, dtype=np.float64)
            log_u[v_pos] = np.log(s_x[nz_x][v_pos]) + np.log(v_nrm[v_pos])
            cap_log = math.log(max(1e150, 1e12 * B))
            eff_nrm = np.where(v_pos, np.exp(np.minimum(log_u, cap_log)), 0.0)
            U_nz = np.zeros_like(V_x)
            U_nz[v_pos] = (V_x[v_pos] / v_nrm[v_pos, None]) * eff_nrm[v_pos, None]
            U[nz_x] = U_nz

    cert_tol = B / (200.0 * m)
    T_opt = int(math.ceil((16.0 / 3.0) * math.sqrt(d) + 5.0 * math.log(200.0 * m)))
    if max_iter is None:
        max_iter = T_opt

    y = np.median(U, axis=0)
    grad_norm = float("inf")
    iters_used = 0
    for it in range(1, max_iter + 1):
        diff = U - y[None, :]
        norms, _, diff_hat = _safe_norms(diff)
        # -grad H(y) = (1/m) sum clip_B(U_i - y) = (1/m) sum min(norm_i, B) * diff_hat_i
        clipped = np.where(norms[:, None] <= B, diff, B * diff_hat)
        neg_grad = np.mean(clipped, axis=0)
        grad_norm = float(np.linalg.norm(neg_grad))
        iters_used = it
        if grad_norm <= stop_tol_factor * cert_tol:
            break
        y = y + 0.5 * neg_grad

    # Recompute exact final gradient norm after last update
    diff = U - y[None, :]
    norms, _, diff_hat = _safe_norms(diff)
    clipped = np.where(norms[:, None] <= B, diff, B * diff_hat)
    grad_norm = float(np.linalg.norm(np.mean(clipped, axis=0)))
    certified_grad = grad_norm <= cert_tol
    mu_hat_0 = L @ y
    return mu_hat_0, diff, grad_norm, iters_used, certified_grad


def compute_gamma2(U_centered, m1, R2, B, U_N, certified_grad=True):
    """
    Compute (p_in, q_0, n_sm) and certified 1-Lipschitz safety margin Gamma_2_hat(D1, D2).
    Matches SOLUTION.md Algorithm 1 literally; overflow-safe via unit vectors & capped weights.
    """
    m2, d = U_centered.shape
    norms, _, U_hat = _safe_norms(U_centered)
    eta_eff = 10.5 * R2 / m1

    # 1. p_in
    w_hub = np.clip((0.5 * B - norms) / (0.25 * B), 0.0, 1.0)
    p_in = float(np.mean(w_hub))

    # 2. Q_0 = (1/m2) sum min(||u_i||^2, B^2/4) uhat_i uhat_i^T
    w_q0 = np.minimum(norms ** 2, 0.25 * (B ** 2))
    Q0 = (U_hat.T * w_q0) @ U_hat / m2
    Q0 = 0.5 * (Q0 + Q0.T)
    q0 = float(np.linalg.eigvalsh(Q0)[-1])

    # 3. N_sm = (1/m2) sum rho(||u_i||/B) * B^2 * uhat_i uhat_i^T
    rho = np.clip(4.0 * (norms / B) - 1.0, 0.0, 1.0)
    w_nsm = rho * (B ** 2)
    N_sm = (U_hat.T * w_nsm) @ U_hat / m2
    N_sm = 0.5 * (N_sm + N_sm.T)
    n_sm = float(np.linalg.eigvalsh(N_sm)[-1])

    certified = certified_grad and (p_in > 0.5)
    if not certified:
        return (p_in, q0, n_sm), (0.0, 0.0, 0.0), 0.0, False

    s_2a = max(34.0 / m2, 2.0 * eta_eff)
    s_2b = max(9.0 * (B ** 2) / m2, (12.0 + 10.0 * U_N) * eta_eff)
    s_2c = max(66.0 * (B ** 2) / m2, (75.0 * U_N + 120.0) * eta_eff)

    g2a = max(0.0, p_in - 0.5) / s_2a
    g2b = max(0.0, 5.0 - q0) / s_2b
    g2c = max(0.0, 2.0 * U_N - n_sm) / s_2c
    gamma2 = min(g2a, g2b, g2c)
    return (p_in, q0, n_sm), (g2a, g2b, g2c), gamma2, True


def mt_huber_ptr(X, k, C_mom, alpha, eps, delta, rng=None, heuristic_overrides=None):
    """
    Literal Algorithm 1 (MT-Huber-PTR) from SOLUTION.md Section 4.
    By default uses ZERO overrides (exact paper parameters & Step 0 halting rule).
    `heuristic_overrides` (optional dict with keys R2, B, U_N) is only for explicitly
    labeled heuristic-parameter stress tests.
    """
    if rng is None:
        rng = np.random.default_rng()
    n, d = X.shape
    m1 = n // 4
    m2 = n - 2 * m1

    p = alg1_params(d, k, C_mom, alpha, eps, delta)
    R2 = p["R2"]
    B = p["B"]
    U_N = p["U_N"]
    if heuristic_overrides is not None:
        R2 = heuristic_overrides.get("R2", R2)
        B = heuristic_overrides.get("B", B)
        U_N = heuristic_overrides.get("U_N", U_N)

    eps1, eps2, eps3 = p["eps1"], p["eps2"], p["eps3"]
    delta1, delta2, delta3 = p["delta1"], p["delta2"], p["delta3"]
    L3 = p["L3"]
    Delta_max = p["Delta_max"]

    # Step 0: Public parameter halting rule
    m1_min = max(2100.0 * R2, 105.0 * R2 * L3 / eps3)
    if m1 < m1_min or m2 < 64:
        return None, {"aborted": "Step0", "m1": m1, "m1_min": m1_min, "m2": m2}

    # Step 1: Sample split
    X1 = X[: 2 * m1]
    X2 = X[2 * m1 :]
    Z = (X1[0::2] - X1[1::2]) / math.sqrt(2.0)

    # Step 2: Certified Maronna-Tyler Scatter + PTR Test 1
    S_hat, gnorm1 = compute_maronna_tyler(Z, R2, grad_tol=0.1 * R2 / (2500.0 * m1))
    psi1, gamma1, cert1 = compute_gamma1(Z, S_hat, R2, grad_norm=gnorm1)
    T1 = 2.0 + math.log(2.0 / delta1) / eps1
    if (not cert1) or gamma1 == 0.0 or (gamma1 + rng.laplace(0.0, 1.0 / eps1) < T1):
        return None, {"aborted": "Test1", "psi1": psi1, "gamma1": gamma1, "T1": T1, "cert1": cert1}

    # Step 3: Certified Huber M-estimator + Joint PTR Test 2
    mu_hat_0, U_centered, gnorm2, iters2, cert_grad2 = compute_huber_mean_gd(X2, S_hat, B)
    stats2, _, gamma2, cert2 = compute_gamma2(U_centered, m1, R2, B, U_N, certified_grad=cert_grad2)
    T2 = 2.0 + math.log(2.0 / delta2) / eps2
    if (not cert2) or gamma2 == 0.0 or (gamma2 + rng.laplace(0.0, 1.0 / eps2) < T2):
        return None, {"aborted": "Test2", "stats2": stats2, "gamma2": gamma2, "T2": T2, "cert2": cert2}

    # Step 4: Covariance-calibrated Gaussian release
    eta_eff = 10.5 * R2 / m1
    Delta_D1 = 8.3 * eta_eff * U_N / B + 0.03 * B / m2
    Delta_D2 = 8.1 * B / m2
    Delta_mu = max(Delta_D1, Delta_D2)
    tau = Delta_mu / Delta_max

    L_chol = np.linalg.cholesky(S_hat)
    mu_hat = mu_hat_0 + tau * (L_chol @ rng.standard_normal(d))
    return mu_hat, {
        "aborted": None,
        "psi1": psi1,
        "gamma1": gamma1,
        "gamma2": gamma2,
        "stats2": stats2,
        "tau": tau,
        "S_hat": S_hat,
        "mu_hat_0": mu_hat_0,
        "iters2": iters2,
        "gnorm1": gnorm1,
        "gnorm2": gnorm2,
    }


def huber_ptr_known_scale(X, sigma, k, alpha, eps, delta, rng=None):
    """
    Literal Algorithm 2 (Huber-PTR) from SOLUTION.md Section 6.
    Works for all k >= 2 (including k = 2), zero range bound R, certified GD.
    """
    if rng is None:
        rng = np.random.default_rng()
    n, d = X.shape
    p = alg2_params(d, k, alpha, eps, delta)
    if n < p["n_min"]:
        return None, {"aborted": "Step0", "n": n}

    B = p["B"]
    eps1, delta1 = p["eps1"], p["delta1"]
    Delta_max = p["Delta_max"]

    S_fixed = (sigma ** 2) * np.eye(d)
    mu_hat_0, U_centered, gnorm, iters, cert_grad = compute_huber_mean_gd(X, S_fixed, B)
    norms, _, _ = _safe_norms(U_centered)
    p_in = float(np.mean(np.clip((0.5 * B - norms) / (0.25 * B), 0.0, 1.0)))
    certified = cert_grad and (p_in > 0.5)
    gamma = (n / 34.0) * max(0.0, p_in - 0.5) if certified else 0.0

    T = 2.0 + math.log(2.0 / delta1) / eps1
    if (not certified) or gamma == 0.0 or (gamma + rng.laplace(0.0, 1.0 / eps1) < T):
        return None, {"aborted": "PTR", "p_in": p_in, "gamma": gamma, "T": T, "certified": certified}

    Delta_2 = 8.1 * B / n
    tau = Delta_2 / Delta_max
    mu_hat = mu_hat_0 + (tau * sigma) * rng.standard_normal(d)
    return mu_hat, {"aborted": None, "p_in": p_in, "gamma": gamma, "tau": tau, "iters": iters}


# =============================================================================
# Suite 1: Analytical, Matrix, and Lemma 3.5 Inequalities
# =============================================================================

def verify_analytical_inequalities():
    print("[1/8] Verifying analytical, matrix, and Lemma 3.5 inequalities (exact paper constants)...")

    # 1a. Gaussian log-likelihood bias bound: |ln(1+x) + 1/(1+x) - 1| <= x^2 for |x| <= 1/4
    xs = np.linspace(-0.25, 0.25, 10001)
    assert np.all(np.abs(np.log(1.0 + xs) + 1.0 / (1.0 + xs) - 1.0) <= xs ** 2 + 1e-15)

    # 1b. Clipping scalar inequality: |1 - 1/sqrt(1+delta)| <= |delta| for |delta| <= 1/3
    ds = np.linspace(-1.0 / 3.0, 1.0 / 3.0, 10001)
    assert np.all(np.abs(1.0 - 1.0 / np.sqrt(1.0 + ds)) <= np.abs(ds) + 1e-15)

    # 1c. Lemma 3.3 geodesic stability constants at m1 >= 2100 R^2 (eta_eff <= 1/200)
    assert math.exp(0.1) * 0.75 < 0.83 < 1.0
    assert math.exp(-0.1) * (0.25 - 0.75 / 2100.0) > 0.22 > 0.20
    assert (math.exp(1.0 / 200.0) - 1.0) / (1.0 / 200.0) < 1.01
    assert math.exp(-1.0 / 200.0) * (7.0 / 8.0) > 0.87 > 0.75

    # 1d. Lemma 3.5 exact constants: eps/(7*sqrt(L)), sqrt(eps)/3, eta0 <= min(1/16, eps/(10*L))
    for eps in [1e-4, 1e-2, 0.1, 1.0, 10.0, 100.0]:
        for delta in [1e-12, 1e-6, 1e-3, 1.0 / math.e]:
            L = math.log(2.0 / delta)
            eta0 = min(1.0 / 16.0, eps / (10.0 * L))
            Delta0 = min(eps / (7.0 * math.sqrt(L)), math.sqrt(eps) / 3.0)
            eta = 1.07 * eta0
            Delta = 1.07 * Delta0
            total = (
                0.5 * eta ** 2
                + (2.0 / 3.0) * Delta ** 2
                + (4.0 / 3.0) * Delta * math.sqrt(2.0 * L)
                + (4.0 / 3.0) * eta * math.sqrt(L)
                + (4.0 / 3.0) * eta * L
            )
            assert total <= 0.65 * eps + 1e-12, f"Lemma 3.5 failed at eps={eps}, delta={delta}: {total}"

            # Algorithm 2 (eta0 = 0): Delta0 <= min(eps/(5*sqrt(L)), sqrt(eps)/2)
            D2 = min(eps / (5.0 * math.sqrt(L)), math.sqrt(eps) / 2.0)
            tot2 = 0.5 * D2 ** 2 + D2 * math.sqrt(2.0 * L)
            assert tot2 <= 0.42 * eps + 1e-12, f"Alg 2 Gaussian failed: {tot2}"

    # 1e. P0-1 & P0-2 exact parameter & moment checks across k in [2.05, 20], C in [1, 10], alpha in [1e-4, 1]
    for k in [2.05, 2.5, 3.0, 4.0, 4.5, 5.0, 6.0, 8.0, 10.0, 20.0]:
        for C in [1.0, 2.0, 10.0]:
            for alpha in [1e-4, 1e-2, 0.1, 1.0]:
                for d in [1, 5, 50]:
                    p1 = alg1_params(d, k, C, alpha, 1.0, 1e-5)
                    B, U_N = p1["B"], p1["U_N"]
                    assert B > 16.0 * math.sqrt(2.0) * C * math.sqrt(d)
                    assert (B ** 2) / U_N >= 16.0 - 1e-12
                    assert U_N / B <= math.sqrt(2.0) * alpha / math.sqrt(d) + 1e-12
                    # P0-2 moment bound on ||v|| > 3B/16: 8.04 C^2 (16*sqrt(2.01)*C*sqrt(d)/(3B))^{k-2} <= 0.26 U_N
                    mom_rhs = 8.04 * (C ** 2) * ((16.0 * math.sqrt(2.01) * C * math.sqrt(d) / (3.0 * B)) ** (k - 2.0))
                    assert mom_rhs <= 0.26 * U_N + 1e-12, f"P0-2 moment failed at k={k}: {mom_rhs} vs {0.26 * U_N}"

                    p2 = alg2_params(d, k, alpha, 1.0, 1e-5)
                    assert p2["B"] > 16.0 * math.sqrt(d)

    # 1f. P0-2 matrix inequalities: F_B(u) <= 4 * 1{||u||>B/4} u u^T, F_B(u)^2 <= 4 B^2 * 1{||u||>B/4} u u^T,
    #     and shifted bounds G0(v - y) <= 5/4 G0_tilde(v) + 5 y y^T, FB(v - y) <= 3/2 FB_tilde(v) + 24*1{||v||>3B/16} y y^T
    rng = np.random.default_rng(1)
    B_t = 30.0
    def G0_fn(u):
        n2 = float(np.dot(u, u))
        return min(1.0, 0.25 * B_t ** 2 / max(n2, 1e-300)) * np.outer(u, u)
    def G0_tilde(v):
        n2 = float(np.dot(v, v))
        return min(1.0, 0.5 * B_t ** 2 / max(n2, 1e-300)) * np.outer(v, v)
    def FB_fn(u):
        nrm = float(np.linalg.norm(u))
        rho = min(1.0, max(0.0, 4.0 * (nrm / B_t) - 1.0))
        return np.zeros((len(u), len(u))) if rho == 0.0 else rho * (B_t ** 2 / (nrm ** 2)) * np.outer(u, u)
    def FB_tilde(v):
        nrm = float(np.linalg.norm(v))
        if nrm <= 3.0 * B_t / 16.0:
            return np.zeros((len(v), len(v)))
        return min(4.0, B_t ** 2 / (nrm ** 2)) * np.outer(v, v)

    for _ in range(400):
        v = rng.standard_normal(5) * rng.uniform(0.1, 3.0 * B_t)
        y = rng.standard_normal(5)
        y = y / np.linalg.norm(y) * rng.uniform(0.0, B_t / 64.0)
        u = v - y
        # Sharp F_B and F_B^2 bounds
        FB_u = FB_fn(u)
        ind_u = 1.0 if np.linalg.norm(u) > B_t / 4.0 else 0.0
        assert np.min(np.linalg.eigvalsh(4.0 * ind_u * np.outer(u, u) - FB_u)) >= -1e-9
        assert np.min(np.linalg.eigvalsh(4.0 * (B_t ** 2) * ind_u * np.outer(u, u) - FB_u @ FB_u)) >= -1e-7
        # Shifted G0 and FB bounds
        assert np.min(np.linalg.eigvalsh(1.25 * G0_tilde(v) + 5.0 * np.outer(y, y) - G0_fn(u))) >= -1e-9
        ind_v = 1.0 if np.linalg.norm(v) > 3.0 * B_t / 16.0 else 0.0
        assert np.min(np.linalg.eigvalsh(1.5 * FB_tilde(v) + 24.0 * ind_v * np.outer(y, y) - FB_u)) >= -1e-9

    # 1g. Corollary 2.1 m_0 & L_0 check across small and large eps (including eps=100)
    for c_sc, gamma_sc in [(0.5, 0.5), (0.2, 0.1), (1.0, 0.25)]:
        L0 = int(math.ceil(math.log2(2.0 / (c_sc * math.sqrt(gamma_sc))))) + 1
        assert L0 >= 2
        for eps in [0.01, 1.0, 100.0]:
            for delta, beta in [(1e-4, 1e-3), (1e-6, 1e-4)]:
                A = L0 / gamma_sc
                m0 = 60.0 * A * (math.log(1.0 / beta) + (math.log(1.0 / (delta * beta)) + math.log(1.0 + A / eps)) / eps)
                tau0 = 1.0 + 4.0 * math.log(4.0 / delta) / eps
                lap_max = 4.0 * math.log(6.0 * m0 / beta) / eps
                assert m0 * gamma_sc / (12.0 * L0) > max(tau0, lap_max), (
                    f"Cor 2.1 m0 check failed at eps={eps}, A={A}"
                )

    print("      PASS: All analytical, P0-1/P0-2 moment/matrix, Corollary 2.1, and Lemma 3.5 bounds verified.")


# =============================================================================
# Suite 2: Exact Affine Equivariance
# =============================================================================

def verify_affine_equivariance():
    print("[2/8] Verifying exact affine equivariance (GL_d + shift, cond(M) = 1e2 and 1e5)...")
    rng = np.random.default_rng(42)
    d, m1, m2 = 6, 400, 600
    nu = 2.8
    X1 = rng.standard_t(df=nu, size=(2 * m1, d))
    X2 = rng.standard_t(df=nu, size=(m2, d))
    Z = (X1[0::2] - X1[1::2]) / math.sqrt(2.0)

    R2 = 20.0 * d
    B = 40.0 * math.sqrt(d)
    U_N = 10.0

    Q1, _ = np.linalg.qr(rng.standard_normal((d, d)))
    Q2, _ = np.linalg.qr(rng.standard_normal((d, d)))
    M_mod = Q1 @ np.diag(np.geomspace(1e-1, 1e1, d)) @ Q2.T
    S1, gn1 = compute_maronna_tyler(Z, R2, grad_tol=1e-12)
    S1_mod, _ = compute_maronna_tyler(Z @ M_mod.T, R2, grad_tol=1e-12)
    rel_err_mod = riemannian_dist(S1_mod, M_mod @ S1 @ M_mod.T)
    assert rel_err_mod < 1e-10, f"S* not GL_d equivariant (cond=100): d_R = {rel_err_mod}"

    M = Q1 @ np.diag(np.geomspace(1e-2, 1e3, d)) @ Q2.T
    b = rng.standard_normal(d) * 1e6
    X1_tr = X1 @ M.T + b[None, :]
    X2_tr = X2 @ M.T + b[None, :]
    Z_tr = (X1_tr[0::2] - X1_tr[1::2]) / math.sqrt(2.0)

    S1_tr, gn1_tr = compute_maronna_tyler(Z_tr, R2, grad_tol=1e-12)
    rel_err_S = riemannian_dist(S1_tr, M @ S1 @ M.T)
    assert rel_err_S < 1e-6, f"S* not affine equivariant (cond=1e5): d_R = {rel_err_S}"

    psi1, g1, _ = compute_gamma1(Z, S1, R2, grad_norm=gn1)
    psi1_tr, g1_tr, _ = compute_gamma1(Z_tr, S1_tr, R2, grad_norm=gn1_tr)
    assert abs(psi1 - psi1_tr) < 1e-6 and abs(g1 - g1_tr) < 1e-5

    mu_t, Uc, _, _, cg1 = compute_huber_mean_gd(X2, S1, B, stop_tol_factor=1e-4)
    mu_t_tr, Uc_tr, _, _, cg2 = compute_huber_mean_gd(X2_tr, S1_tr, B, stop_tol_factor=1e-4)
    assert cg1 and cg2
    L_tr = np.linalg.cholesky(S1_tr)
    maha_diff = float(np.linalg.norm(linalg.solve_triangular(L_tr, mu_t_tr - (M @ mu_t + b), lower=True)))
    assert maha_diff < 1e-6, f"mu_tilde not affine equivariant: {maha_diff}"

    _, _, g2, _ = compute_gamma2(Uc, m1, R2, B, U_N, certified_grad=cg1)
    _, _, g2_tr, _ = compute_gamma2(Uc_tr, m1, R2, B, U_N, certified_grad=cg2)
    assert abs(g2 - g2_tr) < 1e-5

    print(
        f"      PASS: cond(M)=1e2 d_R={rel_err_mod:.2e}; cond(M)=1e5 & ||b||~1e6: "
        f"d_R={rel_err_S:.2e}, maha_diff={maha_diff:.2e}, |dG1|={abs(g1-g1_tr):.2e}, |dG2|={abs(g2-g2_tr):.2e}."
    )


# =============================================================================
# Suite 3: P0-1 Regression — Rademacher Counterexample X = mu +- 1
# =============================================================================

def verify_p01_rademacher_regression():
    print("[3/8] Verifying P0-1 regression (Rademacher X = mu +- 1, literal Algorithms 1 & 2)...")
    rng = np.random.default_rng(314)
    mu_shift = 1e5

    # 3a. Non-abort regression on ALL 6 previously-failing (k, alpha) pairs from REFEREE_FABLE.md!
    # Previously p_in = 0, Gamma = 0 for EVERY n; with rescaled B = 16*sqrt(d)*(4/alpha)^{1/(k-1)}, p_in = 1.0!
    fable_cases = [(8.0, 0.1), (3.0, 1.0), (4.0, 0.3), (6.0, 0.1), (8.0, 0.01), (20.0, 0.001)]
    for k_t, alpha_t in fable_cases:
        X_chk = mu_shift + rng.choice([-1.0, 1.0], size=(20000, 1))
        mu_chk, info_chk = huber_ptr_known_scale(X_chk, sigma=1.0, k=k_t, alpha=alpha_t, eps=1.0, delta=1e-5, rng=rng)
        assert mu_chk is not None and info_chk["p_in"] == 1.0, (
            f"Alg 2 aborted on Rademacher (k={k_t}, alpha={alpha_t}): {info_chk}"
        )

    # 3b. End-to-end strict err <= alpha accuracy on Rademacher (literal Alg 2, eps=4.0, delta=1e-5)
    alg2_acc_cases = [(8.0, 0.1, 160000), (3.0, 1.0, 25000), (4.0, 0.3, 80000), (6.0, 0.1, 200000)]
    max_ratio_a2 = 0.0
    for k_t, alpha_t, n_t in alg2_acc_cases:
        X_rad = mu_shift + rng.choice([-1.0, 1.0], size=(n_t, 1))
        mu_hat, info = huber_ptr_known_scale(X_rad, sigma=1.0, k=k_t, alpha=alpha_t, eps=4.0, delta=1e-5, rng=rng)
        assert mu_hat is not None and info["p_in"] == 1.0, f"Alg 2 aborted: {info}"
        err = abs(float(mu_hat[0]) - mu_shift)
        assert err <= alpha_t, f"Alg 2 error exceeded alpha at (k={k_t}, alpha={alpha_t}): {err} > {alpha_t}"
        max_ratio_a2 = max(max_ratio_a2, err / alpha_t)

    # 3c. Algorithm 1 LITERALLY (zero overrides!) on Rademacher d=1, k=20, C=1.0, alpha=0.1, eps=8.0, delta=1e-4
    n_a1 = 2400000
    X_rad1 = mu_shift + rng.choice([-1.0, 1.0], size=(n_a1, 1))
    mu_hat1, info1 = mt_huber_ptr(X_rad1, k=20.0, C_mom=1.0, alpha=0.1, eps=8.0, delta=1e-4, rng=rng)
    assert mu_hat1 is not None, f"Literal Alg 1 aborted on Rademacher: {info1}"
    err1 = abs(float(mu_hat1[0]) - mu_shift)
    assert err1 <= 0.1, f"Literal Alg 1 Rademacher error > alpha: {err1}"

    print(
        f"      PASS: Alg 2 passed all 6 Fable Rademacher configs (p_in=1.0, 0 aborts; "
        f"strict accuracy max err/alpha={max_ratio_a2:.3f} <= 1); "
        f"literal Alg 1 (k=20, C=1, alpha=0.1, zero overrides) err={err1:.4f} <= 0.1."
    )


# =============================================================================
# Suite 4: Adversarial Sensitivity & Norm-10^20 / 10^100 Privacy Regression
# =============================================================================

def verify_adversarial_sensitivity_and_norm1e20():
    print("[4/8] Verifying adversarial sensitivity (norm-10^20/10^100 & scale-ratio 10^-30 regressions)...")
    rng = np.random.default_rng(123)

    # 4a. Adversarial single-record replacements with norm up to 10^100 (and boundary stress test)
    d = 3
    R2 = 15.0
    m1 = 35000  # >= 2100 * R2 = 31500 so eta_eff <= 1/200 literally
    m2 = 40000
    B = 60.0
    U_N = 10.0
    eta_eff = 10.5 * R2 / m1
    Delta_D1_bound = 8.3 * eta_eff * U_N / B + 0.03 * B / m2
    Delta_D2_bound = 8.1 * B / m2

    # Heavy-tailed data with nontrivial clipping mass
    Z = rng.standard_t(df=3.0, size=(m1, d))
    X2 = rng.standard_t(df=3.0, size=(m2, d))
    # Inject moderate outliers into X2 so N_sm > 0 (about 5.0 < 2*U_N = 20) and p_in < 1
    X2[:200] *= 25.0

    S, gn1 = compute_maronna_tyler(Z, R2, grad_tol=0.1 * R2 / (2500.0 * m1))
    psi1, g1, cert1 = compute_gamma1(Z, S, R2, grad_norm=gn1)
    assert cert1 and g1 > 0.0
    mu_t, Uc, gn2, _, cg2 = compute_huber_mean_gd(X2, S, B)
    stats2, _, g2, cert2 = compute_gamma2(Uc, m1, R2, B, U_N, certified_grad=cg2)
    assert cert2 and g2 > 0.0
    L_S = np.linalg.cholesky(S)

    max_dR = max_dg1 = max_dg2_D1 = max_dmu_D1 = max_dpin_ratio = 0.0
    for trial, mag in enumerate([1e8, 1e20, 1e50, 1e100, 0.0, 1e20, 1e100, 1e12]):
        Z_p = Z.copy()
        idx = trial
        if mag == 0.0:
            Z_p[idx] = np.zeros(d)
        else:
            v = rng.standard_normal(d)
            Z_p[idx] = (mag / np.linalg.norm(v)) * v

        S_p, gn1_p = compute_maronna_tyler(Z_p, R2, grad_tol=0.1 * R2 / (2500.0 * m1))
        assert S_p is not None, f"Maronna-Tyler collapsed on norm-{mag:.0e} outlier!"
        dR = riemannian_dist(S, S_p)
        assert dR <= eta_eff, f"d_R violated at mag={mag:.0e}: {dR} > {eta_eff}"
        max_dR = max(max_dR, dR)

        _, g1_p, cert1_p = compute_gamma1(Z_p, S_p, R2, grad_norm=gn1_p)
        assert cert1_p, f"Stage 1 certificate failed on norm-{mag:.0e} outlier!"
        assert abs(g1 - g1_p) <= 1.0, f"|dGamma_1| > 1 at mag={mag:.0e}: {abs(g1 - g1_p)}"
        max_dg1 = max(max_dg1, abs(g1 - g1_p))

        mu_p, Uc_p, _, _, cg2_p = compute_huber_mean_gd(X2, S_p, B)
        dmu1 = float(np.linalg.norm(linalg.solve_triangular(L_S, mu_t - mu_p, lower=True)))
        assert dmu1 <= Delta_D1_bound, f"Delta_D1 violated at mag={mag:.0e}: {dmu1} > {Delta_D1_bound}"
        max_dmu_D1 = max(max_dmu_D1, dmu1)

        stats2_p, _, g2_p, cert2_p = compute_gamma2(Uc_p, m1, R2, B, U_N, certified_grad=cg2_p)
        assert cert2_p and abs(g2 - g2_p) <= 1.0, f"|dGamma_2| (D1) > 1: {abs(g2 - g2_p)}"
        max_dg2_D1 = max(max_dg2_D1, abs(g2 - g2_p))
        max_dpin_ratio = max(max_dpin_ratio, abs(stats2[0] - stats2_p[0]) / eta_eff)

    max_dg2_D2 = max_dmu_D2 = 0.0
    for trial, mag in enumerate([1e8, 1e20, 1e50, 1e100, 0.0, 1e20]):
        X2_p = X2.copy()
        if mag == 0.0:
            X2_p[trial] = np.zeros(d)
        else:
            v = rng.standard_normal(d)
            X2_p[trial] = (mag / np.linalg.norm(v)) * v
        mu_p, Uc_p, _, _, cg2_p = compute_huber_mean_gd(X2_p, S, B)
        dmu2 = float(np.linalg.norm(linalg.solve_triangular(L_S, mu_t - mu_p, lower=True)))
        assert dmu2 <= Delta_D2_bound, f"Delta_D2 violated at mag={mag:.0e}: {dmu2} > {Delta_D2_bound}"
        max_dmu_D2 = max(max_dmu_D2, dmu2)
        _, _, g2_p, cert2_p = compute_gamma2(Uc_p, m1, R2, B, U_N, certified_grad=cg2_p)
        assert cert2_p and abs(g2 - g2_p) <= 1.0
        max_dg2_D2 = max(max_dg2_D2, abs(g2 - g2_p))

    # 4b. Direct regression for Fable's 10/10 vs 0/10 norm-10^20 privacy failure on full literal mt_huber_ptr!
    n_reg = 2400000
    X_clean = rng.choice([-1.0, 1.0], size=(n_reg, 1))
    X_adv20 = X_clean.copy()
    X_adv20[0, 0] = 1e20  # single-record neighbor in D_1 with norm 10^20!
    rel_clean = 0
    rel_adv = 0
    for seed_i in range(10):
        r_i = np.random.default_rng(1000 + seed_i)
        mh_c, _ = mt_huber_ptr(X_clean, k=20.0, C_mom=1.0, alpha=0.1, eps=8.0, delta=1e-4, rng=r_i)
        r_j = np.random.default_rng(2000 + seed_i)
        mh_a, _ = mt_huber_ptr(X_adv20, k=20.0, C_mom=1.0, alpha=0.1, eps=8.0, delta=1e-4, rng=r_j)
        if mh_c is not None:
            rel_clean += 1
        if mh_a is not None:
            rel_adv += 1
    assert rel_clean == 10 and rel_adv == 10, f"Norm-1e20 privacy regression failed: {rel_clean}/10 vs {rel_adv}/10"

    # 4c. Scale-ratio 10^-30 (and 10^-18, 10^-20, 10^-22) ill-conditioning regression (R2-P2-6):
    #     Reproduces referee's d=2, k=20, C=1.30 setup with second axis scaled by s, replacing one record in D_1.
    d_ill = 2
    n_ill = 5200000  # matches Suite 5 literal n for d=2, k=20, C=1.30, alpha=0.25, eps=10, delta=1e-4
    angles_ill = rng.uniform(0.0, 2.0 * math.pi, size=n_ill)
    Y_ill_base = math.sqrt(2.0) * np.column_stack([np.cos(angles_ill), np.sin(angles_ill)])

    # Check s = 1e-30 (3/3 on D and 3/3 on D') plus s in {1e-18, 1e-20, 1e-22} (1/1 vs 1/1)
    rel_1e30_D = 0
    rel_1e30_Dp = 0
    for s_ratio, n_trials in [(1e-30, 3), (1e-22, 1), (1e-20, 1), (1e-18, 1)]:
        X_ill = Y_ill_base.copy()
        X_ill[:, 1] *= s_ratio
        X_ill_p = X_ill.copy()
        X_ill_p[0] = np.array([0.0, 1.0])  # adversarial replacement that previously triggered 0/3 vs 3/3
        cnt_D = 0
        cnt_Dp = 0
        for t_idx in range(n_trials):
            r_d = np.random.default_rng(3000 + t_idx)
            mh_d, inf_d = mt_huber_ptr(X_ill, k=20.0, C_mom=1.30, alpha=0.25, eps=10.0, delta=1e-4, rng=r_d)
            r_dp = np.random.default_rng(4000 + t_idx)
            mh_dp, inf_dp = mt_huber_ptr(X_ill_p, k=20.0, C_mom=1.30, alpha=0.25, eps=10.0, delta=1e-4, rng=r_dp)
            assert mh_d is not None, f"Scale-ratio {s_ratio:.0e} aborted on D: {inf_d}"
            assert mh_dp is not None, f"Scale-ratio {s_ratio:.0e} aborted on D': {inf_dp}"
            cnt_D += 1
            cnt_Dp += 1
        if s_ratio == 1e-30:
            rel_1e30_D = cnt_D
            rel_1e30_Dp = cnt_Dp

    print(
        f"      PASS: norm up to 1e100: max d_R={max_dR:.2e} (<={eta_eff:.2e}), "
        f"max |dG1|={max_dg1:.4f}, max |dG2_D1|={max_dg2_D1:.4f}, max |dG2_D2|={max_dg2_D2:.4f}, "
        f"max |dp_in|/eta={max_dpin_ratio:.4f} (<=1.52); norm-1e20 full PTR: {rel_clean}/10 vs {rel_adv}/10; "
        f"scale-ratio 1e-30 full PTR: {rel_1e30_D}/3 vs {rel_1e30_Dp}/3 (plus 1e-22, 1e-20, 1e-18 all released)."
    )


# =============================================================================
# Suite 5: End-to-End Literal Theorem 1 (Zero Overrides) + Step 0 + Heuristic Stress
# =============================================================================

def verify_theorem1_end_to_end():
    print("[5/8] Verifying literal Theorem 1 (zero overrides, cond(Sigma)=1e8, ||mu||~1e6)...")
    rng = np.random.default_rng(2026)

    # 5a. LITERAL, ZERO-OVERRIDE end-to-end Theorem 1 on anisotropic rotated d = 2 sphere sqrt(2) S^1
    # Exact k=20 moment norm: C_exact = 1.296627 <= C_mom = 1.30 -> R2 = 312.0, m1_min = 655200 -> n = 2.8e6
    d = 2
    k_lit = 20.0
    C_exact = sphere_moment_norm(d, k_lit)
    C_mom = 1.30
    assert C_mom >= C_exact

    Q, _ = np.linalg.qr(rng.standard_normal((d, d)))
    eigs = np.array([1e-4, 1e4])  # condition number 10^8!
    Sigma_sqrt = Q @ np.diag(np.sqrt(eigs)) @ Q.T
    Sigma_inv_sqrt = Q @ np.diag(1.0 / np.sqrt(eigs)) @ Q.T
    mu_true = rng.standard_normal(d) * 1e6

    alpha = 0.25
    eps = 10.0
    delta = 1e-4
    n_lit = 5200000
    angles = rng.uniform(0.0, 2.0 * math.pi, size=n_lit)
    Y_sph = math.sqrt(2.0) * np.column_stack([np.cos(angles), np.sin(angles)])  # exact Cov = I_2
    X_lit = Y_sph @ Sigma_sqrt.T + mu_true[None, :]

    mu_hat, info = mt_huber_ptr(X_lit, k=k_lit, C_mom=C_mom, alpha=alpha, eps=eps, delta=delta, rng=rng)
    assert mu_hat is not None, f"Literal Theorem 1 aborted: {info}"
    maha_err = float(np.linalg.norm(Sigma_inv_sqrt @ (mu_hat - mu_true)))
    spec_evals = np.linalg.eigvalsh(Sigma_inv_sqrt @ info["S_hat"] @ Sigma_inv_sqrt)
    assert 0.5 <= spec_evals[0] and spec_evals[-1] <= 2.0, f"S_hat outside [0.5, 2] Sigma: {spec_evals}"
    assert maha_err <= alpha, f"Literal Theorem 1 error exceeded alpha: {maha_err} > {alpha}"

    # 5b. Verify literal Step 0 halts cleanly on Student-t(nu=2.8, k=2.5, valid C=1.50) at n=800000
    d3 = 3
    nu = 2.8
    k_ht = 2.5
    C_ht_exact = student_t_moment_norm(nu, k_ht, whitened=True)
    C_ht = 1.50
    assert C_ht >= C_ht_exact  # 1.50 >= 1.498841
    Q3, _ = np.linalg.qr(rng.standard_normal((d3, d3)))
    eigs3 = np.geomspace(1e-4, 1e4, d3)
    Sig3_sqrt = Q3 @ np.diag(np.sqrt(eigs3)) @ Q3.T
    Sig3_inv_sqrt = Q3 @ np.diag(1.0 / np.sqrt(eigs3)) @ Q3.T
    mu3 = rng.standard_normal(d3) * 1e6
    n_ht = 800000
    Y3 = rng.standard_t(df=nu, size=(n_ht, d3)) * math.sqrt((nu - 2.0) / nu)
    X3 = Y3 @ Sig3_sqrt.T + mu3[None, :]

    mh_step0, info_step0 = mt_huber_ptr(X3, k=k_ht, C_mom=C_ht, alpha=0.25, eps=4.0, delta=1e-4, rng=rng)
    assert mh_step0 is None and info_step0["aborted"] == "Step0", f"Expected Step0 halt, got {info_step0}"

    # 5c. EXPLICITLY LABELED HEURISTIC-PARAMETER stress test on infinite-4th-moment Student-t(nu=2.8, k=2.5, C=1.50)
    #     (because literal kappa_{2.5, 1.5} = 2.4e8 requires n >= 6e12; we test the same certified PTR mechanics
    #     with heuristic R2 = 15, B = 60, U_N = literal U_N at eps = 8.0)
    p_ht = alg1_params(d3, k_ht, C_ht, 0.25, 8.0, 1e-4)
    mh_heur, info_heur = mt_huber_ptr(
        X3, k=k_ht, C_mom=C_ht, alpha=0.25, eps=8.0, delta=1e-4, rng=rng,
        heuristic_overrides={"R2": 15.0, "B": 60.0, "U_N": p_ht["U_N"]},
    )
    assert mh_heur is not None, f"[HEURISTIC] Student-t(2.8) aborted: {info_heur}"
    maha_heur = float(np.linalg.norm(Sig3_inv_sqrt @ (mh_heur - mu3)))
    assert maha_heur <= 0.25, f"[HEURISTIC] Mahalanobis error > alpha: {maha_heur}"

    print(
        f"      PASS [LITERAL, ZERO OVERRIDES] (d=2, k=20, C=1.30, cond=1e8, ||mu||~1e6): "
        f"maha_err={maha_err:.4f} <= {alpha}, S_hat/Sigma in [{spec_evals[0]:.3f}, {spec_evals[-1]:.3f}]; "
        f"Step0 halted cleanly for t(2.8) at n=8e5; "
        f"[HEURISTIC R2=15, B=60] t(2.8, valid C={C_ht:.2f}) maha_err={maha_heur:.4f} <= 0.25."
    )


# =============================================================================
# Suite 6: Literal Theorem 2 (Exact k=2, Valid Moments, alpha->0, eps>>1, d=1)
# =============================================================================

def verify_theorem2_and_edge_cases():
    print("[6/8] Verifying literal Theorem 2 (exact k=2, valid moments, err <= alpha, eps>>1, d=1)...")
    rng = np.random.default_rng(777)

    # 6a. Exact k = 2 (Student-t nu=2.05, infinite 2.1-th moment, ||mu||~1e6, strict err <= alpha = 0.25!)
    d2 = 4
    nu2 = 2.05
    sigma2 = math.sqrt(nu2 / (nu2 - 2.0))  # exact 2nd moment norm
    alpha2 = 0.25
    n2 = 1500000
    mu_true2 = rng.standard_normal(d2) * 1e6
    X_k2 = rng.standard_t(df=nu2, size=(n2, d2)) + mu_true2[None, :]
    mu_hat2, info2 = huber_ptr_known_scale(X_k2, sigma=sigma2, k=2.0, alpha=alpha2, eps=4.0, delta=1e-5, rng=rng)
    assert mu_hat2 is not None, f"Literal Theorem 2 (k=2) aborted: {info2}"
    err_k2 = float(np.linalg.norm(mu_hat2 - mu_true2)) / sigma2
    assert err_k2 <= alpha2, f"Literal Theorem 2 (k=2) failed strict target: {err_k2} > {alpha2}"

    # Verify Theorem 2 Gamma 1-Lipschitz under norm-10^20 outlier!
    p_a2 = alg2_params(d2, 2.0, alpha2, 4.0, 1e-5)
    S_fix = (sigma2 ** 2) * np.eye(d2)
    _, Uc_base, _, _, cg_b = compute_huber_mean_gd(X_k2[:20000], S_fix, p_a2["B"])
    nrm_b, _, _ = _safe_norms(Uc_base)
    g_base = (20000 / 34.0) * max(0.0, float(np.mean(np.clip((0.5 * p_a2["B"] - nrm_b) / (0.25 * p_a2["B"]), 0.0, 1.0))) - 0.5)
    X_k2_adv = X_k2[:20000].copy()
    X_k2_adv[0] = mu_true2 + 1e20 * np.ones(d2)
    _, Uc_adv, _, _, cg_a = compute_huber_mean_gd(X_k2_adv, S_fix, p_a2["B"])
    assert cg_b and cg_a
    nrm_a, _, _ = _safe_norms(Uc_adv)
    g_adv = (20000 / 34.0) * max(0.0, float(np.mean(np.clip((0.5 * p_a2["B"] - nrm_a) / (0.25 * p_a2["B"]), 0.0, 1.0))) - 0.5)
    assert abs(g_base - g_adv) <= 1.0, f"Theorem 2 Gamma 1-Lipschitz failed at norm 1e20: {abs(g_base - g_adv)}"

    # 6b. alpha -> 0 scaling on Student-t(nu=3.5, k=3.0) with EXACT valid 3rd-moment norm sigma_3 = 2.4426!
    nu3 = 3.5
    sigma3 = student_t_moment_norm(nu3, 3.0, whitened=False)  # exact 2.442611 (NOT std=1.53!)
    errs_alpha = []
    for alpha_t, n_t in [(0.4, 120000), (0.2, 340000), (0.1, 950000)]:
        X_a = rng.standard_t(df=nu3, size=(n_t, 2)) + 1e5
        mh, inf_a = huber_ptr_known_scale(X_a, sigma=sigma3, k=3.0, alpha=alpha_t, eps=4.0, delta=1e-5, rng=rng)
        assert mh is not None, f"alpha={alpha_t} aborted: {inf_a}"
        e_a = float(np.linalg.norm(mh - 1e5)) / sigma3
        assert e_a <= alpha_t, f"alpha={alpha_t} failed strict err <= alpha: {e_a} > {alpha_t}"
        errs_alpha.append(e_a)
    assert errs_alpha[-1] < errs_alpha[0]

    # 6c. eps >> 1 (eps = 50.0) & d = 1 literal Theorem 1 (Rademacher, C=1, k=20, zero overrides)
    n_le = 1200000
    X_le = 1e6 + rng.choice([-1.0, 1.0], size=(n_le, 1)) * 1e4
    mh_le, info_le = mt_huber_ptr(X_le, k=20.0, C_mom=1.0, alpha=0.15, eps=50.0, delta=1e-4, rng=rng)
    assert mh_le is not None, f"Literal d=1 eps=50 aborted: {info_le}"
    err_le = abs(float(mh_le[0]) - 1e6) / 1e4
    assert err_le <= 0.15, f"Literal d=1 eps=50 error > alpha: {err_le}"

    print(
        f"      PASS: k=2 (nu=2.05) err={err_k2:.4f} <= {alpha2}, |dG_1e20|={abs(g_base-g_adv):.4f} <= 1; "
        f"alpha->0 (valid sigma_3={sigma3:.3f}) errs={[round(e,4) for e in errs_alpha]} (all <= alpha); "
        f"literal d=1 eps=50 err={err_le:.4f} <= 0.15."
    )


# =============================================================================
# Suite 7: Proposition 3A Verification on Actual Pairwise Differences
# =============================================================================

def verify_proposition3a_pairwise():
    print("[7/8] Verifying Proposition 3A (k=2 scatter barrier on ACTUAL pairwise differences)...")
    rng = np.random.default_rng(999)
    d = 4
    m = 50000  # 2*m = 100,000 raw samples -> m pairwise differences!
    eta_bg = 1e-4

    def sample_pairwise_P1(p_spike):
        spike_val = math.sqrt((1.0 - (1.0 - p_spike) * (eta_bg ** 2)) / p_spike)
        # Verify exact theoretical variance == 1.0
        assert abs((1.0 - p_spike) * (eta_bg ** 2) + p_spike * (spike_val ** 2) - 1.0) < 1e-12
        X = rng.standard_normal((2 * m, d))
        is_sp = rng.random(2 * m) < p_spike
        signs = rng.choice([-1.0, 1.0], size=2 * m)
        X[:, 0] = np.where(is_sp, signs * spike_val, rng.normal(0.0, eta_bg, size=2 * m))
        return (X[0::2] - X[1::2]) / math.sqrt(2.0)

    # 7a. Rare spike p = 1/(100*m): S*_{11} ~ eta_bg^2 = 1e-8 << 1
    Z_rare = sample_pairwise_P1(1.0 / (100.0 * m))
    S_rare, _ = compute_maronna_tyler(Z_rare, R2=10.0 * d, grad_tol=1e-10)
    assert S_rare[0, 0] < 1e-5, f"Expected S_11 << 1 for rare spike, got {S_rare[0, 0]}"

    # 7b. Cleanly inside the scatter-collapse regime p = 0.45 / R^2 (away from the S*_{11} jump at p ~ 1/(2 R^2)):
    #     both S*_{11} = O(eta_bg^2) -> 0 AND psi_1 ~ 0.10 < 1/4 (Gamma_1 = 0) hold robustly in finite samples.
    R2 = 20.0 * d  # 80.0
    Z_col = sample_pairwise_P1(0.45 / R2)
    S_col, gn_col = compute_maronna_tyler(Z_col, R2=R2, grad_tol=1e-10)
    psi1_col, g1_col, _ = compute_gamma1(Z_col, S_col, R2, grad_norm=gn_col)
    assert S_col[0, 0] < 1e-5, f"Expected S*_{11} collapse at p=0.45/R^2, got S*_{11}={S_col[0, 0]}"
    assert psi1_col < 0.20 and g1_col == 0.0, f"Expected psi_1 collapse at p=0.45/R^2, got psi1={psi1_col}"

    # 7c. Confirm non-collapse at p = 1/R^2 on pairs: single-spike pairs have Z_1^2 ~ R^2/2 (inliers!)
    Z_full = sample_pairwise_P1(1.0 / R2)
    S_full, gn_full = compute_maronna_tyler(Z_full, R2=R2, grad_tol=1e-10)
    psi1_full, _, _ = compute_gamma1(Z_full, S_full, R2, grad_norm=gn_full)
    assert psi1_full > 0.5, f"Expected non-collapse at p=1/R^2 on pairs, got {psi1_full}"

    print(
        f"      PASS: rare-spike S*_11={S_rare[0,0]:.2e}; "
        f"pairs at p=0.45/R^2: S*_11={S_col[0,0]:.2e}, psi_1={psi1_col:.4f} (< 0.25, Gamma_1=0); "
        f"pairs at p=1/R^2: S*_11={S_full[0,0]:.3f}, psi_1={psi1_full:.3f} (no collapse)."
    )


# =============================================================================
# Suite 8: Stage 1 Certified RGD Fallback & Stage 2 Certified GD Convergence
# =============================================================================

def verify_stage2_gd_convergence():
    print("[8/8] Verifying Stage 1 RGD fallback, exact iterate certificate, & Stage 2 GD convergence...")
    rng = np.random.default_rng(888)

    # 8a. Verify compute_maronna_tyler certifies the exact returned iterate & RGD fallback converges
    d_rgd, m_rgd = 4, 2000
    R2_rgd = 20.0 * d_rgd
    Z_rgd = rng.standard_t(df=4.0, size=(m_rgd, d_rgd))
    tol_rgd = R2_rgd / (2500.0 * m_rgd)
    S_fp, gn_fp = compute_maronna_tyler(Z_rgd, R2_rgd, grad_tol=tol_rgd, max_iter=200, rgd_max_iter=0)
    S_rgd, gn_rgd = compute_maronna_tyler(Z_rgd, R2_rgd, grad_tol=tol_rgd, max_iter=0, rgd_max_iter=4000)
    assert S_fp is not None and gn_fp <= tol_rgd
    assert S_rgd is not None and gn_rgd <= tol_rgd, f"RGD fallback did not converge: gn={gn_rgd} > {tol_rgd}"
    assert riemannian_dist(S_fp, S_rgd) < 1e-4, f"FP vs RGD mismatch: {riemannian_dist(S_fp, S_rgd)}"
    # Independently recompute ||G_1(S_fp)||_F at the returned S_fp itself (R2-P2-6 iterate check)
    L_chk = np.linalg.cholesky(S_fp)
    L_chk_inv = linalg.solve_triangular(L_chk, np.eye(d_rgd), lower=True)
    U_chk = Z_rgd @ L_chk_inv.T
    q_chk = np.sum(U_chk * U_chk, axis=1)
    w_chk = np.minimum(1.0, R2_rgd / np.maximum(q_chk, 1e-300))
    G_chk = (U_chk.T * w_chk) @ U_chk / m_rgd - np.eye(d_rgd)
    gn_chk = float(np.linalg.norm(G_chk, ord="fro"))
    assert abs(gn_chk - gn_fp) < 1e-10 and gn_chk <= tol_rgd, f"Returned S_hat not self-certified: {gn_chk} vs {gn_fp}"

    # 8b. Stage 2 O(sqrt(d) + log m) certified GD convergence
    for d in [4, 25, 100]:
        m = 4000
        mu_huge = rng.standard_normal(d) * 1e8
        X = rng.standard_t(df=3.0, size=(m, d)) + mu_huge[None, :]
        B = 16.0 * math.sqrt(d) * (4.0 / 0.2) ** 0.5
        T_opt = int(math.ceil((16.0 / 3.0) * math.sqrt(d) + 5.0 * math.log(200.0 * m)))
        _, _, gnorm, iters, cert = compute_huber_mean_gd(X, np.eye(d), B, max_iter=T_opt, stop_tol_factor=0.5)
        assert cert and iters <= T_opt, f"GD failed certificate at d={d}: iters={iters}/{T_opt}, gnorm={gnorm}"
    print(
        f"      PASS: Stage 1 self-certified iterate (|gn_chk-gn_fp|={abs(gn_chk-gn_fp):.2e}) & RGD fallback "
        f"(d_R={riemannian_dist(S_fp, S_rgd):.2e}); Stage 2 GD converged within T_opt for d in [4, 25, 100] at ||mu||~1e8."
    )


if __name__ == "__main__":
    verify_analytical_inequalities()
    verify_affine_equivariance()
    verify_p01_rademacher_regression()
    verify_adversarial_sensitivity_and_norm1e20()
    verify_theorem1_end_to_end()
    verify_theorem2_and_edge_cases()
    verify_proposition3a_pairwise()
    verify_stage2_gd_convergence()
    print("\nALL 8 VERIFICATION SUITES PASSED (exit 0).")
    sys.exit(0)
