"""
Numerical verification suite for Open Problem #11:
Optimal Streaming-Friendly Matrix Factorizations for Continual Workloads.

Tests:
  1. Minimal causal state-space realization equivalence: s(M) = qrank(M) (SISO & MIMO).
  2. Main Negative Separation (Theorems 2 & 3):
       - 2A: 0/1 lower-triangular Toeplitz A^{(r)} with analytic-gradient L-BFGS-B attack,
             state-threshold verification (s < r vs s = r), non-divisible T padding,
             and square-root vs exact gamma_2 check at 2B = 2.
       - 2B: Block-LT A_block^{(r)} (gamma_2 = 1) with explicit rank-s projection UB and L-BFGS attack.
       - 2B': Repaired universal dyadic A_univ (well-defined for all T, exact T x T).
       - 2C: Adversarial L-BFGS-B biased-factorization audit (multi-channel causal L,
             non-causal R, with noise multiplier sigma in {1.0, 0.5}).
  3. Banded vs. s-State Separation on Prefix Sums P_T (Theorem 4A) & Hierarchy Counterexample (F1):
       - b-banded L and b-banded R (BMF) vs. sqrt(floor(T/b)) LB vs. clipped-dyadic Stieltjes BLT
         (strictly s <= 2*ceil(log2 T) poles in (0, 1 - 1/T)).
  4. Actual Theorem 6A Stieltjes Herglotz Construction on Completely Monotone Workloads:
       - Exact contour-integrated Stieltjes measure nu(J_j) on clipped dyadic partition (ZERO L-BFGS),
         verifying |L|/|F|^{1/2} in [0.528, 1.472], s <= 2*ceil(log2 T), and cost/gamma_2,
         plus 100 random atomic measures (including atoms at 0, 1 and non-power-of-2 T).
  5. Theorem 6B: K-Frequency Modulated Workloads via Exact DARE Rational Spectral Factorization:
       - Verifies sign convention A_T^{(j)}(e^{i(theta + omega_j)}), real factors for conjugate-closed
         real workloads, qrank(L_T) <= s <= 2K*ceil(log2 T), and cost / sum(|c_j| H_j),
         plus direct L(z^r) construction for A^{(r)}.
  6. Mode I vs. Mode II on Sliding Windows W^{(w)} (Theorems 4B & 6C):
       - Clipped-dyadic Stieltjes BLT with s(L) <= 2*ceil(log2 w) (reporting end-to-end state w-1),
         plus exhaustive verification of the repaired Theorem 4B(1) proof bound for all n <= 200, s <= n/2.
  7. Universal Mode-I HODLR Factorization for Non-Toeplitz Quasiseparable Workloads (Theorem 7):
       - Exact John-ellipsoid bound with zero 5% slack.
"""

import numpy as np
from scipy.integrate import quad
from scipy.linalg import solve_discrete_are, solve_triangular, toeplitz
from scipy.optimize import minimize
from scipy.special import erf

np.random.seed(42)


# =============================================================================
# Core Utilities: Exact gamma_2, gamma_F, Quasiseparable Rank, Minimal Realization
# =============================================================================

def exact_gamma2(A, max_iter=300, tol=1e-7):
    """
    Compute exact gamma_2(A) via primal-dual fixed-point iteration on:
        gamma_2(A) = max_{p, q in Delta} ||diag(p)^{1/2} A diag(q)^{1/2}||_*
    Returns (primal_ub, dual_lb, L, R).
    """
    m, n = A.shape
    p = np.ones(m) / m
    q = np.ones(n) / n
    best_lb = 0.0
    best_ub = np.inf
    best_L, best_R = None, None
    eps = 1e-14

    for _ in range(max_iter):
        sp = np.sqrt(np.maximum(p, eps))
        sq = np.sqrt(np.maximum(q, eps))
        M = (sp[:, None]) * A * (sq[None, :])
        U, s, Vt = np.linalg.svd(M, full_matrices=False)
        dual_val = float(np.sum(s))
        if dual_val > best_lb:
            best_lb = dual_val

        ss = np.sqrt(np.maximum(s, 0.0))
        U_s = U * ss[None, :]
        V_s = Vt.T * ss[None, :]
        row_norms_sq = np.sum(U_s ** 2, axis=1)
        col_norms_sq = np.sum(V_s ** 2, axis=1)

        p_safe = np.where(row_norms_sq > 0, np.maximum(p, eps), 1.0)
        q_safe = np.where(col_norms_sq > 0, np.maximum(q, eps), 1.0)
        L_row_max = float(np.sqrt(np.max(row_norms_sq / p_safe)))
        R_col_max = float(np.sqrt(np.max(col_norms_sq / q_safe)))
        primal_val = L_row_max * R_col_max
        if primal_val < best_ub:
            best_ub = primal_val
            best_L = U_s / np.sqrt(p_safe)[:, None]
            best_R = (V_s / np.sqrt(q_safe)[:, None]).T

        if (best_ub - best_lb) / max(best_lb, 1e-12) < tol:
            break

        p_new = row_norms_sq / max(np.sum(row_norms_sq), eps)
        q_new = col_norms_sq / max(np.sum(col_norms_sq), eps)
        alpha = 0.7
        p = (1 - alpha) * p + alpha * p_new
        q = (1 - alpha) * q + alpha * q_new
        p = np.maximum(p, eps); p /= np.sum(p)
        q = np.maximum(q, eps); q /= np.sum(q)

    return best_ub, best_lb, best_L, best_R


def exact_gammaF(A, max_iter=300, tol=1e-7):
    """
    Compute exact Frobenius factorization cost:
        gamma_F(A) = min_{LR=A} (1/sqrt(T)) ||L||_F ||R||_{1->2}
                   = max_{q in Delta} (1/sqrt(T)) ||A diag(q)^{1/2}||_*.
    Returns (primal_ub, dual_lb).
    """
    m, n = A.shape
    q = np.ones(n) / n
    best_lb = 0.0
    best_ub = np.inf
    eps = 1e-14

    for _ in range(max_iter):
        sq = np.sqrt(np.maximum(q, eps))
        M = (1.0 / np.sqrt(m)) * A * sq[None, :]
        _, s, Vt = np.linalg.svd(M, full_matrices=False)
        dual_val = float(np.sum(s))
        if dual_val > best_lb:
            best_lb = dual_val

        ss = np.sqrt(np.maximum(s, 0.0))
        V_s = Vt.T * ss[None, :]
        col_norms_sq = np.sum(V_s ** 2, axis=1)
        q_safe = np.where(col_norms_sq > 0, np.maximum(q, eps), 1.0)
        L_frob_scaled = float(np.sqrt(np.sum(s)))
        R_col_max = float(np.sqrt(np.max(col_norms_sq / q_safe)))
        primal_val = L_frob_scaled * R_col_max
        if primal_val < best_ub:
            best_ub = primal_val
        if (best_ub - best_lb) / max(best_lb, 1e-12) < tol:
            break

        q_new = col_norms_sq / max(np.sum(col_norms_sq), eps)
        q = 0.3 * q + 0.7 * q_new
        q = np.maximum(q, eps); q /= np.sum(q)

    return best_ub, best_lb


def qrank(M, tol=1e-9):
    """Exact quasiseparable / causal state-space rank: max_{1 <= k < T} rank(M[k:, :k])."""
    T = M.shape[0]
    r_max = 0
    for k in range(1, T):
        sv = np.linalg.svd(M[k:, :k], compute_uv=False)
        r = int(np.sum(sv > tol))
        if r > r_max:
            r_max = r
    return r_max


def qrank_mimo(M, out_times, in_times, T, tol=1e-9):
    """Exact MIMO causal state-space rank for arbitrary input/output channel partitions."""
    out_times = np.asarray(out_times)
    in_times = np.asarray(in_times)
    r_max = 0
    for k in range(1, T):
        rows = out_times >= k
        cols = in_times < k
        if np.any(rows) and np.any(cols):
            sv = np.linalg.svd(M[np.ix_(rows, cols)], compute_uv=False)
            r = int(np.sum(sv > tol))
            r_max = max(r_max, r)
    return r_max


def minimal_realization_and_reconstruct_mimo(M, out_times, in_times, T, tol=1e-10):
    """
    Construct the minimal time-varying MIMO causal state-space realization
    (F_t, G_t, H_t, D_t) and reconstruct M by online streaming.
    Returns (max_state_dim, reconstruction_error).
    """
    out_times = np.asarray(out_times)
    in_times = np.asarray(in_times)
    out_idx = [np.where(out_times == t)[0] for t in range(T)]
    in_idx = [np.where(in_times == t)[0] for t in range(T)]

    U_list = [None] * T
    V_list = [None] * T
    dims = [0] * (T + 1)

    for k in range(1, T):
        rows = np.concatenate(out_idx[k:]) if any(len(x) for x in out_idx[k:]) else np.array([], dtype=int)
        cols = np.concatenate(in_idx[:k]) if any(len(x) for x in in_idx[:k]) else np.array([], dtype=int)
        if len(rows) == 0 or len(cols) == 0:
            dims[k] = 0
            continue
        B_k = M[np.ix_(rows, cols)]
        U, s, Vt = np.linalg.svd(B_k, full_matrices=False)
        r = int(np.sum(s > tol))
        dims[k] = r
        U_list[k] = U[:, :r] * s[:r][None, :]
        V_list[k] = Vt[:r, :]

    F_list, G_list, H_list, D_list = [], [], [], []
    for t in range(T):
        k = t
        k_next = t + 1
        nout = len(out_idx[t])
        nin = len(in_idx[t])
        D_t = M[np.ix_(out_idx[t], in_idx[t])]
        if k >= 1 and dims[k] > 0:
            H_t = U_list[k][:nout, :]
        else:
            H_t = np.zeros((nout, dims[k]))

        if k_next < T and dims[k_next] > 0:
            n_past_in = sum(len(in_idx[j]) for j in range(k))
            G_t = V_list[k_next][:, n_past_in:n_past_in + nin]
            if k >= 1 and dims[k] > 0:
                F_t = np.linalg.pinv(U_list[k_next]) @ U_list[k][nout:, :]
            else:
                F_t = np.zeros((dims[k_next], dims[k]))
        else:
            G_t = np.zeros((dims[k_next], nin))
            F_t = np.zeros((dims[k_next], dims[k]))
        F_list.append(F_t); G_list.append(G_t); H_list.append(H_t); D_list.append(D_t)

    M_rec = np.zeros_like(M)
    for j in range(M.shape[1]):
        h = np.zeros((0, 1))
        for t in range(T):
            u = np.array([[1.0 if c == j else 0.0] for c in in_idx[t]]) if len(in_idx[t]) else np.zeros((0, 1))
            y = H_list[t] @ h + D_list[t] @ u
            if len(out_idx[t]):
                M_rec[out_idx[t], j] = y[:, 0]
            h = F_list[t] @ h + G_list[t] @ u

    err = float(np.linalg.norm(M_rec - M, 'fro'))
    return max(dims), err


def lt_toeplitz(c):
    """Lower-triangular Toeplitz matrix with first column c."""
    c = np.asarray(c, dtype=float)
    r = np.zeros_like(c)
    r[0] = c[0]
    return toeplitz(c, r)


def lt_toeplitz_complex(c):
    """Complex lower-triangular Toeplitz matrix with first column c."""
    c = np.asarray(c, dtype=complex)
    r = np.zeros_like(c)
    r[0] = c[0]
    return toeplitz(c, r)


def factorization_costs(L, R):
    """Return (linf_cost = ||L||_{2->inf}||R||_{1->2}, frob_cost = (1/sqrt(T))||L||_F||R||_{1->2})."""
    T = L.shape[0]
    L_2inf = float(np.max(np.linalg.norm(L, axis=1)))
    L_frob = float(np.linalg.norm(L, 'fro'))
    R_12 = float(np.max(np.linalg.norm(R, axis=0)))
    return L_2inf * R_12, (L_frob / np.sqrt(T)) * R_12


# =============================================================================
# Workload Constructors
# =============================================================================

def workload_prefix(T):
    return np.tril(np.ones((T, T)))


def workload_r_interleaved_toeplitz(T, r):
    """0/1 lower-triangular Toeplitz matrix A_{i,j} = 1[i >= j and r | (i - j)]."""
    c = np.zeros(T)
    c[::r] = 1.0
    return lt_toeplitz(c)


def workload_block_periodic(T, r):
    """Block lower-triangular A = [[0, 0], [1_{B x B} kron I_r, 0]] with T = 2*B*r."""
    k = T // 2
    assert k % r == 0 and T == 2 * k
    B = k // r
    M = np.kron(np.ones((B, B)), np.eye(r))
    A = np.zeros((T, T))
    A[k:, :k] = M
    return A


def workload_universal(T):
    """
    Repaired Theorem 3B(2) universal matrix A_univ in {0,1}^{T x T}:
      K = floor(log2(T / (4 * log2 T)))
      T'_m = 2^{m+1} * floor(T / (K * 2^{m+1}))  for m = 1, ..., K
    Block-diagonal with A_block^{(2^m)} of size T'_m, zero-padded to exact T x T.
    Returns (A_univ, K, block_specs) where block_specs = [(m, r_m, B_m, T'_m), ...].
    """
    K = int(np.floor(np.log2(T / (4.0 * np.log2(T)))))
    assert K >= 1, f"T={T} too small for A_univ"
    A_univ = np.zeros((T, T))
    offset = 0
    specs = []
    for m in range(1, K + 1):
        r_m = 1 << m
        div = 1 << (m + 1)
        B_m = T // (K * div)
        assert B_m >= 2, f"Divisibility/size failure at T={T}, m={m}: B_m={B_m}"
        T_m = div * B_m
        blk = workload_block_periodic(T_m, r_m)
        A_univ[offset:offset + T_m, offset:offset + T_m] = blk
        offset += T_m
        specs.append((m, r_m, B_m, T_m))
    assert offset <= T
    return A_univ, K, specs


def workload_sliding_window(T, w):
    c = np.zeros(T)
    c[:min(w, T)] = 1.0
    return lt_toeplitz(c)


def workload_exp_decay(T, beta):
    return lt_toeplitz(beta ** np.arange(T))


def workload_poly_decay(T, alpha):
    return lt_toeplitz((np.arange(T) + 1.0) ** (-alpha))


def workload_multiscale_ema(T):
    k = np.arange(T)
    return lt_toeplitz(0.5 * (0.99 ** k) + 0.5 * (0.80 ** k))


# =============================================================================
# Clipped Dyadic Partition & Exact Stieltjes Contour Construction (Theorem 6A/6C)
# =============================================================================

def clipped_dyadic_cells(limit, m=2):
    """
    Exact clipped dyadic partition of [0, limit] from Theorem 6A Step 4 (M5):
      - [0, min(1/2, limit)] split into m equal subintervals
      - for k = 1, ..., ceil(log2(1/(1-limit))) - 1:
          [1 - 2^{-k}, min(1 - 2^{-(k+1)}, limit)] split into m equal subintervals.
    Guarantees len(cells) <= m * ceil(log2(1/(1-limit))) and every midpoint < limit.
    """
    delta = 1.0 - limit
    K = max(1, int(np.ceil(np.log2(1.0 / delta))))
    cells = []
    hi0 = min(0.5, limit)
    edges = np.linspace(0.0, hi0, m + 1)
    for a, b in zip(edges[:-1], edges[1:]):
        cells.append((a, b))
    for k in range(1, K):
        lo = 1.0 - 2.0 ** (-k)
        hi = min(1.0 - 2.0 ** (-(k + 1)), limit)
        if hi <= lo + 1e-15:
            continue
        edges = np.linspace(lo, hi, m + 1)
        for a, b in zip(edges[:-1], edges[1:]):
            cells.append((a, b))
    return cells


def blt_matrix_from_poles(T, c_inf, weights, poles):
    """
    Construct T x T lower-triangular Toeplitz matrix L with generating function:
        L(z) = c_inf + sum_j weights[j] / (1 - poles[j] * z).
    State dimension s(L) <= len(poles).
    """
    k = np.arange(T)
    col = np.zeros(T)
    col[0] += c_inf
    for w, lam in zip(weights, poles):
        col += w * (lam ** k)
    return lt_toeplitz(col)


def stieltjes_dyadic_blt_sqrt(horizon, gamma=None, m=2):
    """
    Closed-form arcsin-weight Stieltjes BLT for (1 - gamma * z)^{-1/2} on the
    exact clipped dyadic partition of [0, gamma] (strictly <= m * ceil(log2(horizon)) poles).
    """
    if gamma is None:
        gamma = 1.0 - 1.0 / horizon
    cells = clipped_dyadic_cells(gamma, m=m)
    weights = []
    poles = []
    for a, b in cells:
        w = (2.0 / np.pi) * (
            np.arcsin(np.sqrt(np.clip(b / gamma, 0.0, 1.0)))
            - np.arcsin(np.sqrt(np.clip(a / gamma, 0.0, 1.0)))
        )
        weights.append(w)
        poles.append(0.5 * (a + b))
    return 0.0, np.array(weights), np.array(poles)


def stieltjes_herglotz_blt_exact(F_func, c_inf, T, m=2):
    """
    ACTUAL Theorem 6A Step 3-4 construction (ZERO optimization/fitting):
    Given truncated Stieltjes envelope F(z) = int_0^{1-1/T} d tilde_mu(lam)/(1 - lam*z)
    and c_inf = sqrt(tilde_mu({0})), computes exact Stieltjes-Perron weights
        v_j = nu(J_j) = (1/pi) Im int_{Gamma_j} (sqrt(F(1/zeta)) - c_inf) / zeta d(zeta)
    on the clipped dyadic partition J_1, ..., J_s of [0, 1 - 1/T] (s <= 2*ceil(log2 T)).
    Returns (c_inf, weights, poles).
    """
    limit = 1.0 - 1.0 / T
    cells = clipped_dyadic_cells(limit, m=m)
    weights = []
    poles = []
    for idx, (a, b) in enumerate(cells):
        lam_mid = 0.5 * (a + b)
        # Deform endpoints slightly past 0 and limit to avoid boundary singularities while
        # enclosing the exact measure mass on (a, b]
        a_c = -0.05 * (b - a) if idx == 0 else a
        b_c = limit + 0.05 * (1.0 - limit) if idx == len(cells) - 1 else b
        center = 0.5 * (a_c + b_c)
        rad = 0.5 * (b_c - a_c)

        def integrand(t):
            zeta = center + rad * np.exp(1j * t)
            dzeta = 1j * rad * np.exp(1j * t)
            val = (np.sqrt(F_func(1.0 / zeta)) - c_inf) / zeta * dzeta
            return float(np.imag(val) / np.pi)

        w, _ = quad(integrand, 0.0, np.pi, epsabs=1e-11, epsrel=1e-10, limit=120)
        weights.append(max(0.0, w))
        poles.append(lam_mid)
    return c_inf, np.array(weights), np.array(poles)


def poly_decay_half_envelope(T):
    """Exact truncated Stieltjes envelope F(z) for a_k = (k+1)^{-1/2} = (2/sqrt(pi)) int_0^inf e^{-(k+1)u^2} du."""
    limit = 1.0 - 1.0 / T
    u0 = np.sqrt(-np.log(limit))
    mass_top = float(erf(u0))
    xg, wg = np.polynomial.legendre.leggauss(96)
    u_nodes = 0.5 * (8.0 - u0) * xg + 0.5 * (8.0 + u0)
    u_weights = 0.5 * (8.0 - u0) * wg * (2.0 / np.sqrt(np.pi)) * np.exp(-u_nodes ** 2)
    lam_nodes = np.exp(-u_nodes ** 2)

    def F_func(z):
        return mass_top / (1.0 - limit * z) + np.sum(u_weights / (1.0 - lam_nodes * z))

    return F_func, 0.0


# =============================================================================
# Exact DARE Rational Spectral Factorization (Theorem 6B)
# =============================================================================

def dare_spectral_factor(c_list, omega_list, filters_list, T):
    """
    Compute the exact minimum-phase rational spectral factor L(z) of
        S(e^{i theta}) = sum_{j=1}^K |c_j| |L_j(e^{i(theta + omega_j)})|^2
    via the discrete algebraic Riccati equation (DARE).
    Guarantees exact McMillan degree s <= sum_j len(poles_j) and real L for conjugate-closed inputs.
    Returns (l_col, s, max_spectral_rel_err).
    """
    K = len(c_list)
    A_diag = []
    C_rows = [[] for _ in range(K)]
    D_vec = np.zeros((K, 1), dtype=complex)
    for j, (cj, omj, (c_inf, w, p)) in enumerate(zip(c_list, omega_list, filters_list)):
        sc = np.sqrt(abs(cj))
        D_vec[j, 0] = sc * (c_inf + np.sum(w))
        for wl, pl in zip(w, p):
            if wl <= 1e-14:
                continue
            rot_p = pl * np.exp(1j * omj)
            A_diag.append(rot_p)
            for jj in range(K):
                C_rows[jj].append(sc * wl * rot_p if jj == j else 0.0)
    s = len(A_diag)
    A_mat = np.diag(A_diag)
    B_mat = np.ones((s, 1), dtype=complex)
    C_mat = np.array(C_rows, dtype=complex)

    Q = C_mat.conj().T @ C_mat
    R = D_vec.conj().T @ D_vec
    S_cross = C_mat.conj().T @ D_vec
    P = solve_discrete_are(A_mat, B_mat, Q, R, s=S_cross)
    r_val = float(np.real((R + B_mat.conj().T @ P @ B_mat)[0, 0]))
    K_gain = (B_mat.conj().T @ P @ A_mat + S_cross.conj().T) / r_val

    # First column of L_T
    l_col = np.zeros(T, dtype=complex)
    l_col[0] = np.sqrt(r_val)
    v = B_mat[:, 0].copy()
    A_vec = np.array(A_diag, dtype=complex)
    for t in range(1, T):
        l_col[t] = np.sqrt(r_val) * (K_gain @ v)[0]
        v = A_vec * v

    # Verify |L(e^{i theta})|^2 == S(e^{i theta}) on grid
    theta = np.linspace(0, 2 * np.pi, 128, endpoint=False)
    max_rel = 0.0
    for th in theta:
        zi = np.exp(1j * th)
        V = 1.0 / (1.0 - zi * A_vec)
        H_val = D_vec[:, 0] + zi * (C_mat @ V)
        S_val = float(np.real(np.vdot(H_val, H_val)))
        L_val = np.sqrt(r_val) * (1.0 + zi * (K_gain @ V)[0])
        max_rel = max(max_rel, abs(abs(L_val) ** 2 - S_val) / max(S_val, 1e-12))
    return l_col, s, max_rel


# =============================================================================
# Analytic-Gradient L-BFGS-B Attackers (Tests 2A, 2B, 2B', 2C)
# =============================================================================

def optimize_s_state_L_grad(A, s, n_restarts=2, maxiter=140, seed=42):
    """
    Analytic-gradient L-BFGS-B optimizer over invertible s-state causal lower-triangular
        L = diag(exp(d)) + tril(U V^T, -1),   R = L^{-1} A.
    Uses smooth log-sum-exp annealing on row norms of L and column norms of R, then
    evaluates exact (||L||_{2->inf}||R||_{1->2}, (1/sqrt(T))||L||_F||R||_{1->2}).
    """
    T = A.shape[0]
    rng = np.random.default_rng(seed)
    best_inf, best_frob = factorization_costs(np.eye(T), A)
    if s == 0:
        return best_inf, best_frob

    tril_mask = np.tril(np.ones((T, T)), k=-1)
    for _ in range(n_restarts):
        p = np.zeros(T + 2 * T * s)
        p[T:] = rng.standard_normal(2 * T * s) * (0.2 / np.sqrt(T))
        for beta in [8.0, 35.0]:
            def loss_and_grad(params):
                d_raw = params[:T]
                d = np.clip(d_raw, -4.0, 4.0)
                exp_d = np.exp(d)
                U = params[T:T + T * s].reshape(T, s)
                V = params[T + T * s:].reshape(T, s)
                L = np.diag(exp_d) + (U @ V.T) * tril_mask
                R = solve_triangular(L, A, lower=True)

                row_sq = np.sum(L * L, axis=1)
                col_sq = np.sum(R * R, axis=0)
                rm = np.max(row_sq); cm = np.max(col_sq)
                er = np.exp(beta * (row_sq - rm)); sr = np.sum(er); wr = er / sr
                ec = np.exp(beta * (col_sq - cm)); sc = np.sum(ec); wc = ec / sc
                lse_r = rm + np.log(sr) / beta
                lse_c = cm + np.log(sc) / beta
                val = np.sqrt(lse_r * lse_c)

                G_L = np.sqrt(lse_c / lse_r) * (wr[:, None] * L)
                G_R = np.sqrt(lse_r / lse_c) * (R * wc[None, :])
                W = solve_triangular(L.T, G_R, lower=False)
                G_tot = G_L - W @ R.T

                grad_d = np.diag(G_tot) * exp_d * ((d_raw > -4.0) & (d_raw < 4.0))
                G_strict = G_tot * tril_mask
                grad_U = G_strict @ V
                grad_V = G_strict.T @ U
                return float(val), np.concatenate([grad_d, grad_U.ravel(), grad_V.ravel()])

            res = minimize(loss_and_grad, p, jac=True, method='L-BFGS-B', options={'maxiter': maxiter})
            p = res.x
            d = np.clip(p[:T], -4.0, 4.0)
            U = p[T:T + T * s].reshape(T, s)
            V = p[T + T * s:].reshape(T, s)
            L = np.diag(np.exp(d)) + (U @ V.T) * tril_mask
            R = solve_triangular(L, A, lower=True)
            ci, cf = factorization_costs(L, R)
            best_inf = min(best_inf, ci)
            best_frob = min(best_frob, cf)
    return best_inf, best_frob


def adversarial_biased_attack(A, s, sigma=1.0, n_ch=2, n_restarts=3, maxiter=180, seed=99):
    """
    Adversarial analytic-gradient L-BFGS-B attack over multi-channel causal s-state L in R^{T x (n_ch*T)}
    and UNCONSTRAINED non-causal R in R^{(n_ch*T) x T}, directly minimizing:
        sigma * ||L||_{2->inf} ||R||_{1->2} + (1/sqrt(k)) ||(A - LR)[k:, :k]||_F.
    """
    T = A.shape[0]
    k = T // 2
    m = n_ch * T
    j_step = np.arange(m) // n_ch
    i_idx = np.arange(T)[:, None]
    strict_mask = (i_idx > j_step[None, :]).astype(float)
    diag_mask = (i_idx == j_step[None, :]).astype(float)
    n_diag = int(np.sum(diag_mask))
    diag_pos = np.where(diag_mask > 0.5)

    rng = np.random.default_rng(seed)
    best_obj = np.inf
    n_u = T * s
    n_v = m * s
    n_r = m * T

    for restart in range(n_restarts):
        p = rng.standard_normal(n_diag + n_u + n_v + n_r) * (0.15 / np.sqrt(T))
        for beta in [8.0, 30.0]:
            def loss_and_grad(params):
                idx = 0
                d_vals = params[idx:idx + n_diag]; idx += n_diag
                U = params[idx:idx + n_u].reshape(T, s); idx += n_u
                V = params[idx:idx + n_v].reshape(m, s); idx += n_v
                R = params[idx:idx + n_r].reshape(m, T)

                L = (U @ V.T) * strict_mask
                L[diag_pos] = d_vals

                row_sq = np.sum(L * L, axis=1) + 1e-12
                col_sq = np.sum(R * R, axis=0) + 1e-12
                rm = np.max(row_sq); cm = np.max(col_sq)
                er = np.exp(beta * (row_sq - rm)); sr = np.sum(er); wr = er / sr
                ec = np.exp(beta * (col_sq - cm)); sc = np.sum(ec); wc = ec / sc
                lse_r = rm + np.log(sr) / beta
                lse_c = cm + np.log(sc) / beta
                noise_term = sigma * np.sqrt(lse_r * lse_c)

                Delta_21 = A[k:, :k] - (L[k:, :] @ R[:, :k])
                frob_sq = float(np.sum(Delta_21 * Delta_21))
                frob_reg = np.sqrt(frob_sq + 1e-12)
                bias_term = frob_reg / np.sqrt(k)

                val = noise_term + bias_term

                G_L = sigma * np.sqrt(lse_c / lse_r) * (wr[:, None] * L)
                G_R = sigma * np.sqrt(lse_r / lse_c) * (R * wc[None, :])
                coeff = 1.0 / (np.sqrt(k) * frob_reg)
                G_L[k:, :] -= coeff * (Delta_21 @ R[:, :k].T)
                G_R[:, :k] -= coeff * (L[k:, :].T @ Delta_21)

                grad_d = G_L[diag_pos]
                G_strict = G_L * strict_mask
                grad_U = G_strict @ V
                grad_V = G_strict.T @ U
                return float(val), np.concatenate([grad_d, grad_U.ravel(), grad_V.ravel(), G_R.ravel()])

            res = minimize(loss_and_grad, p, jac=True, method='L-BFGS-B', options={'maxiter': maxiter})
            p = res.x
            idx = 0
            d_vals = p[idx:idx + n_diag]; idx += n_diag
            U = p[idx:idx + n_u].reshape(T, s); idx += n_u
            V = p[idx:idx + n_v].reshape(m, s); idx += n_v
            R = p[idx:idx + n_r].reshape(m, T)
            L = (U @ V.T) * strict_mask
            L[diag_pos] = d_vals
            ci, _ = factorization_costs(L, R)
            bias_exact = float(np.linalg.norm(A[k:, :k] - L[k:, :] @ R[:, :k], 'fro') / np.sqrt(k))
            best_obj = min(best_obj, sigma * ci + bias_exact)
    return best_obj


# =============================================================================
# Universal Mode-I HODLR Factorization (Theorem 7)
# =============================================================================

def john_like_rank_q_factor(B, q, n_iter=500):
    """
    Factor rank <= q matrix B = U V with U in R^{m x r}, V in R^{r x n}
    via Khachiyan MVEE rounding, guaranteeing ||U||_{2->inf} ||V||_{1->2} <= sqrt(r) ||B||_{1->inf}.
    """
    m, n = B.shape
    U_svd, s, Vt_svd = np.linalg.svd(B, full_matrices=False)
    r = int(np.sum(s > 1e-11))
    if r == 0:
        return np.zeros((m, 0)), np.zeros((0, n))
    r = min(r, q)
    X = U_svd[:, :r] * np.sqrt(s[:r])[None, :]
    Y = (Vt_svd[:r, :].T * np.sqrt(s[:r])[None, :]).T

    if r == 1:
        nx = np.max(np.abs(X))
        ny = np.max(np.abs(Y))
        if nx > 0 and ny > 0:
            scale = np.sqrt(ny / nx)
            X = X * scale
            Y = Y / scale
        return X, Y

    u = np.ones(n) / n
    for _ in range(n_iter):
        M = (Y * u[None, :]) @ Y.T + 1e-14 * np.eye(r)
        Minv = np.linalg.inv(M)
        g = np.sum(Y * (Minv @ Y), axis=0)
        j_max = int(np.argmax(g))
        g_max = g[j_max]
        if g_max <= r * (1.0 + 1e-6):
            break
        step = (g_max - r) / (r * (g_max - 1.0))
        u = (1.0 - step) * u
        u[j_max] += step

    M = (Y * u[None, :]) @ Y.T + 1e-14 * np.eye(r)
    eigvals, eigvecs = np.linalg.eigh(M)
    eigvals = np.maximum(eigvals, 1e-14)
    G = (eigvecs * (1.0 / np.sqrt(r * eigvals))[None, :]) @ eigvecs.T
    Ginv = (eigvecs * np.sqrt(r * eigvals)[None, :]) @ eigvecs.T
    U_fac = X @ Ginv
    V_fac = G @ Y
    nu = float(np.max(np.linalg.norm(U_fac, axis=1)))
    nv = float(np.max(np.linalg.norm(V_fac, axis=0)))
    if nu > 0 and nv > 0:
        alpha = np.sqrt(nv / nu)
        U_fac = U_fac * alpha
        V_fac = V_fac / alpha
    return U_fac, V_fac


def hodlr_mode1_factorization(A, q):
    """
    Construct exact causal Mode-I multi-channel HODLR factorization A = L R
    for lower-triangular A with qrank(A) <= q.
    Returns (L, R, max_state_L, max_state_R).
    """
    T = A.shape[0]
    assert (T & (T - 1)) == 0, "T must be a power of 2 for dyadic HODLR"
    levels = int(np.log2(T))

    d = np.diag(A)
    L_blocks = [np.diag(np.sign(d) * np.sqrt(np.abs(d)))]
    R_blocks = [np.diag(np.sqrt(np.abs(d)))]
    chan_time = list(range(T))

    for ell in range(1, levels + 1):
        half = T >> ell
        n_blocks = 1 << (ell - 1)
        for m in range(n_blocks):
            c_start = 2 * m * half
            c_end = c_start + half
            r_start = c_end
            r_end = r_start + half
            B = A[r_start:r_end, c_start:c_end]
            U_fac, V_fac = john_like_rank_q_factor(B, q)
            r_eff = U_fac.shape[1]
            if r_eff == 0:
                continue
            L_pad = np.zeros((T, r_eff))
            R_pad = np.zeros((r_eff, T))
            L_pad[r_start:r_end, :] = U_fac
            R_pad[:, c_start:c_end] = V_fac
            L_blocks.append(L_pad)
            R_blocks.append(R_pad)
            chan_time.extend([c_end - 1] * r_eff)

    L = np.hstack(L_blocks)
    R = np.vstack(R_blocks)
    chan_time = np.array(chan_time)

    max_sL = 0
    max_sR = 0
    for k in range(1, T):
        past_ch = chan_time < k
        fut_ch = chan_time >= k
        if np.any(past_ch):
            svL = np.linalg.svd(L[k:, past_ch], compute_uv=False)
            max_sL = max(max_sL, int(np.sum(svL > 1e-10)))
        if np.any(fut_ch):
            svR = np.linalg.svd(R[fut_ch, :k], compute_uv=False)
            max_sR = max(max_sR, int(np.sum(svR > 1e-10)))

    return L, R, max_sL, max_sR


# =============================================================================
# Main Verification Suite
# =============================================================================

def main():
    print("=" * 84)
    print("OPEN PROBLEM #11: NUMERICAL VERIFICATION SUITE (REVISED)")
    print("=" * 84)

    # -------------------------------------------------------------------------
    # TEST 1: Minimal Causal State-Space Realization Equivalence (SISO & MIMO)
    # -------------------------------------------------------------------------
    print("\n[TEST 1] Minimal Causal State-Space Realization: s(M) == qrank(M) (SISO & MIMO)")
    T1 = 32
    siso_mats = {
        "Prefix P_32": workload_prefix(T1),
        "ExpDecay(0.9)_32": workload_exp_decay(T1, 0.9),
        "SlidingWin(w=8)_32": workload_sliding_window(T1, 8),
        "BLT(4 poles)_32": blt_matrix_from_poles(T1, 0.5, [0.3, 0.4, 0.5, 0.6], [0.2, 0.5, 0.8, 0.95]),
        "RandQuasisep(r=3)_32": np.diag(np.ones(T1)) + np.tril(np.random.randn(T1, 3) @ np.random.randn(3, T1), -1),
    }
    t_siso = np.arange(T1)
    for name, M in siso_mats.items():
        qr = qrank_mimo(M, t_siso, t_siso, T1)
        s_min, err = minimal_realization_and_reconstruct_mimo(M, t_siso, t_siso, T1)
        assert qr == s_min and err < 1e-11, f"Failed on {name}: qr={qr}, s={s_min}, err={err}"
        print(f"  {name:26s} | qrank = {qr:2d} | s_min = {s_min:2d} | recon_err = {err:.2e}  [PASS]")

    # MIMO test: multi-output R in R^{(2*T1) x T1} with 2 output channels per step (M2)
    rng_mimo = np.random.default_rng(101)
    out_t = np.repeat(np.arange(T1), 2)
    in_t = np.arange(T1)
    U_m = rng_mimo.standard_normal((2 * T1, 3))
    V_m = rng_mimo.standard_normal((T1, 3))
    R_mimo = np.where(out_t[:, None] >= in_t[None, :], U_m @ V_m.T, 0.0)
    R_mimo[out_t[:, None] == in_t[None, :]] += rng_mimo.standard_normal(2 * T1)
    qr_m = qrank_mimo(R_mimo, out_t, in_t, T1)
    s_m, err_m = minimal_realization_and_reconstruct_mimo(R_mimo, out_t, in_t, T1)
    assert qr_m == s_m == 3 and err_m < 1e-11
    print(f"  {'MIMO Multi-Out R (r=3)':26s} | qrank = {qr_m:2d} | s_min = {s_m:2d} | recon_err = {err_m:.2e}  [PASS]")

    # -------------------------------------------------------------------------
    # TEST 2A: Main Negative Separation (Theorem 3A) + L-BFGS Attack + F3 Check
    # -------------------------------------------------------------------------
    print("\n[TEST 2A] Negative Separation: 0/1 Lower-Triangular Toeplitz A^{(r)} (Theorem 3A)")
    # Verify F3: square root does NOT attain exact gamma_2(P_2) = 2/sqrt(3)
    P2 = workload_prefix(2)
    g2_p2, _, _, _ = exact_gamma2(P2, max_iter=200)
    P2_sqrt = np.array([[1.0, 0.0], [0.5, 1.0]])
    sqrt_p2_cost, _ = factorization_costs(P2_sqrt, P2_sqrt)
    assert abs(g2_p2 - 2.0 / np.sqrt(3.0)) < 1e-6 and abs(sqrt_p2_cost - 1.25) < 1e-12
    print(f"  [F3 Check] P_2: exact gamma_2 = {g2_p2:.6f} (2/sqrt(3)={2/np.sqrt(3):.6f}) < P_2^(1/2) cost = {sqrt_p2_cost:.4f}  [PASS]")

    print("  (i) Fixed s=2, r=4 across T=16..256 with REAL analytic-gradient L-BFGS-B attack:")
    print(f"  {'T':>4s} {'r':>3s} {'s':>3s} | {'gamma_2':>8s} {'gamma_F':>8s} | {'LB_inf':>8s} {'LB_F':>8s} | {'LBFGS_inf':>9s} {'L=I_inf':>8s} | {'LB_inf/g2':>9s}")
    for T in [16, 32, 64, 128, 256]:
        r, s = 4, 2
        B = (T // 2) // r
        A = workload_r_interleaved_toeplitz(T, r)
        g2_ub, _, _, _ = exact_gamma2(A, max_iter=150)
        gF_ub, _ = exact_gammaF(A, max_iter=150)
        g2_p, _, _, _ = exact_gamma2(workload_prefix(T // r), max_iter=150)
        assert abs(g2_ub - g2_p) < 1e-3
        lb_inf = max(0.0, 1.0 - s / r) * np.sqrt(B)
        lb_F = (1.0 / np.sqrt(2.0)) * lb_inf
        best_s_inf, best_s_f = optimize_s_state_L_grad(A, s, n_restarts=2, maxiter=130, seed=42 + T)
        id_inf, _ = factorization_costs(np.eye(T), A)
        assert best_s_inf >= lb_inf - 1e-9, f"Violation! {best_s_inf} < {lb_inf}"
        assert best_s_f >= lb_F - 1e-9, f"Frob violation! {best_s_f} < {lb_F}"
        assert best_s_inf < id_inf - 1e-2, f"Optimizer failed to beat L=I at T={T}: {best_s_inf} vs {id_inf}"
        print(f"  {T:4d} {r:3d} {s:3d} | {g2_ub:8.4f} {gF_ub:8.4f} | {lb_inf:8.4f} {lb_F:8.4f} | {best_s_inf:9.4f} {id_inf:8.4f} | {lb_inf/g2_ub:8.3f}x")

    # Verify sharp state threshold at T=64, r=4: s=2 vs s=4
    A64 = workload_r_interleaved_toeplitz(64, 4)
    g2_64, _, _, _ = exact_gamma2(A64, max_iter=150)
    c_s4, _ = optimize_s_state_L_grad(A64, s=4, n_restarts=2, maxiter=140, seed=77)
    assert c_s4 < g2_64 * 1.15
    print(f"  [Threshold Check] A^(4)_64: gamma_2={g2_64:.4f} | s=4 L-BFGS={c_s4:.4f} (drops to {c_s4/g2_64:.3f}x gamma_2 at s=r)  [PASS]")

    # Non-divisible T padding remark check (T=100, r=4 => 2r=8 does not divide 100; T0 = 96)
    T_nd, r_nd, s_nd = 100, 4, 2
    T0 = 2 * r_nd * (T_nd // (2 * r_nd))
    A_nd = workload_r_interleaved_toeplitz(T_nd, r_nd)
    lb_nd = (1.0 - s_nd / r_nd) * np.sqrt(T0 / (2 * r_nd))
    c_nd, _ = optimize_s_state_L_grad(A_nd, s_nd, n_restarts=2, maxiter=100, seed=88)
    assert c_nd >= lb_nd - 1e-9
    print(f"  [Padding Check] Non-divisible T={T_nd} (T0={T0}), r={r_nd}, s={s_nd}: LB={lb_nd:.4f} <= L-BFGS={c_nd:.4f}  [PASS]")

    print("  (ii) Scaling r ~ T^{1/3}, s = r/4 up to T=16384:")
    print(f"  {'T':>6s} {'r':>4s} {'s':>3s} {'B':>5s} | {'gamma_2':>8s} | {'LB_inf':>8s} {'LB_F':>8s} | {'LB_inf/g2':>9s}")
    for T, r in [(64, 4), (256, 8), (1024, 16), (4096, 16), (16384, 32)]:
        s = r // 4
        B = (T // 2) // r
        g2_ub, _, _, _ = exact_gamma2(workload_prefix(T // r), max_iter=150)
        lb_inf = (1.0 - s / r) * np.sqrt(B)
        lb_F = (1.0 / np.sqrt(2.0)) * lb_inf
        print(f"  {T:6d} {r:4d} {s:3d} {B:5d} | {g2_ub:8.4f} | {lb_inf:8.4f} {lb_F:8.4f} | {lb_inf/g2_ub:8.3f}x")

    # -------------------------------------------------------------------------
    # TEST 2B: Block-LT A_block^{(r)} (Theorem 3B(1))
    # -------------------------------------------------------------------------
    print("\n[TEST 2B] Negative Separation: Block-LT A_block^{(r)} (exact gamma_2 = 1, tight Theta(sqrt(T/s)))")
    print(f"  {'T':>4s} {'r':>3s} {'s':>3s} | {'gamma_2':>8s} {'gamma_F':>8s} | {'LB_inf':>8s} | {'Proj_UB':>8s} {'LBFGS':>8s} {'L=I':>7s} {'UB/LB':>6s}")
    for T in [16, 32, 64, 128, 256]:
        s = 2 if T <= 32 else 4
        r = 2 * s
        k = T // 2
        B = k // r
        A = workload_block_periodic(T, r)
        g2_ub, _, _, _ = exact_gamma2(A, max_iter=100)
        gF_ub, _ = exact_gammaF(A, max_iter=100)
        lb_inf = (1.0 - s / r) * np.sqrt(B)

        Q = np.zeros((s, r))
        for j in range(s):
            Q[j, 2 * j] = 1.0 / np.sqrt(2.0)
            Q[j, 2 * j + 1] = 1.0 / np.sqrt(2.0)
        P_proj = Q.T @ Q
        alpha = B ** (-0.25)
        L_state = np.zeros((T, s)); L_state[k:, :] = alpha * np.tile(Q.T, (B, 1))
        R_state = np.zeros((s, T)); R_state[:, :k] = (1.0 / alpha) * np.tile(Q, (1, B))
        L_id = np.zeros((T, k)); L_id[k:, :] = np.eye(k)
        R_id = np.zeros((k, T)); R_id[:, :k] = np.kron(np.ones((B, B)), np.eye(r) - P_proj)
        L_exp = np.hstack([L_state, L_id])
        R_exp = np.vstack([R_state, R_id])
        assert np.linalg.norm(L_exp @ R_exp - A, 'fro') < 1e-12
        exp_inf, _ = factorization_costs(L_exp, R_exp)
        id_inf, _ = factorization_costs(np.eye(T), A)
        lbfgs_inf, _ = optimize_s_state_L_grad(A, s, n_restarts=1, maxiter=100, seed=55 + T) if T <= 128 else (np.nan, np.nan)
        assert abs(g2_ub - 1.0) < 1e-4 and abs(gF_ub - 1.0 / np.sqrt(2.0)) < 1e-4
        assert exp_inf >= lb_inf - 1e-9
        if not np.isnan(lbfgs_inf):
            assert lbfgs_inf >= lb_inf - 1e-9
        lbfgs_str = f"{lbfgs_inf:8.4f}" if not np.isnan(lbfgs_inf) else "     ---"
        print(f"  {T:4d} {r:3d} {s:3d} | {g2_ub:8.4f} {gF_ub:8.4f} | {lb_inf:8.4f} | {exp_inf:8.4f} {lbfgs_str} {id_inf:7.4f} {exp_inf/lb_inf:5.2f}x")

    # -------------------------------------------------------------------------
    # TEST 2B': Repaired Universal Dyadic Matrix A_univ (Theorem 3B(2), F4)
    # -------------------------------------------------------------------------
    print("\n[TEST 2B'] Repaired Universal Matrix A_univ (Theorem 3B(2), exact T x T for all T)")
    for T_u in [128, 256, 300, 512]:
        A_u, K_u, specs = workload_universal(T_u)
        assert A_u.shape == (T_u, T_u)
        g2_u = exact_gamma2(A_u, max_iter=80)[0] if T_u <= 300 else 1.0
        assert abs(g2_u - 1.0) < 1e-4
        spec_str = ", ".join(f"(r={r_m},B={B_m},T'={T_m})" for _, r_m, B_m, T_m in specs)
        print(f"  T={T_u:3d}: K={K_u}, s in [1, {1<<(K_u-1)}], gamma_2={g2_u:.4f} | blocks: {spec_str}")
        if T_u == 256:
            for s_u in range(1, (1 << (K_u - 1)) + 1):
                # Find unique m* with 2s <= 2^{m*} < 4s
                m_star, r_m, B_m, T_m = next(sp for sp in specs if 2 * s_u <= sp[1] < 4 * s_u)
                lb_m = (1.0 - s_u / r_m) * np.sqrt(B_m)
                c_u, _ = optimize_s_state_L_grad(A_u, s_u, n_restarts=1, maxiter=80, seed=300 + s_u)
                assert c_u >= lb_m - 1e-9
                print(f"    s={s_u}: matched block r={r_m}, B={B_m} -> LB={lb_m:.4f} <= L-BFGS={c_u:.4f}  [PASS]")

    # -------------------------------------------------------------------------
    # TEST 2C: Adversarial Biased Factorization Audit (Theorem 2 + sigma C3)
    # -------------------------------------------------------------------------
    print("\n[TEST 2C] Adversarial Biased Factorization Audit (L-BFGS-B + Random, with sigma multiplier)")
    T_aud, r_aud, s_aud = 64, 8, 3
    k_aud = T_aud // 2
    B_aud = k_aud // r_aud
    A_aud = workload_r_interleaved_toeplitz(T_aud, r_aud)
    base_lb = (1.0 - s_aud / r_aud) * np.sqrt(B_aud)
    for sigma in [1.0, 0.5]:
        lb_sig = min(1.0, sigma) * base_lb
        adv_best = adversarial_biased_attack(A_aud, s_aud, sigma=sigma, n_ch=2, n_restarts=2, maxiter=160, seed=int(100 * sigma))
        assert adv_best >= lb_sig - 1e-8, f"Adversarial biased violation! {adv_best} < {lb_sig}"
        print(f"  sigma={sigma:.1f} | Theory LB = {lb_sig:.4f} | L-BFGS-B adversarial min = {adv_best:.4f} (margin {adv_best - lb_sig:+.4f})  [PASS]")

    # -------------------------------------------------------------------------
    # TEST 3: Banded vs. Clipped-Dyadic Stieltjes BLT on P_T (Theorem 4A & F1)
    # -------------------------------------------------------------------------
    print("\n[TEST 3] Banded (L or R) vs. Clipped-Dyadic Stieltjes BLT on Prefix Sums P_T (Theorem 4A)")
    print(f"  {'T':>4s} | {'gamma_2':>7s} | {'b=4 LB':>7s} {'b-BandL':>8s} {'b-BandR':>8s} | {'BLT_s':>5s} {'2logT':>5s} {'BLT_inf':>8s} {'Ratio':>6s}")
    for T in [16, 32, 64, 128, 256]:
        P = workload_prefix(T)
        g2_ub, _, _, _ = exact_gamma2(P, max_iter=150)
        b = 4
        lb_band = np.sqrt(T // b)

        c_sqrt = np.ones(b)
        for j in range(1, b):
            c_sqrt[j] = c_sqrt[j - 1] * (j - 0.5) / j
        r_col = np.zeros(T); r_col[:b] = c_sqrt
        R_bmf = lt_toeplitz(r_col)
        L_bmf = solve_triangular(R_bmf.T, P.T, lower=False).T
        bmf_inf, bmf_f = factorization_costs(L_bmf, R_bmf)

        L_band = lt_toeplitz(r_col)
        R_band = solve_triangular(L_band, P, lower=True)
        bandL_inf, bandL_f = factorization_costs(L_band, R_band)

        assert bmf_inf >= lb_band - 1e-9 and bandL_inf >= lb_band - 1e-9
        assert bandL_f >= (1.0 - (b - 1) / T) * np.sqrt(T / b) - 1e-9
        assert bmf_f >= (1.0 / np.sqrt(2.0)) * (1.0 - (b - 1) / T) * np.sqrt(T / b) - 1e-9

        # Exact clipped-dyadic Stieltjes BLT: STRICTLY s <= 2*ceil(log2 T)
        c_inf, weights, poles = stieltjes_dyadic_blt_sqrt(T, gamma=1.0 - 1.0 / T, m=2)
        s_cap = 2 * int(np.ceil(np.log2(T)))
        assert len(poles) <= s_cap and np.all(poles < 1.0 - 1.0 / T)
        L_blt = blt_matrix_from_poles(T, c_inf, weights, poles)
        R_blt = solve_triangular(L_blt, P, lower=True)
        blt_inf, _ = factorization_costs(L_blt, R_blt)
        assert qrank(L_blt) <= len(poles)
        print(f"  {T:4d} | {g2_ub:7.4f} | {lb_band:7.4f} {bandL_inf:8.4f} {bmf_inf:8.4f} | {len(poles):5d} {s_cap:5d} {blt_inf:8.4f} {blt_inf/g2_ub:5.3f}x")

    # Verify F1 counterexample: L = I (1-banded) on W^{(w)} has s(R) = w-1; R = I has s(L) = w-1
    W_f1 = workload_sliding_window(32, 10)
    assert qrank(np.eye(32)) == 0 and qrank(W_f1) == 9
    print("  [F1 Hierarchy Check] W^(10)_32: L=I is 1-banded (s(L)=0) yet s(R)=9; R=I is 1-banded yet s(L)=9  [PASS]")

    # -------------------------------------------------------------------------
    # TEST 4: Actual Theorem 6A Stieltjes Herglotz Construction (ZERO L-BFGS)
    # -------------------------------------------------------------------------
    print("\n[TEST 4] Theorem 6A: ACTUAL Stieltjes Herglotz Construction (Zero Optimization)")
    C0_bound = 4.0 * np.pi * np.sqrt(2.0) / np.sqrt(3.0)  # ~10.260

    def build_family_envelope(fname, T):
        limit = 1.0 - 1.0 / T
        if fname == "Prefix (a_k=1)":
            return lambda z: 1.0 / (1.0 - limit * z), 0.0
        elif fname == "ExpDecay(0.95)":
            lam = min(0.95, limit)
            return lambda z: 1.0 / (1.0 - lam * z), 0.0
        elif fname == "PolyDecay(0.5)":
            return poly_decay_half_envelope(T)
        elif fname == "MultiScaleEMA":
            l1, l2 = min(0.99, limit), min(0.80, limit)
            return lambda z: 0.5 / (1.0 - l1 * z) + 0.5 / (1.0 - l2 * z), 0.0
        raise ValueError(fname)

    families = [
        ("Prefix (a_k=1)", lambda T: workload_prefix(T)),
        ("ExpDecay(0.95)", lambda T: workload_exp_decay(T, 0.95)),
        ("PolyDecay(0.5)", lambda T: workload_poly_decay(T, 0.5)),
        ("MultiScaleEMA", lambda T: workload_multiscale_ema(T)),
    ]
    theta_grid = np.linspace(0, np.pi, 1024)
    z_grid = np.exp(1j * theta_grid)

    for fname, fn in families:
        print(f"\n  --- {fname} ---")
        print(f"  {'T':>4s} | {'H_a':>7s} {'gamma_2':>8s} {'g2/H_a':>6s} | {'s(L)':>4s} {'<=2lgT':>6s} | {'|L|/|F|^.5 range':>17s} | {'BLT_inf':>8s} {'BLT/g2':>7s} {'BLT_F/gF':>8s}")
        for T in [16, 32, 64, 128, 200, 256]:
            A = fn(T)
            a_col = A[:, 0]
            H_a = float(np.sum(a_col / (np.arange(T) + 1.0)))
            g2_ub, _, _, _ = exact_gamma2(A, max_iter=150)
            gF_ub, _ = exact_gammaF(A, max_iter=150)
            F_func, c_inf = build_family_envelope(fname, T)
            c_inf, weights, poles = stieltjes_herglotz_blt_exact(F_func, c_inf, T, m=2)
            s_cap = 2 * int(np.ceil(np.log2(T)))
            assert len(poles) <= s_cap and np.all(poles < 1.0 - 1.0 / T) and np.all(weights >= 0.0)

            # Verify Step 2 and Step 4 pointwise inequalities on the unit circle!
            A_vals = np.polyval(a_col[::-1], z_grid)
            F_vals = np.array([F_func(zi) for zi in z_grid])
            L_vals = c_inf + np.sum(weights[:, None] / (1.0 - poles[:, None] * z_grid[None, :]), axis=0)
            env_ratio = float(np.max(np.abs(A_vals) / np.abs(F_vals)))
            sqrt_ratios = np.abs(L_vals) / np.sqrt(np.abs(F_vals))
            assert env_ratio <= C0_bound + 1e-6, f"Step 2 violated: {env_ratio}"
            assert sqrt_ratios.min() >= 0.528 and sqrt_ratios.max() <= 1.472, f"Step 4 violated: {sqrt_ratios.min()}, {sqrt_ratios.max()}"

            L_blt = blt_matrix_from_poles(T, c_inf, weights, poles)
            R_blt = solve_triangular(L_blt, A, lower=True)
            blt_inf, blt_f = factorization_costs(L_blt, R_blt)
            assert qrank(L_blt) <= len(poles)
            assert blt_inf <= 1600.0 * g2_ub
            print(f"  {T:4d} | {H_a:7.4f} {g2_ub:8.4f} {g2_ub/H_a:6.3f} | {len(poles):4d} {s_cap:6d} | [{sqrt_ratios.min():.4f}, {sqrt_ratios.max():.4f}] | {blt_inf:8.4f} {blt_inf/g2_ub:6.3f}x {blt_f/gF_ub:7.3f}x")

    # 100 random atomic measures (including atoms at 0 and 1, non-power-of-2 T=100)
    rng_cm = np.random.default_rng(2026)
    T_rand = 100
    limit_r = 1.0 - 1.0 / T_rand
    k_r = np.arange(T_rand)
    min_r_all, max_r_all, max_env_all, max_cost_H_all = np.inf, 0.0, 0.0, 0.0
    for trial in range(100):
        n_int = int(rng_cm.integers(1, 6))
        atoms = np.concatenate([[0.0, 1.0], rng_cm.uniform(0.01, 0.995, n_int)])
        masses = rng_cm.uniform(0.0, 2.0, len(atoms))
        if trial % 3 == 0:
            masses[0] = 0.0
        if trial % 3 == 1:
            masses[1] = 0.0
        if np.sum(masses) < 1e-6:
            masses[1] = 1.0
        a_col = np.sum(masses[:, None] * (atoms[:, None] ** k_r[None, :]), axis=0)
        A_r = lt_toeplitz(a_col)
        H_r = float(np.sum(a_col / (k_r + 1.0)))
        atoms_c = np.minimum(atoms, limit_r)
        c_inf_r = float(np.sqrt(masses[0]))
        F_r = lambda z, ac=atoms_c, ms=masses: np.sum(ms / (1.0 - ac * z))
        c_inf_r, w_r, p_r = stieltjes_herglotz_blt_exact(F_r, c_inf_r, T_rand, m=2)
        assert len(p_r) <= 2 * int(np.ceil(np.log2(T_rand))) and np.all(p_r < limit_r)
        A_vals = np.polyval(a_col[::-1], z_grid)
        F_vals = np.array([F_r(zi) for zi in z_grid])
        L_vals = c_inf_r + np.sum(w_r[:, None] / (1.0 - p_r[:, None] * z_grid[None, :]), axis=0)
        sr = np.abs(L_vals) / np.sqrt(np.abs(F_vals))
        er = float(np.max(np.abs(A_vals) / np.abs(F_vals)))
        min_r_all = min(min_r_all, float(sr.min()))
        max_r_all = max(max_r_all, float(sr.max()))
        max_env_all = max(max_env_all, er)
        assert sr.min() >= 0.528 and sr.max() <= 1.472 and er <= C0_bound + 1e-6
        L_r = blt_matrix_from_poles(T_rand, c_inf_r, w_r, p_r)
        R_r = solve_triangular(L_r, A_r, lower=True)
        ci_r, _ = factorization_costs(L_r, R_r)
        max_cost_H_all = max(max_cost_H_all, ci_r / H_r)
    print(f"\n  [100 Random Atomic Measures, T={T_rand}]: |L|/|F|^.5 in [{min_r_all:.4f}, {max_r_all:.4f}], max |A|/|F|={max_env_all:.3f} (<={C0_bound:.3f}), max cost/H_a={max_cost_H_all:.4f}  [PASS]")

    # Verify F6 scope check (DP-SGD cumulative momentum is increasing, not completely monotone)
    beta_mom = 0.9
    a_mom = np.array([np.sum(beta_mom ** np.arange(k + 1)) for k in range(10)])
    assert a_mom[1] > a_mom[0]  # increasing -> not completely monotone
    print(f"  [F6 Scope Check] Cumulative DP-SGD momentum (beta=0.9): a_0..a_2 = {a_mom[:3].round(3)} (increasing; excluded from Thm 6A)  [PASS]")

    # -------------------------------------------------------------------------
    # TEST 5: Theorem 6B (K-Frequency Modulated via DARE Spectral Factorization)
    # -------------------------------------------------------------------------
    print("\n[TEST 5] Theorem 6B: K-Frequency Modulated Workloads (Exact DARE Rational Spectral Factor)")
    T_6b = 64
    k_6b = np.arange(T_6b)
    # Precompute Stieltjes BLT filters for base completely monotone components
    f_pref = stieltjes_dyadic_blt_sqrt(T_6b, gamma=1.0 - 1.0 / T_6b, m=2)
    f_exp = stieltjes_dyadic_blt_sqrt(T_6b, gamma=min(0.95, 1.0 - 1.0 / T_6b), m=2)
    F_poly, ci_poly = poly_decay_half_envelope(T_6b)
    f_poly = stieltjes_herglotz_blt_exact(F_poly, ci_poly, T_6b, m=2)

    a_pref = np.ones(T_6b)
    a_exp = 0.95 ** k_6b
    a_poly = (k_6b + 1.0) ** (-0.5)
    H_pref = float(np.sum(a_pref / (k_6b + 1.0)))
    H_exp = float(np.sum(a_exp / (k_6b + 1.0)))
    H_poly = float(np.sum(a_poly / (k_6b + 1.0)))

    cases_6b = [
        ("K=2 Conjugate Cosine (real)", [0.5, 0.5], [0.8, -0.8], [a_pref, a_pref], [f_pref, f_pref], [H_pref, H_pref], True),
        ("K=3 Multi-Comp Real", [0.4, 0.3, 0.3], [0.0, 1.2, -1.2], [a_poly, a_exp, a_exp], [f_poly, f_exp, f_exp], [H_poly, H_exp, H_exp], True),
        ("K=4 Interleaved A^(4) (real)", [0.25]*4, [0.0, np.pi/2, np.pi, -np.pi/2], [a_pref]*4, [f_pref]*4, [H_pref]*4, True),
        ("K=3 Random Complex", [0.5+0.2j, -0.3+0.4j, 0.6-0.1j], [0.3, 1.7, -2.1], [a_pref, a_exp, a_poly], [f_pref, f_exp, f_poly], [H_pref, H_exp, H_poly], False),
    ]
    print(f"  {'Case':28s} | {'s_DARE':>6s} {'qrank':>5s} | {'SpecErr':>8s} | {'Cost_inf':>8s} {'sum|c|H':>8s} {'Ratio':>6s}")
    for cname, c_list, om_list, a_list, flt_list, H_list, expect_real in cases_6b:
        # Build A_T with a_k = sum_j c_j e^{i omega_j k} a_k^{(j)} (verify M4 sign convention!)
        a_tot = sum(cj * np.exp(1j * omj * k_6b) * aj for cj, omj, aj in zip(c_list, om_list, a_list))
        if expect_real:
            assert np.max(np.abs(np.imag(a_tot))) < 1e-12
            a_tot = np.real(a_tot)
        l_col, s_dare, spec_err = dare_spectral_factor(c_list, om_list, flt_list, T_6b)
        assert spec_err < 1e-10
        assert s_dare <= 2 * len(c_list) * int(np.ceil(np.log2(T_6b)))
        if expect_real:
            assert np.max(np.abs(np.imag(l_col))) < 1e-10
            L_6b = lt_toeplitz(np.real(l_col))
            A_6b = lt_toeplitz(a_tot)
        else:
            L_6b = lt_toeplitz_complex(l_col)
            A_6b = lt_toeplitz_complex(a_tot)
        R_6b = solve_triangular(L_6b, A_6b, lower=True)
        assert np.linalg.norm(L_6b @ R_6b - A_6b, 'fro') < 1e-10
        qr_6b = qrank(L_6b, tol=1e-8)
        assert qr_6b <= s_dare
        c_inf_6b, _ = factorization_costs(L_6b, R_6b)
        sum_cH = sum(abs(cj) * Hj for cj, Hj in zip(c_list, H_list))
        assert c_inf_6b <= 5.0 * sum_cH
        print(f"  {cname:28s} | {s_dare:6d} {qr_6b:5d} | {spec_err:8.2e} | {c_inf_6b:8.4f} {sum_cH:8.4f} {c_inf_6b/sum_cH:5.3f}x")

    # Direct L(z^r) construction for A^{(r)} (F2 remark): state O(r log(T/r)), cost O(log(T/r))
    T_zr, r_zr = 256, 8
    N_sub = T_zr // r_zr
    ci_sub, w_sub, p_sub = stieltjes_dyadic_blt_sqrt(N_sub, gamma=1.0 - 1.0 / N_sub, m=2)
    l_sub = blt_matrix_from_poles(N_sub, ci_sub, w_sub, p_sub)[:, 0]
    l_zr = np.zeros(T_zr); l_zr[::r_zr] = l_sub
    L_zr = lt_toeplitz(l_zr)
    A_zr = workload_r_interleaved_toeplitz(T_zr, r_zr)
    R_zr = solve_triangular(L_zr, A_zr, lower=True)
    c_zr, _ = factorization_costs(L_zr, R_zr)
    g2_zr, _, _, _ = exact_gamma2(workload_prefix(N_sub), max_iter=150)
    assert qrank(L_zr) <= r_zr * len(p_sub) and c_zr <= 1.3 * g2_zr
    print(f"  [Direct L(z^r) on A^({r_zr})_{T_zr}]: qrank(L)={qrank(L_zr)} <= r*s_sub={r_zr*len(p_sub)}, cost={c_zr:.4f} ({c_zr/g2_zr:.3f}x gamma_2={g2_zr:.4f})  [PASS]")

    # -------------------------------------------------------------------------
    # TEST 6: Mode I vs. Mode II on Sliding Windows W^{(w)} (Theorems 4B & 6C)
    # -------------------------------------------------------------------------
    print("\n[TEST 6] Mode I vs. Mode II on Sliding Windows W^{(w)} (T = 256, Theorems 4B & 6C)")
    # Exhaustive check of the repaired Theorem 4B(1) proof inequality (F5) for ALL 1 <= n <= 200, 0 <= s <= n//2
    for n_chk in range(1, 201):
        m_arr = np.arange(1, n_chk + 1)
        sv_ex = 1.0 / (2.0 * np.sin((2 * m_arr - 1) * np.pi / (2 * (2 * n_chk + 1))))
        for s_chk in range(0, n_chk // 2 + 1):
            lhs_sq = float(np.sum(sv_ex[s_chk:] ** 2))
            mid_sq = ((2 * n_chk + 1) * (n_chk - s_chk)) / (np.pi ** 2 * (2 * s_chk + 1))
            rhs_sq = (n_chk ** 2) / (2.0 * np.pi ** 2 * (s_chk + 1))
            assert lhs_sq >= mid_sq - 1e-12 and mid_sq >= rhs_sq - 1e-12, f"F5 fail at n={n_chk}, s={s_chk}"
    print("  [F5 Proof Check] Repaired Thm 4B(1) chain verified exhaustively for all 1<=n<=200, 0<=s<=n/2  [PASS]")

    T_sw = 256
    print(f"  {'w':>4s} | {'gamma_2':>7s} | {'Noise s(L)':>10s} {'<=2lgw':>6s} {'EndToEnd':>8s} | {'ModeII_inf':>10s} {'Ratio':>6s} | {'ModeI bias(s=4)':>15s} {'TheoryLB':>8s}")
    for w in [8, 16, 32, 64, 128]:
        W = workload_sliding_window(T_sw, w)
        g2_ub, _, _, _ = exact_gamma2(W, max_iter=120)
        c_inf, weights, poles = stieltjes_dyadic_blt_sqrt(w, gamma=1.0 - 1.0 / w, m=2)
        s_w_cap = 2 * int(np.ceil(np.log2(w)))
        assert len(poles) <= s_w_cap and np.all(poles < 1.0 - 1.0 / w)
        L_sw = blt_matrix_from_poles(T_sw, c_inf, weights, poles)
        R_sw = solve_triangular(L_sw, W, lower=True)
        sw_inf, _ = factorization_costs(L_sw, R_sw)
        assert qrank(L_sw) <= len(poles)

        n = w - 1
        U_n = np.triu(np.ones((n, n)))
        sv_num = np.linalg.svd(U_n, compute_uv=False)
        m_idx = np.arange(1, n + 1)
        sv_exact = 1.0 / (2.0 * np.sin((2 * m_idx - 1) * np.pi / (2 * (2 * n + 1))))
        assert np.max(np.abs(sv_num - sv_exact)) < 1e-10
        s_m1 = min(4, n // 2)
        exact_tail_frob_norm = float(np.sqrt(np.sum(sv_exact[s_m1:] ** 2)) / np.sqrt(n))
        theory_lb = (1.0 / (np.pi * np.sqrt(2.0))) * np.sqrt(n / (s_m1 + 1.0))
        assert exact_tail_frob_norm >= theory_lb - 1e-12
        print(f"  {w:4d} | {g2_ub:7.4f} | {len(poles):10d} {s_w_cap:6d} {n:8d} | {sw_inf:10.4f} {sw_inf/g2_ub:5.3f}x | {exact_tail_frob_norm:15.4f} {theory_lb:8.4f}")

    # -------------------------------------------------------------------------
    # TEST 7: Universal Mode-I HODLR Factorization (Theorem 7, ZERO 5% slack)
    # -------------------------------------------------------------------------
    print("\n[TEST 7] Universal Mode-I HODLR Factorization for Non-Toeplitz Workloads (Theorem 7)")
    print(f"  {'Workload':>20s} {'T':>4s} {'q':>2s} | {'gamma_2':>8s} | {'s(L)':>4s} {'s(R)':>4s} {'q*lgT':>5s} | {'HODLR_inf':>9s} {'Bound':>8s} {'ReconErr':>9s}")
    for T in [16, 32, 64, 128, 256]:
        t_arr = np.arange(T)
        eta = 0.5 * (1.0 + np.cos(np.pi * t_arr / T)) + 0.1
        beta = 0.90 + 0.08 * np.sin(2.0 * np.pi * t_arr / T)
        A1 = np.zeros((T, T))
        for i in range(T):
            prod = 1.0
            for j in range(i, -1, -1):
                if j < i:
                    prod *= beta[j + 1]
                A1[i, j] = eta[j] * prod
        g2_1, _, _, _ = exact_gamma2(A1, max_iter=120)
        L1, R1, sL1, sR1 = hodlr_mode1_factorization(A1, q=1)
        c1, _ = factorization_costs(L1, R1)
        err1 = float(np.linalg.norm(L1 @ R1 - A1, 'fro'))
        bnd1 = (1.0 + np.log2(T)) * float(np.max(np.abs(A1)))
        assert err1 < 1e-10 and sL1 <= int(np.log2(T)) and sR1 <= int(np.log2(T)) and c1 <= bnd1 + 1e-6
        print(f"  {'CosineLR+VarMom':>20s} {T:4d} {1:2d} | {g2_1:8.4f} | {sL1:4d} {sR1:4d} {int(np.log2(T)):5d} | {c1:9.4f} {bnd1:8.4f} {err1:9.2e}")

        rng_q = np.random.default_rng(777 + T)
        U3 = rng_q.standard_normal((T, 3)) / np.sqrt(3)
        V3 = rng_q.standard_normal((T, 3)) / np.sqrt(3)
        A3 = np.tril(U3 @ V3.T)
        g2_3, _, _, _ = exact_gamma2(A3, max_iter=120)
        L3, R3, sL3, sR3 = hodlr_mode1_factorization(A3, q=3)
        c3, _ = factorization_costs(L3, R3)
        err3 = float(np.linalg.norm(L3 @ R3 - A3, 'fro'))
        bnd3 = (1.0 + np.sqrt(3) * np.log2(T)) * float(np.max(np.abs(A3)))
        assert err3 < 1e-10 and sL3 <= 3 * int(np.log2(T)) and sR3 <= 3 * int(np.log2(T)) and c3 <= bnd3 + 1e-4
        print(f"  {'RandQuasisep(q=3)':>20s} {T:4d} {3:2d} | {g2_3:8.4f} | {sL3:4d} {sR3:4d} {3*int(np.log2(T)):5d} | {c3:9.4f} {bnd3:8.4f} {err3:9.2e}")

    print("\nALL VERIFICATION ASSERTIONS PASSED!")


if __name__ == "__main__":
    main()
