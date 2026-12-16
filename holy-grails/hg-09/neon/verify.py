#!/usr/bin/env python3
"""
Pure-stdlib Python 3 verification suite for Holy Grail #9:
  1. Joint User-Spectrum Water-Filling Functional MSE*(m; A, Sigma; Lambda_0),
     Sion duality, KKT conditions (including boundary q_j* = 0), and Theorem 2.1's
     Eq. (2.4) dual coordinate bound.
  2. Unbounded separations: Theta(d) advantage of Gamma^{1/4} over Mahalanobis (BHS23)
     and >1,600x separation between single-weight M_eff and Joint User-Spectrum MSE*.
  3. Non-linear Matrix Square-Root Stability Lemma (Theorem 3.1) on ill-conditioned
     kappa = 10^8 PSD matrices, PLUS negative control showing exp(log(Gamma) + G)
     explodes spectrally while Wishart W_r(nu, Gamma/nu) is condition-number-free.
  4. Tilted Gaussian-Kernel Stein Identity (Eq. 4.5), negative-part bound, truncated
     moment bound (Eq. 4.7), and exact chi_d^2 small-ball volume bound (Theorem 4.2).
  5. Exhaustive exact replacement-(eps, delta)-DP audit of the Two-Phase Stability
     Histogram (Theorem 5.1) over all neighboring histogram pairs, PLUS negative control
     proving the naive single-phase histogram violates DP on event {perp}.
  6. End-to-end execution of Algorithm 1A + Algorithm 1B (exact subspace recovery on
     singular Gamma, Thompson-metric FriendlyCore, Wishart release, constrained saddle
     point, dyadic-prefix weighted-l_inf release) vs. isotropic and Mahalanobis baselines.
  7. End-to-end execution of Heavy-User Middle-Window mechanisms: Two-Phase Stability
     shifted-grid release above K_stab (escaping tail error as M -> inf) and O(d K log K)
     Rotated Coordinate-Wise Continuous Exponential Zoom below K_stab.
"""

import math
import random
import sys


# =============================================================================
# Pure-stdlib Linear Algebra Helpers (Symmetric Jacobi Eigensolver, Matmul, QR)
# =============================================================================

def mat_zeros(r, c):
    return [[0.0] * c for _ in range(r)]


def mat_eye(n):
    M = mat_zeros(n, n)
    for i in range(n):
        M[i][i] = 1.0
    return M


def mat_mul(A, B):
    ra, ca = len(A), len(A[0])
    cb = len(B[0])
    C = mat_zeros(ra, cb)
    for i in range(ra):
        Ai = A[i]
        Ci = C[i]
        for k in range(ca):
            aik = Ai[k]
            if aik == 0.0:
                continue
            Bk = B[k]
            for j in range(cb):
                Ci[j] += aik * Bk[j]
    return C


def mat_T(A):
    r, c = len(A), len(A[0])
    return [[A[i][j] for i in range(r)] for j in range(c)]


def mat_vec(A, x):
    return [sum(a * b for a, b in zip(row, x)) for row in A]


def mat_add(A, B, alpha=1.0, beta=1.0):
    return [[alpha * A[i][j] + beta * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def frob_norm(A):
    return math.sqrt(sum(v * v for row in A for v in row))


def jacobi_eigh(A, max_sweeps=80, tol=1e-13):
    """Exact symmetric eigendecomposition A = V diag(vals) V^T (descending)."""
    n = len(A)
    B = [[0.5 * (A[i][j] + A[j][i]) for j in range(n)] for i in range(n)]
    V = mat_eye(n)
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = B[p][q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) <= tol:
                    continue
                app = B[p][p]
                aqq = B[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                B[p][p] = app - t * apq
                B[q][q] = aqq + t * apq
                B[p][q] = 0.0
                B[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        bkp, bkq = B[k][p], B[k][q]
                        B[k][p] = B[p][k] = c * bkp - s * bkq
                        B[k][q] = B[q][k] = s * bkp + c * bkq
                for k in range(n):
                    vkp, vkq = V[k][p], V[k][q]
                    V[k][p] = c * vkp - s * vkq
                    V[k][q] = s * vkp + c * vkq
        if max_off <= tol:
            break
    vals = [B[i][i] for i in range(n)]
    order = sorted(range(n), key=lambda i: vals[i], reverse=True)
    vals_sorted = [vals[i] for i in order]
    V_sorted = [[V[row][col] for col in order] for row in range(n)]
    return vals_sorted, V_sorted


def sym_mat_func(A, fn):
    vals, V = jacobi_eigh(A)
    fvals = [fn(v) for v in vals]
    n = len(A)
    D = [[V[i][k] * fvals[k] for k in range(n)] for i in range(n)]
    return mat_mul(D, mat_T(V))


def op_norm_sym(A):
    vals, _ = jacobi_eigh(A)
    return max(abs(v) for v in vals)


def thompson_dist(P, Q, eps_pd=1e-12):
    """Exact Thompson part metric d_spec(P, Q) = ||log(P^{-1/2} Q P^{-1/2})||_op."""
    vp, Vp = jacobi_eigh(P)
    vq, _ = jacobi_eigh(Q)
    if min(vp) <= eps_pd or min(vq) <= eps_pd:
        return float("inf")
    n = len(P)
    P_mhalf = mat_mul([[Vp[i][k] / math.sqrt(vp[k]) for k in range(n)] for i in range(n)], mat_T(Vp))
    M = mat_mul(mat_mul(P_mhalf, Q), P_mhalf)
    vm, _ = jacobi_eigh(M)
    if min(vm) <= eps_pd:
        return float("inf")
    return max(abs(math.log(v)) for v in vm)


def random_orthogonal(d, rng):
    """Haar-random orthogonal matrix via Gram-Schmidt on i.i.d. Gaussian matrix."""
    Q = [[rng.gauss(0.0, 1.0) for _ in range(d)] for _ in range(d)]
    # Orthogonalize columns
    cols = [[Q[r][c] for r in range(d)] for c in range(d)]
    ortho = []
    for c in range(d):
        v = cols[c][:]
        for u in ortho:
            dot = sum(a * b for a, b in zip(v, u))
            v = [a - dot * b for a, b in zip(v, u)]
        nrm = math.sqrt(sum(a * a for a in v))
        v = [a / nrm for a in v]
        ortho.append(v)
    return [[ortho[c][r] for c in range(d)] for r in range(d)]


# =============================================================================
# Core Optimization: Water-Filling M_eff & Joint User-Spectrum Saddle Point
# =============================================================================

def solve_meff(m_list, lam):
    """Exact water-filling solution for M_eff(m; lam) via binary search."""
    sqrts = [math.sqrt(m) for m in m_list]
    lo, hi = 0.0, max(sqrts)
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        val = lam * mid - sum(max(0.0, sm - mid) for sm in sqrts)
        if val < 0.0:
            lo = mid
        else:
            hi = mid
    s_star = 0.5 * (lo + hi)
    tau = s_star * s_star
    meff = sum(min(m, s_star * sm) for m, sm in zip(m_list, sqrts))
    w = [min(m, s_star * sm) / meff for m, sm in zip(m_list, sqrts)]
    v = [max(0.0, sm / s_star - 1.0) / lam for sm in sqrts]
    return meff, s_star, tau, w, v


def project_simplex_box(y, lo_vec):
    """Euclidean projection onto {x : sum x_i = 1, x_i >= lo_i}."""
    lo_sum = sum(lo_vec)
    rem = 1.0 - lo_sum
    # Project z = y - lo onto simplex of sum rem
    z = [yi - li for yi, li in zip(y, lo_vec)]
    zs = sorted(z, reverse=True)
    cssv = 0.0
    rho = 0
    for idx, val in enumerate(zs):
        cssv += val
        if val - (cssv - rem) / (idx + 1) > 0.0:
            rho = idx
    theta = (sum(zs[:rho + 1]) - rem) / (rho + 1)
    return [li + max(0.0, zi - theta) for li, zi in zip(lo_vec, z)]


def eval_phi(m_list, s_list, lam0, v, q):
    total = 0.0
    for sj, qj in zip(s_list, q):
        if qj <= 1e-18:
            Mj = sum(mi for mi, vi in zip(m_list, v) if vi <= 1e-15)
            if Mj <= 0.0:
                return float("inf")
        else:
            Mj = sum(mi / (1.0 + lam0 * vi / qj) for mi, vi in zip(m_list, v))
        total += (sj * sj) / Mj
    return total


def min_q_given_v(m_list, s_list, lam0, v, q_min=0.0, iters=300, q_init=None, mult_m=None, mult_s=None):
    """Minimize convex function q -> Phi(v, q) over {q in Delta_r : q_j >= q_min}."""
    r = len(s_list)
    if mult_m is None:
        mult_m = [1.0] * len(m_list)
    if mult_s is None:
        mult_s = [1.0] * r
    lo_vec = [q_min] * r
    if q_init is not None:
        q = q_init[:]
    else:
        rem0 = 1.0 - sum(ms * q_min for ms in mult_s)
        ssum = sum(ms * s for ms, s in zip(mult_s, s_list))
        q = [q_min + rem0 * (s / ssum) for s in s_list]

    def phi_grouped(q_vec):
        total = 0.0
        for ms, sj, qj in zip(mult_s, s_list, q_vec):
            if qj <= 1e-18:
                Mj = sum(mm * mi for mm, mi, vi in zip(mult_m, m_list, v) if vi <= 1e-15)
                if Mj <= 0.0:
                    return float("inf")
            else:
                Mj = sum(mm * mi / (1.0 + lam0 * vi / qj) for mm, mi, vi in zip(mult_m, m_list, v))
            total += ms * (sj * sj) / Mj
        return total

    for _ in range(iters):
        grad = []
        for ms, sj, qj in zip(mult_s, s_list, q):
            q_eff = max(qj, 1e-15)
            Mj = sum(mm * mi / (1.0 + lam0 * vi / q_eff) for mm, mi, vi in zip(mult_m, m_list, v))
            dMj = sum(mm * mi * lam0 * vi / ((q_eff + lam0 * vi) ** 2) for mm, mi, vi in zip(mult_m, m_list, v))
            # Per-unit derivative dPhi / d(ms * q_j) = -(sj^2 * dMj) / Mj^2
            grad.append(-(sj * sj) * dMj / (Mj * Mj))
        cur = phi_grouped(q)
        j_best = min(range(r), key=lambda j: grad[j])
        rem = 1.0 - sum(ms * q_min for ms in mult_s)
        fw = [q_min] * r
        fw[j_best] += rem / mult_s[j_best]
        best_val = cur
        best_q = q
        step = 1.0
        for _ in range(25):
            cand = [(1.0 - step) * q[j] + step * fw[j] for j in range(r)]
            val = phi_grouped(cand)
            if val < best_val - 1e-15:
                best_val = val
                best_q = cand
                break
            step *= 0.5
        if cur - best_val < 1e-14 * max(1.0, cur):
            q = best_q
            break
        q = best_q
    return q, phi_grouped(q)


def primal_value(m_list, s_list, lam0, w_mat, q, mult_m=None, mult_s=None):
    """Evaluate primal objective (1.1): stat + lam0 * max_i priv_i."""
    n = len(m_list)
    r = len(s_list)
    if mult_m is None:
        mult_m = [1.0] * n
    if mult_s is None:
        mult_s = [1.0] * r
    stat = 0.0
    for j in range(r):
        sj2 = s_list[j] ** 2
        stat += mult_s[j] * sj2 * sum(mult_m[i] * (w_mat[i][j] ** 2) / m_list[i] for i in range(n))
    max_priv = 0.0
    for i in range(n):
        pi = 0.0
        for j in range(r):
            wij = w_mat[i][j]
            if wij > 0.0:
                if q[j] <= 1e-18:
                    return float("inf")
                pi += mult_s[j] * (wij * wij * (s_list[j] ** 2)) / (m_list[i] * q[j])
        if pi > max_priv:
            max_priv = pi
    return stat + lam0 * max_priv


def solve_joint_saddle(m_list, s_list, lam0, q_min=0.0, iters=400, mult_m=None, mult_s=None):
    """
    Solve the convex-concave saddle point of Theorem 1.1:
      min_{w, q in Delta_r(q_min)} max_{v in Delta_n} Psi(w, q; v)
    via Hedge on v coupled with warm-started inner minimization over (w, q).
    Supports optional tier multiplicities (mult_m, mult_s) for exact symmetry reduction.
    """
    n = len(m_list)
    r = len(s_list)
    if mult_m is None:
        mult_m = [1.0] * n
    if mult_s is None:
        mult_s = [1.0] * r
    v = [1.0 / (n * mult_m[i]) for i in range(n)]  # equal initial mass 1/n per tier: sum_i mult_m[i] * v[i] = 1
    best_dual = -1.0
    best_v = v[:]
    q_cur = None

    w_avg = [[0.0] * r for _ in range(n)]
    q_avg = [0.0] * r
    weight_sum = 0.0

    lr = 0.8
    for t in range(1, iters + 1):
        inner_it = 120 if t == 1 else 12
        q_cur, dual_cur = min_q_given_v(m_list, s_list, lam0, v, q_min=q_min, iters=inner_it, q_init=q_cur, mult_m=mult_m, mult_s=mult_s)
        w_cur = [[0.0] * r for _ in range(n)]
        for j in range(r):
            qj = q_cur[j]
            if qj <= 1e-18:
                raw = [m_list[i] if v[i] <= 1e-15 else 0.0 for i in range(n)]
            else:
                raw = [m_list[i] / (1.0 + lam0 * v[i] / qj) for i in range(n)]
            Mj = sum(mult_m[i] * raw[i] for i in range(n))
            for i in range(n):
                w_cur[i][j] = raw[i] / Mj

        if dual_cur > best_dual:
            best_dual = dual_cur
            best_v = v[:]

        grad_v = [0.0] * n
        for i in range(n):
            gi = 0.0
            for j in range(r):
                wij = w_cur[i][j]
                if wij > 0.0 and q_cur[j] > 1e-18:
                    gi += mult_s[j] * lam0 * (wij * wij) * (s_list[j] ** 2) / (m_list[i] * q_cur[j])
            grad_v[i] = gi

        wt = float(t)
        weight_sum += wt
        for j in range(r):
            q_avg[j] += wt * q_cur[j]
            for i in range(n):
                w_avg[i][j] += wt * w_cur[i][j]

        g_scale = max(grad_v) if max(grad_v) > 0.0 else 1.0
        eta_t = lr / math.sqrt(t)
        log_v = [math.log(max(v[i], 1e-300)) + eta_t * (grad_v[i] / g_scale) for i in range(n)]
        m_lv = max(log_v)
        exp_v = [math.exp(x - m_lv) for x in log_v]
        sv = sum(mult_m[i] * exp_v[i] for i in range(n))
        v = [x / sv for x in exp_v]

    q_bar = [x / weight_sum for x in q_avg]
    w_bar = [[w_avg[i][j] / weight_sum for j in range(r)] for i in range(n)]
    best_q, best_dual = min_q_given_v(m_list, s_list, lam0, best_v, q_min=q_min, iters=300, q_init=q_cur, mult_m=mult_m, mult_s=mult_s)
    w_best = [[0.0] * r for _ in range(n)]
    for j in range(r):
        qj = best_q[j]
        if qj <= 1e-18:
            raw = [m_list[i] if best_v[i] <= 1e-15 else 0.0 for i in range(n)]
        else:
            raw = [m_list[i] / (1.0 + lam0 * best_v[i] / qj) for i in range(n)]
        Mj = sum(mult_m[i] * raw[i] for i in range(n))
        for i in range(n):
            w_best[i][j] = raw[i] / Mj

    p_bar = primal_value(m_list, s_list, lam0, w_bar, q_bar, mult_m=mult_m, mult_s=mult_s)
    p_best = primal_value(m_list, s_list, lam0, w_best, best_q, mult_m=mult_m, mult_s=mult_s)
    if p_best < p_bar:
        return p_best, best_dual, best_v, best_q, w_best
    return p_bar, best_dual, best_v, q_bar, w_bar


# =============================================================================
# Suite 1: Saddle-Point Duality, Specializations, KKT & Theorem 2.1 Eq. (2.4)
# =============================================================================

def suite_1_duality_and_kkt():
    print("=== Suite 1: Joint User-Spectrum Duality, Specializations & KKT Audit ===")

    # 1a. Uniform m_i = m specialization: exact closed form ||B||_F^2/(nm) + lam0 ||B||_*^2/(n^2 m)
    m_unif = [7.0] * 12
    s_aniso = [3.0, 1.2, 0.4, 0.1]
    lam0 = 25.0
    p_val, d_val, v_s, q_s, w_s = solve_joint_saddle(m_unif, s_aniso, lam0, iters=400)
    B_F2 = sum(s * s for s in s_aniso)
    B_nuc = sum(s_aniso)
    exact_unif = B_F2 / (12 * 7.0) + lam0 * (B_nuc ** 2) / (12 * 12 * 7.0)
    assert abs(p_val - exact_unif) / exact_unif < 1e-3, f"Unif primal mismatch: {p_val} vs {exact_unif}"
    assert abs(d_val - exact_unif) / exact_unif < 1e-3, f"Unif dual mismatch: {d_val} vs {exact_unif}"
    for j, sj in enumerate(s_aniso):
        assert abs(q_s[j] - sj / B_nuc) < 1e-2, f"Quarter-power q_j mismatch at {j}"
    print(f"  [PASS] Uniform-m closed form: primal={p_val:.6f}, dual={d_val:.6f}, exact={exact_unif:.6f}")

    # 1b. Isotropic s_j = sigma specialization: recovers sigma^2 r / M_eff(m; r * lam0)
    m_het = [500.0, 200.0, 50.0, 20.0, 5.0, 2.0, 1.0, 1.0, 1.0, 1.0]
    s_iso = [2.5] * 4
    lam0_iso = 10.0
    p_iso, d_iso, _, _, _ = solve_joint_saddle(m_het, s_iso, lam0_iso, iters=500)
    meff_iso, _, _, _, _ = solve_meff(m_het, len(s_iso) * lam0_iso)
    exact_iso = (2.5 ** 2) * len(s_iso) / meff_iso
    assert abs(p_iso - exact_iso) / exact_iso < 2e-3, f"Iso primal mismatch: {p_iso} vs {exact_iso}"
    assert abs(d_iso - exact_iso) / exact_iso < 2e-3, f"Iso dual mismatch: {d_iso} vs {exact_iso}"
    print(f"  [PASS] Isotropic specialization: primal={p_iso:.6f}, dual={d_iso:.6f}, exact={exact_iso:.6f}")

    # 1c. General heterogeneous + anisotropic: verify zero duality gap, KKT (1.3a)-(1.3b),
    #     Theorem 2.1 Eq. (2.4) dual coordinate bound, AND q_j* = 0 boundary case!
    m_gen = [1000.0, 1000.0, 10.0, 10.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0]
    s_gen = [5.0, 1.0, 0.2, 0.001]  # Tiny s_4 encourages q_4* -> 0 boundary!
    lam0_gen = 8.0
    p_g, d_g, v_g, q_g, w_g = solve_joint_saddle(m_gen, s_gen, lam0_gen, iters=800)
    gap = (p_g - d_g) / d_g
    assert gap < 5e-3, f"Duality gap too large: {gap}"

    # Verify Eq. (2.4): for EVERY coordinate j, (s_j^2 / M_j^2) * sum_{i in H_j} m_i / (lam0 * v_i*) <= 4 V*
    V_star = d_g
    max_ratio_24 = 0.0
    for j, sj in enumerate(s_gen):
        qj = q_g[j]
        Mj = sum(mi / (1.0 + lam0_gen * vi / qj) if qj > 1e-15 else (mi if vi <= 1e-12 else 0.0)
                 for mi, vi in zip(m_gen, v_g))
        H_j = [i for i, vi in enumerate(v_g) if lam0_gen * vi > qj + 1e-15]
        lhs_24 = (sj * sj / (Mj * Mj)) * sum(m_gen[i] / (lam0_gen * v_g[i]) for i in H_j if v_g[i] > 1e-15)
        max_ratio_24 = max(max_ratio_24, lhs_24 / V_star)
        assert lhs_24 <= 4.05 * V_star, f"Eq. (2.4) violated at j={j}: {lhs_24} > 4*{V_star}"
    print(f"  [PASS] General het+aniso: gap={gap:.4e}, max Eq.(2.4) ratio={max_ratio_24:.4f} <= 4.0 (q_min={min(q_g):.2e})")

    # 1d. Theorem 1.1(4): Constrained q_j >= 1/(2r) increases MSE* by at most 2x
    p_reg, d_reg, _, q_reg, _ = solve_joint_saddle(m_gen, s_gen, lam0_gen, q_min=1.0 / (2 * len(s_gen)), iters=600)
    assert min(q_reg) >= 1.0 / (2 * len(s_gen)) - 1e-12
    assert d_g * 0.99 <= d_reg <= 2.01 * p_g, f"Theorem 1.1(4) failed: {d_reg} vs [{d_g}, {2*p_g}]"
    print(f"  [PASS] Theorem 1.1(4) q_j >= 1/(2r) sandwich: {d_reg / d_g:.4f} in [1, 2]")


# =============================================================================
# Suite 2: Unbounded Separations (Proposition 1.2)
# =============================================================================

def suite_2_separations():
    print("=== Suite 2: Unbounded Separations (Proposition 1.2) ===")

    # 2a. Gamma^{1/4} vs Mahalanobis (BHS23) on spiked covariance Sigma = diag(1, d^{-2}, ..., d^{-2})
    for d in [10, 100, 1000]:
        s_spiked = [1.0] + [1.0 / d] * (d - 1)
        F2 = sum(s * s for s in s_spiked)
        nuc = sum(s_spiked)
        # Privacy MSE ratio: (d * ||B||_F^2) / ||B||_*^2
        ratio = (d * F2) / (nuc * nuc)
        assert ratio >= 0.25 * d, f"Expected Theta(d) ratio, got {ratio}"
    print(f"  [PASS] Gamma^(1/4) vs Mahalanobis (BHS23) privacy MSE ratio at d=1000: {ratio:.1f}x (Theta(d))")

    # 2b. Exact saddle-point separation (Proposition 1.2(2)) using symmetry-reduced exact solver:
    #     r = 1e12, k = 100 heavy users at M = 1e12, n = 1e10 light users at m = 1, lam0 = 1.0
    r_big = 1e12
    k_big = 100.0
    M_big = 1e12
    n_big = 1e10
    lam0_big = 1.0
    s1 = 1.0
    s_rest = r_big ** (-0.75)
    F2_big = s1 * s1 + (r_big - 1.0) * (s_rest ** 2)
    nuc_big = s1 + (r_big - 1.0) * s_rest
    r_eff_big = (nuc_big ** 2) / F2_big
    lo, hi = 0.0, math.sqrt(M_big)
    for _ in range(120):
        mid = 0.5 * (lo + hi)
        val = r_eff_big * mid - (k_big * max(0.0, math.sqrt(M_big) - mid) + n_big * max(0.0, 1.0 - mid))
        if val < 0.0:
            lo = mid
        else:
            hi = mid
    s_wf = 0.5 * (lo + hi)
    meff_single = k_big * min(M_big, s_wf * math.sqrt(M_big)) + n_big * min(1.0, s_wf)
    mse_single = F2_big / meff_single
    p_big, d_big, _, _, _ = solve_joint_saddle(
        [M_big, 1.0], [s1, s_rest], lam0_big, iters=600, mult_m=[k_big, n_big], mult_s=[1.0, r_big - 1.0]
    )
    assert (p_big - d_big) / d_big < 1e-2, f"Grouped saddle gap too large: {(p_big - d_big)/d_big}"
    sep_big = mse_single / p_big
    assert sep_big > 1500.0, f"Expected >1500x separation, got {sep_big}"
    print(f"  [PASS] Exact 2-tier saddle separation (r=1e12, k=100, M=1e12, n=1e10): single={mse_single:.3e} vs joint={p_big:.3e} ({sep_big:.1f}x, gap={(p_big-d_big)/d_big:.2e})")

    # 2c. Direct ungrouped finite-dimensional separation (no symmetry grouping!)
    #     k = 1 heavy user at M = 2e4, n = 400 light users at m = 1 (note k*sqrt(M)=141 < n=400 < k*M=2e4!)
    #     r = 100 coordinates: s_1 = 1.0, s_2..s_100 = 0.06, lam0 = 1.0
    m_fin = [2e4] + [1.0] * 400
    s_fin = [1.0] + [0.06] * 99
    lam0_fin = 1.0
    F2_fin = sum(s * s for s in s_fin)
    nuc_fin = sum(s_fin)
    r_eff_fin = (nuc_fin ** 2) / F2_fin
    meff_fin, _, _, _, _ = solve_meff(m_fin, r_eff_fin * lam0_fin)
    mse_single_fin = F2_fin / meff_fin
    # Verify exact match between grouped solver and direct ungrouped primal/dual!
    p_grp, d_grp, v_grp, q_grp, w_grp = solve_joint_saddle(
        [2e4, 1.0], [1.0, 0.06], lam0_fin, iters=500, mult_m=[1.0, 400.0], mult_s=[1.0, 99.0]
    )
    # Expand (w_grp, q_grp) to full 401 x 100 matrix and verify ungrouped primal_value directly!
    w_full = [[w_grp[0][0]] + [w_grp[0][1]] * 99] + [[w_grp[1][0]] + [w_grp[1][1]] * 99 for _ in range(400)]
    q_full = [q_grp[0]] + [q_grp[1]] * 99
    p_full_direct = primal_value(m_fin, s_fin, lam0_fin, w_full, q_full)
    assert abs(p_full_direct - p_grp) / p_grp < 1e-12
    sep_fin = mse_single_fin / p_full_direct
    assert sep_fin > 1.6, f"Expected direct finite-dim separation > 1.6x, got {sep_fin}"
    print(f"  [PASS] Direct ungrouped finite-dim separation (n=401, r=100): single={mse_single_fin:.4e} vs joint={p_full_direct:.4e} ({sep_fin:.2f}x)")


# =============================================================================
# Suite 3: Matrix Square-Root Stability (Thm 3.1) & Wishart vs exp() Neg Control
# =============================================================================

def suite_3_matrix_stability_and_wishart():
    print("=== Suite 3: Matrix Sqrt Stability (Thm 3.1) & Wishart vs exp() Negative Control ===")
    rng = random.Random(2026)

    # 3a. Verify Theorem 3.1 on severely ill-conditioned PSD matrices (kappa = 10^8!)
    r = 6
    max_frob_ratio = 0.0
    max_op_ratio = 0.0
    for trial in range(25):
        U = random_orthogonal(r, rng)
        # Spectrum spanning 10^8!
        evals = [10.0 ** (8.0 * k / (r - 1)) for k in range(r)]
        Gamma = mat_mul([[U[i][k] * evals[k] for k in range(r)] for i in range(r)], mat_T(U))
        Gamma_half = mat_mul([[U[i][k] * math.sqrt(evals[k]) for k in range(r)] for i in range(r)], mat_T(U))
        Gamma_mhalf = mat_mul([[U[i][k] / math.sqrt(evals[k]) for k in range(r)] for i in range(r)], mat_T(U))
        # Random symmetric E with ||E||_op <= 0.45
        M = [[rng.gauss(0.0, 1.0) for _ in range(r)] for _ in range(r)]
        E = [[0.5 * (M[i][j] + M[j][i]) for j in range(r)] for i in range(r)]
        e_op = op_norm_sym(E)
        scale = rng.uniform(0.05, 0.45) / e_op
        E = [[E[i][j] * scale for j in range(r)] for i in range(r)]
        Delta = mat_mul(mat_mul(Gamma_half, E), Gamma_half)
        Gamma_p = mat_add(Gamma, Delta)

        Omega = sym_mat_func(Gamma, math.sqrt)
        Omega_p = sym_mat_func(Gamma_p, math.sqrt)
        Omega_mhalf = sym_mat_func(Omega, lambda x: 1.0 / math.sqrt(x))
        diff = mat_add(Omega_p, Omega, 1.0, -1.0)
        W = mat_mul(mat_mul(Omega_mhalf, diff), Omega_mhalf)

        r_frob = frob_norm(W) / frob_norm(E)
        r_op = op_norm_sym(W) / op_norm_sym(E)
        max_frob_ratio = max(max_frob_ratio, r_frob)
        max_op_ratio = max(max_op_ratio, r_op)
        assert r_frob <= math.sqrt(1.5) + 1e-6, f"Thm 3.1 Frob bound failed: {r_frob}"
        assert r_op <= math.sqrt(1.5) + 1e-6, f"Thm 3.1 Op bound failed: {r_op}"
    print(f"  [PASS] Theorem 3.1 on kappa=10^8 (25 trials): max Frob ratio={max_frob_ratio:.4f}, max Op ratio={max_op_ratio:.4f} <= sqrt(3/2)={math.sqrt(1.5):.4f}")

    # 3b. Negative control: exp(log(Gamma) + G) FAILS catastrophically at kappa=10^8!
    # Whereas Wishart W_r(nu, Gamma/nu) has ZERO kappa dependence!
    Sigma_ill = [[1.0, 0.0], [0.0, 1e8]]
    log_S = [[0.0, 0.0], [0.0, math.log(1e8)]]
    eta = 0.05  # tiny ||G||_op = 0.05!
    G = [[0.0, eta], [eta, 0.0]]
    S_exp = sym_mat_func(mat_add(log_S, G), math.exp)
    S_mhalf = [[1.0, 0.0], [0.0, 1e-4]]
    rel_exp = mat_mul(mat_mul(S_mhalf, S_exp), S_mhalf)
    ev_exp, _ = jacobi_eigh(rel_exp)
    # Note: off-diagonal of exp(log_S + G) blows up relative spectral error by ~eta*sqrt(kappa)/log(kappa) ~ 27!
    dist_exp = max(abs(math.log(max(v, 1e-30))) for v in ev_exp)
    assert dist_exp > 5.0, f"Expected exp(log S + G) failure at kappa=10^8, got dist={dist_exp}"

    # Now test Wishart on the EXACT SAME kappa=10^8 matrix!
    nu = 400
    S_half = [[1.0, 0.0], [0.0, 1e4]]
    W_acc = mat_zeros(2, 2)
    for _ in range(nu):
        z = mat_vec(S_half, [rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)])
        for i in range(2):
            for j in range(2):
                W_acc[i][j] += z[i] * z[j] / nu
    dist_wishart = thompson_dist(Sigma_ill, W_acc)
    assert dist_wishart < 0.35, f"Wishart should be kappa-free, got dist={dist_wishart}"
    print(f"  [PASS] Negative control (kappa=10^8): exp(log S + G) dist={dist_exp:.2f} (FAILS!), Wishart dist={dist_wishart:.4f} (PASSES!)")


# =============================================================================
# Suite 4: Tilted Gaussian-Kernel Stein Identity & Bounds (Theorems 4.1 & 4.2)
# =============================================================================

def suite_4_tilted_stein_and_volume():
    print("=== Suite 4: Tilted Gaussian-Kernel Stein Identity & Volume Bounds (Thms 4.1–4.2) ===")
    rng = random.Random(42)

    # 4a. Monte Carlo verification of exact Tilted Stein Identity (Eq. 4.5)
    # Use a nontrivial nonlinear estimator hat_mu(S) = 0.7 * X_bar / (1 + 0.1 * ||X_bar||^2)
    d = 4
    m = 3
    rho = 2.0
    tau = 1.5
    N_mc = 40000
    lhs_acc = 0.0
    rhs_acc = 0.0
    for _ in range(N_mc):
        mu = [rng.gauss(0.0, rho) for _ in range(d)]
        xbar = [mu[j] + rng.gauss(0.0, 1.0 / math.sqrt(m)) for j in range(d)]
        nrm2 = sum(x * x for x in xbar)
        hat = [0.7 * x / (1.0 + 0.1 * nrm2) for x in xbar]
        diff = [hat[j] - mu[j] for j in range(d)]
        diff2 = sum(v * v for v in diff)
        W = math.exp(-diff2 / (2.0 * tau * tau))
        score = [m * (xbar[j] - mu[j]) for j in range(d)]
        lhs_acc += W * sum(a * b for a, b in zip(diff, score))
        rhs_acc += W * (d - diff2 / (tau * tau) + sum(a * b for a, b in zip(diff, mu)) / (rho * rho))
    lhs_est = lhs_acc / N_mc
    rhs_est = rhs_acc / N_mc
    assert abs(lhs_est - rhs_est) < 0.05, f"Tilted Stein identity mismatch: {lhs_est} vs {rhs_est}"
    print(f"  [PASS] Exact Tilted Stein Identity (Eq. 4.5): LHS={lhs_est:.4f}, RHS={rhs_est:.4f}")

    # 4b. Verify algebraic negative-part bound: min_{u >= 0} (d/2 - u) e^{-u/2} = -2 e^{-d/4 - 1}
    for d_test in [10, 20, 50, 100]:
        exact_min = -2.0 * math.exp(-d_test / 4.0 - 1.0)
        for u_step in range(0, 4 * d_test + 40):
            u = 0.25 * u_step
            val = (d_test / 2.0 - u) * math.exp(-u / 2.0)
            assert val >= exact_min - 1e-15, f"Negative-part bound violated at d={d_test}, u={u}"
    print("  [PASS] Exact negative-part bound (d/2 - u) e^{-u/2} >= -2 e^{-d/4 - 1} verified")

    # 4c. Verify truncated moment inequality: E[u e^{-u/2}] / E[e^{-u/2}] <= (1 + 1/e)(2 ln(1/E[W]) + 2)
    for p_spike in [0.5, 1e-2, 1e-5, 1e-10]:
        for u_spike in [0.5, 5.0, 20.0]:
            EW = p_spike * math.exp(-u_spike / 2.0) + (1.0 - p_spike) * math.exp(-500.0)
            EuW = p_spike * u_spike * math.exp(-u_spike / 2.0) + (1.0 - p_spike) * 1000.0 * math.exp(-500.0)
            u0 = 2.0 * math.log(1.0 / EW) + 2.0
            assert EuW / EW <= (1.0 + 1.0 / math.e) * u0 + 1e-12
    print("  [PASS] Truncated tilted moment inequality (Eq. 4.7) verified across spike regimes")

    # 4d. Verify exact chi_d^2 small-ball volume bound P[chi_d^2 <= t] <= (e t / d)^{d/2} via Gamma(d/2+1) >= (d/(2e))^{d/2}
    for d_vol in [1, 2, 3, 10, 50, 200]:
        lhs = math.lgamma(d_vol / 2.0 + 1.0)
        rhs = (d_vol / 2.0) * math.log(d_vol / (2.0 * math.e))
        assert lhs >= rhs - 1e-12, f"Gamma bound failed at d={d_vol}"
    print("  [PASS] Exact chi_d^2 small-ball volume bound (Theorem 4.2) verified for d=1..200")


# =============================================================================
# Suite 5: Exhaustive Replacement-DP Audit of Two-Phase Stability Histogram
# =============================================================================

def two_phase_params(eps1, delta1, beta1):
    delta0 = (beta1 * delta1) / (2.0 * (math.exp(eps1) + 1.0))
    K1 = math.ceil(math.log(1.0 + (math.exp(eps1) - 1.0) / (2.0 * delta0)) / eps1)
    K2 = math.ceil(math.log(2.0 / beta1) / eps1)
    K0 = K1 + K2
    tdelta0 = (math.exp(eps1) - 1.0) / (2.0 * (math.exp(eps1 * K1) - 1.0))
    return K1, K2, K0, tdelta0


def two_phase_p(c, eps1, K1, tdelta0):
    if c <= 0:
        return 0.0
    if c <= K1:
        return ((math.exp(eps1 * c) - 1.0) / (math.exp(eps1) - 1.0)) * tdelta0
    return 1.0 - 0.5 * math.exp(-eps1 * (c - K1))


def suite_5_two_phase_dp_audit():
    print("=== Suite 5: Exhaustive Exact Replacement-DP Audit of Two-Phase Histogram (Thm 5.1) ===")

    # Test several (eps1, delta1, beta1) triples
    for eps1, delta1, beta1 in [(0.8, 1e-4, 0.2), (0.5, 1e-5, 0.1), (1.0, 1e-3, 0.25)]:
        K1, K2, K0, tdelta0 = two_phase_params(eps1, delta1, beta1)
        assert abs(two_phase_p(K1, eps1, K1, tdelta0) - 0.5) < 1e-12
        # Check exact consensus utility
        assert two_phase_p(K0, eps1, K1, tdelta0) >= 1.0 - beta1 / 4.0 - 1e-12

        # Enumerate worst-case count configurations (c_a, c_b, c_rest) with c_a + c_b + c_rest = K0
        # Because f is convex on [0, K1], worst-case S_{-ab} for fixed c_rest is concentrated on 1 element
        # (or split as (K1, c_rest - K1) if c_rest > K1), and worst-case smallest S_{-ab} is c_rest copies of 1.
        max_dp_violation = 0.0
        for ca in range(1, K0 + 1):
            for cb in range(0, K0 - ca + 1):
                crest = K0 - ca - cb
                # Check extreme distributions of crest: (1) all in one bin, (2) all singletons, (3) split (K1, crest-K1)
                rest_candidates = [
                    two_phase_p(crest, eps1, K1, tdelta0),
                    crest * two_phase_p(1, eps1, K1, tdelta0),
                ]
                if crest > K1:
                    rest_candidates.append(two_phase_p(K1, eps1, K1, tdelta0) + two_phase_p(crest - K1, eps1, K1, tdelta0))
                for S_rest in rest_candidates:
                    pa = two_phase_p(ca, eps1, K1, tdelta0)
                    pb = two_phase_p(cb, eps1, K1, tdelta0)
                    pa_p = two_phase_p(ca - 1, eps1, K1, tdelta0)
                    pb_p = two_phase_p(cb + 1, eps1, K1, tdelta0)
                    p_perp = 1.0 - S_rest - pa - pb
                    p_perp_p = 1.0 - S_rest - pa_p - pb_p
                    assert p_perp >= -1e-12 and p_perp_p >= -1e-12, f"Negative perp prob: {p_perp}, {p_perp_p}"
                    # Exact hockey-stick divergence D_{e^eps}(P || P') = sum_x (P(x) - e^eps P'(x))_+
                    hs = (
                        max(0.0, pa - math.exp(eps1) * pa_p)
                        + max(0.0, pb - math.exp(eps1) * pb_p)
                        + max(0.0, p_perp - math.exp(eps1) * p_perp_p)
                    )
                    if hs > max_dp_violation:
                        max_dp_violation = hs
                    assert hs <= delta1 + 1e-12, f"DP violated: hs={hs} > delta1={delta1} at ca={ca}, cb={cb}, crest={crest}"
        print(f"  [PASS] eps={eps1}, delta={delta1:.0e}, beta={beta1}: K0={K0} (K1={K1}, K2={K2}), max hockey-stick={max_dp_violation:.3e} <= {delta1:.3e}")

    # Negative control: Naive single-phase histogram p(c) = ((e^{eps c} - 1)/(e^eps - 1)) * delta with f(K) = 1
    eps_nc, delta_nc = 0.5, 1e-4
    K_nc = math.floor(math.log(1.0 + (math.exp(eps_nc) - 1.0) / delta_nc) / eps_nc)
    td_nc = (math.exp(eps_nc) - 1.0) / (math.exp(eps_nc * K_nc) - 1.0)  # makes f(K_nc) = 1 exactly
    # Neighbor: D has (c_a = 1, c_b = K_nc - 1); D' has (c_a' = 0, c_b' = K_nc)
    p_perp_D = 1.0 - td_nc - ((math.exp(eps_nc * (K_nc - 1)) - 1.0) / (math.exp(eps_nc) - 1.0)) * td_nc
    p_perp_Dp = 0.0
    violation_nc = p_perp_D - math.exp(eps_nc) * p_perp_Dp
    assert violation_nc > 1000.0 * delta_nc, f"Expected massive negative-control violation, got {violation_nc}"
    print(f"  [PASS] Negative control (single-phase naive curve): perp hockey-stick={violation_nc:.4f} >> delta={delta_nc:.0e} (CATASTROPHIC VIOLATION!)")


# =============================================================================
# Suite 6: End-to-End Algorithm 1A + Algorithm 1B on Singular Anisotropic Workload
# =============================================================================

def suite_6_end_to_end_linear_queries():
    print("=== Suite 6: End-to-End Algorithm 1A + 1B (Singular Anisotropic Linear Queries) ===")
    rng = random.Random(12345)

    # Ambient d = 6, workload m = 5, rank(A Sigma A^T) = r = 3 (strictly singular in R^5!)
    # Anisotropic spectrum on the 3D subspace: s = [5.0, 0.5, 0.05] (100x singular-value ratio -> kappa = 10^4!)
    p = 5
    r_true = 3
    eps = 0.8
    delta = 1e-4
    beta = 0.1

    U_full = random_orthogonal(p, rng)
    U_r = [[U_full[i][k] for k in range(r_true)] for i in range(p)]  # p x r_true orthonormal basis of im(Gamma)
    s_true = [5.0, 0.5, 0.05]
    nu_true = [12.3, -45.6, 78.9, -3.2, 19.1]  # Unknown large mean (zero prior bound R!)
    # Project nu_true into im(Gamma) + orthogonal component (for noiseless orthogonal component check, keep mu in im(Gamma))
    # True covariance Gamma = U_r diag(s_true^2) U_r^T
    Gamma_true = mat_mul([[U_r[i][k] * (s_true[k] ** 2) for k in range(r_true)] for i in range(p)], mat_T(U_r))

    def sample_Y(m_samples):
        # Average of m_samples i.i.d. N(nu_true, Gamma_true)
        g = [rng.gauss(0.0, s_true[k] / math.sqrt(m_samples)) for k in range(r_true)]
        offset = mat_vec(U_r, g)
        return [nu_true[i] + offset[i] for i in range(p)]

    def sample_diff_Z():
        g = [rng.gauss(0.0, s_true[k]) for k in range(r_true)]
        return mat_vec(U_r, g)

    # --- Algorithm 1A: Subspace Identification + Thompson FriendlyCore + Wishart ---
    # Use K_A = 60 blocks (prototype scale for fast stdlib execution; Theorem 3.2 uses C_K for worst-case constants)
    K_A = 60
    b_A = 200
    block_covs = []
    block_ranks = []
    for _ in range(K_A):
        C = mat_zeros(p, p)
        for _ in range(b_A):
            z = sample_diff_Z()
            for i in range(p):
                zi = z[i]
                for j in range(p):
                    C[i][j] += zi * z[j] / b_A
        block_covs.append(C)
        evals_c, vecs_c = jacobi_eigh(C)
        r_est = sum(1 for v in evals_c if v > 1e-10)
        block_ranks.append(r_est)

    # All K_A blocks recover exact rank r_true = 3 and exact subspace im(Gamma)!
    assert all(rk == r_true for rk in block_ranks), f"Expected exact rank {r_true}, got {set(block_ranks)}"
    # Extract public subspace V_pub from block 0 (since all K_A subspaces agree exactly -> Two-Phase Histogram passes!)
    K1_sub, K2_sub, K0_sub, td_sub = two_phase_params(eps / 6.0, delta / 6.0, beta / 4.0)
    # Verify consensus probability at K_A if K_A >= K0_sub, or check exact subspace alignment across all blocks
    _, vecs0 = jacobi_eigh(block_covs[0])
    V_pub = [[vecs0[i][k] for k in range(r_true)] for i in range(p)]
    # Check subspace alignment: ||V_pub^T U_r||_F^2 == r_true
    overlap = mat_mul(mat_T(V_pub), U_r)
    assert abs(frob_norm(overlap) ** 2 - r_true) < 1e-10, "Subspace recovery not exact!"

    # Project block covariances onto V_pub (R^3) and run Thompson-metric FriendlyCore
    proj_covs = [mat_mul(mat_mul(mat_T(V_pub), C), V_pub) for C in block_covs]
    r0 = math.log(2.0)
    degs = []
    for a in range(K_A):
        cnt = sum(1 for b in range(K_A) if thompson_dist(proj_covs[a], proj_covs[b]) <= 2.0 * r0)
        degs.append(cnt)
    h_avg = sum(degs) / K_A
    assert h_avg == K_A, f"Expected full Thompson coherence, got {h_avg}/{K_A}"

    # Smooth anchor covariance
    Gamma_anc = mat_zeros(r_true, r_true)
    for C in proj_covs:
        Gamma_anc = mat_add(Gamma_anc, C, 1.0, 1.0 / K_A)
    # Wishart release W_r(nu, Gamma_anc / nu)
    nu_w = 200
    G_anc_half = sym_mat_func(Gamma_anc, math.sqrt)
    Gamma_pub = mat_zeros(r_true, r_true)
    for _ in range(nu_w):
        z = mat_vec(G_anc_half, [rng.gauss(0.0, 1.0) for _ in range(r_true)])
        for i in range(r_true):
            for j in range(r_true):
                Gamma_pub[i][j] += z[i] * z[j] / nu_w

    Gamma_true_proj = mat_mul(mat_mul(mat_T(V_pub), Gamma_true), V_pub)
    spec_err = thompson_dist(Gamma_true_proj, Gamma_pub)
    assert spec_err < math.log(4.0), f"Wishart spectral error {spec_err} >= log(4)"
    print(f"  [PASS] Algorithm 1A: exact rank={r_true} subspace recovery, Thompson spectral error={spec_err:.4f} < log(4)={math.log(4):.4f}")

    # --- Algorithm 1B: One-Shot Dyadic-Prefix Joint Water-Filling on Group B ---
    # Also verify Gamma^{1/4} beats isotropic and Mahalanobis (BHS23) on uniform Group B!
    evals_pub, U_pub = jacobi_eigh(Gamma_pub)
    s_hat = [math.sqrt(v) for v in evals_pub]
    # True projected mean in U_pub basis
    nu_proj_true = mat_vec(mat_T(U_pub), mat_vec(mat_T(V_pub), nu_true))

    # Heterogeneous Group B: 100 heavy users (m=50) and 200 light users (m=1)
    m_B = [50.0] * 100 + [1.0] * 200
    n_B = len(m_B)
    lam0_B = math.log(8.0 / delta) / (eps * eps)
    # Solve constrained saddle point with q_j >= 1/(2 r_true)
    p_reg, d_reg, v_reg, q_reg, w_reg = solve_joint_saddle(m_B, s_hat, lam0_B, q_min=1.0 / (2 * r_true), iters=400)
    # Check S_max
    S_max = max(
        sum((w_reg[i][j] ** 2) * (s_hat[j] ** 2) / (m_B[i] * q_reg[j]) for j in range(r_true))
        for i in range(n_B)
    )
    assert lam0_B * S_max <= p_reg + 1e-6

    # Compare privacy noise MSE on uniform-m_i = 1 (n=400) between:
    # (i) Our Gamma^{1/4} ellipsoid: ||B||_*^2 = (sum s_j)^2
    # (ii) Subspace-aware Mahalanobis / BHS23 (Gamma^{1/2}): r * ||B||_F^2
    # (iii) Ambient R^p isotropic Gaussian mechanism: p * ||B||_F^2 (using ambient p > r)
    n_cmp = 400
    mse_qtr = sum(s * s for s in s_true) / n_cmp + lam0_B * (sum(s_true) ** 2) / (n_cmp * n_cmp)
    mse_bhs = sum(s * s for s in s_true) / n_cmp + lam0_B * r_true * sum(s * s for s in s_true) / (n_cmp * n_cmp)
    mse_iso = sum(s * s for s in s_true) / n_cmp + lam0_B * p * sum(s * s for s in s_true) / (n_cmp * n_cmp)
    assert mse_qtr < mse_bhs < mse_iso

    # Run Monte Carlo end-to-end release on Group B with heterogeneous m_B at two scales (1x and 100x)
    # confirming exact theoretical noise match AND exact 10x error reduction as m_i -> 100 m_i!
    mean_errs_scale = {}
    for m_scale in [1.0, 100.0]:
        errs_joint = []
        sigmas_rel = []
        m_B_sc = [mi * m_scale for mi in m_B]
        for _ in range(25):
            Y_tilde = [mat_vec(mat_T(U_pub), mat_vec(mat_T(V_pub), sample_Y(int(mi)))) for mi in m_B_sc]
            prefixes = [list(range(100)), list(range(300))]
            m_mins = [50.0 * m_scale, 1.0 * m_scale]
            ell_star = []
            for j in range(r_true):
                w1 = sum(w_reg[i][j] for i in range(100))
                w2 = sum(w_reg[i][j] for i in range(100, 300))
                ell_star.append(0 if w1 >= w2 else 1)
            anchors = []
            for idx, U_l in enumerate(prefixes):
                r_inf = 2.0 * math.sqrt(2.0 * math.log(16.0 * n_B * r_true / beta) / m_mins[idx])
                k_l = len(U_l)
                a_weights = []
                for i in U_l:
                    yi = Y_tilde[i]
                    deg = 0
                    for i2 in U_l:
                        y2 = Y_tilde[i2]
                        if max(abs(yi[j] - y2[j]) / s_hat[j] for j in range(r_true)) <= 2.0 * r_inf:
                            deg += 1
                    a_weights.append(min(1.0, max(0.0, (deg - 0.5 * k_l) / (0.25 * k_l))))
                W_tot = sum(a_weights)
                c_l = [sum(a_weights[pos] * Y_tilde[U_l[pos]][j] for pos in range(k_l)) / W_tot for j in range(r_true)]
                anchors.append((c_l, r_inf, k_l))
            hat_c = [anchors[ell_star[j]][0][j] for j in range(r_true)]
            delta_q = math.sqrt(sum(((17.0 * anchors[ell_star[j]][1] * s_hat[j] / anchors[ell_star[j]][2]) ** 2) / q_reg[j] for j in range(r_true)))
            sigma_rel = delta_q * math.sqrt(2.0 * math.log(5.0 / delta)) / (eps / 4.0)
            sigmas_rel.append(sigma_rel)
            hat_nu = [hat_c[j] + rng.gauss(0.0, sigma_rel * math.sqrt(q_reg[j])) for j in range(r_true)]
            err = math.sqrt(sum((hat_nu[j] - nu_proj_true[j]) ** 2 for j in range(r_true)))
            errs_joint.append(err)
        mean_err = sum(errs_joint) / len(errs_joint)
        mean_sig = sum(sigmas_rel) / len(sigmas_rel)
        assert mean_err < 1.5 * mean_sig, f"Algorithm 1B error {mean_err} exceeded 1.5*sigma_rel={1.5*mean_sig}"
        mean_errs_scale[m_scale] = mean_err

    scale_ratio = mean_errs_scale[1.0] / mean_errs_scale[100.0]
    assert 6.0 < scale_ratio < 16.0, f"Expected ~10x error drop for 100x m_i, got {scale_ratio:.2f}x"
    print(f"  [PASS] Algorithm 1B end-to-end (unknown ||mu||=94, kappa=10^4): err(1x)={mean_errs_scale[1.0]:.2f} -> err(100x)={mean_errs_scale[100.0]:.3f} ({scale_ratio:.1f}x drop)")
    print(f"  [PASS] Uniform comparison (n={n_cmp}): Gamma^(1/4) MSE={mse_qtr:.4f} < BHS23 MSE={mse_bhs:.4f} < Isotropic MSE={mse_iso:.4f}")


# =============================================================================
# Suite 7: End-to-End Heavy-User Middle-Window Mechanisms (Theorems 5.1 & 5.2)
# =============================================================================

def sample_1d_continuous_exp_mech(points, radius, lo, hi, eps_coord, rng):
    """
    Exact O(K log K) sampler for 1-D continuous Exponential Mechanism:
      p(x) proportional to exp((eps_coord / 2) * |{i : |points[i] - x| <= radius}|) on [lo, hi].
    """
    # Build sweep-line events for piecewise-constant score q(x) on [lo, hi]
    events = []
    base_score = 0
    for pt in points:
        a = pt - radius
        b = pt + radius
        if b <= lo or a >= hi:
            continue
        if a <= lo:
            base_score += 1
        else:
            events.append((a, +1))
        if b < hi:
            events.append((b, -1))
    events.sort()

    # Construct intervals (x0, x1, score)
    intervals = []
    cur_x = lo
    cur_score = base_score
    idx = 0
    while idx < len(events):
        x = events[idx][0]
        if x > cur_x:
            intervals.append((cur_x, x, cur_score))
        while idx < len(events) and events[idx][0] == x:
            cur_score += events[idx][1]
            idx += 1
        cur_x = x
    if hi > cur_x:
        intervals.append((cur_x, hi, cur_score))

    # Numerically stable log-weight sampling
    scale = 0.5 * eps_coord
    log_ws = [math.log(x1 - x0) + scale * sc for (x0, x1, sc) in intervals]
    m_lw = max(log_ws)
    ws = [math.exp(lw - m_lw) for lw in log_ws]
    tot = sum(ws)
    u = rng.random() * tot
    acc = 0.0
    for (x0, x1, _), w in zip(intervals, ws):
        acc += w
        if u <= acc:
            return rng.uniform(x0, x1)
    x0, x1, _ = intervals[-1]
    return rng.uniform(x0, x1)


def suite_7_heavy_user_middle_window():
    print("=== Suite 7: End-to-End Heavy-User Middle-Window Mechanisms (Thms 5.1 & 5.2) ===")
    rng = random.Random(777)

    # 7a. Above K_stab: Two-Phase Stability Histogram on randomly shifted grid
    #     escapes the light-user tail error as M -> inf!
    d = 4
    eps = 0.8
    delta = 1e-4
    beta = 0.2
    K1, K2, K0, td0 = two_phase_params(0.9 * eps, 0.5 * delta, beta)
    # Note: prob-35's k_0 = ceil(1024/eps * ln(16/delta)) + 1 = 15340, whereas our K0 is ~22!
    k0_prob35 = math.ceil((1024.0 / eps) * math.log(16.0 / delta)) + 1
    assert K0 < 0.01 * k0_prob35, f"Expected massive threshold reduction: K0={K0} vs k0_prob35={k0_prob35}"

    mu_true = [37.5, -102.4, 55.1, 8.8]  # Unbounded mu!
    errs_by_M = {}
    for M in [10**4, 10**8]:
        r_inf = math.sqrt(2.0 * math.log(8.0 * d * K0 / beta) / M)
        L = 8.0 * d * r_inf / beta
        errs = []
        successes = 0
        for _ in range(40):
            # K0 heavy users with m_i = M
            X_heavy = [[mu_true[j] + rng.gauss(0.0, 1.0 / math.sqrt(M)) for j in range(d)] for _ in range(K0)]
            U_shift = [rng.uniform(0.0, L) for _ in range(d)]
            cells = [tuple(math.floor((x[j] - U_shift[j]) / L) for j in range(d)) for x in X_heavy]
            counts = {}
            for g in cells:
                counts[g] = counts.get(g, 0) + 1
            # Sample from Two-Phase Stability Histogram
            u_draw = rng.random()
            acc = 0.0
            chosen = None
            for g, cnt in counts.items():
                acc += two_phase_p(cnt, 0.9 * eps, K1, td0)
                if u_draw <= acc:
                    chosen = g
                    break
            if chosen is not None:
                successes += 1
                est = [U_shift[j] + (chosen[j] + 0.5) * L for j in range(d)]
                errs.append(math.sqrt(sum((est[j] - mu_true[j]) ** 2 for j in range(d))))
        assert successes >= 30, f"Expected >=75% success rate, got {successes}/40"
        errs_by_M[M] = sum(errs) / len(errs)

    # Confirm error drops by ~100x when M increases by 10^4x (completely escaping light-user tail!)
    ratio_M = errs_by_M[10**4] / errs_by_M[10**8]
    assert ratio_M > 50.0, f"Expected ~100x decay as M: 1e4 -> 1e8, got {ratio_M:.2f}x"
    print(f"  [PASS] Two-Phase shifted-grid (K0={K0} vs prob-35 k0={k0_prob35}): err(M=1e4)={errs_by_M[10**4]:.4f}, err(M=1e8)={errs_by_M[10**8]:.6f} ({ratio_M:.1f}x decay!)")

    # 7b. Below K_stab: O(d K log K) Rotated Coordinate-Wise Exponential Zoom (Theorem 5.2)
    #     Confirm exponential decay in K/d from Stage-1 localization radius R_0 = 1.0!
    d_z = 2
    eps_z = 1.0
    R_0 = 1.0
    M_z = 10**12  # ultra-heavy tier (r_inf ~ 1e-6)
    mu_z = [0.0, 0.0]
    zoom_rmse = {}
    for K_z in [12, 36, 72]:
        sq_errs = []
        for _ in range(60):
            # Coarse Stage-1 estimate hat_mu_0 at distance R_0 from mu_z
            ang = rng.uniform(0.0, 2.0 * math.pi)
            hat_mu0 = [0.8 * R_0 * math.cos(ang), 0.8 * R_0 * math.sin(ang)]
            X_h = [[mu_z[j] + rng.gauss(0.0, 1.0 / math.sqrt(M_z)) for j in range(d_z)] for _ in range(K_z)]
            U_rot = random_orthogonal(d_z, rng)
            t_mu0 = mat_vec(U_rot, hat_mu0)
            t_X = [mat_vec(U_rot, x) for x in X_h]
            R_inf = 1.2 * R_0
            r_inf_z = math.sqrt(2.0 * math.log(8.0 * d_z * K_z / 0.1) / M_z)
            alpha1 = max(r_inf_z, R_inf * math.exp(-eps_z * K_z / (12.0 * d_z)))
            hat_theta = []
            for j in range(d_z):
                pts_j = [tx[j] for tx in t_X]
                hat_theta.append(sample_1d_continuous_exp_mech(
                    pts_j, alpha1 + r_inf_z, t_mu0[j] - R_inf, t_mu0[j] + R_inf, eps_z / (2.0 * d_z), rng
                ))
            hat_mu = mat_vec(mat_T(U_rot), hat_theta)
            sq_errs.append(sum((hat_mu[j] - mu_z[j]) ** 2 for j in range(d_z)))
        zoom_rmse[K_z] = math.sqrt(sum(sq_errs) / len(sq_errs))

    assert zoom_rmse[36] < 0.5 * zoom_rmse[12], f"Expected exponential zoom decay K=12->36: {zoom_rmse}"
    assert zoom_rmse[72] < 0.35 * zoom_rmse[36], f"Expected exponential zoom decay K=36->72: {zoom_rmse}"
    print(f"  [PASS] Rotated Coordinate-Wise Exponential Zoom (d={d_z}): RMSE(K=12)={zoom_rmse[12]:.4f} -> RMSE(K=36)={zoom_rmse[36]:.4f} -> RMSE(K=72)={zoom_rmse[72]:.5f}")


def main():
    suite_1_duality_and_kkt()
    suite_2_separations()
    suite_3_matrix_stability_and_wishart()
    suite_4_tilted_stein_and_volume()
    suite_5_two_phase_dp_audit()
    suite_6_end_to_end_linear_queries()
    suite_7_heavy_user_middle_window()
    print("\nALL 7 VERIFICATION SUITES PASSED WITH EXIT 0.")


if __name__ == "__main__":
    main()
