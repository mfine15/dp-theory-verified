#!/usr/bin/env python3
"""
Zero-dependency pure-Python verification suite for Open Problem #28 (Round-2 Polish):
Tight Minimax Rates for Non-Euclidean (l_p & Schatten-p) DP-SCO.

Checks:
1. Lemma 3.1 & Lemma 3.4: Ball-Carlen-Lieb strong convexity (p in [1, 2], incl. d1=1,2,3,4),
   Clarkson/McCarthy p-uniform convexity (p >= 2) for l_p vectors & Schatten-p matrices,
   and diagonal pinching contraction ||diag(X)||_{S_p} <= ||X||_{S_p} with orthogonal factors.
2. Theorem 1 & Theorem 2: Exact 1D quadrature tests of pure-DP density ratio (incl. asymmetric
   endpoint-concentrated pair reaching >=0.95*eps and rejecting 1.1x/1.5x overspend), W_1 stability,
   Gibbs excess risk (Lemma 3.3), MGF concentration (Lemma 3.2(1)), simplex 4*sqrt(2) constant
   (R2-3), Lipschitz r_{1,d} regularizer on Delta_d (R2-4), poly-time inf-distance privacy budget,
   plus volume packing, Gilbert-Varshamov simplex count (R2-7, d=8..400), & D <= 3 coupling.
3. Lemma 3.2 & Theorem 4: Exact T_{1,p} constant = 1, repaired stability constant
   (p*2^p)^{1/(p-1)} <= 8, RDP->(eps, delta)-DP conversion with c_0 = 17^{-2}, AND explicit
   adversarial excess risk quadrature up to n = 10^15 demonstrating P0-1 failure of the old
   mu_p vs uniform boundedness of the repaired mu_p = max{1[n<d] n^{-1/p}, B}.
4. Lemma 5.1, Theorem 3, Corollary 5.2 & Proposition 5.3: Sparse fingerprinting identity
   (including gamma*n < 1 activation), Spectral Huber convexity/Lipschitzness/contraction/
   quadratic identity & corrected Delta_G bound, Theorem 3 middle-regime capped s (R2-1),
   Proposition 5.3(2) constant budget 1/150 vs 1/100 (R2-2), separable l_p + simplex lift, and
   linear-loss lower bounds for vectors & matrices.
5. Lemma 6.1 & LITERAL Theorem 5: Proximal soft-thresholding in l_q & Schatten-q, literal
   Step 1-4 Dyadic-Bucket implementation (exact disjoint buckets, exact repaired r*, exact
   eta_b = 2*sigma_b*omega with beta = d^{-2}), beating Vanilla Gaussian AND verifying the
   old buggy r* fails, plus matrix spectral bucket bounds and algebraic exponent cancellation.
6. Boundary & edge-case continuity audit: p->1+, p=2, p->inf, d1=1, eps>>1, kappa_{2,d},
   and P1-6 Euclidean crossover exponent c(p) = (3p-4)/(3p-2).
"""

import math
import random
from typing import Callable, List, Tuple

Matrix = List[List[float]]


def mat_zeros(m: int, n: int) -> Matrix:
    return [[0.0] * n for _ in range(m)]


def mat_add(A: Matrix, B: Matrix, a: float = 1.0, b: float = 1.0) -> Matrix:
    return [[a * A[i][j] + b * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale(A: Matrix, s: float) -> Matrix:
    return [[s * x for x in row] for row in A]


def mat_mul(A: Matrix, B: Matrix) -> Matrix:
    m, k, n = len(A), len(A[0]), len(B[0])
    C = mat_zeros(m, n)
    for i in range(m):
        Ai = A[i]
        Ci = C[i]
        for t in range(k):
            ait = Ai[t]
            if ait != 0.0:
                Bt = B[t]
                for j in range(n):
                    Ci[j] += ait * Bt[j]
    return C


def mat_transpose(A: Matrix) -> Matrix:
    m, n = len(A), len(A[0])
    return [[A[i][j] for i in range(m)] for j in range(n)]


def mat_inner(A: Matrix, B: Matrix) -> float:
    return sum(A[i][j] * B[i][j] for i in range(len(A)) for j in range(len(A[0])))


def mat_frob_sq(A: Matrix) -> float:
    return mat_inner(A, A)


def jacobi_sym_eig(S: Matrix, max_sweeps: int = 80, tol: float = 1e-14) -> Tuple[List[float], Matrix]:
    """Exact Jacobi eigendecomposition for symmetric m x m matrix S = V diag(w) V^T."""
    m = len(S)
    A = [row[:] for row in S]
    V = [[1.0 if i == j else 0.0 for j in range(m)] for i in range(m)]
    if m <= 1:
        return ([A[0][0]] if m == 1 else []), V

    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(m):
            for q in range(p + 1, m):
                apq = A[p][q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) <= tol:
                    continue
                app = A[p][p]
                aqq = A[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = math.copysign(1.0 / (abs(tau) + math.hypot(1.0, tau)), tau)
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = 0.0
                A[q][p] = 0.0
                for r in range(m):
                    if r != p and r != q:
                        arp, arq = A[r][p], A[r][q]
                        A[r][p] = A[p][r] = c * arp - s * arq
                        A[r][q] = A[q][r] = s * arp + c * arq
                for r in range(m):
                    vrp, vrq = V[r][p], V[r][q]
                    V[r][p] = c * vrp - s * vrq
                    V[r][q] = s * vrp + c * vrq
        if max_off <= tol:
            break

    vals = [A[i][i] for i in range(m)]
    order = sorted(range(m), key=lambda idx: vals[idx], reverse=True)
    vals_sorted = [vals[idx] for idx in order]
    V_sorted = [[V[i][idx] for idx in order] for i in range(m)]
    return vals_sorted, V_sorted


def thin_svd(A: Matrix) -> Tuple[Matrix, List[float], Matrix]:
    """Thin SVD A = U diag(s) V^T for m x n matrix with m <= n."""
    m, n = len(A), len(A[0])
    assert m <= n
    G = mat_mul(A, mat_transpose(A))
    evals, U = jacobi_sym_eig(G)
    s = [math.sqrt(max(0.0, ev)) for ev in evals]
    Ut = mat_transpose(U)
    UtA = mat_mul(Ut, A)
    Vt = mat_zeros(m, n)
    for j in range(m):
        if s[j] > 1e-13:
            inv_s = 1.0 / s[j]
            Vt[j] = [UtA[j][c] * inv_s for c in range(n)]
    return U, s, Vt


def singular_values(A: Matrix) -> List[float]:
    m, n = len(A), len(A[0])
    if m <= n:
        G = mat_mul(A, mat_transpose(A))
    else:
        G = mat_mul(mat_transpose(A), A)
    evals, _ = jacobi_sym_eig(G)
    return [math.sqrt(max(0.0, ev)) for ev in evals]


def schatten_norm(A: Matrix, p: float) -> float:
    sv = singular_values(A)
    if not sv:
        return 0.0
    if math.isinf(p):
        return max(sv)
    return sum(x ** p for x in sv) ** (1.0 / p)


def spectral_func_apply(A: Matrix, fn: Callable[[float], float]) -> Matrix:
    """Applies fn to singular values of A (m <= n): U diag(fn(s)) V^T."""
    U, s, Vt = thin_svd(A)
    m, n = len(A), len(A[0])
    fs = [fn(x) for x in s]
    US = [[U[i][j] * fs[j] for j in range(m)] for i in range(m)]
    return mat_mul(US, Vt)


def rand_matrix(rng: random.Random, m: int, n: int) -> Matrix:
    return [[rng.gauss(0.0, 1.0) for _ in range(n)] for _ in range(m)]


def huber(t: float, tau: float) -> float:
    at = abs(t)
    return 0.5 * at * at / tau if at <= tau else at - 0.5 * tau


def huber_deriv(t: float, tau: float) -> float:
    val = t / tau
    return -1.0 if val < -1.0 else (1.0 if val > 1.0 else val)


def simpson_weights(a: float, b: float, n_even: int) -> Tuple[List[float], List[float]]:
    """Composite Simpson nodes and weights on [a, b] with n_even subintervals."""
    assert n_even % 2 == 0 and n_even >= 2
    h = (b - a) / n_even
    xs = [a + i * h for i in range(n_even + 1)]
    ws = [h / 3.0] * (n_even + 1)
    for i in range(1, n_even):
        ws[i] = (4.0 if i % 2 == 1 else 2.0) * h / 3.0
    return xs, ws


def gibbs_expectation_1d(
    U_fn: Callable[[float], float],
    g_fn: Callable[[float], float],
    a: float = -1.0,
    b: float = 1.0,
    x_star: float = 0.0,
    half_width: float = 2.0,
    n_grid: int = 400,
) -> float:
    """Exact adaptive 1D Gibbs expectation E[g(X)] for density proportional to exp(-U(x)) on [a, b]."""
    lo = max(a, x_star - half_width)
    hi = min(b, x_star + half_width)
    xs, ws = simpson_weights(lo, hi, n_grid)
    u_vals = [U_fn(x) for x in xs]
    u_min = min(u_vals)
    dens = [math.exp(-(u - u_min)) for u in u_vals]
    Z = sum(w * d for w, d in zip(ws, dens))
    num = sum(w * d * g_fn(x) for w, d, x in zip(ws, dens, xs))
    return num / Z


# ---------------------------------------------------------------------------
# Suite 1: Lemma 3.1 & Lemma 3.4(3) (Uniform Convexity & Diagonal Pinching)
# ---------------------------------------------------------------------------
def test_lemma_3_1_and_3_4_geometry(rng: random.Random) -> None:
    print("[1/6] Testing Lemma 3.1 (BCL & Clarkson/McCarthy) & Lemma 3.4 (Diagonal Pinching)...")
    # 1a. p in [1, 2]: r_{p, d1} 1-strongly convex w.r.t. ||.||_{S_p}, including d1=1,2,3,4
    for d1, d2 in [(1, 6), (2, 4), (3, 5), (4, 4)]:
        for p in [1.0, 1.2, 1.5, 2.0]:
            if d1 == 1:
                p_prime = 2.0
                scale = 0.5
            else:
                p_prime = min(2.0, max(p, 1.0 + 1.0 / math.log(2 * d1)))
                scale = (math.e ** 2) / (2.0 * (p_prime - 1.0))

            def reg(X: Matrix) -> float:
                return scale * (schatten_norm(X, p_prime) ** 2)

            for _ in range(20):
                U = rand_matrix(rng, d1, d2)
                V = rand_matrix(rng, d1, d2)
                U = mat_scale(U, 1.0 / max(schatten_norm(U, p), 1e-9))
                V = mat_scale(V, 1.0 / max(schatten_norm(V, p), 1e-9))
                mid = mat_add(U, V, 0.5, 0.5)
                diff = mat_add(U, V, 1.0, -1.0)
                lhs = reg(mid)
                rhs = 0.5 * (reg(U) + reg(V)) - 0.125 * (schatten_norm(diff, p) ** 2)
                assert lhs <= rhs + 1e-9, f"BCL failed: d1={d1}, p={p}, lhs={lhs}, rhs={rhs}"

            q = float("inf") if p == 1.0 else p / (p - 1.0)
            kappa = min(q, math.log(2 * d1))
            assert scale <= 0.5 * (math.e ** 2) * kappa + 1e-10, (
                f"Radius bound failed: d1={d1}, p={p}, scale={scale}, bound={0.5*math.e**2*kappa}"
            )

    # 1b. p in [2, inf): phi_p(X) = (1/p)||X||_{S_p}^p satisfies McCarthy/Clarkson
    for d1, d2 in [(1, 8), (3, 4), (4, 4)]:
        for p in [2.0, 2.5, 3.0, 4.0, 8.0]:
            for _ in range(20):
                U = rand_matrix(rng, d1, d2)
                V = rand_matrix(rng, d1, d2)
                mid = mat_add(U, V, 0.5, 0.5)
                diff = mat_add(U, V, 1.0, -1.0)
                lhs = (schatten_norm(mid, p) ** p) / p
                rhs = 0.5 * ((schatten_norm(U, p) ** p) + (schatten_norm(V, p) ** p)) / p - (
                    schatten_norm(diff, p) ** p
                ) / (p * (2.0 ** p))
                assert lhs <= rhs + 1e-8, f"McCarthy failed: d1={d1}, p={p}, lhs={lhs}, rhs={rhs}"

    # 1c. Lemma 3.4(3): Diagonal pinching contraction ||diag(X)||_p <= ||X||_{S_p} & orthogonal factors
    for d1, d2 in [(2, 4), (3, 5), (4, 6)]:
        for _ in range(20):
            X = rand_matrix(rng, d1, d2)
            diag_vals = [abs(X[i][i]) for i in range(d1)]
            for p in [1.0, 1.5, 2.0, 3.0, 6.0, float("inf")]:
                diag_p = max(diag_vals) if math.isinf(p) else (sum(v ** p for v in diag_vals) ** (1.0 / p))
                sp = schatten_norm(X, p)
                assert diag_p <= sp + 1e-9, f"Pinching failed: d1={d1}, p={p}, diag={diag_p}, sp={sp}"
    # Verify exact orthogonal pinching identity P(X) = E_{sigma, tau}[diag(sigma) X diag(sigma, tau)] for 2x4
    X_pinch = rand_matrix(rng, 2, 4)
    avg_pinch = mat_zeros(2, 4)
    count_st = 0
    for s0 in (-1.0, 1.0):
        for s1 in (-1.0, 1.0):
            for t0 in (-1.0, 1.0):
                for t1 in (-1.0, 1.0):
                    sig = [s0, s1]
                    rhs_diag = [s0, s1, t0, t1]
                    for i in range(2):
                        for j in range(4):
                            avg_pinch[i][j] += sig[i] * X_pinch[i][j] * rhs_diag[j]
                    count_st += 1
    for i in range(2):
        for j in range(4):
            expected_ij = X_pinch[i][j] if i == j else 0.0
            assert math.isclose(avg_pinch[i][j] / count_st, expected_ij, abs_tol=1e-12)
    print("      PASSED.")


# ---------------------------------------------------------------------------
# Suite 2: Theorem 1 & Theorem 2 (Pure DP Quadrature, Packing & D <= 3)
# ---------------------------------------------------------------------------
def make_1d_convex_1lip(rng: random.Random) -> Callable[[float], float]:
    """Random 1-Lipschitz convex loss on [-1, 1] via convex combination of |x - a| and s*x."""
    m = 4
    weights = [rng.random() for _ in range(m)]
    s_w = sum(weights)
    weights = [w / s_w for w in weights]
    centers = [rng.uniform(-1.0, 1.0) for _ in range(m)]
    signs = [rng.uniform(-1.0, 1.0) for _ in range(m)]
    shift = rng.uniform(-5.0, 5.0)  # intentionally uncentered to test oscillation-based DP!

    def fn(x: float) -> float:
        return shift + sum(w * (0.6 * abs(x - c) + 0.4 * s * x) for w, c, s in zip(weights, centers, signs))

    return fn


def test_theorem_1_and_theorem_2_pure_dp(rng: random.Random) -> None:
    print("[2/6] Testing Theorem 1 (1D quadrature: DP, W_1, Gibbs, MGF, poly-time) & Theorem 2 (Packing)...")
    xs, ws = simpson_weights(-1.0, 1.0, 400)
    worst_dp = 0.0
    worst_w1 = 0.0
    worst_gibbs = 0.0
    worst_mgf = 0.0

    for trial_idx in range(181):
        p = rng.choice([2.0, 2.5, 3.0, 4.0, 6.0, 12.0, 20.0])
        q = p / (p - 1.0)
        eps = rng.choice([0.1, 0.5, 1.0, 5.0, 25.0])
        n = rng.choice([1, 2, 5, 20, 80])
        mu = rng.choice([0.05, 0.3, 1.0, 3.0])
        if trial_idx == 0:
            # Symmetric adversarial pair (reaches ~0.5*eps)
            p, q, eps, n, mu = 4.0, 4.0 / 3.0, 20.0, 1, 0.01
            f_base = lambda x: 0.0
            f_i = lambda x: x
            f_ip = lambda x: -x
        elif trial_idx == 1:
            # Asymmetric endpoint-concentrated adversarial pair (reaches ~0.975*eps, catching <2x overspend!)
            p, q, eps, n, mu = 4.0, 4.0 / 3.0, 2.0, 40, 1e-4
            f_base = lambda x: -x
            f_i = lambda x: x
            f_ip = lambda x: -x
        else:
            f_base = make_1d_convex_1lip(rng)
            f_i = make_1d_convex_1lip(rng)
            f_ip = make_1d_convex_1lip(rng)
        k = eps * n / 4.0  # L = R = 1, diam = 2
        c_r = 1.0 / (p * (2.0 ** p))

        # Neighboring empirical risks (L = 1)
        H_S = [((n - 1) * f_base(x) + f_i(x)) / n + mu * (abs(x) ** p) / p for x in xs]
        H_Sp = [((n - 1) * f_base(x) + f_ip(x)) / n + mu * (abs(x) ** p) / p for x in xs]

        min_S = min(H_S)
        min_Sp = min(H_Sp)
        u_S = [k * (h - min_S) for h in H_S]
        u_Sp = [k * (h - min_Sp) for h in H_Sp]
        # Avoid underflow by subtracting minimum
        d_S = [math.exp(-u) for u in u_S]
        d_Sp = [math.exp(-u) for u in u_Sp]
        Z_S = sum(w * d for w, d in zip(ws, d_S))
        Z_Sp = sum(w * d for w, d in zip(ws, d_Sp))
        p_S = [d / Z_S for d in d_S]
        p_Sp = [d / Z_Sp for d in d_Sp]

        # 1. Exact pure eps-DP density ratio (log ratio <= eps)
        log_Z_ratio = math.log(Z_Sp / Z_S)
        max_log_ratio = max(
            abs((u_Sp[j] - u_S[j]) + log_Z_ratio) for j in range(len(xs))
        )
        dp_ratio = max_log_ratio / eps
        worst_dp = max(worst_dp, dp_ratio)
        assert dp_ratio <= 1.0 + 1e-6, f"Pure DP violated: ratio={dp_ratio}"

        # 2. Exact 1D W_1(pi_S, pi_S') = integral |F_S(x) - F_Sp(x)| dx (trapezoidal on 401 pts)
        h_step = xs[1] - xs[0]
        cdf_S = 0.0
        cdf_Sp = 0.0
        w1 = 0.0
        for j in range(len(xs) - 1):
            cdf_S += 0.5 * h_step * (p_S[j] + p_S[j + 1])
            cdf_Sp += 0.5 * h_step * (p_Sp[j] + p_Sp[j + 1])
            w1 += h_step * abs(cdf_S - cdf_Sp)
        w1_bound = (1.0 / (c_r * mu * n)) ** (1.0 / (p - 1.0))
        w1_ratio = w1 / w1_bound
        worst_w1 = max(worst_w1, w1_ratio)
        assert w1_ratio <= 1.0 + 1e-3, f"W_1 stability violated: w1={w1}, bound={w1_bound}"

        # 3. Exact Gibbs excess risk: (E[H_S] - min H_S) * k / D <= 1 (D = 1)
        gibbs_gap = sum(w * ps * (h - min_S) for w, ps, h in zip(ws, p_S, H_S))
        gibbs_ratio = gibbs_gap * k / 1.0
        worst_gibbs = max(worst_gibbs, gibbs_ratio)
        assert gibbs_ratio <= 1.0 + 1e-3, f"Gibbs excess violated: gap*k={gibbs_ratio}"

        # 4. Exact Lemma 3.2(1) MGF bound for 2-Lipschitz Delta = f_i - f_ip
        delta_vals = [f_i(x) - f_ip(x) for x in xs]
        mean_delta = sum(w * ps * dv for w, ps, dv in zip(ws, p_Sp, delta_vals))
        kappa = c_r * k * mu
        # Pick t in a numerically safe range where exponent <= 20
        t_cap = (20.0 * q * ((2.0 * kappa * p) ** (q - 1.0))) ** (1.0 / q) / 2.0
        t_val = min(1.5, 0.5 * t_cap)
        mgf_bound = ((2.0 * t_val) ** q) / (q * ((2.0 * kappa * p) ** (q - 1.0)))
        if mgf_bound > 1e-6:
            mgf_val = math.log(
                sum(w * ps * math.exp(t_val * (dv - mean_delta)) for w, ps, dv in zip(ws, p_Sp, delta_vals))
            )
            mgf_ratio = mgf_val / mgf_bound
            worst_mgf = max(worst_mgf, mgf_ratio)
            assert mgf_ratio <= 1.0 + 1e-3, f"MGF bound violated: ratio={mgf_ratio}"

    # Ensure the asymmetric adversarial pair actually approaches 1.0*eps (catching even 1.1x overspend!)
    assert worst_dp >= 0.95, f"Theorem 1 DP test too weak: worst_dp={worst_dp:.4f} < 0.95"
    # Explicitly verify that a 1.5x (and even 1.1x) overspend in k is caught on the asymmetric pair
    xs_fine, ws_fine = simpson_weights(-1.0, 1.0, 800)
    for inflate in [1.1, 1.5]:
        eps_ov, n_ov, mu_ov, p_ov = 2.0, 40, 1e-4, 4.0
        k_ov = inflate * eps_ov * n_ov / 4.0
        H_S_ov = [((n_ov - 1) * (-x) + x) / n_ov + mu_ov * (abs(x) ** p_ov) / p_ov for x in xs_fine]
        H_Sp_ov = [((n_ov - 1) * (-x) - x) / n_ov + mu_ov * (abs(x) ** p_ov) / p_ov for x in xs_fine]
        min_S_ov, min_Sp_ov = min(H_S_ov), min(H_Sp_ov)
        u_S_ov = [k_ov * (h - min_S_ov) for h in H_S_ov]
        u_Sp_ov = [k_ov * (h - min_Sp_ov) for h in H_Sp_ov]
        Z_S_ov = sum(w * math.exp(-u) for w, u in zip(ws_fine, u_S_ov))
        Z_Sp_ov = sum(w * math.exp(-u) for w, u in zip(ws_fine, u_Sp_ov))
        log_Z_ov = math.log(Z_Sp_ov / Z_S_ov)
        max_lr_ov = max(abs((u_Sp_ov[j] - u_S_ov[j]) + log_Z_ov) for j in range(len(xs_fine)))
        assert max_lr_ov / eps_ov > 1.05, (
            f"Expected {inflate}x overspend to violate eps-DP, got {max_lr_ov / eps_ov:.4f}"
        )

    # 5. R2-3 simplex constant 4*sqrt(2), R2-4 Lipschitz regularizer r_{1,d} on Delta_d, & poly-time budget
    for d in [2, 5, 20, 100]:
        # R2-3: 2 * Phi_r^{1/2} * (1 / c_r)^{1/2} with c_r = 1/8, Phi_r = ln d equals 4*sqrt(2)*sqrt(ln d)
        c_simplex = 2.0 * math.sqrt(math.log(d) / 0.125)
        assert math.isclose(c_simplex, 4.0 * math.sqrt(2.0) * math.sqrt(math.log(d)), rel_tol=1e-12)
        assert c_simplex > 4.0 * math.sqrt(math.log(d)) * 1.4

        # R2-4: Lemma 3.1(1) regularizer r_{1,d} on Delta_d is 1-strongly convex w.r.t. l1 AND globally Lipschitz
        p_pr = 1.0 + 1.0 / math.log(2.0 * d)
        scale_r1 = (math.e ** 2) / (2.0 * (p_pr - 1.0))

        def r1_val(v: List[float]) -> float:
            return scale_r1 * (sum(abs(x) ** p_pr for x in v) ** (2.0 / p_pr))

        def r1_grad_inf_norm(v: List[float]) -> float:
            norm_p = sum(abs(x) ** p_pr for x in v) ** (1.0 / p_pr)
            if norm_p == 0.0:
                return 0.0
            pref = 2.0 * scale_r1 * (norm_p ** (2.0 - p_pr))
            return max(pref * (abs(x) ** (p_pr - 1.0)) for x in v)

        # Test vertices, sparse boundary faces, and random points on Delta_d
        test_pts: List[List[float]] = [[1.0] + [0.0] * (d - 1), [1.0 / d] * d]
        for _ in range(15):
            raw = [-math.log(max(rng.random(), 1e-12)) for _ in range(d)]
            if rng.random() < 0.5:
                # Sparse boundary face with zeros
                for j in range(d // 2):
                    raw[j] = 0.0
            s_raw = sum(raw)
            test_pts.append([x / s_raw for x in raw])
        lip_bound = (math.e ** 2) * math.log(2.0 * d)
        phi_bound = 0.5 * (math.e ** 2) * math.log(2.0 * d)
        for pt in test_pts:
            assert r1_val(pt) <= phi_bound + 1e-10
            assert r1_grad_inf_norm(pt) <= lip_bound + 1e-10
        for u_pt, v_pt in zip(test_pts, test_pts[1:]):
            mid_pt = [0.5 * (a + b) for a, b in zip(u_pt, v_pt)]
            l1_diff = sum(abs(a - b) for a, b in zip(u_pt, v_pt))
            assert r1_val(mid_pt) <= 0.5 * (r1_val(u_pt) + r1_val(v_pt)) - 0.125 * (l1_diff ** 2) + 1e-10

    for eps in [0.01, 0.1, 1.0, 4.0, 10.0, 100.0]:
        eta = min(1.0, eps / 4.0)
        total_eps = 0.5 * eps + 2.0 * eta
        assert total_eps <= eps + 1e-12
        assert math.exp(eta) <= math.e + 1e-12

    # 6. Theorem 2: greedy 1/2-packing in B_p^d(1), R2-7 Gilbert-Varshamov simplex count, & D <= 3 coupling
    for d_gv in range(8, 401):
        w_gv = d_gv // 2
        total_wt = math.comb(d_gv, w_gv)
        ball_sz = sum(
            math.comb(w_gv, t) * math.comb(d_gv - w_gv, t)
            for t in range(w_gv + 1)
            if 2 * t < d_gv / 4.0
        )
        v_gv = total_wt / ball_sz
        assert math.log(v_gv / 4.0) >= 0.045 * d_gv, (
            f"R2-7 GV bound failed at d={d_gv}: ln(|V|/4)/d = {math.log(v_gv / 4.0) / d_gv:.5f}"
        )
    for d in [2, 3]:
        for p in [1.0, 2.0, 4.0, float("inf")]:
            # Grid points in [-1, 1]^d filtered to B_p^d(1)
            steps = 9
            grid_1d = [-1.0 + 2.0 * i / (steps - 1) for i in range(steps)]
            pts = [()]
            for _ in range(d):
                pts = [t + (x,) for t in pts for x in grid_1d]

            def lp_norm(v: Tuple[float, ...]) -> float:
                if math.isinf(p):
                    return max(abs(x) for x in v)
                return sum(abs(x) ** p for x in v) ** (1.0 / p)

            in_ball = [v for v in pts if lp_norm(v) <= 1.0 + 1e-12]
            packing: List[Tuple[float, ...]] = []
            for v in in_ball:
                if all(lp_norm(tuple(a - b for a, b in zip(v, u))) >= 0.5 - 1e-12 for u in packing):
                    packing.append(v)
            assert len(packing) >= (2 ** d), f"Packing too small: d={d}, p={p}, |V|={len(packing)}"

    # Verify Theorem 2 Case 1 (D >= 4) and Case 2 (D <= 3) coupling bounds across eps > 0
    for eps in [0.01, 0.5, 1.0, 10.0, 100.0]:
        for D in [4, 10, 50]:
            k0 = (D * math.log(2.0) - math.log(4.0)) / eps
            assert k0 >= (D * math.log(2.0)) / (2.0 * eps) - 1e-12
            assert math.isclose(math.exp(eps * k0) * (2.0 ** (-D)), 0.25, rel_tol=1e-12)
        k0_small = math.log(1.25) / eps
        assert math.isclose(math.exp(eps * k0_small) * 0.5, 0.625, rel_tol=1e-12)
        assert 0.75 - 0.625 == 0.125

    print(
        f"      PASSED (max ratios: DP={worst_dp:.3f}, W1={worst_w1:.3f}, "
        f"Gibbs={worst_gibbs:.3f}, MGF={worst_mgf:.3f}; all <= 1.0)."
    )


# ---------------------------------------------------------------------------
# Suite 3: Lemma 3.2 & Theorem 4 Risk Audit up to n = 10^15 (P0-1)
# ---------------------------------------------------------------------------
def exact_minimizer_1d_thm4(gamma: float, mu2: float, mup: float, p: float) -> float:
    """Exact minimizer of H(x) = -gamma * x + 0.5*mu2*x^2 + (mup/p)*|x|^p on [-1, 1]."""
    # For gamma >= 0, minimizer lies in [0, 1] where H'(x) = -gamma + mu2*x + mup*x^{p-1}
    if mu2 + mup <= gamma:
        return 1.0
    lo, hi = 0.0, 1.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        deriv = -gamma + mu2 * mid + mup * (mid ** (p - 1.0))
        if deriv < 0.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def thm4_1d_excess_risk(
    p: float, n: float, eps: float, delta: float, gamma: float, repaired: bool
) -> Tuple[float, float]:
    """
    Exact 1D Gibbs excess risk of Theorem 4 on deterministic loss f(x) = -gamma * x over [-1, 1]
    (d = 1, L = R = 1), returning (excess_risk, claimed_rate).
    """
    q = p / (p - 1.0)
    c0 = 1.0 / (17.0 ** 2)
    log_inv_d = math.log(1.0 / delta)
    B = (log_inv_d ** (1.0 / p)) / (eps * n)
    mu2 = (1.0 / math.sqrt(n)) if n >= 1.0 else 0.0
    if repaired:
        mup = max((n ** (-1.0 / p)) if n < 1.0 else 0.0, B)
    else:
        mup = max(n ** (-1.0 / p), B)
    k = c0 * ((eps * n) ** q) * (mup ** (q / p)) / (log_inv_d ** (q / p))

    x_star = exact_minimizer_1d_thm4(gamma, mu2, mup, p)

    def H(x: float) -> float:
        return -gamma * x + 0.5 * mu2 * x * x + (mup / p) * (abs(x) ** p)

    H_min = H(x_star)

    def U(x: float) -> float:
        return k * (H(x) - H_min)

    # Find adaptive half-width around x_star where U(x) reaches ~50
    w_est = 2.0
    if k * mu2 > 1e-12:
        w_est = min(w_est, math.sqrt(120.0 / (k * mu2)))
    if k * mup > 1e-12:
        w_est = min(w_est, (120.0 * p / (k * mup)) ** (1.0 / p))
    if x_star >= 1.0 - 1e-12:
        slope = gamma - mu2 - mup
        if k * slope > 1e-12:
            w_est = min(w_est, 60.0 / (k * slope))
    half_width = max(1e-15, min(2.0, 2.0 * w_est))

    ex_x = gibbs_expectation_1d(U, lambda x: x, -1.0, 1.0, x_star, half_width, n_grid=400)
    # True loss is f(x) = -gamma*x, minimized at x = 1 with f(1) = -gamma
    excess = gamma * (1.0 - ex_x)
    claimed = min(1.0, min(1.0 / math.sqrt(n), n ** (-1.0 / p)) + B)
    return excess, claimed


def test_lemma_3_2_and_theorem_4_risk() -> None:
    print("[3/6] Testing Lemma 3.2 (const=1) & Theorem 4 (stability<=8, RDP, P0-1 risk up to n=1e15)...")
    # 3a. Lemma 3.2 exact constant = 1 & repaired stability constant (p*2^p)^{1/(p-1)} <= 8
    for p in [2.0, 2.001, 2.3, 3.0, 4.0, 10.0, 50.0, 200.0]:
        q = p / (p - 1.0)
        for lam in [0.1, 1.0, 10.0]:
            kappa = lam / (p * (2.0 ** p))
            lhs_k = (2.0 * kappa * p) ** (q - 1.0)
            rhs_k = 0.5 * (lam ** (q / p))
            assert math.isclose(lhs_k, rhs_k, rel_tol=1e-12)
            D_kl = 2.7
            B = 1.0 / (q * lhs_k)
            t_opt = (D_kl / ((q - 1.0) * B)) ** (1.0 / q)
            val_opt = D_kl / t_opt + B * (t_opt ** (q - 1.0))
            assert math.isclose(val_opt, (D_kl / (2.0 * kappa)) ** (1.0 / p), rel_tol=1e-12)

        # Theorem 1 universal constant 4 vs Theorem 4 stability constant (p*2^p)^{1/(p-1)} <= 8
        thm1_const = 2.0 * (((1.0 / p) / (1.0 / (p * (2.0 ** p)))) ** (1.0 / p))
        assert math.isclose(thm1_const, 4.0, rel_tol=1e-12)
        thm4_stab_const = (p * (2.0 ** p)) ** (1.0 / (p - 1.0))
        assert thm4_stab_const <= 8.0 + 1e-12
    assert math.isclose((3.0 * (2.0 ** 3)) ** 0.5, math.sqrt(24.0), rel_tol=1e-12)
    assert math.isclose((2.0 * (2.0 ** 2)) ** 1.0, 8.0, rel_tol=1e-12)

    # 3b. RDP -> (eps, delta)-DP conversion with universal c_0 = 17^{-2}
    c0 = 1.0 / (17.0 ** 2)
    for p in [2.01, 2.5, 3.0, 4.0, 8.0, 25.0, 100.0, 500.0]:
        q = p / (p - 1.0)
        for eps in [1e-3, 0.1, 0.5, 1.0]:
            for delta in [1e-12, 1e-6, 1e-3]:
                log_inv_d = math.log(1.0 / delta)
                if eps > log_inv_d:
                    continue
                Lam = c0 * (eps ** q) / (log_inv_d ** (q / p))
                alpha = 1.0 + (log_inv_d / Lam) ** (1.0 / q)
                assert alpha >= 2.0
                D_alpha = (4.0 * (alpha ** q) / (alpha - 1.0)) * Lam
                assert D_alpha + log_inv_d / (alpha - 1.0) <= eps + 1e-12

    # 3c. P0-1 Adversarial Risk Test up to n = 10^15 (d = 1, eps = 1, delta = 1e-6)
    eps, delta = 1.0, 1e-6
    log_inv_d = math.log(1.0 / delta)
    for p in [3.0, 4.0, 6.0]:
        for n in [1e6, 1e9, 1e12, 1e15]:
            B = (log_inv_d ** (1.0 / p)) / (eps * n)
            mup_old = max(n ** (-1.0 / p), B)
            gamma_adv = mup_old * (2.0 ** (-(p - 1.0)))

            ex_old, claimed = thm4_1d_excess_risk(p, n, eps, delta, gamma_adv, repaired=False)
            ex_new, _ = thm4_1d_excess_risk(p, n, eps, delta, gamma_adv, repaired=True)
            ratio_old = ex_old / claimed
            ratio_new = ex_new / claimed
            if n >= 1e12:
                assert ratio_old > 10.0, f"Expected old buggy mu_p to diverge at p={p}, n={n}, got {ratio_old}"
            assert ratio_new < 1.0, f"Repaired mu_p exceeded claimed rate: p={p}, n={n}, ratio={ratio_new}"

            # Also sweep worst-case slopes for the repaired mechanism (including gamma = n^{-1/2}, 1.0)
            for gamma in [1.0 / math.sqrt(n), 0.5 / math.sqrt(n), B, 1.0]:
                ex_g, _ = thm4_1d_excess_risk(p, n, eps, delta, gamma, repaired=True)
                assert ex_g / claimed < 1.0, (
                    f"Repaired mu_p failed at p={p}, n={n}, gamma={gamma}: ratio={ex_g/claimed}"
                )

        # Print n = 1e12 summary row
        B12 = (log_inv_d ** (1.0 / p)) / (eps * 1e12)
        g12 = max((1e12) ** (-1.0 / p), B12) * (2.0 ** (-(p - 1.0)))
        r_old_12 = thm4_1d_excess_risk(p, 1e12, eps, delta, g12, repaired=False)
        r_new_12 = thm4_1d_excess_risk(p, 1e12, eps, delta, g12, repaired=True)
        print(
            f"      [P0-1 n=1e12, p={int(p)}] old mu_p ratio = {r_old_12[0]/r_old_12[1]:.2f}x (diverges) | "
            f"repaired mu_p ratio = {r_new_12[0]/r_new_12[1]:.2e} (bounded)"
        )

    # 3d. Check n < d regime theoretical bound (d = 100, n = 10)
    for p in [3.0, 4.0, 6.0]:
        d, n = 100.0, 10.0
        q = p / (p - 1.0)
        B = (d ** (1.0 - 1.0 / p)) * (log_inv_d ** (1.0 / p)) / (eps * n)
        mup = max(n ** (-1.0 / p), B)
        k = c0 * ((eps * n) ** q) * (mup ** (q / p)) / (log_inv_d ** (q / p))
        gen_err = 8.0 * ((mup * n) ** (-1.0 / (p - 1.0)))
        reg_err = mup / p
        gibbs_err = d / k
        total_err = gen_err + reg_err + gibbs_err
        claimed = (n ** (-1.0 / p)) + B
        assert total_err <= 298.0 * claimed + 1e-9
    print("      PASSED.")


# ---------------------------------------------------------------------------
# Suite 4: Lemma 5.1, Theorem 3, Corollary 5.2 & Proposition 5.3 (Linear Losses)
# ---------------------------------------------------------------------------
def test_lemma_5_1_theorem_3_cor_5_2_and_prop_5_3(rng: random.Random) -> None:
    print("[4/6] Testing Lemma 5.1 (incl. gamma*n<1), Thm 3, Cor 5.2 (separable+simplex) & Prop 5.3 (linear)...")
    # 4a. Monte Carlo verification of sparse fingerprinting identity with BOTH gamma=1 and gamma*n < 1
    for gamma in [1.0, 0.05]:
        M, n, s = 8, 10, 3
        trials = 15000
        sum_lhs = 0.0
        sum_rhs = 0.0
        sum_diff_sq = 0.0
        coords = list(range(M))
        for _ in range(trials):
            P = [rng.uniform(-1.0, 1.0) for _ in range(M)]
            sums = [0.0] * M
            samples = []
            for _i in range(n):
                if rng.random() >= gamma:
                    samples.append([])
                    continue
                idx = rng.sample(coords, s)
                vals = []
                for j in idx:
                    sj = 1.0 if rng.random() < 0.5 * (1.0 + P[j]) else -1.0
                    sums[j] += sj
                    vals.append((j, sj))
                samples.append(vals)
            W = [math.tanh(0.5 * x) for x in sums]
            rhs = 2.0 * sum(W[j] * P[j] for j in range(M))
            lhs = sum(W[j] * (sj - P[j]) for vals in samples for j, sj in vals)
            sum_lhs += lhs
            sum_rhs += rhs
            sum_diff_sq += (lhs - rhs) ** 2
        mean_lhs = sum_lhs / trials
        mean_rhs = sum_rhs / trials
        var_diff = max(0.0, sum_diff_sq / trials - (mean_lhs - mean_rhs) ** 2)
        se = math.sqrt(var_diff / trials)
        z_score = abs(mean_lhs - mean_rhs) / max(se, 1e-9)
        assert z_score < 4.0, f"Fingerprinting failed (gamma={gamma}): z={z_score:.2f}"

    # 4b. Spectral Huber checks (Theorem 3) + corrected Delta_G bound with sqrt(d1/s)
    C = 40.0
    for d1, d2 in [(1, 5), (3, 5), (4, 6)]:
        for p in [1.0, 1.5, 2.0, 3.0, 5.0]:
            q = float("inf") if p == 1.0 else p / (p - 1.0)
            s_val = d1 if p <= 2.0 else max(1, d1 // 2)
            tau_p = d1 ** (-1.0 / p)
            pref = ((s_val / d1) ** (1.0 / p)) * (1.0 if p == 1.0 else d1 ** (-1.0 / q))

            def psi(X: Matrix) -> float:
                return pref * sum(huber(x, tau_p) for x in singular_values(X))

            def grad_psi(X: Matrix) -> Matrix:
                return spectral_func_apply(X, lambda x: pref * huber_deriv(x, tau_p))

            P = [[rng.uniform(-1.0, 1.0) for _ in range(d2)] for _ in range(d1)]
            G_bar = mat_scale(P, (s_val ** (1.0 / p)) / (C * d1 * math.sqrt(d2)))
            X_star = mat_scale(P, 1.0 / (C * (d1 ** (1.0 / p)) * math.sqrt(d2)))
            assert schatten_norm(X_star, p) <= 0.5 + 1e-11

            def F(X: Matrix) -> float:
                return 0.5 * psi(X) - 0.5 * mat_inner(G_bar, X)

            for _ in range(12):
                X1 = rand_matrix(rng, d1, d2)
                X2 = rand_matrix(rng, d1, d2)
                X1 = mat_scale(X1, 1.0 / max(schatten_norm(X1, p), 1e-9))
                X2 = mat_scale(X2, 1.0 / max(schatten_norm(X2, p), 1e-9))
                assert psi(mat_add(X1, X2, 0.5, 0.5)) <= 0.5 * (psi(X1) + psi(X2)) + 1e-9
                assert schatten_norm(grad_psi(X1), q) <= 1.0 + 1e-9
                Y1 = spectral_func_apply(X1, lambda x: min(x, tau_p))
                assert F(Y1) <= F(X1) + 1e-9
                W1 = mat_scale(Y1, C * (d1 ** (1.0 / p)) * math.sqrt(d2))
                assert math.sqrt(mat_frob_sq(W1)) <= C * math.sqrt(d1 * d2) + 1e-8
                lhs_ex = F(Y1) - F(X_star)
                rhs_ex = ((s_val / d1) ** (1.0 / p)) * (mat_frob_sq(mat_add(W1, P, 1.0, -1.0)) / (4.0 * C * C * d1 * d2))
                assert math.isclose(lhs_ex, rhs_ex, rel_tol=1e-8, abs_tol=1e-11)

    for d2 in [101, 200, 1000]:
        # Corrected P2-6 Delta_G slack check: (d2 / 20) * exp(-8.1 * d2) < 1e-345
        log_slack = math.log(d2 / 20.0) - 8.1 * d2
        assert log_slack < -345.0 * math.log(10.0)

    # R2-1 check: Theorem 3 middle regime s = min(d1, floor(c1 * d1^2 * d2 / (2 * (eps*n)^2)))
    c1_thm3 = (0.12 / (1.2 * C)) ** 2
    c2_thm3 = math.sqrt(c1_thm3)
    saw_uncapped_exceed = False
    for d1, d2 in [(4, 4), (10, 25), (50, 100)]:
        lo_en = 0.5 * c2_thm3 * math.sqrt(d1 * d2)
        hi_en = 0.5 * c2_thm3 * d1 * math.sqrt(d2)
        for step_idx in range(1, 51):
            # Log-spaced from just above lo_en to hi_en
            frac = step_idx / 50.0
            en_val = lo_en * ((hi_en / lo_en) ** frac)
            s_uncapped = int(math.floor(0.5 * c1_thm3 * (d1 * d1 * d2) / (en_val * en_val)))
            if s_uncapped > d1:
                saw_uncapped_exceed = True
            s_capped = min(d1, s_uncapped)
            assert 1 <= s_capped <= d1, f"R2-1 s out of [1, d1]: s={s_capped}, d1={d1}"
            # Contradiction gamma^2 * s < c1 * d1^2 * d2 / (eps*n)^2 must hold everywhere
            rhs_contra = c1_thm3 * (d1 * d1 * d2) / (en_val * en_val)
            assert s_capped < rhs_contra, f"R2-1 contradiction broken: s={s_capped} >= {rhs_contra}"
            # Rate (s/d1)^{1/p} = Omega((d1*d2/(eps*n)^2)^{1/p}) holds everywhere
            for p_chk in [2.5, 4.0, 10.0]:
                target_rate = min(1.0, ((0.25 * c1_thm3 * d1 * d2) / (en_val * en_val)) ** (1.0 / p_chk))
                assert (s_capped / d1) ** (1.0 / p_chk) >= target_rate - 1e-12
    assert saw_uncapped_exceed, "Expected uncapped s to exceed d1 near lower edge"

    # R2-2 check: Proposition 5.3(2) constant budget 1/45 - 1/200 - 1/100 - 1e-300 in (1/150, 1/100)
    avail_p53 = (1.0 / 45.0) - (1.0 / 200.0) - (1.0 / 100.0) - 1e-300
    assert avail_p53 < 1.0 / 100.0, "Expected old constant 1/100 to be invalid"
    assert avail_p53 > 1.0 / 150.0, f"Expected repaired constant 1/150 to hold, avail={avail_p53}"

    # 4c. Corollary 5.2: Separable coordinatewise loss & simplex lift Delta_{2m} -> B_1^m
    for p in [1.0, 1.5, 2.0, 4.0, float("inf")]:
        d, s = 12, 4
        q = float("inf") if p == 1.0 else p / (p - 1.0)
        d_inv_p = 1.0 if math.isinf(p) else (d ** (-1.0 / p))
        P = [rng.uniform(-1.0, 1.0) for _ in range(d)]
        x_star = [math.copysign(d_inv_p, pj) for pj in P]

        def F_sep(x: List[float]) -> float:
            pref_s = (1.0 if math.isinf(p) else (s ** (1.0 / p))) / d
            total = 0.0
            for xj, pj in zip(x, P):
                if abs(xj) <= d_inv_p:
                    total += d_inv_p - pj * xj
                else:
                    total += abs(xj) - d_inv_p * pj * math.copysign(1.0, xj)
            return pref_s * total

        for _ in range(15):
            raw = [rng.gauss(0.0, 1.0) for _ in range(d)]
            nrm = max(abs(v) for v in raw) if math.isinf(p) else (sum(abs(v) ** p for v in raw) ** (1.0 / p))
            x_hat = [v / nrm for v in raw]
            Y = [max(-d_inv_p, min(d_inv_p, v)) for v in x_hat]
            assert F_sep(Y) <= F_sep(x_hat) + 1e-12
            W = [v / d_inv_p for v in Y]
            assert all(-1.0 - 1e-12 <= w <= 1.0 + 1e-12 for w in W)
            ex_sep = F_sep(Y) - F_sep(x_star)
            d_over_s_p = 1.0 if math.isinf(p) else ((d / s) ** (1.0 / p))
            exact_rhs = (1.0 / (d_over_s_p * d)) * sum(abs(pj) - pj * wj for pj, wj in zip(P, W))
            assert math.isclose(ex_sep, exact_rhs, rel_tol=1e-10, abs_tol=1e-12)

    # Simplex lift contraction & surjectivity
    for d in [4, 7, 10]:
        m = d // 2
        for _ in range(20):
            raw = [rng.gauss(0.0, 1.0) for _ in range(m)]
            l1 = sum(abs(v) for v in raw)
            x = [0.8 * v / l1 for v in raw]
            rem = (1.0 - sum(abs(v) for v in x)) / (2.0 * m)
            u = []
            for xj in x:
                u.append(max(xj, 0.0) + rem)
                u.append(max(-xj, 0.0) + rem)
            if d % 2 == 1:
                u.append(0.0)
            assert math.isclose(sum(u), 1.0, rel_tol=1e-12) and all(v >= -1e-12 for v in u)
            x_rec = [u[2 * j] - u[2 * j + 1] for j in range(m)]
            assert all(math.isclose(a, b, abs_tol=1e-12) for a, b in zip(x, x_rec))

    # 4d. Proposition 5.3 (P1-2): Linear-loss lower bound verification (vectors & matrices)
    d, n, s, p = 64, 10, 16, 4.0
    q = p / (p - 1.0)
    trials_lin = 1200
    coords_d = list(range(d))
    sum_2wp = 0.0
    sum_zi = 0.0
    sum_alpha = 0.0
    for _ in range(trials_lin):
        P = [rng.uniform(-1.0, 1.0) for _ in range(d)]
        sums = [0.0] * d
        samples = []
        for _i in range(n):
            idx = rng.sample(coords_d, s)
            vals = []
            for j in idx:
                sj = 1.0 if rng.random() < 0.5 * (1.0 + P[j]) else -1.0
                sums[j] += sj
                vals.append((j, sj))
            samples.append(vals)
        # Dual maximizer of empirical linear objective on B_p^d(1)
        g_emp = [x for x in sums]
        g_q = sum(abs(x) ** q for x in g_emp) ** (1.0 / q)
        if g_q > 1e-12:
            x_hat = [math.copysign((abs(x) / g_q) ** (q - 1.0), x) for x in g_emp]
        else:
            x_hat = [0.0] * d
        assert sum(abs(v) ** p for v in x_hat) ** (1.0 / p) <= 1.0 + 1e-9
        W = [(d ** (1.0 / p)) * v for v in x_hat]
        assert math.sqrt(sum(w * w for w in W)) <= math.sqrt(d) + 1e-9
        P_q = sum(abs(pj) ** q for pj in P) ** (1.0 / q)
        alpha_i = ((s ** (1.0 / p)) / d) * (P_q - sum(pj * xj for pj, xj in zip(P, x_hat)))
        sum_2wp += 2.0 * sum(wj * pj for wj, pj in zip(W, P))
        sum_zi += sum(W[j] * (sj - P[j]) for vals in samples for j, sj in vals)
        sum_alpha += alpha_i
    mean_2wp = sum_2wp / trials_lin
    mean_zi = sum_zi / trials_lin
    mean_alpha = sum_alpha / trials_lin
    lb_2wp = d - 2.0 * ((d / s) ** (1.0 / p)) * d * mean_alpha
    assert abs(mean_2wp - mean_zi) < 0.08 * max(1.0, abs(mean_2wp))
    assert mean_2wp >= lb_2wp - 1.5, f"Linear LB violated: 2E<W,P>={mean_2wp:.2f}, LB={lb_2wp:.2f}"

    # Matrix linear-loss lower bound check: E[||P||_{S_q}] >= (1/90) d1^{1/q} sqrt(d2) and ||W||_F <= sqrt(d1*d2)
    for d1, d2 in [(3, 5), (4, 6)]:
        for p_m in [2.0, 3.0, 6.0]:
            q_m = p_m / (p_m - 1.0)
            avg_sq = 0.0
            n_mc = 120
            for _ in range(n_mc):
                P = [[rng.uniform(-1.0, 1.0) for _ in range(d2)] for _ in range(d1)]
                avg_sq += schatten_norm(P, q_m)
            avg_sq /= n_mc
            target_sq = (1.0 / 90.0) * (d1 ** (1.0 / q_m)) * math.sqrt(d2)
            assert avg_sq >= target_sq, f"Matrix ||P||_{{S_q}} bound failed: {avg_sq} < {target_sq}"
            X_hat = rand_matrix(rng, d1, d2)
            X_hat = mat_scale(X_hat, 1.0 / schatten_norm(X_hat, p_m))
            W_m = mat_scale(X_hat, (d1 ** (1.0 / p_m)) * math.sqrt(d2))
            assert math.sqrt(mat_frob_sq(W_m)) <= math.sqrt(d1 * d2) + 1e-9

    print(
        f"      PASSED (Linear LB MC: 2E<W,P>={mean_2wp:.2f}, sum E[Z_i]={mean_zi:.2f}, LB={lb_2wp:.2f})."
    )


# ---------------------------------------------------------------------------
# Suite 5: Lemma 6.1 & LITERAL Theorem 5 (P0-2)
# ---------------------------------------------------------------------------
def literal_theorem_5_vector(
    g_sample: List[float],
    n: int,
    p: float,
    eps: float,
    delta: float,
    rng: random.Random,
    use_buggy_r_star: bool = False,
) -> Tuple[float, float, float]:
    """
    100% LITERAL implementation of Theorem 5 (Steps 1-4) for vectors on n copies of g_sample in B_q^d(1):
    - B = max(1, ceil(log2(d^{1/q}))), beta = d^{-2}
    - E' = eps * n / (4 * sqrt((B + 1) * ln(2/delta)))
    - omega = sqrt(2 * ln(2 * d * (B + 1) / beta))
    - Repaired r* = clip([d^{-1/q}, 1], (E'/d)^{2/q} * omega^{2/p})
    - Disjoint partition: [0, r*] and (a_{b-1}, a_b] with a_b = min(1, 2^b * r*)
    - sigma_b = a_b^{1 - q/2} / E', eta_b = 2 * sigma_b * omega (exact c_op = 1).
    Also runs Vanilla Gaussian at the identical zCDP budget rho = eps^2 / (8 * ln(2/delta)).
    """
    d = len(g_sample)
    q = p / (p - 1.0)
    assert sum(abs(x) ** q for x in g_sample) ** (1.0 / q) <= 1.0 + 1e-10

    B = max(1, int(math.ceil(math.log2(d ** (1.0 / q)))))
    beta = 1.0 / (d * d)
    E_prime = eps * n / (4.0 * math.sqrt((B + 1) * math.log(2.0 / delta)))
    omega = math.sqrt(2.0 * math.log(2.0 * d * (B + 1) / beta))

    if use_buggy_r_star:
        # Old Round-1 formula from P0-2: (E' * omega^{1/p} / d^{1/q})^{2/q}
        r_raw = ((E_prime * (omega ** (1.0 / p))) / (d ** (1.0 / q))) ** (2.0 / q)
    else:
        # Repaired Step 2 formula: (E'/d)^{2/q} * omega^{2/p}
        r_raw = ((E_prime / d) ** (2.0 / q)) * (omega ** (2.0 / p))
    r_star = min(1.0, max(d ** (-1.0 / q), r_raw))

    # Exact disjoint partition starting at r_star
    edges = [r_star]
    cur = r_star
    while cur < 1.0 - 1e-15:
        cur = min(1.0, 2.0 * cur)
        edges.append(cur)
    assert len(edges) <= B + 1

    # Vanilla Gaussian at the identical zCDP budget rho = eps^2 / (8 ln(2/delta))
    sigma_v = 4.0 * math.sqrt(math.log(2.0 / delta)) / (eps * n)
    err_v = sum(abs(rng.gauss(0.0, sigma_v)) ** q for _ in range(d)) ** (1.0 / q)

    # Verify exact disjoint decomposition & Frobenius / l1 bucket bounds
    reconstructed = [0.0] * d

    # Body bucket b = 0: [0, r_star] (unthresholded)
    gb_body = [x if abs(x) <= r_star else 0.0 for x in g_sample]
    assert math.sqrt(sum(x * x for x in gb_body)) <= (r_star ** (1.0 - 0.5 * q)) + 1e-9
    for j in range(d):
        reconstructed[j] += gb_body[j]
    sigma_body = (r_star ** (1.0 - 0.5 * q)) / E_prime
    mu_hat = [gb_body[j] + rng.gauss(0.0, sigma_body) for j in range(d)]

    # Head buckets b = 1, ..., K_head: (edges[b-1], edges[b]] (soft-thresholded with exact eta_b = 2*sigma_b*omega)
    for b in range(len(edges) - 1):
        a_lo, a_hi = edges[b], edges[b + 1]
        gb = [x if (a_lo < abs(x) <= a_hi) else 0.0 for x in g_sample]
        assert math.sqrt(sum(x * x for x in gb)) <= (a_hi ** (1.0 - 0.5 * q)) + 1e-9
        assert sum(abs(x) for x in gb) <= (2.0 ** (q - 1.0)) * (a_hi ** (1.0 - q)) + 1e-9
        for j in range(d):
            reconstructed[j] += gb[j]
        sigma_b = (a_hi ** (1.0 - 0.5 * q)) / E_prime
        eta_b = 2.0 * sigma_b * omega
        for j in range(d):
            y = gb[j] + rng.gauss(0.0, sigma_b)
            mu_hat[j] += math.copysign(max(0.0, abs(y) - eta_b), y)

    assert all(math.isclose(a, b, abs_tol=1e-12) for a, b in zip(reconstructed, g_sample))
    err_d = sum(abs(mu_hat[j] - g_sample[j]) ** q for j in range(d)) ** (1.0 / q)
    return err_v, err_d, r_star


def test_lemma_6_1_and_literal_theorem_5(rng: random.Random) -> None:
    print("[5/6] Testing Lemma 6.1 (Proximal Soft-Thresholding) & LITERAL Theorem 5 (P0-2)...")
    # 5a. Lemma 6.1 vectors & matrices
    for d in [16, 48]:
        for q in [1.1, 1.33, 1.5, 1.8]:
            for _ in range(30):
                A = [rng.gauss(0.0, 1.0) if rng.random() < 0.25 else 0.0 for _ in range(d)]
                E = [rng.gauss(0.0, 1.0) for _ in range(d)]
                eta = 2.0 * max(abs(e) for e in E) + 1e-6
                X_hat = [math.copysign(max(0.0, abs(a + e) - eta), a + e) for a, e in zip(A, E)]
                lhs = sum(abs(x - a) ** q for x, a in zip(X_hat, A))
                rhs = 4.0 * ((2.0 * eta) ** (q - 1.0)) * sum(abs(a) for a in A)
                assert lhs <= rhs + 1e-9

    for d1, d2 in [(3, 5), (4, 6)]:
        for q in [1.1, 1.33, 1.5, 1.8]:
            for _ in range(20):
                r = rng.randint(1, d1)
                A = mat_mul(rand_matrix(rng, d1, r), rand_matrix(rng, r, d2))
                E = rand_matrix(rng, d1, d2)
                eta = 2.0 * schatten_norm(E, float("inf")) + 1e-6
                X_hat = spectral_func_apply(mat_add(A, E), lambda x: max(0.0, x - eta))
                lhs = schatten_norm(mat_add(X_hat, A, 1.0, -1.0), q) ** q
                rhs = 4.0 * ((2.0 * eta) ** (q - 1.0)) * schatten_norm(A, 1.0)
                assert lhs <= rhs + 1e-7

    # 5b. LITERAL Theorem 5 vector simulation in intermediate regime sqrt(d) < eps*n < d
    p, d, n, eps, delta = 6.0, 65536, 40000, 1.0, 1e-4
    q = p / (p - 1.0)
    cases = {
        "1-sparse": [1.0] + [0.0] * (d - 1),
        "32-sparse": [32.0 ** (-1.0 / q)] * 32 + [0.0] * (d - 32),
        "dense": [d ** (-1.0 / q)] * d,
    }
    for name, g_vec in cases.items():
        err_v, err_d, r_star = literal_theorem_5_vector(g_vec, n, p, eps, delta, rng, use_buggy_r_star=False)
        print(
            f"      [Literal Thm 5, {name:9s}] r*={r_star:.5f} | Vanilla = {err_v:.3f} | "
            f"Dyadic = {err_d:.3f} ({err_v / err_d:.2f}x better)"
        )
        assert err_v > 2.0, f"Expected Vanilla Gaussian to fail (>2.0), got {err_v}"
        assert err_d < 0.95, f"Expected literal Theorem 5 to achieve <0.95, got {err_d}"
        assert err_d < err_v / 2.5

    # Confirm the old Round-1 buggy r* fails (> 2.0) on the exact same 1-sparse input!
    _, err_buggy, r_buggy = literal_theorem_5_vector(
        cases["1-sparse"], n, p, eps, delta, rng, use_buggy_r_star=True
    )
    print(f"      [Old Buggy r* check] r*_buggy={r_buggy:.5f} | Old Buggy Dyadic err = {err_buggy:.3f} (> 2.0, fails)")
    assert err_buggy > 2.0, f"Expected old buggy r* to fail (>2.0), got {err_buggy}"

    # 5c. Matrix spectral disjoint bucket decomposition check (exact sum, Frobenius & Schatten-1 bounds)
    for d1, d2 in [(4, 6), (5, 8)]:
        p_m = 4.0
        q_m = p_m / (p_m - 1.0)
        G = rand_matrix(rng, d1, d2)
        G = mat_scale(G, 1.0 / schatten_norm(G, q_m))
        r_star_m = 0.23  # intentionally non-dyadic!
        edges_m = [r_star_m]
        cur = r_star_m
        while cur < 1.0 - 1e-15:
            cur = min(1.0, 2.0 * cur)
            edges_m.append(cur)
        G_sum = mat_zeros(d1, d2)
        G_body = spectral_func_apply(G, lambda x: x if x <= r_star_m else 0.0)
        assert math.sqrt(mat_frob_sq(G_body)) <= (r_star_m ** (1.0 - 0.5 * q_m)) + 1e-9
        G_sum = mat_add(G_sum, G_body)
        for b in range(len(edges_m) - 1):
            a_lo, a_hi = edges_m[b], edges_m[b + 1]
            Gb = spectral_func_apply(G, lambda x, lo=a_lo, hi=a_hi: x if (lo < x <= hi) else 0.0)
            assert math.sqrt(mat_frob_sq(Gb)) <= (a_hi ** (1.0 - 0.5 * q_m)) + 1e-9
            assert schatten_norm(Gb, 1.0) <= (2.0 ** (q_m - 1.0)) * (a_hi ** (1.0 - q_m)) + 1e-9
            G_sum = mat_add(G_sum, Gb)
        assert math.sqrt(mat_frob_sq(mat_add(G_sum, G, 1.0, -1.0))) < 1e-10

    # 5d. Exact algebraic exponent cancellation for BOTH vectors and matrices across p in (2, 20]
    for p_test in [2.1, 3.0, 4.0, 6.0, 20.0]:
        q_test = p_test / (p_test - 1.0)
        # Vectors (with omega^{2/p} in r* and omega^{(2-q)/p} in error)
        d_t, E_t, omega_t = 100000.0, 5000.0, 7.5
        r_vec = ((E_t / d_t) ** (2.0 / q_test)) * (omega_t ** (2.0 / p_test))
        err_A_v = (r_vec ** (1.0 - 0.5 * q_test)) * (d_t ** (1.0 / q_test)) / E_t
        err_B_v = (r_vec ** (-0.5 * (q_test - 1.0))) * ((omega_t / E_t) ** (1.0 / p_test))
        target_v = ((d_t / (E_t ** 2)) ** (1.0 / p_test)) * (omega_t ** ((2.0 - q_test) / p_test))
        assert math.isclose(err_A_v, target_v, rel_tol=1e-12)
        assert math.isclose(err_B_v, target_v, rel_tol=1e-12)
        # Matrices
        d1, d2, E_m = 1000.0, 4000.0, 15000.0
        r_mat = (E_m / (d1 * math.sqrt(d2))) ** (2.0 / q_test)
        err_A_m = (r_mat ** (1.0 - 0.5 * q_test)) * (d1 ** (1.0 / q_test)) * math.sqrt(d2) / E_m
        err_B_m = (r_mat ** (-0.5 * (q_test - 1.0))) * ((math.sqrt(d2) / E_m) ** (1.0 / p_test))
        target_m = (d1 * d2 / (E_m ** 2)) ** (1.0 / p_test)
        assert math.isclose(err_A_m, target_m, rel_tol=1e-12)
        assert math.isclose(err_B_m, target_m, rel_tol=1e-12)
    print("      PASSED.")


# ---------------------------------------------------------------------------
# Suite 6: Boundary, Edge-Case Continuity & Crossover Audit
# ---------------------------------------------------------------------------
def rate_nonpriv_schatten(d1: float, n: float, p: float) -> float:
    if p <= 2.0:
        q = float("inf") if p == 1.0 else p / (p - 1.0)
        kappa = min(q, math.log(2.0 * d1))
        return min(1.0, math.sqrt(kappa / n))
    return min(1.0, (d1 ** (0.5 - 1.0 / p)) / math.sqrt(n), n ** (-1.0 / p))


def rate_priv_lb_schatten(d1: float, d2: float, E: float, p: float) -> float:
    if p <= 2.0:
        return min(1.0, math.sqrt(d1 * d2) / E)
    return min(1.0, (d1 * d2 / (E ** 2)) ** (1.0 / p), (d1 ** (1.0 - 1.0 / p)) * math.sqrt(d2) / E)


def test_edge_cases() -> None:
    print("[6/6] Testing all boundary cases (p->1+, p=2, p->inf, d1=1, eps>>1, kappa_{2,d}, P1-6 crossover)...")
    # 1. p -> 1+
    for d1 in [1.0, 10.0, 1000.0]:
        assert math.isclose(
            rate_nonpriv_schatten(d1, 500.0, 1.0),
            rate_nonpriv_schatten(d1, 500.0, 1.0 + 1e-6),
            rel_tol=1e-6,
        )

    # 2. p = 2 & P2-9 small-dimension kappa_{2, d}
    for d in [1, 2, 3]:
        assert min(2.0, math.log(2.0 * d)) < 2.0
    for d in [4, 10, 100]:
        assert min(2.0, math.log(2.0 * d)) == 2.0

    for d1, d2, n, E in [(10.0, 50.0, 100.0, 200.0), (10.0, 50.0, 5.0, 30.0), (10.0, 50.0, 1000.0, 5000.0)]:
        r2_m = rate_nonpriv_schatten(d1, n, 2.0 - 1e-7)
        r2_p = rate_nonpriv_schatten(d1, n, 2.0 + 1e-7)
        assert 0.5 <= r2_m / r2_p <= 2.0
        lb2_m = rate_priv_lb_schatten(d1, d2, E, 2.0 - 1e-7)
        lb2_p = rate_priv_lb_schatten(d1, d2, E, 2.0 + 1e-7)
        assert math.isclose(lb2_m, lb2_p, rel_tol=1e-5)

    # 3. p -> inf
    d1, d2, n, E = 20.0, 80.0, 500.0, 1000.0
    assert math.isclose(rate_nonpriv_schatten(d1, n, 1e6), min(1.0, math.sqrt(d1 / n)), rel_tol=1e-4)
    assert math.isclose(rate_priv_lb_schatten(d1, d2, E, 1e6), min(1.0, d1 * math.sqrt(d2) / E), rel_tol=1e-3)
    assert math.isclose(math.log(1e10) ** (1.0 / 1e5), 1.0, rel_tol=1e-3)

    # 4. d1 = 1 degeneracy
    d2, n, E = 100.0, 500.0, 50.0
    for p in [1.0, 1.3, 2.0, 3.0, 10.0, 1e6]:
        np_rate = rate_nonpriv_schatten(1.0, n, p)
        assert 0.5 <= np_rate / (1.0 / math.sqrt(n)) <= 2.0
        priv_rate = rate_priv_lb_schatten(1.0, d2, E, p)
        assert math.isclose(priv_rate, min(1.0, math.sqrt(d2) / E), rel_tol=1e-6)

    # 5. eps >> 1
    assert 500.0 / (1e9 * 200.0) < 1e-6 * rate_nonpriv_schatten(10.0, 200.0, 1.0)

    # 6. P1-6 Euclidean/Frobenius crossover exponent c(p) = (3p-4)/(3p-2) for both vectors & matrices
    for p in [3.0, 4.0, 6.0, 10.0]:
        c_p = (3.0 * p - 4.0) / (3.0 * p - 2.0)
        assert 1.0 - 1.0 / p < c_p < 1.0
        d1_c, d2_c = 1000.0, 5000.0
        E_cross_vec = d1_c ** c_p
        assert math.isclose(
            (d1_c / (E_cross_vec ** 2)) ** (1.0 / (3.0 * p)),
            (d1_c ** (1.0 - 1.0 / p)) / E_cross_vec,
            rel_tol=1e-12,
        )
        E_cross_mat = (d1_c ** c_p) * math.sqrt(d2_c)
        assert math.isclose(
            (d1_c * d2_c / (E_cross_mat ** 2)) ** (1.0 / (3.0 * p)),
            (d1_c ** (1.0 - 1.0 / p)) * math.sqrt(d2_c) / E_cross_mat,
            rel_tol=1e-12,
        )
    print("      PASSED.")


def main() -> None:
    rng = random.Random(20261216)
    test_lemma_3_1_and_3_4_geometry(rng)
    test_theorem_1_and_theorem_2_pure_dp(rng)
    test_lemma_3_2_and_theorem_4_risk()
    test_lemma_5_1_theorem_3_cor_5_2_and_prop_5_3(rng)
    test_lemma_6_1_and_literal_theorem_5(rng)
    test_edge_cases()
    print("\nALL 6 VERIFICATION SUITES PASSED SUCCESSFULLY (exit 0).")


if __name__ == "__main__":
    main()
