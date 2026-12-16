#!/usr/bin/env python3
"""
Verification suite for Theoretical DP Open Problem #31:
Exact Constant-Factor Optimality in Continual Counting
(Non-Linear Mechanisms vs. Matrix Factorization (1/pi) ln T + O(1)).

Pure Python standard library (zero external dependencies).
Genuinely tests:
  - Prop 1: exact SVD of P_T, O(1) constants, (ln T)/(2*pi*T) nuclear-norm remainder,
             and finite-T normalized square-root norms confirming +o(1) is required
  - Lemma 1: random multivariate distributions (including singular covariances)
  - Lemma 2: zCDP & GDP constants, Taylor expansions, strict monotonicity of C_zCDP*(y)/y,
             concavity proof of rho-zCDP for binary RR, and exact attainment
  - Lemma 3: joint convexity, explicit L, R construction, and variational norm property
  - Theorems 1, 2, 3, 2B, & Lemma 4: brute-force random finite-output mechanisms on {0,1}^2,
             {0,1}^3, {0,1}^4 (unpadded Theorem 2B(2) average RMSE), {0..2}^2, {0..4}^2
             with exact KL, Parseval, nuclear/gamma_F/gamma_2 duals, and I_N < 4*pi^2/N^2
  - Theorem 2 edge cases: large-C plain RR (T=3,10,100 at rho=40; T=1000 at rho=120),
             small-C (T=100, C=0.05), and intermediate regime 4*ln(T)/T <= C <= 4*ln(T)
  - Corollary 1 & Prop 2: uniform ln(mu*T)/(pi*mu) law across mu = T^{-a} (a=0.25,0.5,0.75),
             closed exact (1/2pi) ln ln(mu*T) separation for BOTH average RMSE and MaxRMSE
             (including mu*T = (ln T)^2), and large-mu vs mu <= sqrt(ln(mu*T)) boundary
  - Theorem 4: non-tautological simulation/quadrature of H_T g*(x+Z), H_T RR(x),
             discrete Gaussian ratio -> 2 on Z^T (zCDP), and rounded Gaussian -> 8/pi (GDP)
  - Prop 3: distribution-free bound on P_T^{1/2} verified on continuous Laplace (T=4000)
             and discrete dyadic Laplace (T=7) i.i.d. noise
  - Prop 4: pure-DP crossovers (Arkhipov-Kalinin 1.052 ln T, k=19 signed-digit tree
             1.831 ln T, binary tree 14.818 ln T) vs 0.7019 Gaussian LOWER bound, plus
             exact integer-height k=19 tree RMSE at T=2^20 (h=5, RMSE=67.75) and T=19^40
  - Prop 5 & 6: log-correlated covariance, repaired GREM intermediate Jensen inequality
             on every affine hull segment, and Proposition 6 tail barrier on non-Gaussian
             (Laplace & logistic) noise
"""

from functools import lru_cache
import math
import random

GAMMA_EM = 0.5772156649015328606


# ---------------------------------------------------------------------------
# Pure-Python linear algebra helpers (symmetric Jacobi eigendecomposition)
# ---------------------------------------------------------------------------

def mat_mul(A, B):
    m, k, n = len(A), len(B), len(B[0])
    return [[sum(A[i][p] * B[p][j] for p in range(k)) for j in range(n)] for i in range(m)]


def mat_T(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def jacobi_eigh(S, max_iter=200, tol=1e-13):
    """Symmetric eigendecomposition S = Q diag(evals) Q^T via Jacobi rotations."""
    n = len(S)
    A = [row[:] for row in S]
    Q = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(max_iter * max(1, n * n)):
        p, q, max_off = 0, 1 if n > 1 else 0, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(A[i][j])
                if v > max_off:
                    max_off, p, q = v, i, j
        if max_off < tol or n <= 1:
            break
        diff = A[q][q] - A[p][p]
        if abs(A[p][q]) < tol * abs(diff):
            t = A[p][q] / diff
        else:
            phi = diff / (2.0 * A[p][q])
            t = 1.0 / (abs(phi) + math.sqrt(phi * phi + 1.0))
            if phi < 0.0:
                t = -t
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        tau = s / (1.0 + c)
        apq = A[p][q]
        A[p][p] -= t * apq
        A[q][q] += t * apq
        A[p][q] = A[q][p] = 0.0
        for r in range(n):
            if r != p and r != q:
                arp, arq = A[r][p], A[r][q]
                A[r][p] = A[p][r] = arp - s * (arq + tau * arp)
                A[r][q] = A[q][r] = arq + s * (arp - tau * arq)
        for r in range(n):
            qrp, qrq = Q[r][p], Q[r][q]
            Q[r][p] = qrp - s * (qrq + tau * qrp)
            Q[r][q] = qrq + s * (qrp - tau * qrq)
    evals = [A[i][i] for i in range(n)]
    return evals, Q


def sym_pinv_quad(S, b, eig_tol=1e-10):
    """Compute b^T S^+ b and check b in range(S) for PSD matrix S."""
    evals, Q = jacobi_eigh(S)
    n = len(b)
    quad = 0.0
    null_proj_sq = 0.0
    max_ev = max(max(evals), 1.0)
    for k in range(n):
        proj = sum(Q[i][k] * b[i] for i in range(n))
        if evals[k] > eig_tol * max_ev:
            quad += (proj * proj) / evals[k]
        else:
            null_proj_sq += proj * proj
    return quad, math.sqrt(null_proj_sq)


def sym_sqrt_and_pinv_sqrt(S, eig_tol=1e-11):
    """Return S^{1/2} and (S^+)^{1/2} for PSD matrix S."""
    evals, Q = jacobi_eigh(S)
    n = len(S)
    max_ev = max(max(evals), 1.0)
    sq = [[0.0] * n for _ in range(n)]
    psq = [[0.0] * n for _ in range(n)]
    for k in range(n):
        ev = evals[k]
        if ev > eig_tol * max_ev:
            rs = math.sqrt(ev)
            rps = 1.0 / rs
            for i in range(n):
                qik = Q[i][k]
                for j in range(n):
                    qjk = Q[j][k]
                    sq[i][j] += rs * qik * qjk
                    psq[i][j] += rps * qik * qjk
    return sq, psq


def nuclear_norm(B):
    """Compute ||B||_* = sum sigma_i(B) via eigenvalues of B^T B (or B B^T)."""
    m, n = len(B), len(B[0])
    if m <= n:
        G = mat_mul(B, mat_T(B))
    else:
        G = mat_mul(mat_T(B), B)
    evals, _ = jacobi_eigh(G)
    return sum(math.sqrt(max(ev, 0.0)) for ev in evals)


def gamma_F_dual_lb(B, rng, samples=80):
    """
    Certified lower bound (tight approximation) on gamma_F(B) via exact dual:
    gamma_F(B) = max_{d in Delta_T} (1/sqrt(m)) ||B diag(sqrt(d))||_*.
    Always <= exact gamma_F(B).
    """
    m, T = len(B), len(B[0])
    inv_sqrt_m = 1.0 / math.sqrt(m)
    best = 0.0
    # Start with uniform weights + Dirichlet random weights + coordinate refinement
    candidates = [[1.0 / T] * T]
    for _ in range(samples):
        g = [-math.log(max(rng.random(), 1e-12)) for _ in range(T)]
        s = sum(g)
        candidates.append([x / s for x in g])
    for d in candidates:
        sd = [math.sqrt(x) for x in d]
        Bs = [[B[i][j] * sd[j] for j in range(T)] for i in range(m)]
        val = inv_sqrt_m * nuclear_norm(Bs)
        if val > best:
            best = val
    return best


def gamma_2_dual_lb(B, rng, samples=80):
    """
    Certified lower bound on gamma_2(B) via exact dual:
    gamma_2(B) = max_{p in Delta_m, q in Delta_T} ||diag(sqrt(p)) B diag(sqrt(q))||_*.
    Always <= exact gamma_2(B).
    """
    m, T = len(B), len(B[0])
    best = 0.0
    pairs = [([1.0 / m] * m, [1.0 / T] * T)]
    for _ in range(samples):
        gp = [-math.log(max(rng.random(), 1e-12)) for _ in range(m)]
        gq = [-math.log(max(rng.random(), 1e-12)) for _ in range(T)]
        sp, sq = sum(gp), sum(gq)
        pairs.append(([x / sp for x in gp], [x / sq for x in gq]))
    for p, q in pairs:
        sp = [math.sqrt(x) for x in p]
        sq = [math.sqrt(x) for x in q]
        Bs = [[sp[i] * B[i][j] * sq[j] for j in range(T)] for i in range(m)]
        val = nuclear_norm(Bs)
        if val > best:
            best = val
    return best


# ---------------------------------------------------------------------------
# Quadrature & privacy constants
# ---------------------------------------------------------------------------

def quad_gauss(f, n=4000, limit=12.0):
    """High-precision Simpson quadrature for E_{W ~ N(0,1)}[f(W)]."""
    h = 2.0 * limit / n
    inv_sqrt2pi = 1.0 / math.sqrt(2.0 * math.pi)
    total = 0.0
    for i in range(n + 1):
        w = -limit + i * h
        wt = 1.0 if (i == 0 or i == n) else (4.0 if i % 2 == 1 else 2.0)
        total += wt * f(w) * math.exp(-0.5 * w * w) * inv_sqrt2pi
    return total * h / 3.0


def norm_cdf(x):
    return 0.5 * math.erfc(-x / math.sqrt(2.0))


def solve_x_star_zcdp(rho):
    """Solve x * tanh(x) = rho / 2 for x > 0 via bisection (stable for arbitrarily large rho)."""
    if rho <= 0.0:
        return 0.0
    target = 0.5 * rho
    lo, hi = 0.0, max(1.0, target + 2.0)
    while hi * math.tanh(hi) < target:
        hi *= 2.0
    for _ in range(120):
        mid = 0.5 * (lo + hi)
        if mid * math.tanh(mid) < target:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def solve_h_star_zcdp(rho):
    x = solve_x_star_zcdp(rho)
    t = math.tanh(x)
    return t * t


def c_zcdp_star(rho):
    if rho <= 0.0:
        return 0.0
    x = solve_x_star_zcdp(rho)
    s = math.sinh(x)
    return 4.0 * s * s


def h_gdp(mu):
    val = quad_gauss(lambda w: 1.0 / math.cosh(0.5 * mu * w))
    return 1.0 - math.exp(-mu * mu / 8.0) * val


def c_gdp_star(mu):
    h = h_gdp(mu)
    return 4.0 * h / (1.0 - h)


# ---------------------------------------------------------------------------
# Test 1: Proposition 1 (Exact SVD, O(1) constants, and (ln T)/(2 pi T) remainder)
# ---------------------------------------------------------------------------

def test_proposition_1():
    print("=== Test 1: Proposition 1 (Exact SVD, O(1) Constants, & (ln T)/(2 pi T) Remainder) ===")
    for T in [8, 16]:
        for k in range(1, T + 1):
            lam = 4.0 * (math.sin((2 * k - 1) * math.pi / (2 * (2 * T + 1))) ** 2)
            u = [
                math.sqrt(2.0 / (T + 0.5))
                * math.sin((2 * k - 1) * t * math.pi / (2 * T + 1))
                for t in range(1, T + 1)
            ]
            assert abs(sum(x * x for x in u) - 1.0) < 1e-12
            max_res = 0.0
            for i in range(T):
                diag = 1.0 if i == T - 1 else 2.0
                au_i = diag * u[i] - (u[i - 1] if i > 0 else 0.0) - (u[i + 1] if i < T - 1 else 0.0)
                max_res = max(max_res, abs(au_i - lam * u[i]))
            assert max_res < 1e-12
        frob_sq_svd = sum(
            1.0 / (4.0 * (math.sin((2 * k - 1) * math.pi / (2 * (2 * T + 1))) ** 2))
            for k in range(1, T + 1)
        )
        assert abs(frob_sq_svd - T * (T + 1) / 2.0) < 1e-9

    c_nuc_theo = (GAMMA_EM + math.log(16.0 / math.pi)) / math.pi
    c_gf_theo = (GAMMA_EM + 4.0 * math.log(2.0) - 0.5) / math.pi
    c_g2_theo = (GAMMA_EM + 4.0 * math.log(2.0)) / math.pi

    # Verify (ln T)/(2 pi T) + O(1/T) nuclear-norm remainder across T = 10^3, 10^4, 10^5
    c_o1_vals = []
    for T in [1000, 10000, 100000]:
        nuc_avg = sum(
            1.0 / (2.0 * math.sin((2 * k - 1) * math.pi / (2 * (2 * T + 1))))
            for k in range(1, T + 1)
        ) / T
        err = nuc_avg - (math.log(T) / math.pi + c_nuc_theo)
        t_err = T * err
        rem = t_err - math.log(T) / (2.0 * math.pi)
        c_o1_vals.append(rem)
        print(f"  T={T:6d}: T*(nuc_err) = {t_err:.5f}, T*(nuc_err) - ln(T)/(2pi) = {rem:.5f}")
    # The O(1/T) residual after subtracting (ln T)/(2 pi T) stabilizes to a constant!
    assert abs(c_o1_vals[2] - c_o1_vals[1]) < 1e-3
    assert abs(c_o1_vals[1] - c_o1_vals[0]) < 1e-2

    T = 50000
    r_sq = [1.0] * T
    r_cur = 1.0
    for k in range(1, T):
        r_cur *= (2 * k - 1) / (2.0 * k)
        r_sq[k] = r_cur * r_cur
    g2_sqrt = sum(r_sq)
    frob_avg_sq = sum((1.0 - k / T) * r_sq[k] for k in range(T))
    gf_sqrt = math.sqrt(frob_avg_sq * g2_sqrt)
    asymp = math.log(T) / math.pi
    assert abs((g2_sqrt - asymp) - c_g2_theo) < 1e-4
    assert abs((gf_sqrt - asymp) - c_gf_theo) < 5e-3

    # Verify finite-T normalized square-root (2509.14334) exceeds 0.748/0.846 -> +o(1) is essential (R2-P1-3)
    for Tn in [2, 16, 64]:
        # R = P_T^{1/2} D^{-1} (unit-norm columns), L = P_T D P_T^{-1/2}
        # First column of P_T^{-1/2} is q_k = (-1)^k * (1/2 choose k) = -r_k / (2k - 1) for k >= 1, q_0 = 1
        r_n = [1.0] * Tn
        q_n = [1.0] * Tn
        for k in range(1, Tn):
            r_n[k] = r_n[k - 1] * (2 * k - 1) / (2.0 * k)
            q_n[k] = -r_n[k] / (2 * k - 1)
        # Column norms d_j = sqrt(sum_{k=0}^{Tn-1-j} r_k^2)
        pref_r2 = [0.0] * (Tn + 1)
        for k in range(Tn):
            pref_r2[k + 1] = pref_r2[k] + r_n[k] * r_n[k]
        d_col = [math.sqrt(pref_r2[Tn - j]) for j in range(Tn)]
        # L[i][j] = sum_{l=j}^{i} d_col[l] * q_n[l - j] for i >= j
        frob_sq = 0.0
        max_row_sq = 0.0
        for i in range(Tn):
            row_sq = 0.0
            for j in range(i + 1):
                val = sum(d_col[l] * q_n[l - j] for l in range(j, i + 1))
                row_sq += val * val
            frob_sq += row_sq
            max_row_sq = max(max_row_sq, row_sq)
        gf_nsr_off = math.sqrt(frob_sq / Tn) - math.log(Tn) / math.pi
        g2_nsr_off = math.sqrt(max_row_sq) - math.log(Tn) / math.pi
        assert gf_nsr_off > 0.748 and g2_nsr_off > 0.846
        if Tn == 2:
            assert abs(gf_nsr_off - 0.9265) < 1e-3 and abs(g2_nsr_off - 0.9549) < 1e-3
    print("  [PASS] Proposition 1 verified (including (ln T)/(2 pi T) remainder & NSR +o(1)).\n")


# ---------------------------------------------------------------------------
# Test 2: Lemmas 1, 2, and 3 (Genuine tests including singular covariances)
# ---------------------------------------------------------------------------

def test_lemmas_1_2_3():
    print("=== Test 2: Lemmas 1, 2, & 3 (Multivariate Le Cam, Privacy Constants, Joint Convexity) ===")
    rng = random.Random(2026)

    # 2a. Lemma 1: random discrete pairs (P, Q) on R^m, including rank-deficient covariances
    max_ratio_full = 0.0
    max_ratio_sing = 0.0
    for trial in range(400):
        m = rng.choice([2, 3, 4])
        K = rng.choice([2, 4, 6])
        singular = (trial >= 250)
        # Support points in R^m (project onto a lower-dim subspace for singular trials)
        if singular:
            rank = m - 1
            basis = [[rng.gauss(0.0, 1.0) for _ in range(rank)] for _ in range(m)]
            pts = []
            for _ in range(K):
                coeff = [rng.gauss(0.0, 1.0) for _ in range(rank)]
                pts.append([sum(basis[i][r] * coeff[r] for r in range(rank)) for i in range(m)])
        else:
            pts = [[rng.gauss(0.0, 1.0) for _ in range(m)] for _ in range(K)]

        raw_p = [rng.random() + 0.05 for _ in range(K)]
        raw_q = [rng.random() + 0.05 for _ in range(K)]
        sp, sq = sum(raw_p), sum(raw_q)
        p = [x / sp for x in raw_p]
        q = [x / sq for x in raw_q]

        h = 0.5 * sum(((q[k] - p[k]) ** 2) / (q[k] + p[k]) for k in range(K))
        mu_p = [sum(p[k] * pts[k][i] for k in range(K)) for i in range(m)]
        mu_q = [sum(q[k] * pts[k][i] for k in range(K)) for i in range(m)]
        delta = [mu_q[i] - mu_p[i] for i in range(m)]
        Sigma_avg = [[0.0] * m for _ in range(m)]
        for i in range(m):
            for j in range(m):
                cp = sum(p[k] * (pts[k][i] - mu_p[i]) * (pts[k][j] - mu_p[j]) for k in range(K))
                cq = sum(q[k] * (pts[k][i] - mu_q[i]) * (pts[k][j] - mu_q[j]) for k in range(K))
                Sigma_avg[i][j] = 0.5 * (cp + cq)

        quad, null_norm = sym_pinv_quad(Sigma_avg, delta)
        bound = 4.0 * h / (1.0 - h)
        assert null_norm < 1e-9, f"delta not in range(Sigma_avg): {null_norm}"
        assert quad <= bound + 1e-9, f"Lemma 1 violated: {quad} > {bound}"
        ratio = quad / bound if bound > 1e-12 else 0.0
        if singular:
            max_ratio_sing = max(max_ratio_sing, ratio)
        else:
            max_ratio_full = max(max_ratio_full, ratio)
    print(f"  Lemma 1 (400 random pairs): max ratio full-rank={max_ratio_full:.7f}, singular={max_ratio_sing:.7f} (<= 1.0)")

    # 2b. Lemma 2: zCDP Taylor, strict monotonicity of C*(y)/y, RR zCDP concavity, GDP Taylor & attainment
    for rho in [1e-3, 5e-3, 1e-2]:
        coeff = (c_zcdp_star(rho) - 2.0 * rho) / (rho * rho)
        assert abs(coeff - 2.0 / 3.0) < 5e-3
    # Strict monotonicity of C_zCDP*(y)/y = sinh(2x)/x
    prev_ratio = 2.0
    for y in [1e-4, 1e-2, 0.1, 0.5, 1.0, 2.0, 5.0]:
        x = solve_x_star_zcdp(y)
        r1 = c_zcdp_star(y) / y
        r2 = math.sinh(2.0 * x) / x
        assert abs(r1 - r2) < 1e-10
        assert r1 > prev_ratio
        prev_ratio = r1

    # Verify binary RR satisfies rho-zCDP via D_alpha/alpha <= rho AND matches concavity identity
    for rho in [0.05, 0.2, 1.0, 2.0, 4.0]:
        x = solve_x_star_zcdp(rho)
        delta = math.tanh(x)
        p, q = 0.5 * (1.0 - delta), 0.5 * (1.0 + delta)
        for alpha in [1.001, 1.1, 1.5, 2.0, 5.0, 20.0]:
            d_alpha = math.log((p ** alpha) * (q ** (1 - alpha)) + (q ** alpha) * (p ** (1 - alpha))) / (alpha - 1.0)
            u = (2.0 * alpha - 1.0) ** 2
            secant = 4.0 * (math.log(math.cosh(x * math.sqrt(u))) - math.log(math.cosh(x))) / (u - 1.0)
            assert abs(d_alpha / alpha - secant) < 1e-11
            assert d_alpha / alpha <= rho + 1e-11
        assert abs(1.0 / (p * q / (delta * delta)) - c_zcdp_star(rho)) < 1e-10

    # Verify P1-10 practical leading-constant figures
    assert abs(math.sqrt(c_gdp_star(1.0)) - 1.01265) < 1e-4
    assert abs(math.sqrt(c_zcdp_star(0.5) / 1.0) - 1.09164) < 1e-4
    assert abs(math.sqrt(c_zcdp_star(0.1) / 0.2) - 1.01698) < 1e-4

    # GDP Taylor & post-processed Gaussian attainment
    coeff_gdp = (c_gdp_star(0.05) - 0.05 ** 2) / (0.05 ** 6)
    assert abs(coeff_gdp - 1.0 / 24.0) < 2e-4
    for mu in [0.1, 0.5, 1.0, 2.0, 4.0]:
        h = h_gdp(mu)
        e0 = quad_gauss(lambda u: 0.5 + math.tanh(0.5 * mu * (u - 0.5 * mu)) / (2.0 * h))
        e1 = quad_gauss(lambda u: 0.5 + math.tanh(0.5 * mu * (u + 0.5 * mu)) / (2.0 * h))
        v0 = quad_gauss(lambda u: (0.5 + math.tanh(0.5 * mu * (u - 0.5 * mu)) / (2.0 * h)) ** 2) - e0 * e0
        assert abs(e0) < 1e-10 and abs(e1 - 1.0) < 1e-10
        assert abs(1.0 / v0 - c_gdp_star(mu)) < 1e-9

    # 2c. Lemma 3: random averaged (b_{j,w}, Sigma_{j,w}) pairs -> explicit L, R & gamma_F, gamma_2
    for _ in range(30):
        m, T, W = 3, 3, 4
        C = 1.5
        # Create W random PSD covariances with common average Sigma_bar
        Sigmas = []
        for _ in range(W):
            G = [[rng.gauss(0.0, 1.0) for _ in range(m)] for _ in range(m)]
            S = mat_mul(G, mat_T(G))
            for i in range(m):
                S[i][i] += 0.2
            Sigmas.append(S)
        Sigma_bar = [[sum(Sigmas[w][i][j] for w in range(W)) / W for j in range(m)] for i in range(m)]
        # For each column j and state w, draw b_{j,w} = sqrt(C) * Sigma_{w}^{1/2} u_{j,w} with ||u|| <= 1
        B = [[0.0] * T for _ in range(m)]
        for j in range(T):
            for w in range(W):
                sq, _ = sym_sqrt_and_pinv_sqrt(Sigmas[w])
                u = [rng.gauss(0.0, 1.0) for _ in range(m)]
                unorm = math.sqrt(sum(x * x for x in u))
                scale = math.sqrt(C) * rng.random() / unorm
                u = [x * scale for x in u]
                b_jw = [sum(sq[i][r] * u[r] for r in range(m)) for i in range(m)]
                for i in range(m):
                    B[i][j] += b_jw[i] / W
        # Explicit Lemma 3 factorization L = sqrt(C) Sigma_bar^{1/2}, R = (1/sqrt(C)) (Sigma_bar^+)^{1/2} B
        sq_bar, psq_bar = sym_sqrt_and_pinv_sqrt(Sigma_bar)
        L = [[math.sqrt(C) * sq_bar[i][j] for j in range(m)] for i in range(m)]
        R = mat_mul([[psq_bar[i][k] / math.sqrt(C) for k in range(m)] for i in range(m)], B)
        LR = mat_mul(L, R)
        max_rec_err = max(abs(LR[i][j] - B[i][j]) for i in range(m) for j in range(T))
        assert max_rec_err < 1e-9
        r_col_norms_sq = [sum(R[i][j] ** 2 for i in range(m)) for j in range(T)]
        assert max(r_col_norms_sq) <= 1.0 + 1e-9
        gf_lb = gamma_F_dual_lb(B, rng, samples=40)
        g2_lb = gamma_2_dual_lb(B, rng, samples=40)
        tr_avg = sum(Sigma_bar[i][i] for i in range(m)) / m
        max_diag = max(Sigma_bar[i][i] for i in range(m))
        assert tr_avg >= (gf_lb ** 2) / C - 1e-8
        assert max_diag >= (g2_lb ** 2) / C - 1e-8
    print("  [PASS] Lemmas 1, 2, & 3 genuinely verified.\n")


# ---------------------------------------------------------------------------
# Test 3: Brute-force finite-output mechanisms for Theorems 1, 2, 3, & Lemma 4
# ---------------------------------------------------------------------------

def sym_kl_discrete(p, q):
    return 0.5 * sum((p[k] - q[k]) * math.log(p[k] / q[k]) for k in range(len(p)))


def test_brute_force_theorems_1_2_3_and_lemma_4():
    print("=== Test 3: Brute-Force Finite-Output Mechanisms (Theorems 1, 2, 3, Parseval, & Lemma 4) ===")
    rng = random.Random(3131)

    # 3a. Binary hypercube {0,1}^T (T=2, 3): test Parseval, Theorem 1 (unbiased), & Theorem 2 (biased)
    for T in [2, 3]:
        P_mat = [[1.0 if i >= j else 0.0 for j in range(T)] for i in range(T)]
        inputs = [tuple((mask >> j) & 1 for j in range(T)) for mask in range(1 << T)]
        idx_of = {x: i for i, x in enumerate(inputs)}
        num_in = len(inputs)
        sv = [1.0 / (2.0 * math.sin((2 * k - 1) * math.pi / (2 * (2 * T + 1)))) for k in range(1, T + 1)]

        max_ratio_t2_full = 0.0
        max_ratio_t2_param = 0.0
        max_ratio_t1_gf = 0.0
        max_ratio_t1_g2 = 0.0

        for trial in range(40):
            K_out = 5
            # Random conditional distributions P(y | x) with smooth dependence on x
            logits = [[rng.gauss(0.0, 0.8) for _ in range(K_out)] for _ in range(num_in)]
            probs = []
            for i in range(num_in):
                exps = [math.exp(v) for v in logits[i]]
                s = sum(exps)
                probs.append([e / s for e in exps])
            # Exact worst-case symmetric KL over all adjacent pairs
            rho = 0.0
            for x in inputs:
                i = idx_of[x]
                for j in range(T):
                    if x[j] == 0:
                        x2 = x[:j] + (1,) + x[j + 1:]
                        rho = max(rho, sym_kl_discrete(probs[i], probs[idx_of[x2]]))
            C = c_zcdp_star(rho)

            # Use Bayes-optimal decoder on half the trials (stress-tests near tightness ~0.99)
            # and random distorted decoder on the other half
            if trial % 2 == 0:
                dec = [[0.0] * T for _ in range(K_out)]
                for k in range(K_out):
                    pk_sum = sum(probs[idx][k] for idx in range(num_in))
                    for t in range(T):
                        dec[k][t] = sum(
                            probs[idx][k] * sum(P_mat[t][j] * inputs[idx][j] for j in range(T))
                            for idx in range(num_in)
                        ) / max(pk_sum, 1e-15)
            else:
                dec = [[rng.gauss(0.0, 1.5) for _ in range(T)] for _ in range(K_out)]
            mus = []
            covs = []
            mse_list = []
            for idx, x in enumerate(inputs):
                px = [sum(P_mat[t][j] * x[j] for j in range(T)) for t in range(T)]
                mu_x = [sum(probs[idx][k] * dec[k][t] for k in range(K_out)) for t in range(T)]
                mus.append(mu_x)
                cov_x = [
                    [
                        sum(probs[idx][k] * (dec[k][a] - mu_x[a]) * (dec[k][b] - mu_x[b]) for k in range(K_out))
                        for b in range(T)
                    ]
                    for a in range(T)
                ]
                covs.append(cov_x)
                mse_x = sum(
                    probs[idx][k] * sum((dec[k][t] - px[t]) ** 2 for t in range(T))
                    for k in range(K_out)
                ) / T
                mse_list.append(mse_x)

            avg_mse = sum(mse_list) / num_in
            # Compute average-derivative matrix B
            B = [[0.0] * T for _ in range(T)]
            for j in range(T):
                for x in inputs:
                    if x[j] == 0:
                        x1 = x[:j] + (1,) + x[j + 1:]
                        for t in range(T):
                            B[t][j] += (mus[idx_of[x1]][t] - mus[idx_of[x]][t]) / (num_in // 2)
            # Check Parseval bias^2 lower bound directly
            bias_sq_avg = sum(
                sum((mus[idx][t] - sum(P_mat[t][j] * x[j] for j in range(T))) ** 2 for t in range(T))
                for idx, x in enumerate(inputs)
            ) / (num_in * T)
            frob_diff_sq = sum((B[t][j] - P_mat[t][j]) ** 2 for t in range(T) for j in range(T))
            assert bias_sq_avg >= frob_diff_sq / (4.0 * T) - 1e-12

            # Check full bias+variance bound & Theorem 2 parametric bound
            gf_B = gamma_F_dual_lb(B, rng, samples=30)
            full_lb = frob_diff_sq / (4.0 * T) + (gf_B ** 2) / C
            assert avg_mse >= full_lb - 1e-9, f"Full MSE bound failed: {avg_mse} < {full_lb}"
            max_ratio_t2_full = max(max_ratio_t2_full, full_lb / avg_mse)
            for K in range(1, T + 1):
                sb_K = sum(sv[:K]) / T
                p_lb = (sb_K ** 2) / (C + 4.0 * K / T)
                assert avg_mse >= p_lb - 1e-9
                max_ratio_t2_param = max(max_ratio_t2_param, p_lb / avg_mse)

            # Unbiased check (Theorem 1): build an unbiased mechanism via debiasing M_unb(x) = M(x) - mu(x) + P_T x
            # Note: debiasing shifts the distribution differently per x, so instead build an actual unbiased
            # mechanism by adding exact mean-zero noise scaled to achieve E[Y|x] = P_T x:
            # Take two-point unbiased coordinatewise perturbations P(x_j) with common support (or linear post-proc of RR)
            eps_j = [rng.uniform(0.15, 0.8) for _ in range(T)]
            # Independent coordinatewise binary RR with flip prob p_j = (1 - delta_j)/2, then apply P_T
            deltas = [math.tanh(e) for e in eps_j]
            rho_unb = max(2.0 * e * math.tanh(e) for e in eps_j)
            C_unb = c_zcdp_star(rho_unb)
            # Exact variance of unbiased P_T * RR(x): Cov = P_T diag(v_j) P_T^T where v_j = (1-d_j^2)/(4 d_j^2)
            v_j = [(1.0 - d * d) / (4.0 * d * d) for d in deltas]
            cov_unb = [
                [sum(P_mat[a][j] * v_j[j] * P_mat[b][j] for j in range(T)) for b in range(T)]
                for a in range(T)
            ]
            mse_unb = sum(cov_unb[t][t] for t in range(T)) / T
            maxmse_unb = max(cov_unb[t][t] for t in range(T))
            gf_P = gamma_F_dual_lb(P_mat, rng, samples=40)
            g2_P = gamma_2_dual_lb(P_mat, rng, samples=40)
            assert mse_unb >= (gf_P ** 2) / C_unb - 1e-9
            assert maxmse_unb >= (g2_P ** 2) / C_unb - 1e-9
            max_ratio_t1_gf = max(max_ratio_t1_gf, ((gf_P ** 2) / C_unb) / mse_unb)
            max_ratio_t1_g2 = max(max_ratio_t1_g2, ((g2_P ** 2) / C_unb) / maxmse_unb)

        print(
            f"  {{0,1}}^{T} (40 trials): max LB/actual: T1(gF)={max_ratio_t1_gf:.4f}, "
            f"T1(g2)={max_ratio_t1_g2:.4f}, T2(full)={max_ratio_t2_full:.4f}, T2(param)={max_ratio_t2_param:.4f}"
        )

    # 3b. Theorem 3 (Binomial embedding on {0,1,2}^2) & Lemma 4 (smooth sine-squared prior on {0..N}^2)
    # First check Lemma 4(1) exact Fisher information bound I_N < 16 sin^2(pi/(2N)) <= 4 pi^2 / N^2
    for N in [2, 3, 4, 8, 10, 100, 1000]:
        w = [(2.0 / N) * (math.sin(math.pi * (s + 0.5) / N) ** 2) for s in range(N)]
        assert abs(sum(w) - 1.0) < 1e-12
        pi_N = [0.5 * ((w[s - 1] if s > 0 else 0.0) + (w[s] if s < N else 0.0)) for s in range(N + 1)]
        assert abs(sum(pi_N) - 1.0) < 1e-12
        psi_N = [((w[s - 1] if s > 0 else 0.0) - (w[s] if s < N else 0.0)) / pi_N[s] for s in range(N + 1)]
        assert abs(sum(pi_N[s] * psi_N[s] for s in range(N + 1))) < 1e-12
        I_N = sum(pi_N[s] * (psi_N[s] ** 2) for s in range(N + 1))
        assert I_N < 16.0 * (math.sin(math.pi / (2.0 * N)) ** 2) <= 4.0 * math.pi * math.pi / (N * N)
        if N == 1000:
            assert abs(I_N / (4.0 * math.pi * math.pi / (N * N)) - 0.997) < 1e-3

    # Brute force random mechanisms on {0, ..., N}^2 for N = 2 (Theorem 3 Binomial & Lemma 4) and N = 4 (Lemma 4)
    for N in [2, 4]:
        m = 2
        P_m = [[1.0, 0.0], [1.0, 1.0]]
        states = [(s1, s2) for s1 in range(N + 1) for s2 in range(N + 1)]
        idx_s = {s: i for i, s in enumerate(states)}
        w = [(2.0 / N) * (math.sin(math.pi * (s + 0.5) / N) ** 2) for s in range(N)]
        pi_N = [0.5 * ((w[s - 1] if s > 0 else 0.0) + (w[s] if s < N else 0.0)) for s in range(N + 1)]
        I_N = sum(
            (((w[s - 1] if s > 0 else 0.0) - (w[s] if s < N else 0.0)) ** 2) / pi_N[s]
            for s in range(N + 1)
        )
        # Binomial(N, 1/2) weights
        binom_p = [math.comb(N, s) * (0.5 ** N) for s in range(N + 1)]

        max_ratio_smooth = 0.0
        max_ratio_binom = 0.0
        for tr_n in range(30):
            K_out = 5
            # Smoothly varying mechanism across adjacent grid points
            base = [[rng.gauss(0.0, 0.5) for _ in range(K_out)] for _ in range(3)]
            probs = []
            for s1, s2 in states:
                lg = [base[0][k] + 0.25 * s1 * base[1][k] + 0.25 * s2 * base[2][k] + rng.gauss(0.0, 0.2) for k in range(K_out)]
                ex = [math.exp(v) for v in lg]
                tot = sum(ex)
                probs.append([e / tot for e in ex])
            # Exact worst-case symmetric KL over all l1-adjacent grid pairs
            rho = 0.0
            for s1, s2 in states:
                i = idx_s[(s1, s2)]
                if s1 < N:
                    rho = max(rho, sym_kl_discrete(probs[i], probs[idx_s[(s1 + 1, s2)]]))
                if s2 < N:
                    rho = max(rho, sym_kl_discrete(probs[i], probs[idx_s[(s1, s2 + 1)]]))
            C = c_zcdp_star(rho)
            if tr_n % 2 == 0:
                # Bayes-optimal decoder under smooth prior pi_N^{\otimes 2}
                dec = [[0.0] * m for _ in range(K_out)]
                for k in range(K_out):
                    pk_sum = sum(pi_N[s1] * pi_N[s2] * probs[idx_s[(s1, s2)]][k] for s1, s2 in states)
                    dec[k][0] = sum(pi_N[s1] * pi_N[s2] * probs[idx_s[(s1, s2)]][k] * s1 for s1, s2 in states) / max(pk_sum, 1e-15)
                    dec[k][1] = sum(pi_N[s1] * pi_N[s2] * probs[idx_s[(s1, s2)]][k] * (s1 + s2) for s1, s2 in states) / max(pk_sum, 1e-15)
            else:
                dec = [[rng.gauss(0.0, 2.0) for _ in range(m)] for _ in range(K_out)]
            mus = []
            mses = []
            for s1, s2 in states:
                i = idx_s[(s1, s2)]
                target = [float(s1), float(s1 + s2)]
                mu_s = [sum(probs[i][k] * dec[k][t] for k in range(K_out)) for t in range(m)]
                mus.append(mu_s)
                mses.append(
                    sum(probs[i][k] * sum((dec[k][t] - target[t]) ** 2 for t in range(m)) for k in range(K_out)) / m
                )

            # Check Lemma 4 smooth sine-squared prior
            exp_mse_smooth = sum(pi_N[s1] * pi_N[s2] * mses[idx_s[(s1, s2)]] for s1, s2 in states)
            B_sm = [[0.0, 0.0], [0.0, 0.0]]
            for s1 in range(N):
                for s2 in range(N + 1):
                    wt = w[s1] * pi_N[s2]
                    for t in range(m):
                        B_sm[t][0] += wt * (mus[idx_s[(s1 + 1, s2)]][t] - mus[idx_s[(s1, s2)]][t])
            for s1 in range(N + 1):
                for s2 in range(N):
                    wt = pi_N[s1] * w[s2]
                    for t in range(m):
                        B_sm[t][1] += wt * (mus[idx_s[(s1, s2 + 1)]][t] - mus[idx_s[(s1, s2)]][t])
            frob_sm = sum((B_sm[t][j] - P_m[t][j]) ** 2 for t in range(m) for j in range(m))
            gf_sm = gamma_F_dual_lb(B_sm, rng, samples=25)
            lb_sm = frob_sm / (m * I_N) + (gf_sm ** 2) / C
            assert exp_mse_smooth >= lb_sm - 1e-9
            max_ratio_smooth = max(max_ratio_smooth, lb_sm / exp_mse_smooth)
            # Also check Lemma 4(3) closed-form spectral bound
            sb_m = sum(1.0 / (2.0 * math.sin((2 * k - 1) * math.pi / (2 * (2 * m + 1)))) for k in range(1, m + 1)) / m
            assert exp_mse_smooth >= (sb_m ** 2) / (C + I_N) - 1e-9

            # Check Theorem 3 Binomial prior on {0..N}^2
            exp_mse_bin = sum(binom_p[s1] * binom_p[s2] * mses[idx_s[(s1, s2)]] for s1, s2 in states)
            # Edge weights for Binomial(N-1, 1/2)
            b_edge = [math.comb(N - 1, s) * (0.5 ** (N - 1)) for s in range(N)]
            B_bin = [[0.0, 0.0], [0.0, 0.0]]
            for s1 in range(N):
                for s2 in range(N + 1):
                    wt = b_edge[s1] * binom_p[s2]
                    for t in range(m):
                        B_bin[t][0] += wt * (mus[idx_s[(s1 + 1, s2)]][t] - mus[idx_s[(s1, s2)]][t])
            for s1 in range(N + 1):
                for s2 in range(N):
                    wt = binom_p[s1] * b_edge[s2]
                    for t in range(m):
                        B_bin[t][1] += wt * (mus[idx_s[(s1, s2 + 1)]][t] - mus[idx_s[(s1, s2)]][t])
            frob_bin = sum((B_bin[t][j] - P_m[t][j]) ** 2 for t in range(m) for j in range(m))
            gf_bin = gamma_F_dual_lb(B_bin, rng, samples=25)
            lb_bin = (N / (4.0 * m)) * frob_bin + (gf_bin ** 2) / C
            assert exp_mse_bin >= lb_bin - 1e-9
            max_ratio_binom = max(max_ratio_binom, lb_bin / exp_mse_bin)

        print(f"  {{0..{N}}}^2 (30 trials): max LB/actual: Theorem 3(Binom)={max_ratio_binom:.4f}, Lemma 4(Smooth)={max_ratio_smooth:.4f}")

    # 3c. Brute-force verification of NEW unpadded Theorem 2B(2) average-RMSE bound on {0,1}^4 (b=2, m=2)
    T_unp, b_unp, m_unp = 4, 2, 2
    P_4 = [[1.0 if i >= j else 0.0 for j in range(T_unp)] for i in range(T_unp)]
    P_2 = [[1.0, 0.0], [1.0, 1.0]]
    w2 = [(2.0 / b_unp) * (math.sin(math.pi * (s + 0.5) / b_unp) ** 2) for s in range(b_unp)]
    pi2 = [0.5 * ((w2[s - 1] if s > 0 else 0.0) + (w2[s] if s < b_unp else 0.0)) for s in range(b_unp + 1)]
    I_2 = sum((((w2[s - 1] if s > 0 else 0.0) - (w2[s] if s < b_unp else 0.0)) ** 2) / pi2[s] for s in range(b_unp + 1))
    s_states = [(s1, s2) for s1 in range(b_unp + 1) for s2 in range(b_unp + 1)]
    idx_unp = {s: i for i, s in enumerate(s_states)}

    def embed_iota(s1, s2):
        return tuple([1] * s1 + [0] * (b_unp - s1) + [1] * s2 + [0] * (b_unp - s2))

    # Exact A^{(q)} = P_2 - (1 - c_q) I_2 for q = 1, 2
    c_qs = [sum(w2[:q]) for q in range(1, b_unp + 1)]
    A_qs = [[[P_2[r][a] - ((1.0 - c_qs[q - 1]) if r == a else 0.0) for a in range(m_unp)] for r in range(m_unp)] for q in range(1, b_unp + 1)]
    nuc_A_qs = [nuclear_norm(Aq) / m_unp for Aq in A_qs]
    sigma_bar_2 = nuclear_norm(P_2) / m_unp

    max_ratio_t2b_avg = 0.0
    for tr_u in range(30):
        K_out = 5
        base = [[rng.gauss(0.0, 0.5) for _ in range(K_out)] for _ in range(3)]
        probs = []
        for s1, s2 in s_states:
            lg = [base[0][k] + 0.3 * s1 * base[1][k] + 0.3 * s2 * base[2][k] + rng.gauss(0.0, 0.15) for k in range(K_out)]
            ex = [math.exp(v) for v in lg]
            tot = sum(ex)
            probs.append([e / tot for e in ex])
        rho = 0.0
        for s1, s2 in s_states:
            i = idx_unp[(s1, s2)]
            if s1 < b_unp:
                rho = max(rho, sym_kl_discrete(probs[i], probs[idx_unp[(s1 + 1, s2)]]))
            if s2 < b_unp:
                rho = max(rho, sym_kl_discrete(probs[i], probs[idx_unp[(s1, s2 + 1)]]))
        C = c_zcdp_star(rho)
        if tr_u % 2 == 0:
            dec = [[0.0] * T_unp for _ in range(K_out)]
            for k in range(K_out):
                pk_sum = sum(pi2[s1] * pi2[s2] * probs[idx_unp[(s1, s2)]][k] for s1, s2 in s_states)
                for t in range(T_unp):
                    dec[k][t] = sum(
                        pi2[s1] * pi2[s2] * probs[idx_unp[(s1, s2)]][k] * sum(embed_iota(s1, s2)[:t + 1])
                        for s1, s2 in s_states
                    ) / max(pk_sum, 1e-15)
        else:
            dec = [[rng.gauss(0.0, 2.0) for _ in range(T_unp)] for _ in range(K_out)]
        # Verify per-offset Lemma 4(3) bound AND overall Theorem 2B(2) average-RMSE bound
        exp_mse_q = [0.0] * b_unp
        for s1, s2 in s_states:
            x_vec = embed_iota(s1, s2)
            px = [sum(x_vec[:t + 1]) for t in range(T_unp)]
            wt = pi2[s1] * pi2[s2]
            i = idx_unp[(s1, s2)]
            for q in range(1, b_unp + 1):
                # times t = (r-1)*b + q (0-indexed: r*b + q - 1)
                ts = [r * b_unp + (q - 1) for r in range(m_unp)]
                err_q = sum(
                    probs[i][k] * sum((dec[k][t] - px[t]) ** 2 for t in ts) / m_unp
                    for k in range(K_out)
                )
                exp_mse_q[q - 1] += wt * err_q
        for q_idx in range(b_unp):
            assert exp_mse_q[q_idx] >= (nuc_A_qs[q_idx] ** 2) / (C + I_2) - 1e-9
        exp_mse_total = sum(exp_mse_q) / b_unp
        lb_t2b_avg = ((m_unp * b_unp) / T_unp) * ((sigma_bar_2 - (b_unp - 1.0) / (2.0 * b_unp)) ** 2) / (C + I_2)
        assert exp_mse_total >= lb_t2b_avg - 1e-9
        max_ratio_t2b_avg = max(max_ratio_t2b_avg, lb_t2b_avg / exp_mse_total)
    print(f"  {{0,1}}^4 unpadded Theorem 2B(2) (30 trials): max LB/actual = {max_ratio_t2b_avg:.4f} (<= 1.0)")
    print("  [PASS] Brute-force verification of Theorems 1, 2, 3, 2B & Lemma 4 passed.\n")


# ---------------------------------------------------------------------------
# Test 4: P0-1 (mu = T^{-a} sweep & Corollary 1), P0-2 (Theorem 2 edge cases), & P1-1 (Prop 2)
# ---------------------------------------------------------------------------

def test_p0_edge_cases_corollary_1_and_prop_2():
    print("=== Test 4: P0-1 (Corollary 1 / mu=T^-a), P0-2 (Theorem 2 Edge Cases), & P1-1 (Prop 2) ===")
    c_nuc = (GAMMA_EM + math.log(16.0 / math.pi)) / math.pi

    # 4a. P0-2 Large-C edge cases: plain randomized response (without debiasing!) vs repaired Theorem 2(2)
    print("  4a. Theorem 2(2) Large-C (C > 4 ln T) vs plain RR (no debiasing):")
    for T, rho in [(3, 40.0), (10, 40.0), (100, 40.0), (1000, 120.0)]:
        x = solve_x_star_zcdp(rho)
        C = 4.0 * (math.sinh(x) ** 2)
        assert C > 4.0 * math.log(T)
        # Flip probability p = (1 - tanh(x))/2 = 1 / (1 + e^{2x})
        p = 1.0 / (1.0 + math.exp(2.0 * x)) if x < 300.0 else math.exp(-2.0 * x)
        # Plain RR without debiasing worst-case MSE occurs at x = (1,...,1): bias_t = t*p, var_t = t*p*(1-p)
        rr_worst_rmse = math.sqrt(sum(t * t * p * p + t * p * (1.0 - p) for t in range(1, T + 1)) / T)
        sigma_bar_T = sum(
            1.0 / (2.0 * math.sin((2 * k - 1) * math.pi / (2 * (2 * T + 1))))
            for k in range(1, T + 1)
        ) / T
        lb_large_C = sigma_bar_T / math.sqrt(C + 4.0)
        print(f"    T={T:4d}, rho={rho:5.1f}: RR RMSE = {rr_worst_rmse:.3e} >= K=T LB = {lb_large_C:.3e}")
        assert lb_large_C <= rr_worst_rmse + 1e-30

    # 4b. P0-2 Small-C & Intermediate-C check (including T=100, C=0.05)
    T_sm, C_sm = 100, 0.05
    assert C_sm < 4.0 * math.log(T_sm) / T_sm  # falls in Theorem 2(3), NOT intermediate display
    sv_sm = [1.0 / (2.0 * math.sin((2 * k - 1) * math.pi / (2 * (2 * T_sm + 1)))) for k in range(1, T_sm + 1)]
    lb_small_C = (sv_sm[0] / T_sm) / math.sqrt(C_sm + 4.0 / T_sm)
    assert lb_small_C > (2.0 / math.pi) / math.sqrt(C_sm + 4.0 / T_sm)
    # Check exact non-asymptotic intermediate display of Theorem 2(1) vs parametric bound across range
    for T in [100, 2000]:
        sv = [1.0 / (2.0 * math.sin((2 * k - 1) * math.pi / (2 * (2 * T + 1)))) for k in range(1, T + 1)]
        c_lo = 4.0 * math.log(T) / T
        c_hi = 4.0 * math.log(T)
        for frac in [0.0, 0.01, 0.1, 0.5, 1.0]:
            C = c_lo * ((c_hi / c_lo) ** frac)
            K = int(C * T / (4.0 * math.log(T)))
            assert 1 <= K <= T
            param_lb = (sum(sv[:K]) / T) / math.sqrt(C + 4.0 * K / T)
            disp_lb = (
                math.log(T) / math.pi
                - math.log(math.log(T)) / math.pi
                + math.log(C / 4.0) / math.pi
                + (GAMMA_EM + 2.0 * math.log(2.0)) / math.pi
                - 8.0 * math.log(T) / (math.pi * C * T)
            ) / math.sqrt(C * (1.0 + 1.0 / math.log(T)))
            assert disp_lb <= param_lb + 1e-12, f"Theorem 2(1) display > param at T={T}, C={C}"
    print("  4b. Theorem 2(1) intermediate & 2(3) small-C (T=100, C=0.05) bounds verified.")

    # 4c. P0-1 Corollary 1: mu = T^{-a} sweep on {0,1}^T confirming exact (1 - a)/(pi mu) ln T = ln(mu T)/(pi mu)
    # Use rigorous finite-m P_m^{1/2} upper bound constant C_0 = (gamma + 4 ln 2)/pi + 0.01 (not 0.846 without +o(1))
    c_p12_ub = (GAMMA_EM + 4.0 * math.log(2.0)) / math.pi + 0.01
    print("  4c. Corollary 1 uniform law on {0,1}^T for mu = T^{-a} (with NEW unpadded Theorem 2B(2)):")
    for log10T, a in [(12, 0.25), (12, 0.50), (12, 0.75), (96, 0.50)]:
        lnT = log10T * math.log(10.0)
        ln_mu = -a * lnT
        ln_muT = (1.0 - a) * lnT
        # Upper bound: M_block with b = floor(sqrt(ln(mu T))/mu), finite-m valid P_m^{1/2} bound
        ln_b_ub = 0.5 * math.log(ln_muT) - ln_mu
        ln_m_ub = lnT - ln_b_ub
        mu_ub = math.sqrt((ln_m_ub / math.pi + c_p12_ub) ** 2 + 0.25 * ln_muT)
        # Lower bound for MaxRMSE (Theorem 2B(1)) & NEW average RMSE (Theorem 2B(2)) with b = ceil(2 pi sqrt(ln(mu T))/mu)
        ln_b_lb = math.log(2.0 * math.pi) + 0.5 * math.log(ln_muT) - ln_mu
        ln_m_lb = lnT - ln_b_lb
        mu_max_lb = (ln_m_lb / math.pi + c_nuc) / math.sqrt(1.0 + 1.0 / ln_muT)
        b_over_T = math.exp(ln_b_lb - lnT)
        mu_avg_lb = math.sqrt(1.0 - b_over_T) * (ln_m_lb / math.pi + c_nuc - 0.5) / math.sqrt(1.0 + 1.0 / ln_muT)

        target = (1.0 - a) * lnT / math.pi
        print(
            f"    T=10^{log10T:2d}, a={a:.2f}: avgLB={mu_avg_lb:6.3f} <= maxLB={mu_max_lb:6.3f} "
            f"<= blockUB={mu_ub:6.3f} (target (1-a)lnT/pi = {target:6.3f}, UB/target={mu_ub/target:.3f})"
        )
        assert mu_avg_lb <= mu_max_lb <= mu_ub
        assert mu_ub < lnT / math.pi  # strictly beats the old (wrong) (1/pi) ln T claim!
    assert abs((mu_ub / (lnT / math.pi)) - 0.5) < 0.02  # at T=10^96, a=0.50, ratio approaches 0.50

    # 4d. R2-P1-2 Proposition 2: closed exact (1/2pi) ln ln(mu T) separation for BOTH RMSE & MaxRMSE at mu = 0.1
    mu = 0.1
    C = c_gdp_star(mu)
    print(f"  4d. Proposition 2 closed (1/2pi) ln ln(mu T) RMSE & MaxRMSE gaps at mu={mu}:")
    max_gaps, avg_gaps = [], []
    for log10T in [6, 100, 10000]:
        lnT = log10T * math.log(10.0)
        ln_muT = lnT + math.log(mu)
        ln_m_ub = ln_muT - 0.5 * math.log(ln_muT)
        ub_off = math.sqrt((ln_m_ub / math.pi + c_p12_ub) ** 2 + 0.25 * ln_muT) - lnT / math.pi
        lnL = lnT + 0.5 * math.log(C)
        ln_b_lb = math.log(2.0 * math.pi) + 0.5 * math.log(lnL) - 0.5 * math.log(C)
        ln_m_lb = lnT - ln_b_lb
        b_over_T = math.exp(ln_b_lb - lnT)
        max_lb_off = ((ln_m_lb / math.pi + c_nuc) / math.sqrt(1.0 + 1.0 / lnL)) * (mu / math.sqrt(C)) - lnT / math.pi
        avg_lb_off = (math.sqrt(1.0 - b_over_T) * (ln_m_lb / math.pi + c_nuc - 0.5) / math.sqrt(1.0 + 1.0 / lnL)) * (mu / math.sqrt(C)) - lnT / math.pi
        max_gaps.append(ub_off - max_lb_off)
        avg_gaps.append(ub_off - avg_lb_off)
        print(
            f"    T=10^{log10T:5d}: AvgLB={avg_lb_off:+.3f} < MaxLB={max_lb_off:+.3f} < BlockUB={ub_off:+.3f} "
            f"(avg_gap={ub_off - avg_lb_off:.3f}, max_gap={ub_off - max_lb_off:.3f})"
        )
        assert avg_lb_off < max_lb_off < ub_off
    # BOTH MaxRMSE and average-RMSE gaps stay bounded O(1) across 9994 orders of magnitude in T!
    assert max(max_gaps) - min(max_gaps) < 0.15
    assert max(avg_gaps) - min(avg_gaps) < 0.15

    # 4e. R2-P0-1 Sub-logarithmic regime mu * T = (ln T)^2 (where ln(mu T) = 2 ln ln T = o(ln T)):
    # Verify old ln ln T claim breaks badly while corrected ln ln(mu T) holds uniformly for BOTH RMSE & MaxRMSE!
    print("  4e. R2-P0-1 Sub-logarithmic regime mu*T = (ln T)^2 (ln ln(mu T) vs broken ln ln T):")
    sub_max_gaps, sub_avg_gaps = [], []
    for lnT in [1e2, 1e8, 1e64, 1e256]:
        ln_muT = 2.0 * math.log(lnT)
        # mu = (ln T)^2 / T -> negligible O(mu^4 ln T) -> sqrt(C)/mu = 1 to machine precision
        ln_m_ub = ln_muT - 0.5 * math.log(ln_muT)
        # Block UB (in units of 1/mu, using finite-m valid P_m^{1/2} constant)
        ub_val = math.sqrt((ln_m_ub / math.pi + c_p12_ub) ** 2 + 0.25 * ln_muT)
        # Theorem 2B(1) MaxRMSE & 2B(2) average RMSE lower bounds (in units of 1/mu)
        ln_m_lb = ln_muT - 0.5 * math.log(ln_muT) - math.log(2.0 * math.pi)
        b_over_T = math.exp(math.log(2.0 * math.pi * math.sqrt(ln_muT)) - ln_muT)
        max_lb_val = (ln_m_lb / math.pi + c_nuc) / math.sqrt(1.0 + 1.0 / ln_muT)
        avg_lb_val = math.sqrt(1.0 - b_over_T) * (ln_m_lb / math.pi + c_nuc - 0.5) / math.sqrt(1.0 + 1.0 / ln_muT)
        # Old broken claim (without O(1)): (1/pi) ln(mu T) - (1/2pi) ln ln T
        old_claim = ln_muT / math.pi - math.log(lnT) / (2.0 * math.pi)
        # Corrected formula (without O(1)): (1/pi) ln(mu T) - (1/2pi) ln ln(mu T)
        corr_val = ln_muT / math.pi - math.log(ln_muT) / (2.0 * math.pi)
        sub_max_gaps.append(ub_val - max_lb_val)
        sub_avg_gaps.append(ub_val - avg_lb_val)
        print(
            f"    lnT=10^{int(round(math.log10(lnT))):3d}: old_lnlnT={old_claim:7.3f} << avgLB={avg_lb_val:7.3f} "
            f"< maxLB={max_lb_val:7.3f} < blockUB={ub_val:7.3f} (corr={corr_val:7.3f}, avg_gap={ub_val - avg_lb_val:.3f})"
        )
        assert avg_lb_val < max_lb_val < ub_val
        assert max_lb_val > old_claim  # old ln ln T claim is violated by growing amount!
    assert max_lb_val - old_claim > 90.0  # unbounded violation of old ln ln T formula at lnT = 10^256
    assert max(sub_max_gaps) < 2.0 and max(sub_avg_gaps) < 2.5  # corrected ln ln(mu T) has O(1) gap!

    # 4f. R2-P1-1 Large-mu vs guarded regime mu <= sqrt(ln(mu T)) in Proposition 2(1):
    print("  4f. R2-P1-1 Large-mu clipping failure vs guarded mu <= sqrt(ln(mu T)) regime:")
    for T_lg, mu_lg, min_needed in [(10, 20.0, 8.5), (10, 100.0, 48.0), (1000, 1000.0, 495.0)]:
        ln_muT = math.log(mu_lg * T_lg)
        assert mu_lg > math.sqrt(ln_muT)  # outside the Proposition 2(1) hypothesis!
        # Clipping b to 1 gives M_block(x)_1 = 0.5 -> exact worst-case error >= 0.5
        # Required O(1) additive constant in units of 1/mu:
        needed_o1 = mu_lg * 0.5 - (ln_muT / math.pi - math.log(ln_muT) / (2.0 * math.pi))
        print(f"    UNGUARDED (T={T_lg:4d}, mu={mu_lg:6.1f}): mu > sqrt(ln(mu T))={math.sqrt(ln_muT):.2f} -> needed O(1) >= {needed_o1:.1f}")
        assert needed_o1 >= min_needed
    # Now check inside guarded regime: mu T >= e AND mu <= sqrt(ln(mu T)) (including exact boundary!)
    max_guarded_excess = 0.0
    for T_g in [10, 1000, 1000000]:
        # Solve mu = sqrt(ln(mu * T)) by fixed-point iteration for boundary mu_max
        mu_bd = math.sqrt(math.log(T_g))
        for _ in range(30):
            mu_bd = math.sqrt(math.log(mu_bd * T_g))
        for mu_g in [math.e / T_g, 0.1, 1.0, 0.999999 * mu_bd]:
            if mu_g * T_g < math.e or mu_g > math.sqrt(math.log(mu_g * T_g)):
                continue
            ln_muT = math.log(mu_g * T_g)
            b_g = int(math.floor(math.sqrt(ln_muT) / mu_g))
            assert 1 <= b_g <= T_g
            m_g = (T_g + b_g - 1) // b_g
            # Valid finite-m upper bound on MaxRMSE * mu using P_m^{1/2}:
            mu_maxrmse_ub = math.sqrt((math.log(max(m_g, 1)) / math.pi + c_p12_ub) ** 2 + 0.25 * (mu_g * b_g) ** 2)
            excess = mu_maxrmse_ub - (ln_muT / math.pi - math.log(ln_muT) / (2.0 * math.pi))
            max_guarded_excess = max(max_guarded_excess, excess)
    print(f"    GUARDED (mu T >= e, mu <= sqrt(ln(mu T))): max O(1) excess = {max_guarded_excess:.3f} (<= 2.5)")
    assert max_guarded_excess <= 2.5
    print("  [PASS] Corollary 1, Theorem 2 edge cases, & Proposition 2 (all regimes) verified.\n")


# ---------------------------------------------------------------------------
# Test 5: Theorem 4 (Non-tautological Hadamard GDP, zCDP, & discrete Gaussian)
# ---------------------------------------------------------------------------

def hadamard(n):
    if n == 1:
        return [[1.0]]
    h = hadamard(n // 2)
    return [row + row for row in h] + [row + [-x for x in row] for row in h]


def discrete_gaussian_var(sigma2, k_max=60):
    weights = [math.exp(-k * k / (2.0 * sigma2)) for k in range(k_max + 1)]
    Z = weights[0] + 2.0 * sum(weights[1:])
    num = 2.0 * sum((k * k) * weights[k] for k in range(1, k_max + 1))
    return num / Z


def test_theorem_4_hadamard_barrier():
    print("=== Test 5: Theorem 4 (Non-Tautological Hadamard Barrier on {0,1}^T & Z^T) ===")
    rng = random.Random(42)

    # 5a. Compute gamma_F(H_T) independently via nuclear norm & verify exact GDP/zCDP mechanism MSE
    for T in [4, 8]:
        H = hadamard(T)
        # Independently compute gamma_F(H_T) via (1/T)||H_T||_* <= gamma_F(H_T) <= (1/sqrt(T))||H_T||_F ||I_T||_{1->2}
        nuc_lb = nuclear_norm(H) / T
        frob_ub = math.sqrt(sum(H[i][j] ** 2 for i in range(T) for j in range(T)) / T)
        assert abs(nuc_lb - math.sqrt(T)) < 1e-10 and abs(frob_ub - math.sqrt(T)) < 1e-10
        gamma_F_H = nuc_lb

        # Non-tautological GDP test: evaluate exact covariance of H_T g*(x + Z) for a concrete binary input x
        # by quadrature of each coordinate's mean and variance, AND cross-check with Monte Carlo simulation!
        x_in = [1 if i % 2 == 0 else 0 for i in range(T)]
        true_Hx = [sum(H[i][j] * x_in[j] for j in range(T)) for i in range(T)]
        for mu in [1.0, 2.0]:
            h = h_gdp(mu)
            # Quadrature of coordinatewise mean and variance of g*(x_j + Z_j)
            coord_means = []
            coord_vars = []
            for xj in x_in:
                shift = 0.5 * mu if xj == 1 else -0.5 * mu
                m_j = quad_gauss(lambda u: 0.5 + math.tanh(0.5 * mu * (u + shift)) / (2.0 * h))
                v_j = quad_gauss(lambda u: (0.5 + math.tanh(0.5 * mu * (u + shift)) / (2.0 * h)) ** 2) - m_j * m_j
                coord_means.append(m_j)
                coord_vars.append(v_j)
            # Exact MSE of M_GDP(x) = H_T g*(x + Z)
            exact_mse_gdp = sum(
                (sum(H[i][j] * coord_means[j] for j in range(T)) - true_Hx[i]) ** 2
                + sum((H[i][j] ** 2) * coord_vars[j] for j in range(T))
                for i in range(T)
            ) / T
            lb_t1 = (gamma_F_H ** 2) / c_gdp_star(mu)
            assert abs(exact_mse_gdp - lb_t1) < 1e-8
            assert exact_mse_gdp < (gamma_F_H ** 2) / (mu * mu)

        # Monte Carlo verification of M_GDP(x) = H_T g*(x + Z) at T=4, mu=2.0
        if T == 4:
            mu = 2.0
            h = h_gdp(mu)
            trials = 25000
            sq_err_sum = 0.0
            for _ in range(trials):
                g_out = [
                    0.5 + math.tanh(0.5 * mu * (mu * (x_in[j] + rng.gauss(0.0, 1.0 / mu)) - 0.5 * mu)) / (2.0 * h)
                    for j in range(T)
                ]
                y = [sum(H[i][j] * g_out[j] for j in range(T)) for i in range(T)]
                sq_err_sum += sum((y[i] - true_Hx[i]) ** 2 for i in range(T)) / T
            mc_mse = sq_err_sum / trials
            theo_mse = (gamma_F_H ** 2) / c_gdp_star(mu)
            gauss_mse = (gamma_F_H ** 2) / (mu * mu)
            print(f"  H_{T}, mu={mu} (MC 25k trials): MC MSE={mc_mse:.4f} vs Theorem 1 LB={theo_mse:.4f} < Gauss={gauss_mse:.4f}")
            assert abs(mc_mse - theo_mse) / theo_mse < 0.03

        # Non-tautological zCDP test: simulate coordinatewise binary RR on H_T
        if T == 4:
            rho = 2.0
            delta = math.sqrt(solve_h_star_zcdp(rho))
            p_flip = 0.5 * (1.0 - delta)
            trials = 25000
            sq_err_sum = 0.0
            for _ in range(trials):
                rr_out = []
                for xj in x_in:
                    bit = (1 - xj) if rng.random() < p_flip else xj
                    # Unbiased rescaling: (bit - p_flip) / (1 - 2 p_flip)
                    rr_out.append((bit - p_flip) / delta)
                y = [sum(H[i][j] * rr_out[j] for j in range(T)) for i in range(T)]
                sq_err_sum += sum((y[i] - true_Hx[i]) ** 2 for i in range(T)) / T
            mc_mse = sq_err_sum / trials
            theo_mse = (gamma_F_H ** 2) / c_zcdp_star(rho)
            print(f"  H_{T}, rho={rho} (RR MC 25k trials): MC MSE={mc_mse:.4f} vs Theorem 1 LB={theo_mse:.4f}")
            assert abs(mc_mse - theo_mse) / theo_mse < 0.03

    # 5b. Discrete Gaussian on Z^T: verify ratio Var(N_Z(0, 1/(2 rho))) * C_zCDP*(rho) -> 2 (not 1!)
    print("  Discrete Gaussian on Z^T (H_T): ratio MSE_DG / Theorem-3-LB:")
    for rho in [1.0, 2.0, 4.0, 8.0, 12.0]:
        v_dg = discrete_gaussian_var(1.0 / (2.0 * rho))
        ratio = v_dg * c_zcdp_star(rho)
        print(f"    rho={rho:4.1f}: Var(N_Z) * C_zCDP*(rho) = {ratio:.4f}  (beats Gauss by {(1.0/(2.0*rho))/v_dg:.2f}x)")
        assert ratio >= 1.0  # never violates Theorem 3
        assert v_dg < 1.0 / (2.0 * rho)  # strictly beats continuous Gaussian
    assert abs(discrete_gaussian_var(1.0 / 24.0) * c_zcdp_star(12.0) - 2.0) < 1e-3

    # 5c. Rounded Gaussian on Z^T under mu-GDP: verify Var(round(N(0, 1/mu^2))) * C_GDP*(mu) -> 8/pi
    print("  Rounded Gaussian on Z^T (H_T, mu-GDP): ratio MSE_RG / Theorem-3-LB:")
    for mu in [4.0, 6.0, 8.0, 24.0]:
        var_rg = 2.0 * sum((2 * k - 1) * norm_cdf(-(k - 0.5) * mu) for k in range(1, 40))
        if mu <= 12.0:
            cg = c_gdp_star(mu)
        else:
            # Stable substitution u = mu * W / 2 for large mu
            n_q, lim_q = 4000, 25.0
            step = 2.0 * lim_q / n_q
            val = sum(
                (1.0 if i in (0, n_q) else (4.0 if i % 2 else 2.0))
                * (1.0 / math.cosh(-lim_q + i * step))
                * math.exp(-2.0 * ((-lim_q + i * step) ** 2) / (mu * mu))
                for i in range(n_q + 1)
            ) * step / 3.0
            omh = math.exp(-mu * mu / 8.0) * (2.0 / (mu * math.sqrt(2.0 * math.pi))) * val
            cg = 4.0 * (1.0 - omh) / omh
        ratio_rg = var_rg * cg
        print(f"    mu={mu:4.1f}: Var(round) * C_GDP*(mu) = {ratio_rg:.4f} (limit 8/pi = {8.0/math.pi:.4f})")
        assert ratio_rg >= 1.0  # never violates Theorem 3
        assert var_rg < 1.0 / (mu * mu)  # strictly beats continuous Gaussian
    assert abs(ratio_rg - 8.0 / math.pi) < 5e-3
    print("  [PASS] Theorem 4 verified non-tautologically (including Z^T discrete & rounded Gaussians).\n")


# ---------------------------------------------------------------------------
# Test 6: Proposition 3 (Distribution-free i.i.d. noise on P_T^{1/2})
# ---------------------------------------------------------------------------

def test_proposition_3():
    print("=== Test 6: Proposition 3 (Distribution-Free i.i.d. Noise on P_T^{1/2}) ===")
    # Test on two concrete non-Gaussian i.i.d. laws:
    # (a) Continuous Laplace(b) (not C^1 at 0!)
    # (b) Discrete symmetric geometric / discrete Laplace on (h * Z)
    for rho in [2.0, 10.0]:
        T = 4000
        r = [1.0] * T
        for k in range(1, T):
            r[k] = r[k - 1] * (2 * k - 1) / (2.0 * k)
        sum_r2 = sum(v * v for v in r)

        # (a) Exact symmetric KL of Lap(b) shifted by r_k:
        # D_KL(Lap(r, b) || Lap(0, b)) = |r|/b + exp(-|r|/b) - 1 (symmetric in +-r)
        # Find minimum b so sum_k y_k <= rho
        def lap_sym_kl_sum(b):
            return sum(rk / b + math.exp(-rk / b) - 1.0 for rk in r)

        lo, hi = 1e-3, 100.0
        while lap_sym_kl_sum(hi) > rho:
            hi *= 2.0
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if lap_sym_kl_sum(mid) > rho:
                lo = mid
            else:
                hi = mid
        b_star = hi
        var_lap = 2.0 * b_star * b_star

        # Verify Proposition 3's exact finite-T lower bound optimizing eta > 0 (must be strictly positive!)
        best_lb_var = max(
            (eta / c_zcdp_star(eta)) * (sum_r2 - rho / eta) / rho
            for eta in [rho / (0.1 * sum_r2), rho / (0.25 * sum_r2), rho / (0.5 * sum_r2), rho / (0.75 * sum_r2)]
        )
        asymp_var = (math.log(T) / math.pi) / (2.0 * rho)
        print(f"  T={T}, rho={rho:4.1f}: Lap Var={var_lap:.4f} >= Prop3 finite LB={best_lb_var:.4f} > 0 (asymp {asymp_var:.4f})")
        assert best_lb_var > 0.0
        assert var_lap >= best_lb_var - 1e-9
        assert var_lap >= asymp_var  # Laplace has strictly worse constant (2x) than Gaussian asymp_var!

        # Test exact 1D Lemma 1-2 bound r_k^2 / Var(Z_1) <= C_zCDP*(y_k) for Lap(b_star) across all k
        for k in [0, 1, 10, 100, 1000]:
            yk = r[k] / b_star + math.exp(-r[k] / b_star) - 1.0
            assert (r[k] ** 2) / var_lap <= c_zcdp_star(yk) + 1e-12

    # (b) Genuine DISCRETE noise test: discrete Laplace on dyadic lattice 2^{-12} Z for T = 7
    # Every r_k (0 <= k <= 6) is an exact integer multiple of Delta = 2^{-12} (since 4^6 * 6!^2 / 12! -> denom divides 2^{12}).
    T_d = 7
    scale_int = 1 << 12
    r_d_num = [scale_int]
    for k in range(1, T_d):
        val_num = r_d_num[-1] * (2 * k - 1)
        assert val_num % (2 * k) == 0
        r_d_num.append(val_num // (2 * k))
    r_d = [v / scale_int for v in r_d_num]
    sum_r2_d = sum(v * v for v in r_d)
    rho_d = 0.5

    def dlap_sym_kl(lam, m_int):
        q = math.exp(-lam)
        return lam * (m_int - 2.0 * q * (1.0 - (q ** m_int)) / (1.0 - q * q))

    lo, hi = 1e-7, 1.0
    while sum(dlap_sym_kl(hi, m_int) for m_int in r_d_num) < rho_d:
        hi *= 2.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if sum(dlap_sym_kl(mid, m_int) for m_int in r_d_num) < rho_d:
            lo = mid
        else:
            hi = mid
    lam_star = lo
    q_star = math.exp(-lam_star)
    var_dlap = (2.0 * q_star / ((1.0 - q_star) ** 2)) / (scale_int * scale_int)
    for k in range(T_d):
        yk = dlap_sym_kl(lam_star, r_d_num[k])
        assert (r_d[k] ** 2) / var_dlap <= c_zcdp_star(yk) + 1e-10
    best_lb_d = max(
        (eta / c_zcdp_star(eta)) * (sum_r2_d - rho_d / eta) / rho_d
        for eta in [rho_d / (0.25 * sum_r2_d), rho_d / (0.5 * sum_r2_d), rho_d / (0.75 * sum_r2_d)]
    )
    assert best_lb_d > 0.0 and var_dlap >= best_lb_d - 1e-9
    print(f"  T={T_d}, rho={rho_d:4.1f}: Discrete dyadic Lap Var={var_dlap:.4f} >= Prop3 finite LB={best_lb_d:.4f} > 0")
    print("  [PASS] Proposition 3 verified on continuous Laplace & discrete dyadic Laplace noise.\n")


# ---------------------------------------------------------------------------
# Test 7: Proposition 4 ((eps, delta)-DP crossover vs 0.7019 Gaussian LOWER bound)
# ---------------------------------------------------------------------------

def calibrate_gaussian_mu(eps, delta):
    """Exact Balle-Wang calibration: max mu s.t. Phi(mu/2 - eps/mu) - e^eps Phi(-mu/2 - eps/mu) <= delta."""
    def delta_of_mu(mu):
        return norm_cdf(0.5 * mu - eps / mu) - math.exp(eps) * norm_cdf(-0.5 * mu - eps / mu)

    lo, hi = 1e-8, 100.0
    while delta_of_mu(hi) < delta:
        hi *= 2.0
    for _ in range(120):
        mid = 0.5 * (lo + hi)
        if delta_of_mu(mid) <= delta:
            lo = mid
        else:
            hi = mid
    return lo


def balanced_base_k_abs_sum(T, k):
    """Exact sum of |d_i| over balanced base-k digits for t = 1..T in O(k log_k T) time."""
    half = (k - 1) // 2

    @lru_cache(maxsize=None)
    def f(lo, hi):
        if lo > hi or (lo == 0 and hi == 0):
            return 0
        total = 0
        for d in range(-half, half + 1):
            q_lo = (lo - d + k - 1) // k
            q_hi = (hi - d) // k
            if q_lo <= q_hi:
                total += abs(d) * (q_hi - q_lo + 1) + f(q_lo, q_hi)
        return total

    return f(1, T)


def test_proposition_4_eps_delta_crossover():
    print("=== Test 7: Proposition 4 ((eps, delta)-DP Crossover vs 0.7019 Gaussian LOWER Bound) ===")
    eps = 0.5
    c_nuc = (GAMMA_EM + math.log(16.0 / math.pi)) / math.pi
    c_p12_ub = (GAMMA_EM + 4.0 * math.log(2.0)) / math.pi + 0.01  # valid finite-T P_T^{1/2} UB constant
    h2 = 20
    T = 2 ** h2
    lnT = math.log(T)

    # Pure-DP asymptotic constants & crossovers:
    # Arkhipov-Kalinin (2607.08963 Thm 1.1): 0.0710 (log_2 T)^3 / eps^2
    # k=19 signed-digit tree (2408.07021): (19^2 - 1)/(38 (ln 19)^3) (ln T)^3 / eps^2
    # Binary tree: 1 / (ln 2)^3 (ln T)^3 / eps^2
    c_ak = 0.0710 / (math.log(2.0) ** 3)
    c_k19 = (19 ** 2 - 1) / (38.0 * (math.log(19.0) ** 3))
    c_bin = 1.0 / (math.log(2.0) ** 3)
    cross_ak = 0.5 * (math.pi ** 2) * c_ak
    cross_k19 = 0.5 * (math.pi ** 2) * c_k19
    cross_bin = 0.5 * (math.pi ** 2) * c_bin
    assert abs(cross_ak - 1.0521) < 1e-3
    assert abs(cross_k19 - 1.8314) < 1e-3
    assert abs(cross_bin - 14.8181) < 1e-3

    # Exact integer-height k=19 balanced signed-digit tree at T = 2^20:
    # Since 2^20 = 1,048,576 <= (19^5 - 1)/2 = 1,238,049, integer height h = 5 suffices with NO root needed.
    # First cross-check fast digit DP against brute force on T = 5000.
    brute_5k = 0
    for t in range(1, 5001):
        n = t
        while n != 0:
            d = n % 19
            if d > 9:
                d -= 19
            n = (n - d) // 19
            brute_5k += abs(d)
    assert balanced_base_k_abs_sum(5000, 19) == brute_5k
    h19 = 5
    assert T <= (19 ** h19 - 1) // 2
    avg_nodes_k19 = balanced_base_k_abs_sum(T, 19) / T
    rmse_k19_exact = math.sqrt(avg_nodes_k19 * 2.0 * h19 * h19) / eps
    assert abs(rmse_k19_exact - 67.7476) < 1e-3
    rmse_bin_exact = (h2 ** 1.5) / eps

    # Compare against valid finite-T P_T^{1/2} upper bound at delta = 1e-4
    mu_fixed = calibrate_gaussian_mu(eps, 1e-4)
    gauss_ub_fixed = (lnT / math.pi + c_p12_ub) / mu_fixed
    assert gauss_ub_fixed < rmse_k19_exact < rmse_bin_exact

    # At T = 2^20, delta = T^-1.90: integer-height h=5 k=19 tree (67.75) does NOT yet beat Gaussian LB (63.74);
    # it strictly beats the Gaussian LB at its actual finite-T crossover (e.g. delta = T^-2.20: 67.75 < 69.85)!
    mu_190 = calibrate_gaussian_mu(eps, math.exp(-1.90 * lnT))
    gauss_lb_190 = (lnT / math.pi + c_nuc) / mu_190
    assert rmse_k19_exact > gauss_lb_190  # honest check: fractional-height asymptotic formula was too optimistic here!

    mu_220 = calibrate_gaussian_mu(eps, math.exp(-2.20 * lnT))
    gauss_lb_220 = (lnT / math.pi + c_nuc) / mu_220
    assert rmse_k19_exact < gauss_lb_220

    mu_1482 = calibrate_gaussian_mu(eps, math.exp(-14.82 * lnT))
    gauss_lb_1482 = (lnT / math.pi + c_nuc) / mu_1482
    assert rmse_bin_exact < gauss_lb_1482

    # Exact integer-height k=19 tree at large T = 19^40 (with root, sensitivity h + 1 = 41) beats Gaussian LB at delta = T^-2.00
    h19_lg = 40
    lnT_19 = h19_lg * math.log(19.0)
    avg_nodes_ub = 0.5 + h19_lg * (19 ** 2 - 1) / (4.0 * 19.0)
    rmse_k19_lg_ub = math.sqrt(avg_nodes_ub * 2.0 * ((h19_lg + 1) ** 2)) / eps
    mu_19_200 = calibrate_gaussian_mu(eps, math.exp(-2.00 * lnT_19))
    gauss_lb_19_200 = (lnT_19 / math.pi + c_nuc) / mu_19_200
    assert rmse_k19_lg_ub < gauss_lb_19_200

    # Asymptotic check for Arkhipov-Kalinin (2607.08963, 1.052 ln T) at T = 2^60, delta = T^-1.15
    lnT_60 = 60.0 * math.log(2.0)
    rmse_ak_asymp = math.sqrt(c_ak) * (lnT_60 ** 1.5) / eps
    mu_ak_115 = calibrate_gaussian_mu(eps, math.exp(-1.15 * lnT_60))
    gauss_lb_ak_115 = (lnT_60 / math.pi + c_nuc) / mu_ak_115
    assert rmse_ak_asymp < gauss_lb_ak_115

    print(
        f"  Asymptotic crossovers: Arkhipov-Kalinin {cross_ak:.3f}*ln(T), "
        f"k=19 tree {cross_k19:.3f}*ln(T), binary tree {cross_bin:.3f}*ln(T)"
    )
    print(f"  Exact finite-T checks (eps={eps}):")
    print(f"    T=2^{h2}, delta=1e-4:     Gauss_UB(P_T^1/2)={gauss_ub_fixed:6.2f} < k19_exact(h=5)={rmse_k19_exact:6.2f} < bin_exact={rmse_bin_exact:6.2f}")
    print(f"    T=2^{h2}, delta=T^-1.90:  k19_exact(h=5)={rmse_k19_exact:6.2f} > Gauss_LB(0.7019)={gauss_lb_190:6.2f} (integer-height overhead)")
    print(f"    T=2^{h2}, delta=T^-2.20:  k19_exact(h=5)={rmse_k19_exact:6.2f} < Gauss_LB(0.7019)={gauss_lb_220:6.2f} (exact h=5 tree beats LB!)")
    print(f"    T=2^{h2}, delta=T^-14.82: bin_exact={rmse_bin_exact:6.2f} < Gauss_LB(0.7019)={gauss_lb_1482:6.2f} (exact binary tree beats LB!)")
    print(f"    T=19^{h19_lg}, delta=T^-2.00: k19_exact_UB(h=40,sens=41)={rmse_k19_lg_ub:7.2f} < Gauss_LB={gauss_lb_19_200:7.2f}")
    print(f"    T=2^60, delta=T^-1.15 [asymptotic]: AK_asymp={rmse_ak_asymp:6.2f} < Gauss_LB={gauss_lb_ak_115:6.2f}")
    print("  [PASS] Proposition 4 verified (exact integer-height trees + asymptotic crossovers).\n")


# ---------------------------------------------------------------------------
# Test 8: Propositions 5 & 6 (Log-correlated field, repaired GREM proof, non-Gaussian tails)
# ---------------------------------------------------------------------------

def concave_majorant_check(v_vals):
    """
    Verify BOTH the final GREM inequality integral sqrt(V_hat'(s)) ds >= 1
    AND the repaired intermediate Jensen inequalities on EVERY affine segment:
      int_{a}^{b} (1/V_hat') ds = (b-a)^2 / int_a^b v_tilde <= int_a^b (1/v_tilde) ds,
      int_0^1 (1/V_hat') ds <= 1, and (int_0^1 1/V_hat')^{-1/2} <= int_0^1 sqrt(V_hat').
    """
    n = len(v_vals)
    inv_mean = sum(1.0 / v for v in v_vals) / n
    v_norm = [v * inv_mean for v in v_vals]  # mean(1/v_norm) = 1
    pts = [(0, 0.0)]
    acc = 0.0
    for i, v in enumerate(v_norm):
        acc += v / n
        pts.append((i + 1, acc))
    hull = []
    for p in pts:
        while len(hull) >= 2:
            i1, y1 = hull[-2]
            i2, y2 = hull[-1]
            i3, y3 = p
            if (y2 - y1) * (i3 - i2) <= (y3 - y2) * (i2 - i1):
                hull.pop()
            else:
                break
        hull.append(p)
    int_inv_vhat = 0.0
    int_sqrt_vhat = 0.0
    for (i1, y1), (i2, y2) in zip(hull[:-1], hull[1:]):
        dx = (i2 - i1) / n
        slope = (y2 - y1) / dx
        piece_inv_vhat = dx / slope
        piece_inv_vtilde = sum(1.0 / v_norm[i] for i in range(i1, i2)) / n
        assert piece_inv_vhat <= piece_inv_vtilde + 1e-12, "Segment Jensen inequality failed!"
        int_inv_vhat += piece_inv_vhat
        int_sqrt_vhat += dx * math.sqrt(slope)
    assert int_inv_vhat <= 1.0 + 1e-11
    assert int_sqrt_vhat >= (int_inv_vhat ** -0.5) - 1e-11
    return int_sqrt_vhat, int_inv_vhat


def test_propositions_5_and_6_linf():
    print("=== Test 8: Propositions 5 & 6 (Log-Correlated Field, Repaired GREM Proof, & Non-Gaussian Tails) ===")
    # 8a. Log-correlated covariance of P_T^{1/2}
    T = 4096
    r = [1.0] * T
    for k in range(1, T):
        r[k] = r[k - 1] * (2 * k - 1) / (2.0 * k)
    s = T - 1
    for d in [16, 64, 256, 1024]:
        cov = sum(r[k] * r[k + d] for k in range(s - d))
        approx = math.log(4.0 * (s - d) / d) / math.pi
        assert abs(cov - approx) < 0.25

    # 8b. Repaired Proposition 5.2 GREM proof (checking intermediate Jensen inequality on every segment)
    n = 200
    profiles = {
        "uniform (flat)": [1.0] * n,
        "decreasing (v=2-s)": [2.0 - i / n for i in range(n)],
        "increasing (v=1+s)": [1.0 + i / n for i in range(n)],
        "power-law (v=(s+0.1)^-0.5)": [(i / n + 0.1) ** (-0.5) for i in range(n)],
        "oscillating": [1.5 + math.sin(6.0 * math.pi * i / n) for i in range(n)],
    }
    for name, prof in profiles.items():
        val, inv_vh = concave_majorant_check(prof)
        print(f"    GREM [{name:26s}]: int(1/Vhat')={inv_vh:.6f} <= 1, int(sqrt(Vhat'))={val:.6f}")
        if "uniform" in name:
            assert abs(val - 1.0) < 1e-12
        else:
            assert val > 1.0 + 1e-4

    # 8c. Proposition 6 tail lower bound on NON-GAUSSIAN noise (Laplace & Logistic) + Gaussian
    # (i) Pure eps-DP Laplace(1/eps) satisfies (eps^2 / 2)-zCDP (Bun-Steinke Prop 3.3: eps-DP => (eps^2/2)-zCDP)
    for eps in [0.5, 1.0]:
        rho_lap = 0.5 * eps * eps
        for k in [1, 2, 4, 8]:
            lap_tail = 0.5 * math.exp(-k * eps)
            zcdp_lb = math.exp(-((math.sqrt(k * k * rho_lap) + math.sqrt(math.log(2.0))) ** 2))
            assert zcdp_lb <= lap_tail + 1e-15
    # (ii) Logistic(0, s): |d/dw log p(w)| <= 1/s -> (1/s)-DP -> (1/(2 s^2))-zCDP
    s_log = 2.0
    rho_log = 1.0 / (2.0 * s_log * s_log)
    for k in [1, 2, 4, 8]:
        log_tail = 1.0 / (1.0 + math.exp(k / s_log))
        zcdp_lb = math.exp(-((math.sqrt(k * k * rho_log) + math.sqrt(math.log(2.0))) ** 2))
        assert zcdp_lb <= log_tail + 1e-15
    # (iii) Gaussian N(0, 1/mu^2)
    mu = 0.5
    rho = 0.5 * mu * mu
    for k in [1, 2, 4, 8]:
        assert math.exp(-((math.sqrt(k * k * rho) + math.sqrt(math.log(2.0))) ** 2)) <= norm_cdf(-k * mu) + 1e-15
    print("  [PASS] Proposition 6 tail barrier verified on Laplace, Logistic, & Gaussian noise.")

    # 8d. Monte Carlo sanity check for l_inf of P_T^{1/2} Z
    rng = random.Random(12345)
    T_mc, trials = 128, 250
    r_mc = r[:T_mc]
    sigma = math.sqrt(sum(v * v for v in r_mc))
    max_vals = []
    for _ in range(trials):
        z = [rng.gauss(0.0, 1.0) for _ in range(T_mc)]
        mx = max(abs(sigma * sum(r_mc[t - j] * z[j] for j in range(t + 1))) for t in range(T_mc))
        max_vals.append(mx)
    emp_linf = sum(max_vals) / trials
    ub = math.sqrt(2.0 * math.log(2.0 * T_mc)) * (sigma * sigma)
    print(f"  Monte Carlo T={T_mc} (mu=1): E[||E||_inf]={emp_linf:.3f} <= Gaussian max UB={ub:.3f}")
    assert 0.5 * ub < emp_linf < ub
    print("  [PASS] Propositions 5 & 6 verified.\n")


if __name__ == "__main__":
    test_proposition_1()
    test_lemmas_1_2_3()
    test_brute_force_theorems_1_2_3_and_lemma_4()
    test_p0_edge_cases_corollary_1_and_prop_2()
    test_theorem_4_hadamard_barrier()
    test_proposition_3()
    test_proposition_4_eps_delta_crossover()
    test_propositions_5_and_6_linf()
    print("ALL VERIFICATION CHECKS PASSED SUCCESSFULLY!")
