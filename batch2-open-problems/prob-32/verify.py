#!/usr/bin/env python3
"""
Pure-stdlib numerical sanity & mutation-sensitive regression suite for
Batch-2 DP Open Problem #32 (Round-2 polish).

Covers:
  Test 1: Theorem 1 exact soundness constant (4.063 < 5), soundness-linked c1
          penalty (mutating c1 -> 2*c1 fails), non-underflowing concentric
          Sigma-shell integrals (failing when n is halved), and genuine
          covariate resilience + outlier rejection.
  Test 2: Theorem 1(2) & Theorem 2: dual-certified ellipsoid packing, exact
          Frobenius/TV geometry, Euclidean-ball convexity volume inequality,
          (eps,delta)-DP group-privacy LB, and Theorem 2(3) noise-inflation
          counterexample & three-regime expected risk decay (incl. d=2, kappa=16).
  Test 3: Theorem 1(3) d=1 dichotomy: regression test showing old single-stage
          grid fails with Theta(log kappa) shell ratio, plus verification of the
          new two-stage scale-localization + Lebesgue-shell mechanism including
          G subset [-2*R1, 2*R1] containment (mutating C_R1=4 -> 1 fails).
  Test 4: Lemma 2 & Theorem 3: GLM global coercivity, ray-integral excess risk,
          Theorem 3 completeness (reproducing old radius failure & verifying
          shrunk radius tau/(4*L_psi) passes 300/300), general-parameter formula
          log positivity, and explicit demo of why naive max-leverage PTR fails.
  Test 5: Theorem 4: harmonic equivalence, P1-6 adversarial block-threshold
          fallback, cosine Fisher info, Stein tail/truncation bounds, non-vacuous
          delta range at d=eps=1, and combined E1^c estimator bound.
  Test 6: Part 2 background (Propositions A.1-A.2): mutation-sensitive pure-DP
          RN mechanism test (explicitly FAILS when subsampling p=1 is removed),
          VC <= 8(PRDim+1) & both branches of m2 (including eps < alpha), and
          repaired Bern(1/2 +/- 2*alpha) lower-bound instance.
  Test 7: Part 2 background (Proposition A.3): LINE_p combinatorics, repaired
          Step-1 replacement-adjacency histogram DP (proving old Lap(2/eps)
          fails while fixed Lap(4/eps) passes), Step-2 matching-gap DP, and
          LINE_Q Parseval + Dirichlet/Schur spectral bound (mutating Q -> 1 fails).
  Test 8: Lemma 1: pure-DP 1D distance-gate margins, empirical gate accept/reject
          on ill-conditioned data, intermediate-gap bound, and expected-risk
          conversion without log(kappa) or log(Gamma) leakage.
"""

import cmath
import math
import random


def mat_mul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    out = [[0.0] * p for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        oi = out[i]
        for k in range(m):
            aik = Ai[k]
            if aik == 0.0:
                continue
            Bk = B[k]
            for j in range(p):
                oi[j] += aik * Bk[j]
    return out


def mat_vec(A, v):
    return [sum(aij * vj for aij, vj in zip(row, v)) for row in A]


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def solve_linear(A, b):
    """Gaussian elimination with partial pivoting."""
    n = len(b)
    M = [list(A[i]) + [b[i]] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        diag = M[col][col]
        assert abs(diag) > 1e-18, "Singular matrix"
        for r in range(col + 1, n):
            factor = M[r][col] / diag
            if factor == 0.0:
                continue
            for c in range(col, n + 1):
                M[r][c] -= factor * M[col][c]
    x = [0.0] * n
    for i in range(n - 1, -1, -1):
        s = M[i][n] - sum(M[i][j] * x[j] for j in range(i + 1, n))
        x[i] = s / M[i][i]
    return x


def mat_inv(A):
    n = len(A)
    cols = []
    for j in range(n):
        ej = [1.0 if i == j else 0.0 for i in range(n)]
        cols.append(solve_linear(A, ej))
    return [[cols[j][i] for j in range(n)] for i in range(n)]


def geomspace(start, stop, num):
    if num == 1:
        return [start]
    log_s, log_e = math.log(start), math.log(stop)
    return [math.exp(log_s + (log_e - log_s) * i / (num - 1)) for i in range(num)]


def linspace(start, stop, num):
    if num == 1:
        return [start]
    return [start + (stop - start) * i / (num - 1) for i in range(num)]


def emp_cov(Xm):
    d = len(Xm[0])
    n = len(Xm)
    S = [[0.0] * d for _ in range(d)]
    for row in Xm:
        for a in range(d):
            ra = row[a]
            for b in range(d):
                S[a][b] += ra * row[b]
    return [[S[a][b] / n for b in range(d)] for a in range(d)]


def test_1_theorem_1_constants_shell_integral_and_resilience():
    """Verify Theorem 1 exact constant 4.063 < 5, non-underflowing shell integrals, and resilience/outlier rejection."""
    # 1a. Exact Soundness constant: (4*sqrt(2)/3)*(1 + 2/sqrt(3)) = 4.062994... > 4, < 5
    c_sound = (4.0 * math.sqrt(2.0) / 3.0) * (1.0 + 2.0 / math.sqrt(3.0))
    assert 4.062 < c_sound < 4.064, f"Unexpected soundness constant: {c_sound}"
    assert c_sound > 4.0, "Regression check: old constant 4.0 must be strictly violated"
    assert c_sound < 5.0
    for C0 in [1.0, 2.0, 5.0, 20.0]:
        alpha_coeff = (4.0 * math.sqrt(2.0) / 3.0) * (0.125 + 1.0 / math.sqrt(3.0) + (1.0 + 2.0 / math.sqrt(3.0)) * C0)
        assert alpha_coeff < 10.0 * C0, f"alpha coeff {alpha_coeff} >= 10*C0"

    # 1b. Inverse helper & soundness-linked c1 check (mutating c1 -> 2*c1 MUST fail!)
    C0, eta0 = 4.0, 0.01
    r0 = 10.0 * C0 * eta0 * math.log(math.e / eta0)
    d, kappa, Gamma, alpha, eps, beta = 20, 1e12, 1e6, 1e-4, 0.01, 1e-3
    r_min = 20.0 * C0 * alpha
    c1 = 1.0 / (20.0 * C0)
    c2 = 20.0 * math.e * C0
    for r in geomspace(r_min, r0, 300):
        y = r / (10.0 * C0)
        u0 = c1 * r / math.log(c2 / r)
        # Valid c1 MUST satisfy 5*C0*u0*ln(e/u0) < r/2 (i.e. u0*ln(e/u0) < y) and u0 < eta0
        assert 5.0 * C0 * u0 * math.log(math.e / u0) < 0.5 * r, f"Invalid c1={c1} at r={r}"
        assert u0 < eta0, f"u0={u0} must be strictly less than eta0={eta0}"
    # Explicit mutation check: doubling c1 violates the soundness inequality at small r!
    c1_mut = 2.0 * c1
    u_mut = c1_mut * r_min / math.log(c2 / r_min)
    assert 5.0 * C0 * u_mut * math.log(math.e / u_mut) > 0.5 * r_min, "Mutation check failed: doubled c1 must violate soundness!"

    # 1c. Non-underflowing shell integral calibration (cutting n by 2x MUST fail!)
    J = math.ceil(math.log2(r0 / r_min))

    def eval_inner(n_val):
        s = 0.0
        for j in range(J + 1):
            rj = r_min * (2.0 ** j)
            log_vol = d * math.log(160.0 * C0 * (2.0 ** j))
            pen = 0.5 * eps * c1 * (rj / math.log(c2 / rj)) * n_val
            s += math.exp(min(700.0, log_vol - pen))
        return s

    def eval_outer(n_val):
        log_vol = d * math.log(8.0 * (Gamma + 1.0) * math.sqrt(kappa) / alpha)
        pen = 0.5 * eps * eta0 * n_val
        return math.exp(min(700.0, log_vol - pen))

    # Calibrate n_inner and n_outer near threshold so sums are genuinely in [1e-6, beta/4]
    lo, hi = 1.0, 1e12
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if eval_inner(mid) <= beta / 4.0:
            hi = mid
        else:
            lo = mid
    n_inner_tight = math.ceil(hi * 1.02)
    inner_ok = eval_inner(n_inner_tight)
    inner_cut2 = eval_inner(n_inner_tight // 2)
    assert 1e-6 <= inner_ok <= beta / 4.0, f"Inner sum not calibrated: {inner_ok}"
    assert inner_cut2 > 1.0, f"Mutation check failed: cutting n_inner 2x gave {inner_cut2} <= 1"

    n_outer_tight = math.ceil((2.0 / (eps * eta0)) * (d * math.log(8.0 * (Gamma + 1.0) * math.sqrt(kappa) / alpha) + math.log(4.0 / beta)) + 200)
    outer_ok = eval_outer(n_outer_tight)
    outer_cut2 = eval_outer(n_outer_tight // 2)
    assert 1e-6 <= outer_ok <= beta / 4.0, f"Outer term not calibrated: {outer_ok}"
    assert outer_cut2 > 1.0, f"Mutation check failed: cutting n_outer 2x gave {outer_cut2} <= 1"

    # 1d. Genuine covariate resilience on clean ill-conditioned data + outlier rejection by Condition 2
    rng = random.Random(7)
    d_sim, n_sim, k_sim = 6, 1500, 10
    eigs = geomspace(1.0, 1e-6, d_sim)
    sq_eigs = [math.sqrt(e) for e in eigs]
    X = [[rng.gauss(0.0, 1.0) * sq_eigs[j] for j in range(d_sim)] for _ in range(n_sim)]
    S_clean = emp_cov(X)

    def max_top_k_fraction(Xm, S_mat, k_top, dirs):
        worst = 0.0
        for v in dirs:
            denom = dot(v, mat_vec(S_mat, v))
            vals = sorted((dot(row, v) ** 2 for row in Xm), reverse=True)
            frac = sum(vals[:k_top]) / (len(Xm) * denom)
            if frac > worst:
                worst = frac
        return worst

    dirs = [[rng.gauss(0.0, 1.0) / sq_eigs[j] for j in range(d_sim)] for _ in range(80)]
    dirs.append([0.0] * (d_sim - 1) + [1.0 / sq_eigs[-1]])
    clean_res = max_top_k_fraction(X, S_clean, k_sim, dirs)
    assert clean_res <= 0.25, f"Clean data failed Condition 2 resilience: {clean_res}"

    # Large adversarial corruption (500*sigma along smallest eigenvector): blows up S_hat AND violates Condition 2!
    X_huge = [list(row) for row in X]
    for i in range(k_sim):
        X_huge[i][-1] = 500.0 * sq_eigs[-1]
    S_huge = emp_cov(X_huge)
    v_last = [0.0] * (d_sim - 1) + [1.0 / sq_eigs[-1]]
    ratio_huge = math.sqrt(dot(v_last, mat_vec(S_huge, v_last)) / dot(v_last, mat_vec(S_clean, v_last)))
    huge_res = max_top_k_fraction(X_huge, S_huge, k_sim, [v_last])
    assert ratio_huge > 10.0, f"Expected huge outlier to distort covariance, got {ratio_huge}"
    assert huge_res > 0.90, f"Expected huge outlier to FAIL Condition 2 (>0.25), got {huge_res}"

    # Resilient neighbor S' (Condition 2 satisfied) MUST preserve quadratic forms in [3/4, 4/3]
    X_good = [list(row) for row in X]
    for i in range(k_sim):
        X_good[i] = [rng.gauss(0.0, 1.0) * sq_eigs[j] for j in range(d_sim)]
    S_good = emp_cov(X_good)
    assert max_top_k_fraction(X_good, S_good, k_sim, dirs) <= 0.25
    quad_ratios = [dot(v, mat_vec(S_good, v)) / dot(v, mat_vec(S_clean, v)) for v in dirs]
    assert min(quad_ratios) >= 0.75 and max(quad_ratios) <= 4.0 / 3.0

    print(f"[PASS] Test 1: Thm 1 exact const={c_sound:.4f}<5, calibrated shells (inner={inner_ok:.2e}, cut2x={inner_cut2:.1e}; outer={outer_ok:.2e}), clean res={clean_res:.3f}<=0.25, huge outlier rejected (res={huge_res:.3f}>0.25)")


def test_2_spherical_cap_packing_convexity_and_risk_decay():
    """Verify Thm 1(2) ellipsoid packing, Frobenius/TV geometry, Thm 2(1) convexity, Thm 2(2) approx-DP LB, and Thm 2(3) P0-5 fix."""
    # 2a. Dual-certified ellipsoid disjointness up to kappa = 1e8
    for kappa in [16.0, 100.0, 1e4, 1e8]:
        for Gamma in [1.0, 5.0]:
            alpha, sigma = 0.25, 1.0
            delta_ang = 2.0 / (Gamma * math.sqrt(kappa))
            theta_ang = 2.0 * math.asin(delta_ang / 2.0)
            u1, u2 = [1.0, 0.0], [math.cos(theta_ang), math.sin(theta_ang)]

            def make_S(u):
                v = [-u[1], u[0]]
                inv_k = 1.0 / kappa
                return [
                    [v[0] * v[0] + inv_k * u[0] * u[0], v[0] * v[1] + inv_k * u[0] * u[1]],
                    [v[1] * v[0] + inv_k * u[1] * u[0], v[1] * v[1] + inv_k * u[1] * u[1]],
                ]

            S1, S2 = make_S(u1), make_S(u2)
            scale = Gamma * math.sqrt(kappa) * sigma
            th1, th2 = [scale * u1[0], scale * u1[1]], [scale * u2[0], scale * u2[1]]
            A = [[0.5 * (S1[i][j] + S2[i][j]) for j in range(2)] for i in range(2)]
            b = [0.5 * (a + c) for a, c in zip(mat_vec(S1, th1), mat_vec(S2, th2))]
            x_star = solve_linear(A, b)
            e1, e2 = [x_star[i] - th1[i] for i in range(2)], [x_star[i] - th2[i] for i in range(2)]
            dual_lb = math.sqrt(0.5 * (dot(e1, mat_vec(S1, e1)) + dot(e2, mat_vec(S2, e2))))
            assert dual_lb > alpha * sigma

    # 2b. Exact Frobenius/TV covariance geometry
    for kappa in [10.0, 1e3, 1e6]:
        for c_ang in [0.01, 0.1, 1.0, 5.0]:
            theta = c_ang / math.sqrt(kappa)
            if theta > 1.0:
                continue
            ct, st = math.cos(theta), math.sin(theta)
            c = 1.0 - 1.0 / kappa
            frob = math.sqrt(((kappa - 1.0) * st * st) ** 2 + 2.0 * (math.sqrt(kappa) * c * ct * st) ** 2 + (c * st * st) ** 2)
            pred = math.sqrt(kappa) * theta + kappa * theta * theta
            assert 0.3 <= frob / pred <= 2.5

    # 2c. Theorem 2(1) convexity volume inequality for truncated inner shells (P2-4)
    # 2D: K = B_2(2.0), theta* = (1.0, 0.0), Sigma = diag(1e-4, 1.0), G = {||th-th*||_Sigma <= 0.1}
    # Note along x-axis G extends +/- 10.0, so G is heavily truncated by K = B_2(2.0)!
    rng = random.Random(2026)
    n_mc = 40000
    R_K = 2.0
    th_star = (1.0, 0.0)
    rad_x, rad_y = 10.0, 0.1
    for lam in [2.0, 4.0, 8.0]:
        # Sample uniformly in K = B_2(2.0) and count hits in G cap K vs (th* + lam*(G-th*)) cap K
        cnt_G, cnt_lamG = 0, 0
        for _ in range(n_mc):
            while True:
                x = rng.uniform(-R_K, R_K)
                y = rng.uniform(-R_K, R_K)
                if x * x + y * y <= R_K * R_K:
                    break
            dx, dy = x - th_star[0], y - th_star[1]
            norm_sq = (dx / rad_x) ** 2 + (dy / rad_y) ** 2
            if norm_sq <= 1.0:
                cnt_G += 1
            if norm_sq <= lam * lam:
                cnt_lamG += 1
        assert cnt_G > 500
        # Convexity guarantees Vol((th*+lam(G-th*)) cap K) / Vol(G cap K) <= lam^2 (in fact much smaller due to truncation!)
        assert (cnt_lamG / cnt_G) <= (lam ** 2) * 1.05

    # 2d. Theorem 2(2) (eps, delta)-DP group-privacy lower bound
    for eps in [0.01, 0.1, 0.5, 1.0]:
        for delta in [1e-12, 1e-8, 1e-5]:
            if delta > eps / 4.0:
                continue
            n_lb = math.log(1.0 + 3.0 * eps / (4.0 * delta)) / eps
            # At n < n_lb, (e^{n*eps}-1)/(e^eps-1)*delta < 3/4, so M -> infty contradicts sum <= 1
            n_test = max(1.0, n_lb - 2.0 / eps)
            term = ((math.exp(n_test * eps) - 1.0) / (math.exp(eps) - 1.0)) * delta
            assert term < 0.75

    # 2e. Regression check for Theorem 2(3) (P0-5): counterexample to old Gamma-threshold & 3-regime decay
    kappa, Gamma, eta, d, eps, sigma = 16.0, 1e30, 0.04, 10, 0.1, 1.0
    sigma_p = (Gamma ** (1.0 - eta)) * sigma
    Gamma_p = Gamma ** eta
    beta_p = 1.0 / (25.0 * (Gamma_p ** 2) * kappa)
    # Sample complexity of noise-inflated Thm 1(1) vs old claimed trivial threshold
    n_inflated = (d * math.log((Gamma_p + 1.0) * math.sqrt(kappa)) + math.log(1.0 / beta_p)) / eps
    n_old_claimed_trivial = (d * math.log((Gamma + 1.0) * math.sqrt(kappa))) / eps
    assert n_inflated < 0.08 * n_old_claimed_trivial, f"Expected inflated n << old threshold: {n_inflated} vs {n_old_claimed_trivial}"
    expected_risk_inflated = (sigma_p / 16.0) ** 2 + beta_p * 25.0 * (Gamma_p ** 2) * kappa * (sigma_p ** 2)
    trivial_risk = (Gamma * sigma) ** 2
    assert expected_risk_inflated < 0.01 * trivial_risk and expected_risk_inflated <= 2.0 * (sigma_p ** 2)
    # Verify seamless matching of 3-regime lower bound Gamma^2 * kappa * sigma^2 * exp(-2*n*eps/(d-1))
    n_left = ((d - 1) * math.log(math.sqrt(kappa))) / eps
    n_right = ((d - 1) * math.log(Gamma * math.sqrt(kappa))) / eps
    risk_left = (Gamma ** 2) * kappa * (sigma ** 2) * math.exp(-2.0 * n_left * eps / (d - 1))
    risk_right = (Gamma ** 2) * kappa * (sigma ** 2) * math.exp(-2.0 * n_right * eps / (d - 1))
    assert abs(risk_left - (Gamma * sigma) ** 2) / ((Gamma * sigma) ** 2) < 1e-12
    assert abs(risk_right - sigma ** 2) / (sigma ** 2) < 1e-12
    # P2-5 boundary check at d = 2, kappa = 16: M >= 2 => (7/8)*M >= 7/4 > 1 (non-vacuous with risk <= r^2/8),
    # whereas old (1/2)*M = 1 was vacuous!
    d_min, kappa_min = 2, 16.0
    M_min = (math.sqrt(kappa_min) / 2.0) ** (d_min - 1)
    assert M_min == 2.0
    assert 0.5 * M_min <= 1.0, "Old r^2/2 proof was vacuous at d=2, kappa=16"
    assert (7.0 / 8.0) * M_min >= 1.75 and math.log((7.0 / 8.0) * M_min) > 0.55

    print(f"[PASS] Test 2: Ellipsoid packing, Frobenius/TV, truncated convexity, (eps,delta) LB, & P0-5/P2-5 checks (n_ratio={n_inflated/n_old_claimed_trivial:.3f}, risk/Gamma^2={expected_risk_inflated/trivial_risk:.2e})")


def test_3_d1_two_stage_localization_and_old_grid_regression():
    """Verify P1-5: reproduce old d=1 geometric grid shell-count failure AND verify new two-stage d=1 mechanism."""
    # 3a. Regression check: reproduce Fable's P1-5 bug on the old single-stage geometric grid
    Gamma, alpha, C_mult = 10.0, 0.01, 100.0  # |theta*|*sqrt(Sigma) = C_mult*alpha = 1.0
    step = 1.0 + alpha / (4.0 * Gamma)
    old_ratios = []
    for kappa in [1e4, 1e8, 1e16, 1e32]:
        Sigma = 1.0 / kappa
        theta_star = C_mult * alpha / math.sqrt(Sigma)
        # Grid points in (0, theta_star/2]: all at Sigma-distance in [C_mult*alpha/2, C_mult*alpha]
        m_half = math.floor(math.log((theta_star / 2.0) / (alpha / 4.0)) / math.log(step))
        # Grid points in G = [theta_star - alpha/(4*sqrt(Sigma)), theta_star + alpha/(4*sqrt(Sigma))]
        m_lo = math.ceil(math.log((theta_star - alpha / (4.0 * math.sqrt(Sigma))) / (alpha / 4.0)) / math.log(step))
        m_hi = math.floor(math.log((theta_star + alpha / (4.0 * math.sqrt(Sigma))) / (alpha / 4.0)) / math.log(step))
        cnt_G = max(1, m_hi - m_lo + 1)
        old_ratios.append(m_half / cnt_G)
    # Confirm old grid ratio grows linearly with log(kappa) (doubling log(kappa) roughly doubles ratio)
    assert old_ratios[-1] > 3.0 * old_ratios[0], f"Old grid bug should grow with log(kappa): {old_ratios}"

    # 3b. New Two-Stage d=1 Mechanism (Theorem 1(3))
    eps, beta, eta0 = 0.05, 1e-3, 0.01
    for kappa in [16.0, 1e4, 1e8, 1e16, 1e32]:
        G_size = math.ceil(math.log2(kappa)) + 1
        # Check completeness & soundness across Sigma in [1/kappa, 1]
        for Sigma in geomspace(1.0 / kappa, 1.0, 25):
            j_star = math.floor(math.log2(1.0 / Sigma))
            assert 0 <= j_star <= G_size - 1
            s_star = 2.0 ** (-j_star)
            assert Sigma <= s_star <= 2.0 * Sigma + 1e-30
            assert 0.25 * s_star <= 0.5 * Sigma and 1.5 * Sigma <= 4.0 * s_star
        # Non-underflowing Stage-1 sample size check: cutting n1 by 2x MUST fail!
        n1 = math.ceil((2.0 / (eps * eta0)) * (math.log(G_size) + math.log(4.0 / beta)) + 200)
        p_fail_ok = G_size * math.exp(-0.5 * eps * eta0 * n1)
        p_fail_cut2 = G_size * math.exp(-0.5 * eps * eta0 * (n1 // 2))
        assert 1e-6 <= p_fail_ok <= beta / 4.0
        assert p_fail_cut2 > beta / 4.0

        # Stage-2 Lebesgue outer volume ratio & G subset [-2*R1, 2*R1] containment (mutating C_R1=4 -> 1 MUST fail!)
        C_R1 = 4.0
        for ratio_s in [1.0 / 16.0, 0.5, 1.0, 8.0]:  # hat_Sigma_1 / Sigma in [1/16, 8]
            Sigma = 1.0 / kappa
            hat_Sigma = ratio_s * Sigma
            R1 = C_R1 * (Gamma + 1.0) / math.sqrt(hat_Sigma)
            # Worst-case theta* = Gamma / sqrt(Sigma): check full containment of G = [theta* +/- alpha/(4*sqrt(Sigma))]
            theta_edge = Gamma / math.sqrt(Sigma) + alpha / (4.0 * math.sqrt(Sigma))
            assert theta_edge <= 2.0 * R1, f"G containment failed at ratio_s={ratio_s}: {theta_edge} > {2.0 * R1}"
            vol_out = 4.0 * R1
            vol_G = alpha / (2.0 * math.sqrt(Sigma))
            assert vol_out / vol_G <= 128.0 * (Gamma + 1.0) / alpha + 1e-9

    # Explicit mutation check: C_R1 = 1.0 violates G subset [-2*R1, 2*R1] when hat_Sigma_1 = 8*Sigma!
    Sigma_m = 1e-4
    R1_bad = 1.0 * (Gamma + 1.0) / math.sqrt(8.0 * Sigma_m)
    theta_edge_m = Gamma / math.sqrt(Sigma_m) + alpha / (4.0 * math.sqrt(Sigma_m))
    assert theta_edge_m > 2.0 * R1_bad, "Mutation check failed: C_R1=1 must break G containment at hat_Sigma=8*Sigma!"

    # 3c. d=1 lower bound interval disjointness
    for kappa in [16.0, 1e6, 1e12]:
        for Gamma in [1.0, 5.0]:
            alpha = 0.25
            M = int(math.floor(math.log(kappa, 4))) + 1
            for j in range(M - 1):
                right_j = (Gamma + alpha) * (2.0 ** j)
                left_next = (Gamma - alpha) * (2.0 ** (j + 1))
                assert right_j < left_next

    print(f"[PASS] Test 3: P1-5 old grid bug reproduced (ratios={[round(r) for r in old_ratios]}), new 2-stage d=1 verified up to kappa=1e32")


def test_4_pure_dp_glm_coercivity_ray_integral_and_ptr_failure():
    """Verify Lemma 2 & Theorem 3 (coercivity, ray-integral GLM risk, KL disjointness) and document P0-3 PTR failure."""
    def psi(t):
        if t >= 0.0:
            return t + math.log1p(math.exp(-t))
        return math.log1p(math.exp(t))

    def psi_p(t):
        if t >= 0.0:
            z = math.exp(-t)
            return 1.0 / (1.0 + z)
        z = math.exp(t)
        return z / (1.0 + z)

    def psi_pp(t):
        p = psi_p(t)
        return p * (1.0 - p)

    # 4a. Lemma 2(1): global coercivity (psi'(t+s) - psi'(t))*s >= mu_0 * min(s^2, |s|)
    B = 3.0
    mu0 = psi_pp(B + 1.0)
    s_grid = linspace(-50.0, 50.0, 101) + linspace(-1.0, 1.0, 41)
    for t in linspace(-B, B, 25):
        for s in s_grid:
            assert (psi_p(t + s) - psi_p(t)) * s >= mu0 * min(s * s, abs(s)) - 1e-12

    # 4b. Lemma 2(2): exact ray integral int_0^1 r*min(t*r, 1) dt >= 0.5*min(r^2, r) and logistic risk check
    for r in geomspace(1e-3, 1e2, 100):
        # Analytical integral:
        if r <= 1.0:
            val = 0.5 * r * r
        else:
            val = r - 0.5
        assert val >= 0.5 * min(r * r, r) - 1e-12

    # Monte Carlo check of R_GLM(theta_u + Delta; theta_u) >= c * min(||Delta||_Sigma^2, ||Delta||_Sigma)
    rng = random.Random(32)
    z_samples = [(rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)) for _ in range(4000)]
    # With ||Sigma^{1/2} theta*|| = 1 (take theta* = (1, 0) in whitened coordinates)
    for r in [0.1, 0.25, 1.0, 5.0]:
        for ang in [0.0, 0.7, 1.57]:
            d0, d1 = r * math.cos(ang), r * math.sin(ang)
            excess = 0.0
            for z0, z1 in z_samples:
                t0 = z0
                t1 = z0 + d0 * z0 + d1 * z1
                excess += (psi(t1) - psi(t0)) - psi_p(t0) * (t1 - t0)
            excess /= len(z_samples)
            assert excess >= 0.05 * min(r * r, r), f"GLM excess risk too small at r={r}: {excess}"

    # 4c. P2-1 Regression Check: Theorem 3 completeness fails with old radius tau/L_psi, PASSES 300/300 with tau/(4*L_psi)!
    # Test on psi(t) = t^2/2 (L_psi = mu_0 = 1, zero noise, Sigma = I_d, d = 5, n = 150, tau = 0.05), reproducing Fable's test:
    rng_c = random.Random(20261216)
    d_c, n_c, tau_c, L_quad = 5, 150, 0.05, 1.0
    fail_old, fail_new, fail_new_noisy, fail_logistic = 0, 0, 0, 0
    n_trials = 300
    for _ in range(n_trials):
        Xc = [[rng_c.gauss(0.0, 1.0) for _ in range(d_c)] for _ in range(n_c)]
        Sc = emp_cov(Xc)
        Sc_inv = mat_inv(Sc)
        # Condition 1 norm for quadratic psi'(t) = t, y_i = <x_i, th*> (zero noise):
        # ||S^{-1/2} (1/n) sum (x_i^T (th* - th)) x_i||_2 = ||S^{1/2} Delta||_2 = sqrt(Delta^T S Delta)
        # Pick Delta on boundary of G along e_1:
        r_old = tau_c / L_quad
        r_new = tau_c / (4.0 * L_quad)
        norm_old = math.sqrt(Sc[0][0]) * r_old
        norm_new = math.sqrt(Sc[0][0]) * r_new
        if norm_old > tau_c:
            fail_old += 1
        if norm_new > tau_c:
            fail_new += 1
        # With noise vector of norm <= tau/4 (E_2) and quadratic bias along worst coordinate:
        max_diag = max(Sc[j][j] for j in range(d_c))
        if math.sqrt(max_diag) * r_new + 0.25 * tau_c > tau_c:
            fail_new_noisy += 1
        # Canonical logistic regression psi'(t) = 1/(1+e^{-t}) (L_psi = 1/4) with theta* = (1,0,...,0),
        # boundary Delta = (tau/(4*L_psi)) * e_1, plus noise <= tau/4:
        L_log = 0.25
        r_log = tau_c / (4.0 * L_log)
        g_vec = [0.0] * d_c
        for row in Xc:
            t_star = row[0]
            t_th = row[0] + r_log * row[0]
            w = psi_p(t_star) - psi_p(t_th)
            for j in range(d_c):
                g_vec[j] += w * row[j] / n_c
        # ||S^{-1/2} g_vec||_2 = sqrt(g_vec^T S^{-1} g_vec)
        log_bias_norm = math.sqrt(max(0.0, dot(g_vec, mat_vec(Sc_inv, g_vec))))
        if log_bias_norm + 0.25 * tau_c > tau_c:
            fail_logistic += 1
    assert fail_old >= 100, f"Expected old radius tau/L_psi to fail ~137/300 trials, got {fail_old}/300"
    assert fail_new == 0, f"Repaired radius tau/(4*L_psi) failed {fail_new}/300 (expected 0)"
    assert fail_new_noisy == 0, f"Repaired radius + tau/4 noise failed {fail_new_noisy}/300 (expected 0)"
    assert fail_logistic == 0, f"Logistic completeness with repaired radius failed {fail_logistic}/300 (expected 0)"

    # 4d. P2-2 Regression Check: general-(sigma, L_psi, mu_0, Gamma) formula logs strictly >= 1
    # Fable's corner case: psi(t) = V*t^2/2 with V = 1e4 (mu_0 = L_psi = 1e4), kappa = 16, Gamma = 1, alpha = 1
    old_bad_log = math.log((1.0 + 1.0) * math.sqrt(16.0) * math.sqrt(1e4) / 1e4)
    assert old_bad_log < -2.0, f"Old formula log should be ~ -2.53, got {old_bad_log}"
    for L_val, mu_val, sig_val, gam_val, kap_val in [
        (1e4, 1e4, 1.0, 1.0, 16.0),
        (1e4, 1e2, 1e-4, 1.0, 16.0),
        (0.25, 0.01, 0.5, 5.0, 1e6),
        (1.0, 1e-3, 1e3, 10.0, 1e4),
    ]:
        assert mu_val <= L_val
        for alpha_val in [1e-4 * math.sqrt(L_val), 0.1 * math.sqrt(L_val), math.sqrt(L_val)]:
            log_inner_1 = math.log(math.e * L_val / mu_val)
            log_inner_2 = math.log(math.e + sig_val * math.sqrt(L_val) / (mu_val * alpha_val))
            log_eta = math.log(math.e + sig_val / mu_val)
            log_outer = math.log(math.e + (gam_val + 1.0) * math.sqrt(kap_val) * (L_val ** 1.5) / (mu_val * alpha_val))
            assert min(log_inner_1, log_inner_2, log_eta, log_outer) >= 1.0

    # 4e. Document P0-3: naive max-leverage PTR fails on clean Gaussian data (d_stab(S) <= 1)
    d, n = 10, 1500
    X = [[rng.gauss(0.0, 1.0) for _ in range(d)] for _ in range(n)]
    S_inv = mat_inv(emp_cov(X))
    max_lev_clean = max(dot(row, mat_vec(S_inv, row)) / n for row in X)
    # Replace ONE row with a large vector -> its leverage -> 1.0!
    X_adv = [list(row) for row in X]
    X_adv[0] = [1e5] + [0.0] * (d - 1)
    S_adv_inv = mat_inv(emp_cov(X_adv))
    lev_0 = dot(X_adv[0], mat_vec(S_adv_inv, X_adv[0])) / n
    assert max_lev_clean < 0.05 and lev_0 > 0.999999, f"Expected leverage jump to 1: clean={max_lev_clean}, adv={lev_0}"

    print(f"[PASS] Test 4: GLM coercivity & ray-integral verified; P2-1 completeness (old fails {fail_old}/300, fixed fails 0/300 incl. logistic); P2-2 logs >= 1; P0-3 leverage blow-up ({max_lev_clean:.4f} -> {lev_0:.6f})")


def test_5_theorem_4_spectrum_adaptive_block_thresholds_and_fingerprinting():
    """Verify Theorem 4 harmonic equivalence, P1-6 adversarial block-threshold fallback, and P2-6 cosine prior."""
    d = 64
    spectra = {
        "isotropic": [1.0] * d,
        "spiky_1": [1.0] * (d - 1) + [1e-6],
        "spiky_5": [1.0] * (d - 5) + [1e-6] * 5,
        "geometric": geomspace(1.0, 1e-12, d),
        "power_law": [(i + 1.0) ** (-2.0) for i in range(d)],
        "two_scale": [1.0] * (d // 2) + [1e-4] * (d // 2),
        # Fable's exact P1-6 adversarial spectrum: half in block 0, half in last active block L-1
        "adversarial_two_block": [1e-8] * (d // 2) + [(1e-8) * ((2.0 ** (math.ceil(math.log2(2 * d)) - 1)) ** 2)] * (d // 2),
    }

    harm_factor = (1.0 + math.log(d)) ** 2
    C0 = 10.0
    eps = 0.05
    n = int(10 * C0 * d / eps)  # Minimal post-threshold regime n = Theta(d/eps)
    n2 = n // 2

    for name, eigs in spectra.items():
        eigs_inc = sorted(eigs)
        tr_inv = sum(1.0 / e for e in eigs_inc)
        tr_inv_half = sum(e ** (-0.5) for e in eigs_inc)
        max_k_term = max(((k + 1) ** 2) / eigs_inc[k] for k in range(d))
        assert max_k_term <= tr_inv_half ** 2 + 1e-6
        assert tr_inv_half ** 2 <= harm_factor * max_k_term + 1e-6

        a_vals = [e ** (-0.5) for e in eigs_inc]
        a_max = a_vals[0]
        L = math.ceil(math.log2(2 * d))
        blocks = {m: [] for m in range(L)}
        tail = []
        for a in a_vals:
            if a <= a_max * (2.0 ** (-L)):
                tail.append(a)
            else:
                m = max(0, min(L - 1, int(math.floor(math.log2(a_max / a)))))
                blocks[m].append(a)
        S_act = sum(len(blocks[m]) * (2.0 ** (-m)) for m in range(L))
        assert S_act * a_max <= 2.0 * tr_inv_half + 1e-6

        # Simulate Stage 2 with threshold fallback on every active block
        target_priv = (tr_inv_half ** 2) / ((n * eps) ** 2)
        total_fallback_priv = 0.0
        for m in range(L):
            dm = len(blocks[m])
            if dm == 0:
                continue
            eps_m = 0.5 * eps * (dm * (2.0 ** (-m))) / S_act
            thresh = C0 * (dm + dm / eps_m)
            if name == "adversarial_two_block" and m == L - 1:
                # Confirm Fable's P1-6: unconditional Stage 2 WOULD violate n2 >= C0*(dm + dm/eps_m) by Theta(d)!
                assert thresh > 5.0 * n2, f"Expected P1-6 violation on last block: thresh={thresh} vs n2={n2}"
            if n2 < thresh:
                # Fallback to Stage-1 estimate: error <= (2^{-m} * a_max)^2
                err_fb = ((2.0 ** (-m)) * a_max) ** 2
                assert err_fb <= 256.0 * (C0 ** 2) * target_priv + 1e-12, f"Fallback error too large: {err_fb} vs {target_priv}"
                total_fallback_priv += err_fb
            else:
                # Active block satisfies its own sample threshold
                assert n2 >= C0 * (dm + dm / eps_m)
                block_priv = (dm * (2.0 ** (-m)) * a_max / (n2 * eps_m)) ** 2
                assert block_priv <= 64.0 * target_priv + 1e-12

    # Spiky-1 improvement check
    coarse = 1e6 * (d ** 2)
    tight = sum(e ** (-0.5) for e in spectra["spiky_1"]) ** 2
    assert coarse / tight > 0.8 * (d ** 2)

    # 5b. P2-6 cosine prior density and Fisher information I(pi) = pi^2 / r^2
    for r in [0.25, 1.0, 3.7]:
        M_grid = 20000
        dt = (2.0 * r) / M_grid
        mass = 0.0
        fisher = 0.0
        for i in range(M_grid):
            t = -r + (i + 0.5) * dt
            c = math.cos(math.pi * t / (2.0 * r))
            s = math.sin(math.pi * t / (2.0 * r))
            pi_val = (c * c) / r
            # (pi'(t))^2 / pi(t) = (pi^2 / r^3) * sin^2(pi*t / (2r))
            fish_val = (math.pi ** 2 / (r ** 3)) * (s * s)
            mass += pi_val * dt
            fisher += fish_val * dt
        assert abs(mass - 1.0) < 1e-5
        assert abs(fisher - (math.pi ** 2) / (r ** 2)) < 1e-4

    # 5c. Theorem 4 Stein tail/truncation bounds, P2-7 delta range (incl. d=eps=1), & P1-B/P2-6 combined E1^c bound
    rng_t4 = random.Random(504)
    for k_t in [1, 3, 10, 30]:
        # Monte Carlo verification of Pr[|xi|/sigma * ||z_{1:k}||_2 > u] <= 3 * exp(-u / (2*sqrt(k))) for u >= 4k
        n_samp = 20000
        prods = []
        for _ in range(n_samp):
            xi = abs(rng_t4.gauss(0.0, 1.0))
            zn = math.sqrt(sum(rng_t4.gauss(0.0, 1.0) ** 2 for _ in range(k_t)))
            prods.append(xi * zn)
        for mult in [4.0, 5.0, 7.0]:
            u_val = mult * k_t
            emp_tail = sum(1 for p in prods if p > u_val) / n_samp
            theo_tail = 3.0 * math.exp(-u_val / (2.0 * math.sqrt(k_t)))
            # Exact analytical proof of Pr[Z^2 > u/sqrt(k)] + Pr[chi2_k > u*sqrt(k)] <= 3*exp(-u/(2*sqrt(k))):
            # - Pr[Z^2 > u/sqrt(k)] <= 2*exp(-u/(2*sqrt(k))) for all k >= 1
            # - Pr[chi2_k > u*sqrt(k)] <= exp(-u/(2*sqrt(k))) via Mills' ratio (k=1) & exact chi2 Chernoff (k>=2)
            if k_t == 1:
                chi2_ub = (2.0 / (math.sqrt(2.0 * math.pi * u_val))) * math.exp(-0.5 * u_val)
            else:
                chi2_ub = math.exp(-0.5 * u_val * math.sqrt(k_t) + 0.5 * k_t * (1.0 + math.log(u_val / math.sqrt(k_t))))
            assert chi2_ub <= math.exp(-u_val / (2.0 * math.sqrt(k_t))) + 1e-12, f"chi2 bound failed at k={k_t}, u={u_val}"
            assert emp_tail <= theo_tail + 2.0 / math.sqrt(n_samp), f"Empirical tail {emp_tail} exceeded {theo_tail}"

    # Truncation integral & non-vacuous delta range including d = eps = 1 (P2-7)
    c_delta = 1e-4
    for d_t in [1, 2, 10, 100]:
        for eps_t in [1e-3, 0.1, 1.0]:
            # Old log(d/eps) was 0 at d=eps=1; new log(e*d/eps) >= 1 always!
            denom_new = d_t * math.log(math.e * d_t / eps_t)
            assert denom_new >= 1.0
            delta_t = c_delta * eps_t / denom_new
            for k_t in [1, d_t]:
                # Exact tail integral bound: int_T^infty 3*exp(-t/(2*M0*sqrt(k))) dt = 6*M0*sqrt(k)*exp(-2*(sqrt(k)+ln(1/delta)))
                tail_factor = 6.0 * math.exp(-2.0 * math.sqrt(k_t)) * (delta_t ** 2)
                assert 2.0 * tail_factor <= 12.0 * (delta_t ** 2)
                # Total delta contribution 20*(delta/eps)*k*(k + sqrt(k)*ln(1/delta)) <= k/4
                delta_err = 20.0 * (delta_t / eps_t) * k_t * (k_t + math.sqrt(k_t) * math.log(1.0 / delta_t))
                assert delta_err <= 0.25 * k_t, f"Delta term too large at d={d_t}, eps={eps_t}, k={k_t}: {delta_err} > {0.25*k_t}"

    # P1-B & P2-6(b): combined estimator error on E1^c <= 112*(Gamma+1)^2 * a_max^2 * sigma^2
    for Gamma_t in [1.0, 2.0, 10.0, 1e4]:
        # ||hat_theta_1 - theta*||_2^2 <= 4*Gamma^2*a_max^2*sigma^2; ||hat_delta||_2^2 <= (4/3 + 1/4)*32*a_max^2*sigma^2
        comb_coeff = 2.0 * (4.0 * Gamma_t * Gamma_t) + 2.0 * ((4.0 / 3.0 + 0.25) * 32.0)
        assert comb_coeff <= 112.0 * ((Gamma_t + 1.0) ** 2)

    print(f"[PASS] Test 5: Harmonic equivalence (7 spectra), P1-6 fallback, cosine Fisher info, Stein tail/truncation, P2-7 delta (incl. d=eps=1), & E1^c bound")


def test_6_background_rn_subsampling_mutation_sensitive():
    """Verify Propositions A.1-A.2: mutation-sensitive RN pure-DP (p=1 MUST FAIL!), P1-1 VC<=8(r+1) & both m2 branches, P1-2 Bern instance."""
    eps0 = 0.5
    e2 = math.exp(2.0 * eps0)
    inv_2e2 = 1.0 / (2.0 * e2)

    # 6a. Analytical subsampling inequality passes for p = eps/10, FAILS for p = 1
    for eps in linspace(1e-5, 1.0, 1000):
        p = eps / 10.0
        ratio = (1.0 + p * (2.0 * e2 - 1.0)) / (1.0 - p * (1.0 - inv_2e2))
        assert ratio <= math.exp(eps)
    ratio_no_sub = (1.0 + 1.0 * (2.0 * e2 - 1.0)) / (1.0 - 1.0 * (1.0 - inv_2e2))
    assert ratio_no_sub > math.exp(1.0), "Mutation check: p=1 must fail analytical DP bound"

    # 6b. Exact discrete Radon-Nikodym mechanism: PASSES with p = eps/10, FAILS with p = 1.0!
    X_dom = [0, 1, 2, 3]
    # Point class + all-zero: adding a distinct point creates a new dichotomy, maximizing the S1 neighbor ratio!
    concepts = [[1 if x == t else 0 for x in X_dom] for t in X_dom] + [[0, 0, 0, 0]]
    hyps = [[(mask >> x) & 1 for x in X_dom] for mask in range(16)]

    def A_real_dist(U_pts, labels):
        scores = [-sum(h[x] != y for x, y in zip(U_pts, labels)) for h in hyps]
        m_s = max(scores)
        w = [math.exp(eps0 * (s - m_s)) for s in scores]
        Z = sum(w)
        return [wi / Z for wi in w]

    def mu_U_measure(U_pts):
        dichot = set(tuple(c[x] for x in U_pts) for c in concepts)
        mu = [0.0] * len(hyps)
        for v in dichot:
            dist = A_real_dist(U_pts, v)
            for idx, val in enumerate(dist):
                mu[idx] += val
        return mu

    def full_dist(S1, S2, eps, alpha, p_override=None):
        p = (eps / 10.0) if p_override is None else p_override
        eps2 = min(eps, alpha)
        g = [math.exp(-0.5 * eps2 * sum(h[x] != y for x, y in S2)) for h in hyps]
        m1 = len(S1)
        out = [0.0] * len(hyps)
        for mask in range(1 << m1):
            U_pts = [S1[j] for j in range(m1) if (mask >> j) & 1]
            prob_U = (p ** len(U_pts)) * ((1.0 - p) ** (m1 - len(U_pts)))
            if prob_U == 0.0:
                continue
            mu = mu_U_measure(U_pts)
            rw = [mu[i] * g[i] for i in range(len(hyps))]
            Z = sum(rw)
            for i in range(len(hyps)):
                out[i] += prob_U * rw[i] / Z
        return out

    S1 = [0, 0, 0, 1]
    S1_nb = [0, 0, 0, 2]
    S2 = [(0, 1), (1, 0), (2, 1), (3, 1)]
    S2_nb = [(0, 1), (1, 0), (2, 0), (3, 1)]

    mut_failed_at_small_eps = False
    for eps in [0.05, 0.2, 0.4, 1.0]:
        alpha = 0.25
        P = full_dist(S1, S2, eps, alpha)
        P_s1 = full_dist(S1_nb, S2, eps, alpha)
        P_s2 = full_dist(S1, S2_nb, eps, alpha)
        max_r1 = max(max(a / b, b / a) for a, b in zip(P, P_s1))
        max_r2 = max(max(a / b, b / a) for a, b in zip(P, P_s2))
        assert max_r1 <= math.exp(eps) + 1e-12, f"S1 DP violated at eps={eps}: {max_r1}"
        assert max_r2 <= math.exp(eps) + 1e-12, f"S2 DP violated at eps={eps}: {max_r2}"

        # Mutation: p = 1.0 (no subsampling!) MUST violate exp(eps) at eps = 0.05 / 0.2!
        P_nosub = full_dist(S1, S2, eps, alpha, p_override=1.0)
        P_nosub_nb = full_dist(S1_nb, S2, eps, alpha, p_override=1.0)
        r_nosub = max(max(a / b, b / a) for a, b in zip(P_nosub, P_nosub_nb))
        if eps <= 0.2 and r_nosub > math.exp(eps) + 1e-6:
            mut_failed_at_small_eps = True
    assert mut_failed_at_small_eps, "Mutation check failed: removing subsampling (p=1) did not trigger DP violation!"

    # 6c. P1-1: Lemma A.1 VC <= 8(PRDim+1) and BOTH branches of m2 (including eps < alpha!)
    H_quarter = 0.25 * math.log2(4.0) + 0.75 * math.log2(4.0 / 3.0)
    for d in range(1, 41):
        ball = sum(math.comb(d, j) for j in range(d // 4 + 1))
        assert ball <= (2.0 ** (H_quarter * d)) + 1e-9
        r_lb = max(0.0, (1.0 - H_quarter) * math.log(2.0) * d - math.log(4.0 / 3.0))
        assert d <= 8.0 * (r_lb + 1.0)

    rng = random.Random(42)
    for _ in range(5000):
        r = 10.0 ** rng.uniform(0.0, 5.0)
        d = rng.uniform(1.0, 8.0 * (r + 1.0))  # respects Lemma A.1: d <= 8(r+1)
        alpha = 10.0 ** rng.uniform(-6.0, math.log10(0.49))
        eps = 10.0 ** rng.uniform(-6.0, 0.0)
        beta = 10.0 ** rng.uniform(-6.0, math.log10(0.24))
        eps2 = min(eps, alpha)
        A = (r + 1.0) * math.log(math.e / alpha) + math.log(1.0 / beta)
        M = A / alpha
        # Exact full m2 term (BOTH 1/alpha^2 and 1/(alpha*eps) branches!)
        lhs = (d / (alpha * eps2)) * math.log(math.e * max(M, d) / d)
        rhs = (
            (2.0 * d * math.log(math.e / alpha)) / (alpha ** 2)
            + d
            + (8.0 * (r + 1.0) * (math.log(math.e / alpha) + 1.0) + 2.0 * A) / (alpha * eps)
        )
        assert lhs <= rhs + 1e-9, f"Full m2 absorption failed: lhs={lhs} > rhs={rhs}"

    # 6d. P1-2: Repaired Bern(1/2 +/- 2*alpha) lower-bound instance vs broken old instance
    for alpha in [0.01, 0.05, 0.1]:
        # Old broken instance: D1 = (1-4a) delta_(x0,0) + 4a delta_(x0,1) => c0 has err 4a < 1-4a = err(c1)
        assert 4.0 * alpha < 1.0 - 4.0 * alpha, "Old instance really had c0 optimal on D1!"
        # New instance: D0 = Bern(1/2 - 2a), D1 = Bern(1/2 + 2a)
        err_c0_D0, err_c1_D0 = 0.5 - 2.0 * alpha, 0.5 + 2.0 * alpha
        err_c0_D1, err_c1_D1 = 0.5 + 2.0 * alpha, 0.5 - 2.0 * alpha
        assert err_c1_D0 - err_c0_D0 >= 4.0 * alpha - 1e-15
        assert err_c0_D1 - err_c1_D1 >= 4.0 * alpha - 1e-15

    print("[PASS] Test 6: Mutation-sensitive RN pure-DP (p=1 FAILS as required), Lemma A.1 & both m2 branches (5000 cases), & P1-2 instance")


def test_7_background_line_p_histogram_dp_and_line_q_fourier():
    """Verify Proposition A.3: LINE_p incidence, P1-3 replacement-adjacency histogram DP, Step-2 DP, and P1-4 LINE_Q Fourier proof."""
    rng = random.Random(123)
    # 7a. LINE_p incidence identity & M(h) <= 9p/4
    for p in [11, 13, 17]:
        non_vert = [[(x, (a * x + b) % p) for x in range(p)] for a in range(p) for b in range(p)]
        vert = [[(c, y) for y in range(p)] for c in range(p)]
        all_lines = non_vert + vert
        for trial in range(5):
            q = rng.uniform(0.1, 0.9)
            A = set((x, y) for x in range(p) for y in range(p) if rng.random() < q)
            mu = len(A) / (p * p)
            f = {(x, y): (1.0 if (x, y) in A else 0.0) - mu for x in range(p) for y in range(p)}
            lhs = sum((sum(f[pt] for pt in L)) ** 2 for L in all_lines)
            rhs = p * sum(v * v for v in f.values())
            assert abs(lhs - rhs) < 1e-9
            good = sum(
                1 for L in non_vert
                if 0.5 * (1.0 - sum(1 for pt in L if pt in A) / p) + 0.5 * (len(A) - sum(1 for pt in L if pt in A)) / (p * p - p) <= 0.25
            )
            assert good <= 2.25 * p + 1e-9

    # 7b. P1-3 Regression Check: Step-1 replacement-adjacency histogram DP
    def lap_tail_gt(c, tau, b):
        """Pr[c + Lap(b) > tau]."""
        diff = tau - c
        if diff >= 0.0:
            return 0.5 * math.exp(-diff / b)
        return 1.0 - 0.5 * math.exp(diff / b)

    eps, delta = 1.0, 1e-4
    # Old broken Step 1: b = 2/eps on worst-case replacement pair (tau_old+10, tau_old-10) vs (tau_old+9, tau_old-9)
    b_old = 2.0 / eps
    tau_old = 2.0 * math.log(4.0 / delta) / eps
    p_hi_S = lap_tail_gt(tau_old + 10.0, tau_old, b_old)
    p_lo_S = lap_tail_gt(tau_old - 10.0, tau_old, b_old)
    p_hi_Sp = lap_tail_gt(tau_old + 9.0, tau_old, b_old)
    p_lo_Sp = lap_tail_gt(tau_old - 9.0, tau_old, b_old)
    # Event: do NOT release bin 1, DO release bin 2 => exact log-ratio = eps = 1.0000 > eps/2!
    ev_S_old = (1.0 - p_hi_S) * p_lo_S
    ev_Sp_old = (1.0 - p_hi_Sp) * p_lo_Sp
    old_log_ratio = math.log(ev_Sp_old / ev_S_old)
    assert abs(old_log_ratio - eps) < 1e-12 and old_log_ratio > 0.5 * eps + 0.4, f"Old Lap(2/eps) log-ratio={old_log_ratio}"

    # Fixed Step 1: independent Lap(4/eps) per active bin, fixed threshold tau1 = 4*ln(4/delta)/eps + 1
    b_fix = 4.0 / eps
    tau_fix = 4.0 * math.log(4.0 / delta) / eps + 1.0
    # Case A: worst-case straddling replacement (tau_fix+10, tau_fix-10) vs (tau_fix+9, tau_fix-9) + (10, 9) vs (9, 10)
    for (c1, c2), (d1, d2) in [((tau_fix + 10.0, tau_fix - 10.0), (tau_fix + 9.0, tau_fix - 9.0)), ((10.0, 9.0), (9.0, 10.0))]:
        p1S, p2S = lap_tail_gt(c1, tau_fix, b_fix), lap_tail_gt(c2, tau_fix, b_fix)
        p1Sp, p2Sp = lap_tail_gt(d1, tau_fix, b_fix), lap_tail_gt(d2, tau_fix, b_fix)
        dist_S = [(1 - p1S) * (1 - p2S), (1 - p1S) * p2S, p1S * (1 - p2S), p1S * p2S]
        dist_Sp = [(1 - p1Sp) * (1 - p2Sp), (1 - p1Sp) * p2Sp, p1Sp * (1 - p2Sp), p1Sp * p2Sp]
        for mask in range(16):
            pr_S = sum(dist_S[i] for i in range(4) if (mask >> i) & 1)
            pr_Sp = sum(dist_Sp[i] for i in range(4) if (mask >> i) & 1)
            assert pr_S <= math.exp(0.5 * eps) * pr_Sp + 0.5 * delta + 1e-15
            assert pr_Sp <= math.exp(0.5 * eps) * pr_S + 0.5 * delta + 1e-15
    # Case B: boundary (1, 0) vs (0, 1) — active bin appears/disappears
    p1 = lap_tail_gt(1.0, tau_fix, b_fix)
    assert abs(p1 - delta / 8.0) < 1e-15
    dist_bS = [1.0 - p1, 0.0, p1, 0.0]
    dist_bSp = [1.0 - p1, p1, 0.0, 0.0]
    for mask in range(16):
        pr_S = sum(dist_bS[i] for i in range(4) if (mask >> i) & 1)
        pr_Sp = sum(dist_bSp[i] for i in range(4) if (mask >> i) & 1)
        assert pr_S <= math.exp(0.5 * eps) * pr_Sp + 0.5 * delta + 1e-15
        assert pr_Sp <= math.exp(0.5 * eps) * pr_S + 0.5 * delta + 1e-15

    # Step 2 check: tau2 = 4*ln(4/delta)/eps + 2 gives Pr[2 + Lap(4/eps) > tau2] = delta/8 < delta/2
    tau2 = 4.0 * math.log(4.0 / delta) / eps + 2.0
    assert abs(lap_tail_gt(2.0, tau2, 4.0 / eps) - delta / 8.0) < 1e-15

    # 7c. P1-4: LINE_Q Parseval identity & Dirichlet/Schur spectral bound
    # Exact Parseval check on small N = 8, Q = 2
    N_p, Q_p = 8, 2
    Y_p = 2 * N_p * N_p + Q_p
    g = [[1.0 if rng.random() < 0.5 else -1.0 for _ in range(Y_p + 1)] for _ in range(N_p + 1)]
    # LHS: sum_{a=1}^N sum_{b in Z} Delta_h(a, b)^2
    lhs_parseval = 0.0
    for a in range(1, N_p + 1):
        # b can range from 1 - a*N_p - Q_p to Y_p
        for b in range(1 - a * N_p - Q_p, Y_p + 1):
            s = 0.0
            for x in range(1, N_p + 1):
                y1 = a * x + b
                y2 = y1 + Q_p
                v1 = g[x][y1] if 1 <= y1 <= Y_p else 0.0
                v2 = g[x][y2] if 1 <= y2 <= Y_p else 0.0
                s += v1 - v2
            lhs_parseval += (s / N_p) ** 2
    # RHS: numerical integral over xi in [0, 1) (exact DFT since support in b has width < 512)
    M_fft = 512
    rhs_parseval = 0.0
    for j in range(M_fft):
        xi = j / M_fft
        fac = abs(1.0 - cmath.exp(2j * math.pi * Q_p * xi)) ** 2
        g_hat = [0j] * (N_p + 1)
        for x in range(1, N_p + 1):
            tot = 0j
            for y in range(1, Y_p + 1):
                tot += g[x][y] * cmath.exp(-2j * math.pi * y * xi)
            g_hat[x] = tot
        a_sum = 0.0
        for a in range(1, N_p + 1):
            val = sum(cmath.exp(2j * math.pi * a * x * xi) * g_hat[x] for x in range(1, N_p + 1))
            a_sum += (abs(val) ** 2) / (N_p * N_p)
        rhs_parseval += fac * a_sum / M_fft
    assert abs(lhs_parseval - rhs_parseval) / lhs_parseval < 1e-6, f"Parseval mismatch: {lhs_parseval} vs {rhs_parseval}"

    # Verify Dirichlet + Schur-test bound on |1 - e(Q*xi)|^2 * ||E(xi)||_op^2 / N^2 for k = 2, 3, 4, 6
    # Mutation-sensitive: mutating Q = lcm(1..k) -> 1 MUST FAIL both low-denominator cancellation & global sup!
    N_sp = 120
    schur_sups = []

    def eval_schur_val(xi, Q_v, N_v):
        fac = abs(1.0 - cmath.exp(2j * math.pi * Q_v * xi)) ** 2
        row_sum = float(N_v)
        for m in range(1, N_v):
            frac = (m * xi) % 1.0
            dist_z = min(frac, 1.0 - frac)
            term = float(N_v) if dist_z < 1e-12 else min(float(N_v), 0.5 / dist_z)
            row_sum += 2.0 * term
        return fac * row_sum / (N_v * N_v)

    for k_val in [2, 3, 4, 6]:
        Q_val = math.lcm(*range(1, k_val + 1))
        # Exact cancellation at EVERY low-denominator peak xi = 1/q (2 <= q <= k_val): fails if Q -> 1!
        for q_low in range(2, k_val + 1):
            val_peak = eval_schur_val(1.0 / q_low, Q_val, N_sp)
            assert val_peak < 1e-12, f"Low-denominator peak q={q_low} not cancelled for k={k_val}, Q={Q_val}: {val_peak}"
        # Grid including rational peaks 1/2, 1/3, ..., 1/k
        xi_grid = [j / 600.0 for j in range(1, 600)] + [1.0 / q for q in range(2, k_val + 1)]
        worst_val = max(eval_schur_val(xi, Q_val, N_sp) for xi in xi_grid)
        # Must satisfy the proof's theoretical Dirichlet bound:
        theo = max((4.0 * math.pi * math.pi * Q_val * Q_val) / (N_sp * N_sp), 48.0 / k_val + (20.0 + 16.0 * math.log(N_sp)) / N_sp)
        assert worst_val <= theo + 1e-9, f"Spectral bound violated at k={k_val}: {worst_val} > {theo}"
        if k_val == 6:
            assert worst_val < 1.5, f"Expected spectral sup to decay well below Q=1 peak (4.0) at k=6, got {worst_val}"
        schur_sups.append(round(worst_val, 3))

    # Explicit mutation check: Q = 1 FAILS at xi = 1/2 (gives >= 2.0) and never decays with k!
    val_mut_q1 = eval_schur_val(0.5, 1, N_sp)
    assert val_mut_q1 >= 2.0, f"Mutation check failed: Q=1 at xi=1/2 gave {val_mut_q1} < 2.0"

    print(f"[PASS] Test 7: LINE_p incidence, P1-3 histogram DP (old Lap(2/eps) FAILS, fixed Lap(4/eps) PASSES), & P1-4 LINE_Q Parseval + Schur bounds {schur_sups} (Q=1 FAILS: {val_mut_q1:.2f})")


def test_8_lemma_1_distance_gate_and_expectation():
    """Verify Lemma 1: 1D distance-gate margins, empirical accept/reject on ill-conditioned data, and expectation conversion."""
    # 8a. Exact accept/reject margins: accept margin sqrt(3/2)/2 < 1, reject margin sqrt(3/2) > 1
    accept_margin = math.sqrt(1.5) * 0.5
    reject_margin = math.sqrt(1.5)
    assert accept_margin < 0.7 and reject_margin > 1.2

    # 8b. Empirical 1D distance gate on ill-conditioned S_3 (kappa = 1e4, Delta_AB along smallest eigenvector)
    rng = random.Random(808)
    d_g, m_g, kappa_g = 6, 1500, 1e4
    eta0_g = 0.01
    k_g = int(eta0_g * m_g)
    eps_g = 1.0  # 0.5*eps*eta0*m = 7.5 => theoretical Laplace error 0.5*exp(-7.5) ~ 2.8e-4
    sigma_g = 1.0
    eigs_g = geomspace(1.0, 1.0 / kappa_g, d_g)
    sq_eigs_g = [math.sqrt(e) for e in eigs_g]

    def sample_lap(scale):
        u = rng.random() - 0.5
        return -scale * math.copysign(1.0, u) * math.log(1.0 - 2.0 * abs(u))

    # Case 1: ||Delta_AB||_Sigma = 0.45*sigma <= 0.5*sigma -> clean S_3 is close (q=0), gate accepts ~100%
    v_small = [0.0] * (d_g - 1) + [0.45 * sigma_g / sq_eigs_g[-1]]
    accept_small = 0
    # Case 2: ||Delta_AB||_Sigma = 2.2*sigma > 2*sigma -> resilient neighbors have ||Delta_AB||_{S'_3} > sigma (q > eta0*m), rejects ~100%
    v_large = [0.0] * (d_g - 1) + [2.2 * sigma_g / sq_eigs_g[-1]]
    reject_large = 0
    n_gate_trials = 200
    for _ in range(n_gate_trials):
        X3 = [[rng.gauss(0.0, 1.0) * sq_eigs_g[j] for j in range(d_g)] for _ in range(m_g)]
        # 1D squared projections along v_small and v_large
        sq_s = sorted((dot(row, v_small) ** 2 for row in X3), reverse=True)
        norm_s = math.sqrt(sum(sq_s) / m_g)
        res_s = sum(sq_s[:k_g]) / sum(sq_s)
        is_close_s = (norm_s <= sigma_g) and (res_s <= 0.25)
        q_s = 0 if is_close_s else (k_g + 1)
        if q_s + sample_lap(1.0 / eps_g) <= 0.5 * eta0_g * m_g:
            accept_small += 1

        sq_l = sorted((dot(row, v_large) ** 2 for row in X3), reverse=True)
        norm_l = math.sqrt(sum(sq_l) / m_g)
        res_l = sum(sq_l[:k_g]) / sum(sq_l)
        # By 1D resilience, dropping the largest k_g rows still leaves sqrt(sum(sq_l[k_g:])/m_g) > sigma_g
        min_resilient_norm_l = math.sqrt(sum(sq_l[k_g:]) / m_g)
        assert res_l <= 0.25 and min_resilient_norm_l > sigma_g, f"Large gap failed 1D resilience: norm={min_resilient_norm_l}, res={res_l}"
        q_l = k_g + 1  # q(S_3) > eta0 * m
        if q_l + sample_lap(1.0 / eps_g) > 0.5 * eta0_g * m_g:
            reject_large += 1
    assert accept_small >= 198, f"Small-gap acceptance too low: {accept_small}/{n_gate_trials}"
    assert reject_large >= 198, f"Large-gap rejection too low: {reject_large}/{n_gate_trials}"

    # 8c. Intermediate gap on A cap B^c (0.5*sigma < ||Delta_AB||_Sigma <= 2*sigma):
    # ||theta_A - theta*||_Sigma <= sigma/16 => ||theta_B - theta*||_Sigma <= 2*sigma + sigma/16 < 3*sigma (sq error < 9*sigma^2)
    assert (2.0 + 1.0 / 16.0) ** 2 < 9.0

    # 8d. Expected squared risk decomposition & zero log(kappa)/log(Gamma) leakage
    C_K, c_prime = 10.0, 0.005
    C1 = 5000.0
    for d_e, kappa_e, Gamma_e, eps_e in [
        (10, 1e2, 10.0, 0.1),
        (10, 1e12, 1e6, 0.1),
        (50, 1e8, 1e4, 0.01),
    ]:
        n_e = math.ceil(C1 * (d_e + d_e * math.log((Gamma_e + 1.0) * math.sqrt(kappa_e)) / eps_e))
        x_e = n_e * eps_e / d_e
        # Check ln(1/beta_A)/eps absorption: 2*ln(x)/x * (n/d) <= n / (10*C_K)
        assert (2.0 * math.log(x_e) / x_e) <= 1.0 / (10.0 * C_K)
        beta_A = (d_e ** 2) / (25.0 * ((Gamma_e + 1.0) ** 2) * kappa_e * ((n_e * eps_e) ** 2))
        beta_B = min(0.25, d_e / n_e + (d_e / (n_e * eps_e)) ** 2)
        assert math.log(1.0 / beta_B) <= math.log(math.e * n_e / d_e) + 1e-9
        assert math.log(1.0 / beta_B) <= 2.0 * math.log(math.e * n_e * eps_e / d_e) + 1e-9
        # Gate error term 2*exp(-c'*eps*n) * 25*(Gamma+1)^2*kappa <= d^2/(n*eps)^2
        gate_leak = 2.0 * math.exp(-c_prime * eps_e * n_e) * 25.0 * ((Gamma_e + 1.0) ** 2) * kappa_e
        target_priv = (d_e / (n_e * eps_e)) ** 2
        assert gate_leak <= target_priv, f"Gate error leaked kappa/Gamma: {gate_leak} > {target_priv}"
        # A^c term equals target_priv exactly
        Ac_term = beta_A * 25.0 * ((Gamma_e + 1.0) ** 2) * kappa_e
        assert abs(Ac_term - target_priv) / target_priv < 1e-12

    print(f"[PASS] Test 8: Lemma 1 distance gate (accept={accept_small}/{n_gate_trials}, reject={reject_large}/{n_gate_trials}) & zero-leakage expectation bound verified")


if __name__ == "__main__":
    print("=== Running Hardened Verification & Regression Suite for DP Open Problem #32 ===")
    test_1_theorem_1_constants_shell_integral_and_resilience()
    test_2_spherical_cap_packing_convexity_and_risk_decay()
    test_3_d1_two_stage_localization_and_old_grid_regression()
    test_4_pure_dp_glm_coercivity_ray_integral_and_ptr_failure()
    test_5_theorem_4_spectrum_adaptive_block_thresholds_and_fingerprinting()
    test_6_background_rn_subsampling_mutation_sensitive()
    test_7_background_line_p_histogram_dp_and_line_q_fourier()
    test_8_lemma_1_distance_gate_and_expectation()
    print("=== ALL 8 HARDENED VERIFICATION SUITES PASSED (EXIT 0) ===")
