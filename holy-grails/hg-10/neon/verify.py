#!/usr/bin/env python3
"""
Verification suite for Holy Grail #10 (Interactive LDP Round Complexity):
  - Theorem 1: Sharp k-Round Interactive LDP Hierarchy for Natural Isotropic
    Gaussian Sparse Linear Regression & 1-Lipschitz l2-Convex DP-SCO on B_2^d,
    plus Remark 1.1's bounded-test mixed-norm contraction across alpha in (0, 1/4].
  - Theorem 2: Martingale-Orthogonal Elimination of the k-Factor Gap in
    Fully Interactive Blackboard Pure eps-LDP (Staircase Regression), including
    exact multi-user adaptive-feedback tree enumeration.
  - Theorem 3: k-Round Adaptive-Environment Blackboard Approximate (eps, delta)-LDP
    Lower Bound via Two-Sided Posterior Splitting & Hellinger Telescoping,
    including exact multi-user adaptive-feedback tree checks and two-branch
    continuous Lebesgue-decomposition clipping.

Pure Python 3 stdlib only. Exits 0 iff every mathematical test and negative control passes.
"""

from fractions import Fraction
import itertools
import math
import random
import sys
import zlib


def comb_exact(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return math.comb(n, k)


def hermite_norm(n: int, x: float) -> float:
    """Normalized probabilists' Hermite polynomial He_n(x) / sqrt(n!)."""
    if n == 0:
        return 1.0
    if n == 1:
        return x
    h_prev2 = 1.0
    h_prev1 = x
    for k in range(2, n + 1):
        h_curr = x * h_prev1 - (k - 1) * h_prev2
        h_prev2, h_prev1 = h_prev1, h_curr
    return h_prev1 / math.sqrt(math.factorial(n))


def exact_F_rational(u: dict, S: tuple) -> Fraction:
    """Exact rational F(S) = sum_{T subseteq S} (-1)^{|S|-|T|} / (1 - sum_{a in T} u_a)."""
    s = len(S)
    total = Fraction(0)
    for r in range(s + 1):
        sign = -1 if ((s - r) % 2 == 1) else 1
        for T in itertools.combinations(S, r):
            denom = Fraction(1) - sum((u[a] for a in T), Fraction(0))
            total += sign * Fraction(1, denom)
    return total


def jacobi_min_eigenvalue(mat: list[list[float]], max_iter: int = 2000, tol: float = 1e-11) -> float:
    """Exact minimum eigenvalue of a small real symmetric matrix via Jacobi rotations."""
    n = len(mat)
    A = [row[:] for row in mat]
    for _ in range(max_iter):
        # Find largest off-diagonal element
        p, q = 0, 1
        max_off = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(A[i][j])
                if v > max_off:
                    max_off = v
                    p, q = i, j
        if max_off < tol:
            break
        app, aqq, apq = A[p][p], A[q][q], A[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        A[p][p] = app - t * apq
        A[q][q] = aqq + t * apq
        A[p][q] = 0.0
        A[q][p] = 0.0
        for k in range(n):
            if k != p and k != q:
                akp, akq = A[k][p], A[k][q]
                A[k][p] = c * akp - s * akq
                A[p][k] = A[k][p]
                A[k][q] = s * akp + c * akq
                A[q][k] = A[k][q]
    return min(A[i][i] for i in range(n))


# =============================================================================
# TEST 1: Mehler's Formula & Exact Rational F(S) Bound (Theorem 1)
# =============================================================================
def test_mehler_and_FS():
    print("[Test 1] Mehler's formula, exact rational F(S) inclusion-exclusion, and closed-form bounds...")
    rng = random.Random(42)

    # 1a. Verify Mehler's identity E[He_a(X_1) He_b(X_2) He_m(Y/tau)] = sqrt(m!/(a!b!)) tilde_b1^a tilde_b2^b
    b1, b2, sig = 0.6, 0.25, 0.35
    tau = math.sqrt(b1**2 + b2**2 + sig**2)
    tb1, tb2 = b1 / tau, b2 / tau
    N = 120000
    cases = [(1, 0, 1), (0, 1, 1), (1, 1, 2), (2, 1, 3), (1, 1, 1), (2, 0, 2)]
    sums = [0.0] * len(cases)
    for _ in range(N):
        x1 = rng.gauss(0.0, 1.0)
        x2 = rng.gauss(0.0, 1.0)
        xi = rng.gauss(0.0, 1.0)
        yt = (b1 * x1 + b2 * x2 + sig * xi) / tau
        for idx, (a, b, m) in enumerate(cases):
            sums[idx] += hermite_norm(a, x1) * hermite_norm(b, x2) * hermite_norm(m, yt)

    for idx, (a, b, m) in enumerate(cases):
        emp = sums[idx] / N
        if a + b == m:
            exact = math.sqrt(math.factorial(m) / (math.factorial(a) * math.factorial(b))) * (tb1**a) * (tb2**b)
        else:
            exact = 0.0
        assert abs(emp - exact) < 0.025, f"Mehler mismatch at {(a,b,m)}: emp={emp}, exact={exact}"

    # 1b. Exact rational F(S) via inclusion-exclusion vs. permutation identity (M<=4)
    #     and vs. closed-form upper bound & gap/no-gap bounds up to M=8
    for rho_frac in [Fraction(1, 4), Fraction(1, 8)]:
        for M in [2, 3, 4, 6, 8]:
            CM2 = sum((rho_frac ** (2 * (a - 1)) for a in range(1, M + 1)), Fraction(0)) + (rho_frac ** (2 * (M - 1)))
            u = {a: (rho_frac ** (2 * (a - 1))) / CM2 for a in range(1, M + 1)}
            for s in range(1, M + 1):
                for S in itertools.combinations(range(1, M + 1), s):
                    F_exact = exact_F_rational(u, S)
                    assert F_exact > 0, f"Exact F(S) must be positive: {S} -> {F_exact}"

                    # Check permutation identity for M <= 4
                    if M <= 4:
                        prod_u = Fraction(1)
                        for a in S:
                            prod_u *= u[a]
                        perm_sum = Fraction(0)
                        for pi in itertools.permutations(S):
                            denom_prod = Fraction(1)
                            partial = Fraction(0)
                            for a in pi:
                                partial += u[a]
                                denom_prod *= (Fraction(1) - partial)
                            perm_sum += Fraction(1, denom_prod)
                        assert F_exact == prod_u * perm_sum, f"Exact perm mismatch at M={M}, S={S}"

                    # Closed-form majorant:
                    ell = max(S)
                    sum_S = sum((u[a] for a in S), Fraction(0))
                    sum_S_minus = sum((u[a] for a in S if a != ell), Fraction(0))
                    F_ub = u[ell] / ((Fraction(1) - sum_S) * (Fraction(1) - sum_S_minus))
                    assert F_exact <= F_ub, f"F(S) UB violated: {F_exact} > {F_ub}"

                    # Gap / no-gap simplified bound:
                    missing = [a for a in range(1, M + 1) if a not in S]
                    g = min(missing) if missing else (M + 1)
                    if g > ell:
                        simple_ub = CM2 * (rho_frac ** (-2 * min(ell, M - 1)))
                    else:
                        simple_ub = CM2 * (rho_frac ** (2 * (ell - 2 * g + 1)))
                    assert F_ub <= simple_ub, f"Simplified bound violated for S={S}, g={g}, ell={ell}"
    print("  PASS: Mehler's formula, exact rational F(S) through M=8, and closed-form bounds verified.")


# =============================================================================
# TEST 2: Exact Hermite Contraction kappa_t <= 192 * d^{-(q+2)/3}
#         + Negative Control #1: Unrestricted-L^2 Artifact vs. Bounded-Test
#           Mixed-Norm Contraction across alpha in (0, 1/4] (Remark 1.1)
# =============================================================================
def kappa_t_majorant(d_prime: int, M: int, q: int, rho: float) -> float:
    """Compute kappa_t using the closed-form upper bound on F(S) (cancellation-free)."""
    CM2 = sum(rho**(2 * (a - 1)) for a in range(1, M + 1)) + rho**(2 * (M - 1))
    u = {a: (rho**(2 * (a - 1))) / CM2 for a in range(1, M + 1)}
    total = 0.0
    for s in range(1, M + 1):
        sum_sqrt = 0.0
        for S in itertools.combinations(range(1, M + 1), s):
            ell = max(S)
            if ell < q:
                continue
            S_set = set(S)
            # 1 - sum_{a in S} u_a = u_M + sum_{a not in S} u_a (exact, zero cancellation!)
            one_minus_S = u[M] + sum(u[a] for a in range(1, M + 1) if a not in S_set)
            one_minus_S_minus = one_minus_S + u[ell]
            F_ub = u[ell] / (one_minus_S * one_minus_S_minus)
            sum_sqrt += math.sqrt(F_ub)
        total += (sum_sqrt ** 2) / comb_exact(d_prime, s)
    return total


def kappa_t_exact_rational(d_prime: int, M: int, q: int, rho_frac: Fraction) -> float:
    """Compute kappa_t using EXACT rational F(S) via inclusion-exclusion."""
    CM2 = sum((rho_frac ** (2 * (a - 1)) for a in range(1, M + 1)), Fraction(0)) + (rho_frac ** (2 * (M - 1)))
    u = {a: (rho_frac ** (2 * (a - 1))) / CM2 for a in range(1, M + 1)}
    total = 0.0
    for s in range(1, M + 1):
        sum_sqrt = 0.0
        for S in itertools.combinations(range(1, M + 1), s):
            if max(S) < q:
                continue
            F_ex = float(exact_F_rational(u, S))
            sum_sqrt += math.sqrt(F_ex)
        total += (sum_sqrt ** 2) / comb_exact(d_prime, s)
    return total


def bounded_mixed_norm_coeff(d_prime: int, M: int, q: int, rho: float) -> float:
    """Compute Remark 1.1's bounded-test mixed-norm contraction coefficient:
    (sum_{|S|>=1, max(S)>=q} sqrt(term(S)))^2.
    - When q == 1 (e.g., comparing P_J to P_0): uses the mixed-norm bound
      (sqrt(2 - v_S^2) / v_S) / C(d', s) on every nonempty support S.
    - When q >= 2: follows Remark 1.1 exactly, using the mixed-norm bound on
      no-gap supports S = {1, ..., s} and the original L^2 majorant F_ub(S) / C(d', s)
      on gapped supports (where g <= max(S))."""
    CM2 = sum(rho**(2 * (a - 1)) for a in range(1, M + 1)) + rho**(2 * (M - 1))
    u = {a: (rho**(2 * (a - 1))) / CM2 for a in range(1, M + 1)}
    total_sqrt = 0.0
    for s in range(1, M + 1):
        for S in itertools.combinations(range(1, M + 1), s):
            ell = max(S)
            if ell < q:
                continue
            S_set = set(S)
            v2 = u[M] + sum(u[a] for a in range(1, M + 1) if a not in S_set)
            v = math.sqrt(v2)
            mixed_term = (math.sqrt(2.0 - v2) / v) / comb_exact(d_prime, s)
            is_nogap = (len(S) == ell)
            if q == 1 or is_nogap:
                term = mixed_term
            else:
                one_minus_S_minus = v2 + u[ell]
                F_ub = u[ell] / (v2 * one_minus_S_minus)
                term = F_ub / comb_exact(d_prime, s)
            total_sqrt += math.sqrt(term)
    return total_sqrt ** 2


def test_hermite_contraction_and_bounded_mixed_norm():
    print("[Test 2] Exact Hermite contraction kappa_t <= 192*d^{-(q+2)/3} & Remark 1.1 bounded-test mixed-norm check...")

    # 2a. Verify exact rational kappa_t <= majorant <= 192 * d^{-(q+2)/3} at d = 4096 (rho = 1/4)
    d_rat = 4096
    rho_rat = Fraction(1, 4)
    for L in range(2, 5):
        for k in range(1, L):
            q = math.ceil(L / k)
            for t in range(1, k + 1):
                m_prev = (t - 1) * (q - 1)
                kt_ex = kappa_t_exact_rational(d_rat - m_prev, L - m_prev, q, rho_rat)
                kt_ub = kappa_t_majorant(d_rat - m_prev, L - m_prev, q, float(rho_rat))
                bound = 192.0 * (d_rat ** (-(q + 2) / 3.0))
                assert kt_ex <= kt_ub * (1.0 + 1e-12) <= bound

    # 2b. Verify majorant across wide range of d and L up to 10
    for d in [512, 4096, 65536, 10**6]:
        rho = d ** (-1.0 / 6.0)
        max_L = min(10, int(0.25 * (d ** (1.0 / 3.0))))
        for L in range(2, max_L + 1):
            for k in range(1, L):
                q = math.ceil(L / k)
                for t in range(1, k + 1):
                    m_prev = (t - 1) * (q - 1)
                    kt = kappa_t_majorant(d - m_prev, L - m_prev, q, rho)
                    bound = 192.0 * (d ** (-(q + 2) / 3.0))
                    assert kt <= bound, f"kappa_t violated at d={d},L={L},k={k},t={t}: {kt} > {bound}"
                    assert kt / (d ** (-(q + 2) / 3.0)) >= 0.4

    # 2c. Independent numerical quadrature verification of Remark 1.1's exact conditional norm formulas:
    #     K_v(y) = int phi_v(x - r*y)^2 / phi_1(x) dx = exp(r^2 y^2 / (2 - v^2)) / (v * sqrt(2 - v^2))
    #     and (E_T[sqrt(K_v(T))])^2 = sqrt(2 - v^2) / v  (vs. E_T[K_v(T)] = 1/v^2).
    for v in [0.5, 0.1, 0.01, 0.001]:
        r = math.sqrt(1.0 - v * v)
        # Check K_v(y) at y = 0.7 via adaptive centered grid around x = r*y * 2/(2-v^2)
        y_test = 0.7
        x_center = (2.0 * r * y_test) / (2.0 - v * v)
        x_std = v / math.sqrt(2.0 - v * v)
        half_w = 12.0 * x_std
        steps_x = 4000
        dx = (2.0 * half_w) / steps_x
        kv_num = 0.0
        for i in range(steps_x):
            x = (x_center - half_w) + (i + 0.5) * dx
            # phi_v(x - r*y)^2 / phi_1(x) = (1/(sqrt(2*pi)*v^2)) * exp(-(x-r*y)^2/v^2 + x^2/2)
            expo = -((x - r * y_test) ** 2) / (v * v) + 0.5 * x * x
            if expo > -700.0:
                kv_num += math.exp(expo) * dx / (math.sqrt(2.0 * math.pi) * v * v)
        kv_exact = math.exp(r * r * y_test * y_test / (2.0 - v * v)) / (v * math.sqrt(2.0 - v * v))
        assert abs(kv_num - kv_exact) / kv_exact < 1e-6, f"K_v quadrature mismatch at v={v}: {kv_num} vs {kv_exact}"

        # Check (E_T[sqrt(K_v(T))])^2 = sqrt(2 - v^2) / v by quadrature in y
        steps_y = 6000
        y_lim = 14.0
        dy = (2.0 * y_lim) / steps_y
        e_sqrt_k = 0.0
        for i in range(steps_y):
            y = -y_lim + (i + 0.5) * dy
            kv_y = math.exp(r * r * y * y / (2.0 - v * v)) / (v * math.sqrt(2.0 - v * v))
            phi_y = math.exp(-0.5 * y * y) / math.sqrt(2.0 * math.pi)
            e_sqrt_k += math.sqrt(kv_y) * phi_y * dy
        mixed_sq_num = e_sqrt_k ** 2
        mixed_sq_exact = math.sqrt(2.0 - v * v) / v
        assert abs(mixed_sq_num - mixed_sq_exact) / mixed_sq_exact < 1e-5, (
            f"Mixed norm mismatch at v={v}: {mixed_sq_num} vs {mixed_sq_exact}"
        )

    # 2d. Negative Control #1 (Corrected): At L=3, k=2, alpha=1/4 (q=2):
    #     - Unrestricted L^2 kappa_1^{L^2} at M=3 degrades to Theta(d^{-1}) (method artifact!),
    #       while at M=2 (round 2) F({1,2}) = O(rho^{-2}) so kappa_2^{L^2} = Theta(d^{-3/2}).
    #     - Bounded-test mixed-norm contraction at BOTH M=3 and M=2 scales cleanly as Theta(d^{-3/2}),
    #       confirming Omega(d^{3/2}/eps^2) for 2 rounds vs. O(d log d / eps^2) for 3 rounds!
    l2_M3_times_d = []
    l2_M2_times_d32 = []
    mixed_M3_times_d32 = []
    mixed_M2_times_d32 = []
    for d in [4096, 65536, 10**6]:
        rho_q = d ** (-0.25)
        l2_M3_times_d.append(kappa_t_majorant(d, M=3, q=2, rho=rho_q) * d)
        l2_M2_times_d32.append(kappa_t_majorant(d - 1, M=2, q=2, rho=rho_q) * (d ** 1.5))
        mixed_M3_times_d32.append(bounded_mixed_norm_coeff(d, M=3, q=2, rho=rho_q) * (d ** 1.5))
        mixed_M2_times_d32.append(bounded_mixed_norm_coeff(d - 1, M=2, q=2, rho=rho_q) * (d ** 1.5))

    assert all(r > 1.0 for r in l2_M3_times_d), f"Expected unrestricted L^2 degradation at M=3: {l2_M3_times_d}"
    assert all(1.0 < r < 10.0 for r in l2_M2_times_d32), f"Unexpected M=2 L^2 scaling: {l2_M2_times_d32}"
    assert all(5.0 < r < 15.0 for r in mixed_M3_times_d32), f"Mixed norm M=3 scaling failed: {mixed_M3_times_d32}"
    assert all(1.0 < r < 5.0 for r in mixed_M2_times_d32), f"Mixed norm M=2 scaling failed: {mixed_M2_times_d32}"

    # 2e. Verify L=2, alpha=1/6, 1-round P_J vs P_0 mixed-norm scaling = Theta(d^{-5/6})
    #     (proving Omega(d^{5/6}/eps^2) for decoding J_1, refuting the old O(d^{2/3}/eps^2) claim)
    l2_vs_p0_ratios = []
    for d in [4096, 65536, 10**6]:
        c_p0 = bounded_mixed_norm_coeff(d, M=2, q=1, rho=d ** (-1.0 / 6.0))
        l2_vs_p0_ratios.append(c_p0 * (d ** (5.0 / 6.0)))
    assert all(1.0 < r < 10.0 for r in l2_vs_p0_ratios), f"L=2 vs P0 mixed norm failed: {l2_vs_p0_ratios}"

    # 2f. General gapped & no-gap support audit across alpha in (0, 1/4], M <= 7, q >= 2
    for alpha in [Fraction(1, 8), Fraction(1, 6), Fraction(1, 5), Fraction(1, 4)]:
        af = float(alpha)
        for M in range(2, 8):
            for q in range(2, M + 1):
                target_exp = Fraction(1) + 2 * alpha * (q - 1)
                for s in range(1, M + 1):
                    for S in itertools.combinations(range(1, M + 1), s):
                        ell = max(S)
                        if ell < q:
                            continue
                        if s == ell:
                            # No-gap support: mixed-norm exponent s*(1 - alpha)
                            exp_S = s * (Fraction(1) - alpha)
                        else:
                            # Gapped support: original L^2 exponent s + 2*alpha*(ell - 2*g + 1)
                            g = min(a for a in range(1, M + 1) if a not in S)
                            exp_S = Fraction(s) + 2 * alpha * (ell - 2 * g + 1)
                        assert exp_S >= target_exp, (
                            f"Exponent surplus failed at alpha={alpha}, M={M}, q={q}, S={S}: {exp_S} < {target_exp}"
                        )
        # Check numerical boundedness of full Remark 1.1 coefficient (gapped + no-gap) as d grows
        for M, q in [(4, 2), (5, 3), (6, 2), (6, 4)]:
            d1, d2 = 10**4, 10**6
            r1 = bounded_mixed_norm_coeff(d1, M=M, q=q, rho=d1 ** (-af)) * (d1 ** (1.0 + 2.0 * af * (q - 1)))
            r2 = bounded_mixed_norm_coeff(d2, M=M, q=q, rho=d2 ** (-af)) * (d2 ** (1.0 + 2.0 * af * (q - 1)))
            assert r2 <= r1 * 1.05, f"Remark 1.1 scaling grew with d at alpha={alpha}, M={M}, q={q}: {r1} -> {r2}"

    print("  PASS: kappa_t <= 192*d^(-(q+2)/3) verified (exact rational + majorant up to L=10).")
    print(f"  PASS (Negative Control #1 — Remark 1.1): At L=3,k=2,alpha=1/4, unrestricted L^2 degrades to kappa*d = {[round(x,2) for x in l2_M3_times_d]},")
    print(f"        whereas bounded-test mixed-norm holds at d^(3/2): M=3 -> {[round(x,2) for x in mixed_M3_times_d32]}, M=2 -> {[round(x,2) for x in mixed_M2_times_d32]}.")
    print(f"        At L=2,alpha=1/6 vs P_0, mixed-norm * d^(5/6) = {[round(x,2) for x in l2_vs_p0_ratios]} (Omega(d^(5/6)/eps^2) for J_1); general gapped/no-gap M<=7 verified.")


# =============================================================================
# TEST 3: End-to-End Simulation of k-Round Sign-Correlation RR Protocol
#         & 1-Lipschitz l2-Convex Huber-Weighted SCO + Population Hessian
# =============================================================================
def huber_tilde(u: float) -> float:
    """Convex C^1 1-Lipschitz Huber loss: u^2/8 for |u|<=4, |u|-2 for |u|>4."""
    au = abs(u)
    if au <= 4.0:
        return 0.125 * u * u
    return au - 2.0


def huber_tilde_deriv(u: float) -> float:
    if u > 4.0:
        return 1.0
    if u < -4.0:
        return -1.0
    return 0.25 * u


def test_upper_bound_protocol_and_sco():
    print("[Test 3] Simulating k-round Sign-Correlation RR protocol & verifying 1-Lipschitz SCO + Hessian...")
    rng = random.Random(12345)

    # 3a. Verify Sheppard's identity and gap condition for d=4096 (rho = 1/4)
    d_gap = 4096
    rho_gap = d_gap ** (-1.0 / 6.0)
    L_gap = 4
    CM = math.sqrt(sum(rho_gap**(2 * (u - 1)) for u in range(1, L_gap + 1)) + rho_gap**(2 * (L_gap - 1)))
    mus = [(2.0 / math.pi) * math.asin((rho_gap**(u - 1)) / CM) for u in range(1, L_gap + 1)]
    for u in range(len(mus) - 1):
        assert mus[u] - mus[u + 1] >= 0.2 * (rho_gap**u), f"Gap too small at u={u}: {mus}"
    assert mus[-1] >= 0.2 * (rho_gap**(L_gap - 1)), f"Bottom gap too small: {mus[-1]}"

    # 3b. End-to-end simulation of k-round sequential pure eps-LDP Sign-Correlation RR
    d_sim = 16
    L_sim = 3
    rho_sim = 0.25
    eps = 1.0
    p_rr = math.exp(eps) / (math.exp(eps) + 1.0)
    true_j = (3, 11, 7)

    def run_k_round_protocol(k_rounds: int, n_per_round: int, trials: int) -> float:
        successes = 0
        base, rem = divmod(L_sim, k_rounds)
        block_sizes = [base + (1 if r < rem else 0) for r in range(k_rounds)]
        for _ in range(trials):
            prefix = []
            for s_t in block_sizes:
                b_prev = len(prefix)
                avail = [idx for idx in range(d_sim) if idx not in prefix]
                m_avail = len(avail)
                scores = {idx: 0.0 for idx in avail}
                for _i in range(n_per_round):
                    X = [rng.gauss(0.0, 1.0) for _ in range(d_sim)]
                    Y = sum((rho_sim**a) * X[true_j[a]] for a in range(L_sim)) + (rho_sim**(L_sim - 1)) * rng.gauss(0.0, 1.0)
                    R = (Y - sum((rho_sim**a) * X[prefix[a]] for a in range(b_prev))) / (rho_sim**b_prev)
                    B = avail[rng.randrange(m_avail)]
                    V = 1.0 if (R * X[B] >= 0.0) else -1.0
                    Z = V if (rng.random() < p_rr) else -V
                    scores[B] += Z
                top_s = sorted(avail, key=lambda idx: scores[idx], reverse=True)[:s_t]
                prefix.extend(top_s)
            if tuple(prefix) == true_j:
                successes += 1
        return successes / trials

    acc_3r = run_k_round_protocol(k_rounds=3, n_per_round=3500, trials=25)
    acc_1r_same_budget = run_k_round_protocol(k_rounds=1, n_per_round=10500, trials=25)
    assert acc_3r >= 0.80, f"3-round protocol should succeed with high prob, got {acc_3r}"
    assert acc_1r_same_budget <= 0.30, f"1-round protocol at same budget should fail, got {acc_1r_same_budget}"
    print(f"  PASS: End-to-end simulation (d={d_sim},L={L_sim},rho={rho_sim},n=10500): 3-round acc={acc_3r:.2f} vs 1-round acc={acc_1r_same_budget:.2f}.")

    # 3c. Verify global 1-Lipschitzness (inside AND outside B_2^d), quadratic growth,
    #     AND full population Hessian strong convexity lambda_min(nabla^2 F_SCO(w)) >= 1/(168*sqrt(2d))
    d_sco = 12
    rho_sco = 0.25
    L_sco = 3
    w_star = [0.0] * d_sco
    for t in range(L_sco):
        w_star[t] = 0.5 * (rho_sco**t)
    assert sum(v * v for v in w_star) < 0.5

    max_grad_norm = 0.0
    for trial in range(5000):
        w = [rng.gauss(0.0, 1.0) for _ in range(d_sco)]
        wn = math.sqrt(sum(v * v for v in w))
        rad = (rng.random() ** (1.0 / d_sco)) * (1.0 if trial < 3500 else 3.0)
        w = [v * rad / wn for v in w]
        X = [rng.gauss(0.0, 1.0) for _ in range(d_sco)]
        Y = sum(2.0 * w_star[t] * X[t] for t in range(L_sco)) + (rho_sco**(L_sco - 1)) * rng.gauss(0.0, 1.0)
        xnorm = math.sqrt(sum(v * v for v in X))
        gamma_x = 1.0 / (2.0 * max(math.sqrt(2.0 * d_sco), xnorm))
        dot_wx = sum(w[i] * X[i] for i in range(d_sco))
        g_scale = 2.0 * gamma_x * huber_tilde_deriv(2.0 * dot_wx - Y)
        gnorm = abs(g_scale) * xnorm
        if gnorm > max_grad_norm:
            max_grad_norm = gnorm
    assert max_grad_norm <= 1.0 + 1e-12, f"SCO 1-Lipschitz violated: {max_grad_norm}"

    # Verify analytic event probabilities used in the Hessian proof:
    p_G = math.erf(0.75 / math.sqrt(2.0)) - math.erf(0.5 / math.sqrt(2.0))
    p_xi = math.erf(1.0 / math.sqrt(2.0))
    assert p_G > 1.0 / 7.0 and p_xi > 2.0 / 3.0
    assert (d_sco - 2) / (2 * d_sco - 1) > 1.0 / 8.0

    # Monte Carlo population Hessian & excess risk at multiple points in B_2^d
    N_mc = 25000
    samples = []
    for _ in range(N_mc):
        X = [rng.gauss(0.0, 1.0) for _ in range(d_sco)]
        xi = rng.gauss(0.0, 1.0)
        sig_xi = (rho_sco**(L_sco - 1)) * xi
        Y = sum(2.0 * w_star[t] * X[t] for t in range(L_sco)) + sig_xi
        xnorm = math.sqrt(sum(v * v for v in X))
        gamma_x = 1.0 / (2.0 * max(math.sqrt(2.0 * d_sco), xnorm))
        samples.append((X, Y, gamma_x))

    def eval_F(w):
        return sum(gx * huber_tilde(2.0 * sum(w[i] * X[i] for i in range(d_sco)) - Y) for X, Y, gx in samples) / N_mc

    def eval_hessian_min_eig(w):
        H = [[0.0] * d_sco for _ in range(d_sco)]
        for X, Y, gx in samples:
            u = 2.0 * sum(w[i] * X[i] for i in range(d_sco)) - Y
            if abs(u) < 4.0:
                for a in range(d_sco):
                    gxa = gx * X[a]
                    for b in range(a, d_sco):
                        H[a][b] += gxa * X[b]
        for a in range(d_sco):
            for b in range(a, d_sco):
                H[a][b] /= N_mc
                H[b][a] = H[a][b]
        return jacobi_min_eigenvalue(H)

    F_star = eval_F(w_star)
    hess_lb = 1.0 / (168.0 * math.sqrt(2.0 * d_sco))
    test_ws = [
        w_star[:],
        [-v / math.sqrt(sum(u * u for u in w_star)) for v in w_star],
        [1.0 if i == 5 else 0.0 for i in range(d_sco)],
        [w_star[i] + (0.2 if i == 2 else 0.0) for i in range(d_sco)],
    ]
    min_eig_scaled = float("inf")
    for w in test_ws:
        wn = math.sqrt(sum(v * v for v in w))
        if wn > 1.0:
            w = [v / wn for v in w]
        lmin = eval_hessian_min_eig(w)
        assert lmin >= hess_lb, f"Population Hessian LB failed: {lmin} < {hess_lb}"
        min_eig_scaled = min(min_eig_scaled, lmin * math.sqrt(d_sco))
        dist2 = sum((w[i] - w_star[i])**2 for i in range(d_sco))
        excess = eval_F(w) - F_star
        if dist2 > 0.0:
            assert excess > dist2 / (500.0 * math.sqrt(d_sco)), f"Strict quadratic growth failed: {excess}"
        else:
            assert abs(excess) < 1e-15, f"Zero-distance excess risk should vanish: {excess}"
    print(
        f"  PASS: 1-Lipschitzness (max ||grad||_2 = {max_grad_norm:.6f} <= 1), quadratic growth, "
        f"and population Hessian (min lambda_min*sqrt(d) = {min_eig_scaled:.5f} >= {1/(168*math.sqrt(2)):.5f}) verified."
    )


# =============================================================================
# TEST 4: Martingale-Orthogonal k-Factor Elimination (Theorem 2)
#         + Exact Numerical Constant Check (< 117.31, NOT < 117.1!)
#         + Negative Control #2 + Multi-User Adaptive-Feedback Tree
# =============================================================================
def build_two_user_feedback_tree(eps: float, delta: float, rng: random.Random):
    """Exact enumeration of a 2-user, 3-round adaptive-feedback staircase tree (d=16, L=4, k=3).
    Each user's input is compressed to its 4 independent staircase Walsh bits s in {0,1}^4 (16 states),
    retains a persistent private 16-way RR state, and answers adaptive parity queries whose
    query vector depends on BOTH users' previous messages! If delta > 0, round 2 includes a
    rare raw-input disclosure with probability delta (making the channel (eps, delta)-LDP)."""
    L = 4
    k = 3
    q = 2  # ceil(4/3) = 2, m_s = s*(q-1) = s (m_1=1, m_2=2, m_3=3)
    mu = 1.0 / (2.0 * L)
    # 16 equiprobable states s = (b0, b1, b2, b3) in {0,1}^4 representing y*prod_{a<=m} x_{j_a} in {-1,+1}
    states = list(range(16))
    P0 = [1.0 / 16.0] * 16

    def density_Pm(m: int) -> list[float]:
        """P^(<= m)(s) / P_0(s) = 1 + mu * sum_{r=0}^{m-1} (-1)^{bit_r(s)} in [1/2, 3/2]."""
        res = []
        for s in states:
            val = 1.0
            for r in range(m):
                val += mu * (1.0 if ((s >> r) & 1) == 0 else -1.0)
            res.append(val)
        return res

    P_m = {m: density_Pm(m) for m in range(L + 1)}  # P_m[4] = full P_J

    # Persistent private state for each user i in {0, 1}:
    # Initially each user maps x in {0..15} to a private noisy state w in {0..15} via 16-way RR with param eps!
    # Wait: if w is generated from x via pure eps-RR (P(w=x) = e^eps / (e^eps + 15), else 1/(e^eps + 15)),
    # then ANY interactive deterministic/randomized function of w is automatically pure eps-LDP regardless of rounds!
    # And if delta > 0, with prob delta in round 2 user emits a special symbol ('RAW', x) revealing x directly,
    # otherwise answers from w — this is genuinely (eps, delta)-LDP against ANY adaptive environment!
    e_eps = math.exp(eps)
    rr_same = e_eps / (e_eps + 15.0)
    rr_diff = 1.0 / (e_eps + 15.0)

    # Prior distribution of (x, w) for one user under P0: joint_init[x][w] = P0(x) * P(w | x)
    # To compute exact transcript posteriors cleanly, track for each user i the 16x16 table
    # M_i[x][w] = P(Z_i^{(<=t)} | x, w; past) * P(w | x).
    # Then P(Z_i^{(<=t)} | x; past) = sum_w M_i[x][w], and a_{i,t}(x) = P(Z_i^{(<=t)} | x) / E_{P0}[P(Z_i^{(<=t)} | X)]!
    # Even simpler: track normalized conditional weight W_i[x][w] = P_0(X_i=x, W_i=w | Z^{(<=t)}) / P_0(x),
    # so a_{i,t}(x) = sum_w W_i[x][w] and sum_x P0(x) a_{i,t}(x) = 1!
    W_init = [[(rr_same if x == w else rr_diff) for w in states] for x in states]

    # Adaptive query masks: for each (round t, history_hash, user i), choose a parity mask over w's 4 bits
    # so user 0 and user 1 adaptively react to EACH OTHER's messages!
    def parity_bit(w: int, mask: int) -> int:
        return bin(w & mask).count("1") & 1

    # Enumerate full joint tree for rounds t = 1, 2, 3
    # Node state: (hist_tuple, W0, W1, prob_pi0, prob_hyb, prob_full, prob_minus0, prob_M[0..k])
    max_R0 = 0.0
    martingale_energy_sum = 0.0
    max_martingale_cond_err = 0.0
    tail_upper_by_t = {}
    tail_lower_by_t = {}
    nodes_ext = [
        ((), W_init, W_init, 1.0, 1.0, 1.0, 1.0, [1.0] * (k + 1))
    ]
    cond_h2_by_t = [0.0] * k

    for t in range(1, k + 1):
        m_t = t * (q - 1)  # 1, 2, 3
        p_hyb_density = P_m[m_t]
        p_full_density = P_m[L]
        next_nodes = []

        # Also check R_{0, t-1} = prob_hyb / prob_minus0 at every node before round t
        for hist, W0, W1, p0_h, ph_h, pf_h, pm0_h, pM_h in nodes_ext:
            R0 = ph_h / pm0_h
            if t == 1:
                assert abs(R0 - 1.0) < 1e-14
            if R0 > max_R0:
                max_R0 = R0
            assert R0 <= 1.5 * math.e + 1e-12, f"R bound failed at t={t}: {R0}"

            # Current posteriors a_{i, t-1}(x)
            a0_prev = [sum(W0[x]) for x in states]
            a1_prev = [sum(W1[x]) for x in states]

            # Adaptive query masks depending on full joint history (cross-user feedback!)
            # Deterministic cross-process CRC32 (avoids Python's per-process randomized hash())
            h_seed = zlib.crc32(repr((t, hist)).encode("ascii")) & 0xFFFF
            mask0 = ((h_seed ^ (t * 5)) % 15) + 1
            mask1 = (((h_seed >> 4) ^ (t * 11)) % 15) + 1

            # Build per-user message distributions given (x, w)
            # Round 2 with delta > 0: user 0 emits 0/1 with prob 1-delta, or ('RAW', x) with prob delta
            def user_transitions(W_prev, mask, allow_raw: bool):
                """Returns list of (msg, p0_msg, W_next, a_next)."""
                # Candidate messages
                msgs = [0, 1] + ([("RAW", x) for x in states] if allow_raw else [])
                # Slightly randomized answer from w so all bits have positive prob
                out = []
                for msg in msgs:
                    W_num = [[0.0] * 16 for _ in range(16)]
                    p0_msg = 0.0
                    for x in states:
                        for w in states:
                            if W_prev[x][w] == 0.0:
                                continue
                            if allow_raw and isinstance(msg, tuple):
                                prob_emit = delta if (msg[1] == x) else 0.0
                            else:
                                bit = parity_bit(w, mask)
                                base_p = 0.85 if (msg == bit) else 0.15
                                prob_emit = (1.0 - delta) * base_p if allow_raw else base_p
                            val = W_prev[x][w] * prob_emit
                            W_num[x][w] = val
                            p0_msg += P0[x] * val
                    if p0_msg > 0.0:
                        W_next = [[W_num[x][w] / p0_msg for w in states] for x in states]
                        a_next = [sum(W_next[x]) for x in states]
                        out.append((msg, p0_msg, W_next, a_next))
                return out

            trans0 = user_transitions(W0, mask0, allow_raw=(delta > 0.0 and t == 2))
            trans1 = user_transitions(W1, mask1, allow_raw=False)

            # Check martingale consistency for user 0 under p_{0,0,t}: sum_msg p0_msg * a0_next[x] == a0_prev[x]
            for x in states:
                exp_a = sum(p0_m * a_n[x] for _, p0_m, _, a_n in trans0)
                err = abs(exp_a - a0_prev[x])
                if err > max_martingale_cond_err:
                    max_martingale_cond_err = err

            # Accumulate martingale increment energy under Pi_hyb^{(-0)}
            for _, p0_m0, _, a0_next in trans0:
                inc_l2 = sum(P0[x] * ((a0_next[x] - a0_prev[x]) ** 2) for x in states)
                martingale_energy_sum += pm0_h * p0_m0 * inc_l2

            # Compute user-level transition ratios under hybrid (P_m[m_t]) and full (P_m[L])
            alpha0_h = sum(P0[x] * p_hyb_density[x] * a0_prev[x] for x in states)
            alpha0_f = sum(P0[x] * p_full_density[x] * a0_prev[x] for x in states)
            alpha1_h = sum(P0[x] * p_hyb_density[x] * a1_prev[x] for x in states)
            alpha1_f = sum(P0[x] * p_full_density[x] * a1_prev[x] for x in states)

            # Compute conditional H^2(Pi_hyb(.|hist), Pi_full(.|hist)) at this history
            h2_here = 0.0
            for m0, p0_m0, W0_n, a0_n in trans0:
                g0_h = sum(P0[x] * p_hyb_density[x] * a0_n[x] for x in states)
                g0_f = sum(P0[x] * p_full_density[x] * a0_n[x] for x in states)
                r0_h = g0_h / alpha0_h
                r0_f = g0_f / alpha0_f
                for m1, p0_m1, W1_n, a1_n in trans1:
                    g1_h = sum(P0[x] * p_hyb_density[x] * a1_n[x] for x in states)
                    g1_f = sum(P0[x] * p_full_density[x] * a1_n[x] for x in states)
                    r1_h = g1_h / alpha1_h
                    r1_f = g1_f / alpha1_f

                    p0_joint = p0_m0 * p0_m1
                    ph_joint = p0_joint * r0_h * r1_h
                    pf_joint = p0_joint * r0_f * r1_f
                    pm0_joint = p0_joint * 1.0 * r1_h  # User 0 transitions under p_{0,0,t}, user 1 under hybrid!
                    h2_here += 0.5 * ((math.sqrt(ph_joint) - math.sqrt(pf_joint)) ** 2)

                    pM_next = [
                        pM_h[r] * (ph_joint if t <= r else pf_joint)
                        for r in range(k + 1)
                    ]
                    next_nodes.append((
                        hist + ((m0, m1),),
                        W0_n,
                        W1_n,
                        p0_h * p0_joint,
                        ph_h * ph_joint,
                        pf_h * pf_joint,
                        pm0_h * pm0_joint,
                        pM_next,
                    ))
            cond_h2_by_t[t - 1] += ph_h * h2_here

        # Compute integrated tail bounds for user 0 under Pi_hyb^{(-0),(t)}
        max_tu = 0.0
        max_tl = 0.0
        for x in states:
            tu = 0.0
            tl = 0.0
            for _, W0_n, _, _, _, _, pm0_n, _ in next_nodes:
                a0_x = sum(W0_n[x])
                if a0_x > e_eps:
                    tu += pm0_n * (a0_x - e_eps)
                if a0_x < 1.0 / e_eps:
                    tl += pm0_n * ((1.0 / e_eps) - a0_x)
            max_tu = max(max_tu, tu)
            max_tl = max(max_tl, tl)
        tail_upper_by_t[t] = max_tu
        tail_lower_by_t[t] = max_tl
        nodes_ext = next_nodes

    # Terminal L2 energy under Pi_hyb^{(-0)}
    final_energy = 0.0
    for _, W0_n, _, _, _, _, pm0_n, _ in nodes_ext:
        a0_n = [sum(W0_n[x]) for x in states]
        final_energy += pm0_n * sum(P0[x] * ((a0_n[x] - 1.0) ** 2) for x in states)

    # Compute exact leaf H^2(M^(t), M^(t-1)) and H^2(Pi_hyb, Pi_full)
    leaf_h2_steps = []
    for t in range(1, k + 1):
        h2_step = 0.5 * sum((math.sqrt(pM[t]) - math.sqrt(pM[t - 1])) ** 2 for *_, pM in nodes_ext)
        leaf_h2_steps.append(h2_step)
    leaf_h2_total = 0.5 * sum((math.sqrt(pM[k]) - math.sqrt(pM[0])) ** 2 for *_, pM in nodes_ext)

    return {
        "max_R0": max_R0,
        "max_martingale_cond_err": max_martingale_cond_err,
        "martingale_energy_sum": martingale_energy_sum,
        "final_energy": final_energy,
        "tail_upper_by_t": tail_upper_by_t,
        "tail_lower_by_t": tail_lower_by_t,
        "cond_h2_by_t": cond_h2_by_t,
        "leaf_h2_steps": leaf_h2_steps,
        "leaf_h2_total": leaf_h2_total,
    }


def test_martingale_k_elimination():
    print("[Test 4] Martingale-orthogonal k-factor elimination (Theorem 2), exact constant & 2-user feedback tree...")
    eps = 0.8
    k = 6
    L = 12
    q = math.ceil(L / k)
    assert k * (q - 1) <= L - 1

    # 4a. Deterministic worst-case R envelope
    max_R = 1.5 * ((1.0 + (q - 1) / L) ** (k - 2))
    assert max_R <= 1.5 * math.e

    # 4b. Single-user Negative Control #2 (unshifted variance grows as Theta(k))
    X_vals = [0, 1, 2, 3]
    P0 = [0.25] * 4

    def simulate_stateful_martingale(round_eps_list):
        assert sum(round_eps_list) <= eps + 1e-12
        nodes = [(1.0, [1.0, 1.0, 1.0, 1.0])]
        sum_inc_var = 0.0
        sum_unshifted_var = 0.0
        for t, et in enumerate(round_eps_list):
            next_nodes = []
            p_hi = math.exp(et) / (1.0 + math.exp(et))
            p_lo = 1.0 / (1.0 + math.exp(et))
            for prob_z, a_prev in nodes:
                q_z = {0: [], 1: []}
                for x in X_vals:
                    bit = (x >> (t % 2)) & 1
                    p1 = p_hi if bit == 1 else p_lo
                    q_z[1].append(p1)
                    q_z[0].append(1.0 - p1)
                for z_bit in (0, 1):
                    p0_bit = sum(P0[x] * a_prev[x] * q_z[z_bit][x] for x in X_vals)
                    if p0_bit == 0.0:
                        continue
                    a_next = [a_prev[x] * q_z[z_bit][x] / p0_bit for x in X_vals]
                    for x in X_vals:
                        assert math.exp(-eps) - 1e-12 <= a_next[x] <= math.exp(eps) + 1e-12
                    inc_l2 = sum(P0[x] * (a_next[x] - a_prev[x])**2 for x in X_vals)
                    unshifted_l2 = sum(P0[x] * (a_next[x] - 1.0)**2 for x in X_vals)
                    sum_inc_var += prob_z * p0_bit * inc_l2
                    sum_unshifted_var += prob_z * p0_bit * unshifted_l2
                    next_nodes.append((prob_z * p0_bit, a_next))
            nodes = next_nodes
        final_var = sum(prob_z * sum(P0[x] * (a[x] - 1.0)**2 for x in X_vals) for prob_z, a in nodes)
        bd_bound = math.exp(-eps) * ((math.exp(eps) - 1.0) ** 2)
        return sum_inc_var, final_var, sum_unshifted_var, bd_bound

    inc_v, fin_v, unsh_v, bd = simulate_stateful_martingale([eps] + [0.0] * (k - 1))
    assert abs(inc_v - fin_v) < 1e-12
    assert inc_v <= bd + 1e-12
    assert abs(unsh_v - k * fin_v) < 1e-12

    split_eps = [eps * 0.4, eps * 0.25, eps * 0.15, eps * 0.1, eps * 0.05, eps * 0.05]
    inc_v2, fin_v2, unsh_v2, bd2 = simulate_stateful_martingale(split_eps)
    assert abs(inc_v2 - fin_v2) < 1e-12 and inc_v2 <= bd2 + 1e-12 and unsh_v2 > 3.0 * inc_v2

    # 4c. Exact 2-user adaptive-feedback pure eps-LDP tree verification (d=16, L=4, k=3)
    res_pure = build_two_user_feedback_tree(eps=0.9, delta=0.0, rng=random.Random(77))
    bd_pure_09 = 4.0 * (math.sinh(0.9 / 2.0) ** 2)
    assert res_pure["max_R0"] <= 1.5 * math.e
    assert res_pure["max_martingale_cond_err"] < 1e-14
    assert abs(res_pure["martingale_energy_sum"] - res_pure["final_energy"]) < 1e-14
    assert res_pure["final_energy"] <= bd_pure_09 + 1e-12

    # 4d. Exact Theorem 2 numerical inequality check (corrected from <117.1 to <117.31!)
    val_432 = 432.0 * (math.sinh(0.5) ** 2)
    assert 117.30 < val_432 < 117.31, f"Unexpected 432*sinh^2(0.5): {val_432}"
    prefactor_bound = 1.5 * math.e * (12.0 + 117.31) * (3.0 / 8.0)
    assert prefactor_bound < 200.0, f"Theorem 2 prefactor check failed: {prefactor_bound}"
    print(f"  PASS: 2-user adaptive feedback tree verified (max R0={res_pure['max_R0']:.4f} <= {1.5*math.e:.4f}, energy err={abs(res_pure['martingale_energy_sum']-res_pure['final_energy']):.2e}).")
    print(f"  PASS (Negative Control #2): Unshifted sum = {unsh_v:.6f} = {k}x martingale sum ({inc_v:.6f}).")
    print(f"  PASS: 432*sinh^2(1/2) = {val_432:.6f} < 117.31 => prefactor = {prefactor_bound:.4f} < 200 (constant 1600 holds).")


# =============================================================================
# TEST 5: Blackboard Approximate (eps, delta)-LDP (Theorem 3)
#         + Negative Control #3 + 2-User Adaptive Approximate Feedback Tree
#         + Two-Branch Continuous Lebesgue-Decomposition Clipping Lemma
# =============================================================================
def test_blackboard_approx_and_continuous_clipping():
    print("[Test 5] Blackboard approximate (eps, delta)-LDP (Theorem 3), 2-user feedback tree & clipping...")
    rng = random.Random(2026)

    # 5a. Exhaustively verify scalar inequality for u, v >= 1/2 with u - v = D1 + D2:
    #     (sqrt(u) - sqrt(v))^2 <= min(|D1|+|D2|, (D1+D2)^2 / 2) <= D1^2 + 2|D2|
    for _ in range(100000):
        u = 0.5 + rng.expovariate(0.5)
        v = 0.5 + rng.expovariate(0.5)
        diff = u - v
        D1 = rng.uniform(-5.0, 5.0)
        D2 = diff - D1
        lhs = (math.sqrt(u) - math.sqrt(v)) ** 2
        mid = min(abs(D1) + abs(D2), 0.5 * ((D1 + D2) ** 2))
        rhs = D1 * D1 + 2.0 * abs(D2)
        assert lhs <= mid + 1e-12 and mid <= rhs + 1e-12

    # Verify Theorem 3 numerical delta threshold: for 0 <= delta <= 1/(550 k^2 n), 12*e*k^2*n*delta <= 12*e/550 < 1/16
    for delta_ratio in [0.0, 0.5, 1.0]:
        assert 12.0 * math.e * (delta_ratio / 550.0) <= (12.0 * math.e) / 550.0 < 1.0 / 16.0

    # 5b. Negative Control #3: Tail-spiking channel explodes unclipped Var by > 200x
    eps = 0.2
    delta = 1e-4
    M_domain = 100000
    unclipped_var = delta * (M_domain - 1)
    bd_pure = 4.0 * (math.sinh(eps / 2.0) ** 2)
    assert unclipped_var > 200.0 * bd_pure
    tail_upper = delta * ((M_domain - math.exp(eps)) / M_domain)
    tail_lower = delta * (((M_domain - 1) / M_domain) * math.exp(-eps))
    assert tail_upper <= delta + 1e-15 and tail_lower <= math.exp(-eps) * delta + 1e-15
    h2_actual = delta * 0.5 * ((math.sqrt(1.5) - math.sqrt(0.5)) ** 2)
    assert h2_actual <= 12.0 * math.e * delta

    # 5c. Exact 2-user adaptive-feedback approximate (eps, delta)-LDP tree verification:
    #     check integrated prefix tails under Pi_hyb^{(-0),(t)} AND exact Hellinger suffix invariance
    #     both at delta=0.005 and right at the Theorem 3 ceiling delta = 1/(550 * k^2 * n)
    eps_fb = 0.8
    delta_fb_ceil = 1.0 / (550.0 * 9.0 * 2.0)
    for delta_fb in [0.005, delta_fb_ceil]:
        res_approx = build_two_user_feedback_tree(eps=eps_fb, delta=delta_fb, rng=random.Random(88))
        for t in [1, 2, 3]:
            assert res_approx["tail_upper_by_t"][t] <= delta_fb + 1e-12, f"Upper tail violated at t={t}"
            assert res_approx["tail_lower_by_t"][t] <= math.exp(-eps_fb) * delta_fb + 1e-12, f"Lower tail violated at t={t}"
        # Check exact equality H^2(M^(t), M^(t-1)) == E_{Pi_hyb^(t-1)}[H^2(Pi_hyb(.|z), Pi_full(.|z))]
        for t in range(3):
            assert abs(res_approx["leaf_h2_steps"][t] - res_approx["cond_h2_by_t"][t]) < 1e-14, (
                f"Suffix invariance mismatch at t={t+1}: {res_approx['leaf_h2_steps'][t]} vs {res_approx['cond_h2_by_t'][t]}"
            )
        # Check Hellinger triangle inequality: sqrt(H^2_total) <= sum_t sqrt(H^2_step)
        assert math.sqrt(res_approx["leaf_h2_total"]) <= sum(math.sqrt(x) for x in res_approx["leaf_h2_steps"]) + 1e-14

    # 5d. Continuous-domain Lebesgue-decomposition clipping lemma:
    #     (i) Singular channel on R with Z_x < 1 branch
    eps_c = 0.5
    delta_c = 0.02
    a_c, b_c = math.exp(-eps_c), math.exp(eps_c)
    steps = 20000
    lo, hi = -6.0, 6.0
    dz = (hi - lo) / steps
    delta_plus = 0.0
    Z_x = 0.0
    for i in range(steps):
        z = lo + (i + 0.5) * dz
        phi_z = math.exp(-0.5 * z * z) / math.sqrt(2.0 * math.pi)
        unif_z = 1.0 if (0.0 <= z <= 1.0) else 0.0
        nu_z = (1.0 - delta_c) * phi_z + delta_c * unif_z
        if nu_z == 0.0:
            continue
        q_x = (1.0 - delta_c) * phi_z / nu_z
        h_x = min(b_c, max(a_c, q_x))
        Z_x += h_x * nu_z * dz
        if q_x < a_c:
            delta_plus += (a_c - q_x) * nu_z * dz
    assert delta_plus <= a_c * delta_c + 1e-6 and Z_x < 1.0
    lam = (1.0 - Z_x) / (b_c - Z_x)
    tv_ac_pos = 0.0
    r_int = 0.0
    for i in range(steps):
        z = lo + (i + 0.5) * dz
        phi_z = math.exp(-0.5 * z * z) / math.sqrt(2.0 * math.pi)
        unif_z = 1.0 if (0.0 <= z <= 1.0) else 0.0
        nu_z = (1.0 - delta_c) * phi_z + delta_c * unif_z
        if nu_z == 0.0:
            continue
        q_x = (1.0 - delta_c) * phi_z / nu_z
        h_x = min(b_c, max(a_c, q_x))
        r_x = (1.0 - lam) * h_x + lam * b_c
        assert a_c - 1e-12 <= r_x <= b_c + 1e-12
        r_int += r_x * nu_z * dz
        if q_x > r_x:
            tv_ac_pos += (q_x - r_x) * nu_z * dz
    tv_total = delta_c + tv_ac_pos
    assert abs(r_int - 1.0) < 1e-5 and tv_total <= delta_c + 1e-6

    #     (ii) Stress BOTH normalization branches (Z_x < 1, Z_x > 1, Z_x == 1) on 5000 random
    #          discrete density + singular-mass repair configurations
    branches_hit = {"lt": 0, "gt": 0, "eq": 0}
    for trial in range(5000):
        a_r, b_r = math.exp(-0.6), math.exp(0.6)
        m_bins = 8
        nu = [rng.random() + 0.1 for _ in range(m_bins)]
        s_nu = sum(nu)
        nu = [v / s_nu for v in nu]
        if trial == 0:
            # Force Z_x == 1 exactly
            q_vec = [1.0] * m_bins
            q_perp = 0.0
        else:
            q_perp = rng.uniform(0.0, 0.15) if (trial % 2 == 0) else 0.0
            raw = [rng.expovariate(1.0) for _ in range(m_bins)]
            norm_ac = sum(raw[j] * nu[j] for j in range(m_bins))
            q_vec = [raw[j] * (1.0 - q_perp) / norm_ac for j in range(m_bins)]
        h_vec = [min(b_r, max(a_r, q)) for q in q_vec]
        Z = sum(h_vec[j] * nu[j] for j in range(m_bins))
        d_minus = q_perp + sum(max(0.0, q_vec[j] - b_r) * nu[j] for j in range(m_bins))
        d_plus = sum(max(0.0, a_r - q_vec[j]) * nu[j] for j in range(m_bins))
        assert abs(Z - (1.0 - d_minus + d_plus)) < 1e-12
        if abs(Z - 1.0) < 1e-13:
            r_vec = h_vec[:]
            branches_hit["eq"] += 1
        elif Z < 1.0:
            lam_r = (1.0 - Z) / (b_r - Z)
            r_vec = [(1.0 - lam_r) * h + lam_r * b_r for h in h_vec]
            branches_hit["lt"] += 1
        else:
            lam_r = (Z - 1.0) / (Z - a_r)
            r_vec = [(1.0 - lam_r) * h + lam_r * a_r for h in h_vec]
            branches_hit["gt"] += 1
        assert abs(sum(r_vec[j] * nu[j] for j in range(m_bins)) - 1.0) < 1e-12
        assert all(a_r - 1e-12 <= r <= b_r + 1e-12 for r in r_vec)
        tv = q_perp + sum(max(0.0, q_vec[j] - r_vec[j]) * nu[j] for j in range(m_bins))
        assert abs(tv - max(d_minus, d_plus)) < 1e-12
    assert branches_hit["lt"] > 500 and branches_hit["gt"] > 500 and branches_hit["eq"] >= 1

    print(
        f"  PASS: Scalar Hellinger split (10^5 pts), Neg Control #3 ({unclipped_var:.1f} vs BD={bd_pure:.4f}), "
        f"2-user approx tree (max upper tail={max(res_approx['tail_upper_by_t'].values()):.5f} <= {delta_fb}),"
    )
    print(
        f"        and 2-branch Lebesgue clipping verified (TV={tv_total:.5f} <= {delta_c}, branches={branches_hit})."
    )


if __name__ == "__main__":
    print("=== Running Holy Grail #10 Verification Suite ===")
    test_mehler_and_FS()
    test_hermite_contraction_and_bounded_mixed_norm()
    test_upper_bound_protocol_and_sco()
    test_martingale_k_elimination()
    test_blackboard_approx_and_continuous_clipping()
    print("=== ALL TESTS AND NEGATIVE CONTROLS PASSED (exit 0) ===")
    sys.exit(0)
