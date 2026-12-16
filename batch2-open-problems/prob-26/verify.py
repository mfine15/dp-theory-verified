#!/usr/bin/env python3
"""
Self-contained pure-Python verification suite for Theoretical DP Open Problem #26:
Edge-DP Densest Subgraph, Maximum Matching, and Spectral/Cut Approximation.

Zero external dependencies (Python standard library only). Implements targeted,
non-vacuous numerical checks for the exact identities, parameter regimes,
mechanisms, and lower-bound constructions documented in Section 7 of SOLUTION.md.
"""

import itertools
import math
import random


# ---------------------------------------------------------------------------
# Pure-Python linear algebra, distributions, & exact matching helpers
# ---------------------------------------------------------------------------

def sample_laplace(rng: random.Random, scale: float) -> float:
    u = rng.random() - 0.5
    return -scale * (1.0 if u >= 0.0 else -1.0) * math.log(max(1e-300, 1.0 - 2.0 * abs(u)))


def sample_binomial(rng: random.Random, n: int, p: float) -> int:
    return sum(1 for _ in range(n) if rng.random() < p)


def sym_operator_norm(A: list[list[float]], tol: float = 1e-11, max_sweeps: int = 80) -> float:
    """Exact spectral norm ||A||_2 = max_i |lambda_i(A)| for real symmetric A via Jacobi rotations."""
    n = len(A)
    if n == 0:
        return 0.0
    if n == 1:
        return abs(A[0][0])
    M = [row[:] for row in A]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            row_p = M[p]
            for q in range(p + 1, n):
                val = abs(row_p[q])
                if val > max_off:
                    max_off = val
        if max_off < tol:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = M[p][q]
                if abs(apq) < tol * 0.1:
                    continue
                app = M[p][p]
                aqq = M[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = (1.0 if tau >= 0.0 else -1.0) / (abs(tau) + math.sqrt(1.0 + tau * tau))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                M[p][p] = app - t * apq
                M[q][q] = aqq + t * apq
                M[p][q] = 0.0
                M[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        akp = M[k][p]
                        akq = M[k][q]
                        M[k][p] = M[p][k] = c * akp - s * akq
                        M[k][q] = M[q][k] = s * akp + c * akq
    return max(abs(M[i][i]) for i in range(n))


def exact_max_matching_bipartite_or_forest(n: int, edges: list[tuple[int, int]]) -> int:
    """Exact maximum matching on any forest/bipartite graph via 2-coloring + augmenting paths."""
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)

    color = [-1] * n
    left: list[int] = []
    for s in range(n):
        if color[s] != -1:
            continue
        color[s] = 0
        stack = [s]
        while stack:
            u = stack.pop()
            if color[u] == 0:
                left.append(u)
            for w in adj[u]:
                if color[w] == -1:
                    color[w] = 1 - color[u]
                    stack.append(w)
                else:
                    assert color[w] != color[u], "Graph is not bipartite"

    match_r: dict[int, int] = {}
    matched = 0
    for u in left:
        visited: set[int] = set()

        def dfs(x: int) -> bool:
            for y in adj[x]:
                if y in visited:
                    continue
                visited.add(y)
                if y not in match_r or dfs(match_r[y]):
                    match_r[y] = x
                    return True
            return False

        if dfs(u):
            matched += 1
    return matched


def sylvester_hadamard(m: int) -> list[list[int]]:
    assert m >= 1 and (m & (m - 1)) == 0
    H = [[1]]
    while len(H) < m:
        H = [row + row for row in H] + [row + [-v for v in row] for row in H]
    return H


def graph_laplacian(n: int, edges: list[tuple[int, int]]) -> list[list[float]]:
    L = [[0.0] * n for _ in range(n)]
    for u, v in edges:
        L[u][u] += 1.0
        L[v][v] += 1.0
        L[u][v] -= 1.0
        L[v][u] -= 1.0
    return L


def cut_value(n: int, W: list[list[float]], S_mask: list[int]) -> float:
    total = 0.0
    for u in range(n):
        if S_mask[u] == 1:
            row = W[u]
            for v in range(n):
                if S_mask[v] == 0:
                    total += row[v]
    return total


def log_comb(n: int, k: int) -> float:
    return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)


# ---------------------------------------------------------------------------
# Check 1: Lemmas 0.1, 0.2, 0.3
# ---------------------------------------------------------------------------

def test_foundational_lemmas(rng: random.Random) -> None:
    print("[1/10] Testing Lemmas 0.1, 0.2, and 0.3...")

    for eps in [0.05, 0.5, 1.0, 3.0]:
        for delta in [0.0, 0.02, 0.2]:
            for q0 in [0.0, 0.1, 0.3, 0.5, 0.8]:
                for M in [0.5, 1.0, 2.5]:
                    q0_s = q0 * M
                    q1_s = min(M, math.exp(eps) * q0_s + M * delta)
                    for p in [0.0, 0.2, 0.5, 0.9, 1.0]:
                        lhs = p * (1.0 - p) * (q1_s - q0_s)
                        Eh = p * q1_s + (1.0 - p) * q0_s
                        rhs = p * (1.0 - p) * ((math.exp(eps) - 1.0) * Eh + M * delta)
                        assert lhs <= rhs + 1e-12, f"Lemma 0.1 failed: {lhs} > {rhs}"

            for idx in range(21):
                q0 = idx / 20.0
                q1_hi = min(1.0, math.exp(eps) * q0 + delta)
                q1_hi2 = 1.0 - max(0.0, (1.0 - q0 - delta) / math.exp(eps))
                q1 = min(q1_hi, q1_hi2)
                if q1 < q0:
                    continue
                corr = 0.25 * (q1 - q0)
                corr_bound = (math.exp(eps) - 1.0 + 2.0 * delta) / (4.0 * (math.exp(eps) + 1.0))
                assert corr <= corr_bound + 1e-12
                l1_err = 0.5 * q0 + 0.5 * (1.0 - q1)
                l1_bound = (1.0 - delta) / (math.exp(eps) + 1.0)
                assert l1_err >= l1_bound - 1e-12

    def beta1_moment(a: int, b: int, lam: float) -> float:
        return lam * math.exp(math.lgamma(a + 1) + math.lgamma(b + lam) - math.lgamma(a + b + lam + 1))

    for k in [1, 2, 4, 6]:
        for lam in [0.5, 1.0, 2.5, 10.0]:
            h_vals = [rng.uniform(-3.0, 3.0) for _ in range(1 << k)]
            lhs = 0.0
            rhs = 0.0
            for mask in range(1 << k):
                s = bin(mask).count("1")
                h = h_vals[mask]
                lhs += h * (s * beta1_moment(s, k - s, lam) - k * beta1_moment(s + 1, k - s, lam))
                rhs += h * (lam * beta1_moment(s + 1, k - s, lam) - beta1_moment(s, k - s + 1, lam))
            assert abs(lhs - rhs) < 1e-12, f"Lemma 0.3 mismatch: {lhs} vs {rhs}"

    print("       PASS (all exact identities within 1e-12)")


# ---------------------------------------------------------------------------
# Check 2: Theorem 1.1 (Elementary One-Vertex-Removal Planted-Clique LB)
# ---------------------------------------------------------------------------

def test_theorem_1_1_one_vertex_removal() -> None:
    print("[2/10] Testing Theorem 1.1 (One-Vertex-Removal Planted-Clique Lower Bound)...")

    # Part A: Exact full enumeration (n=11) verifying Eq. (1) on Stage-2 SPEM across 27 settings
    n_enum = 11
    settings_checked = 0
    for k in [3, 4, 5]:
        rho_star = (k - 1) / 2.0
        for eps in [0.1, 0.5, 1.0]:
            for tau in [0.0, 0.5 * rho_star, rho_star]:
                # Exact Stage-2 SPEM (budget eps, sensitivity 1 => exponent (eps/2)*(|E(S)| - tau*|S|))
                # Equivalently pure eps-DP mechanism over all nonempty S <= [n_enum]
                log_terms = []
                rhos = []
                for a in range(k + 1):
                    edges_s = a * (a - 1) // 2
                    for b in range(n_enum - k + 1):
                        s = a + b
                        if s == 0:
                            continue
                        lc = log_comb(k, a) + log_comb(n_enum - k, b)
                        score = (eps / 2.0) * (edges_s - tau * s)
                        log_terms.append(lc + score)
                        rhos.append(edges_s / s)
                m_log = max(log_terms)
                weights = [math.exp(lt - m_log) for lt in log_terms]
                Z = sum(weights)
                exp_rho = sum(w * r for w, r in zip(weights, rhos)) / Z
                rhs_ub = (k * (k - 1) / 2.0) * (math.exp((k - 1) * eps) / (n_enum - k + 1))
                assert exp_rho <= rhs_ub + 1e-12, (
                    f"Thm 1.1 Eq (1) violated at k={k}, eps={eps}, tau={tau}: {exp_rho} > {rhs_ub}"
                )
                settings_checked += 1
    assert settings_checked == 27

    # Part B: Verify Eq. (2) and closed-form Eq. (3) across pure, approx, large-eps, and large-alpha regimes
    def thm_1_1_best_exact(n: float, eps: float, delta: float, alpha: float) -> float:
        # Exact optimal k from Eq. (2)
        A1 = n * eps / (16.0 * alpha)
        A2 = float("inf") if delta == 0.0 else eps * math.expm1(eps) / (4.0 * alpha * delta)
        A = min(A1, A2)
        assert A > math.e
        u = math.log(A) - math.log(math.log(A))
        assert u >= eps
        t = int(u // eps)
        k = t + 1
        assert k >= 2
        delta_k = 0.0 if delta == 0.0 else delta * math.expm1((k - 1) * eps) / math.expm1(eps)
        exact_lb = 0.5 * (k - 1) * (1.0 / alpha - k * math.exp((k - 1) * eps) / (n - k + 1) - 0.5 * k * delta_k)
        closed_lb = math.log(A) / (13.0 * alpha * eps)
        assert exact_lb >= t / (4.0 * alpha) - 1e-12
        assert exact_lb >= closed_lb - 1e-12
        return exact_lb

    # Pure DP & Approx DP test grid (including eps > 1, small eps = C/n, large alpha)
    regimes = [
        (10**6, 1.0, 10**-9, 1.0),
        (10**12, 1.0, 10**-12, 1.0),
        (10**30, 1.0, 10**-30, 1.0),
        (10**12, 5.0, 0.0, 1.0),          # large eps > 1
        (10**12, 1.0, 0.0, 100.0),        # large alpha = 100
        (10**12, 1000.0 / 10**12, 0.0, 1.0),  # tiny eps = 1000 / n (sharp log(n*eps)/eps law)
        (10**20, 1e-4, 1e-16, 2.0),       # small eps with delta <= eps^2 * n^-c
    ]
    for n, eps, delta, alpha in regimes:
        lb = thm_1_1_best_exact(n, eps, delta, alpha)
        assert lb > 0.0

    # Verify Corollary 1 interval [16*e^2*alpha/n, 0.5*ln(n/(16*alpha))] has u >= eps everywhere
    for n, alpha in [(10**6, 1.0), (10**12, 2.0), (10**20, 10.0)]:
        eps_lo = 16.0 * math.e * math.e * alpha / n
        eps_hi = 0.5 * math.log(n / (16.0 * alpha))
        for frac in [0.0, 0.1, 0.5, 0.9, 1.0]:
            eps = eps_lo * ((eps_hi / eps_lo) ** frac)
            lb = thm_1_1_best_exact(n, eps, 0.0, alpha)
            assert lb >= math.log(n * eps / (16.0 * alpha)) / (13.0 * alpha * eps) - 1e-12

    print("       PASS (27/27 exact n=11 SPEM checks + Eq (2)-(3) & Corollary 1 verified)")


# ---------------------------------------------------------------------------
# Check 3: Theorem 1.2 (Complementary Small-eps Beta-Fingerprinting)
# ---------------------------------------------------------------------------

def test_theorem_1_2_beta_fingerprinting(rng: random.Random) -> None:
    print("[3/10] Testing Theorem 1.2 (Bipartite Beta-Fingerprinting Complementary Bound)...")

    # Part A: Deterministic normalized weight identities
    k_small, m_small = 10, 40
    n_small = k_small + m_small + 8
    X = [[rng.randint(0, 1) for _ in range(m_small)] for _ in range(k_small)]
    p_vec = [rng.betavariate(1.0, 3.0) for _ in range(m_small)]
    for _ in range(150):
        S_mask = [rng.randint(0, 1) for _ in range(n_small)]
        S_size = sum(S_mask)
        A = [u for u in range(k_small) if S_mask[u] == 1]
        B = [v for v in range(m_small) if S_mask[k_small + v] == 1]
        if S_size == 0:
            rho = 0.0
            f = [[0.0] * m_small for _ in range(k_small)]
            u_vec = [0.0] * m_small
        else:
            edges_S = sum(X[u][v] for u in A for v in B)
            rho = edges_S / S_size
            f = [[0.0] * m_small for _ in range(k_small)]
            for u in A:
                for v in B:
                    f[u][v] = 1.0 / S_size
            u_vec = [sum(f[u][v] for u in range(k_small)) / k_small for v in range(m_small)]
        for u in range(k_small):
            for v in range(m_small):
                assert 0.0 <= f[u][v] <= 0.5 + 1e-15
        for v in range(m_small):
            assert 0.0 <= u_vec[v] <= 1.0 / k_small + 1e-15
        assert sum(u_vec) <= 1.0 + 1e-15
        rho_f = sum(X[u][v] * f[u][v] for u in range(k_small) for v in range(m_small))
        assert abs(rho - rho_f) < 1e-14
        pf = sum(p_vec[v] * f[u][v] for u in range(k_small) for v in range(m_small))
        kpu = k_small * sum(p_vec[v] * u_vec[v] for v in range(m_small))
        assert abs(pf - kpu) < 1e-14

    # Part B: Sufficient condition N*eps / log2(N) >= 6 * 2^(40*alpha),
    # including the complementary small-eps regime where delta > eps^2 (Thm 1.1 vacuous!)
    test_cases = [
        (10**30, 1.0, 0.0, 1.0),
        (10**30, 0.1, 10**-25, 1.0),
        (10**100, 10**-40, 10**-70, 1.0),   # delta = 1e-70 >> eps^2 = 1e-80 (Thm 1.1 vacuous, Thm 1.2 succeeds!)
        (10**55, 0.5, 10**-50, 2.0),
    ]
    for n, eps, delta, alpha in test_cases:
        N = n if delta == 0.0 else min(n, int(1.0 / delta))
        assert N * eps / math.log2(N) >= 6.0 * (2.0 ** (40.0 * alpha))
        lo, hi = 1, N // 25
        exp_m1 = math.expm1(eps)
        while lo < hi:
            mid = (lo + hi + 1) // 2
            lam_mid = math.log2((N - mid) / (10.0 * mid))
            if mid * exp_m1 <= 0.5 * lam_mid:
                lo = mid
            else:
                hi = mid - 1
        k = lo
        m = N - k
        lam = math.log2(m / (10.0 * k))
        assert k >= 10, f"k={k} < 10"
        assert lam >= 40.0 * alpha, f"lam={lam} < {40*alpha}"
        assert k * exp_m1 <= 0.5 * lam + 1e-12
        opt_lb = (k / 3.0) * (1.0 - math.exp(-1.25 * k) - math.exp(-(k * k) / 20.0))
        assert opt_lb > 0.33 * k
        md = m * delta
        assert md <= 1.0 + 1e-12
        dp_ub = (2.0 * k * math.exp(eps) / lam) * (1.0 + md / lam) + (k * md) / (2.0 * lam)
        beta_lb = opt_lb / alpha - dp_ub
        assert beta_lb >= k / (6.0 * alpha)

    # Part C: Monte Carlo verification of Step 1
    k_mc = 15
    lam_mc = 4.0
    m_mc = int(round(10 * k_mc * (2.0 ** lam_mc)))
    densities = []
    for _ in range(30):
        p_high = [1.0 - (rng.random() ** (1.0 / lam_mc)) for _ in range(m_mc)]
        B_star = [pv for pv in p_high if pv >= 0.5]
        if not B_star:
            densities.append(0.0)
            continue
        edge_sum = sum(sample_binomial(rng, k_mc, pv) for pv in B_star)
        densities.append(edge_sum / (k_mc + len(B_star)))
    mean_rho = sum(densities) / len(densities)
    assert mean_rho > 0.33 * k_mc
    print(f"       PASS (complementary delta>>eps^2 regime verified; MC mean rho={mean_rho:.2f} > {0.33*k_mc:.2f})")


# ---------------------------------------------------------------------------
# Check 4: Theorem 1.3 (Sharpened Size-Penalized Exponential Mechanism)
# ---------------------------------------------------------------------------

def test_theorem_1_3_spem(rng: random.Random) -> None:
    print("[4/10] Testing Theorem 1.3 (Sharpened SPEM — Exact DP, Both Branches & Non-Vacuous Utility)...")

    def subset_edge_histogram(n: int, edges: list[tuple[int, int]]) -> list[tuple[int, int, int]]:
        """Return list of (s, e_cnt, count) over all nonempty S subseteq [n]."""
        edge_set = {(min(u, v), max(u, v)) for u, v in edges}
        hist: dict[tuple[int, int], int] = {}
        for mask in range(1, 1 << n):
            verts = [i for i in range(n) if (mask >> i) & 1]
            s = len(verts)
            vset = set(verts)
            e_cnt = sum(1 for (u, v) in edge_set if u in vset and v in vset)
            key = (s, e_cnt)
            hist[key] = hist.get(key, 0) + 1
        return [(s, e_cnt, cnt) for (s, e_cnt), cnt in hist.items()]

    def exact_spem_stage2(n: int, edges: list[tuple[int, int]], tau: float, eps2: float):
        """Exact Stage-2 SPEM distribution restricted to |S| >= max(1, ceil(tau))."""
        s0 = max(1, math.ceil(tau))
        edge_set = {(min(u, v), max(u, v)) for u, v in edges}
        scores = []
        densities = []
        for mask in range(1, 1 << n):
            verts = [i for i in range(n) if (mask >> i) & 1]
            s = len(verts)
            if s < s0:
                continue
            vset = set(verts)
            e_cnt = sum(1 for (u, v) in edge_set if u in vset and v in vset)
            densities.append(e_cnt / s)
            scores.append((eps2 / 2.0) * (e_cnt - tau * s))
        max_sc = max(scores)
        weights = [math.exp(sc - max_sc) for sc in scores]
        Z = sum(weights)
        probs = [w / Z for w in weights]
        return probs, densities

    def run_full_spem_from_hist(
        rng_local: random.Random,
        n: int,
        m_edges: int,
        rho_star: float,
        hist: list[tuple[int, int, int]],
        eps: float,
        gamma: float,
    ) -> tuple[str, float, float]:
        """Exact end-to-end Theorem 1.3 mechanism (Stage 1 + Stage 2, both branches)."""
        rho_hat = rho_star + sample_laplace(rng_local, 1.0 / eps)
        tau = min((n - 1) / 2.0, max(0.0, rho_hat - math.log(2.0 / gamma) / eps))
        if tau <= 1.0 / eps:
            return "V", m_edges / float(n), tau
        s0 = max(1, math.ceil(tau))
        entries = [(s, e_cnt, cnt) for (s, e_cnt, cnt) in hist if s >= s0]
        log_w = [math.log(cnt) + (eps / 4.0) * (e_cnt - tau * s) for (s, e_cnt, cnt) in entries]
        m_lw = max(log_w)
        ws = [math.exp(lw - m_lw) for lw in log_w]
        Z = sum(ws)
        u = rng_local.random() * Z
        acc = 0.0
        for (s, e_cnt, _), w in zip(entries, ws):
            acc += w
            if u <= acc:
                return "SPEM", e_cnt / float(s), tau
        s_last, e_last, _ = entries[-1]
        return "SPEM", e_last / float(s_last), tau

    # Part A: Exact pure-DP ratio verification on n=7 across edge cases + Stage-1 sensitivity <= 1/2
    n_dp = 7
    eps_dp = 1.0
    eps2_dp = eps_dp / 2.0
    all_pairs = set(itertools.combinations(range(n_dp), 2))
    graphs_dp = [
        [],
        [(0, 1)],
        [(0, 1), (1, 2), (2, 0), (4, 5)],
        list(itertools.combinations(range(5), 2)),
    ]
    for edges in graphs_dp:
        _, dens = exact_spem_stage2(n_dp, edges, tau=0.0, eps2=eps2_dp)
        rho_star = max(dens)
        missing = sorted(all_pairs - {(min(u, v), max(u, v)) for u, v in edges})
        if missing:
            _, dens_nb = exact_spem_stage2(n_dp, edges + [missing[0]], tau=0.0, eps2=eps2_dp)
            assert abs(max(dens_nb) - rho_star) <= 0.5 + 1e-12, "Stage-1 sensitivity > 1/2"
            for tau_test in [0.0, rho_star]:
                p1, _ = exact_spem_stage2(n_dp, edges, tau=tau_test, eps2=eps2_dp)
                p2, _ = exact_spem_stage2(n_dp, edges + [missing[0]], tau=tau_test, eps2=eps2_dp)
                max_ratio = max(max(a / b, b / a) for a, b in zip(p1, p2))
                assert max_ratio <= math.exp(eps2_dp) + 1e-10

    # Part B: Non-vacuous utility check on n=10 planted K_8 + 2 isolated vertices (BAD SET NONEMPTY!)
    n_u = 10
    edges_u = list(itertools.combinations(range(8), 2))  # K_8, rho* = 3.5
    rho_star_u = 3.5
    eps_u = 12.0
    gamma_u = 0.2
    tau_u = rho_star_u
    s0_u = math.ceil(tau_u)  # 4
    M_tau_u = min(n_u, math.e * n_u / s0_u)
    Delta_u = (4.0 / eps_u) * (math.log(2.0 * M_tau_u) + math.log(4.0 / gamma_u) / s0_u)
    probs_u, dens_u = exact_spem_stage2(n_u, edges_u, tau=tau_u, eps2=eps_u / 2.0)
    bad_indices = [i for i, d in enumerate(dens_u) if d <= tau_u - Delta_u]
    assert len(bad_indices) > 100, f"Vacuous test: only {len(bad_indices)} bad sets"
    bad_prob_u = sum(probs_u[i] for i in bad_indices)
    assert bad_prob_u <= gamma_u / 2.0 + 1e-12, f"SPEM utility violated: {bad_prob_u} > {gamma_u/2}"
    exp_rho_u = sum(p * d for p, d in zip(probs_u, dens_u))
    assert exp_rho_u >= rho_star_u - Delta_u, f"SPEM expected density too low: {exp_rho_u}"

    # Part C: Exact large-n (n=200) binomial-class SPEM distribution verifying:
    # (1) nonempty bad set on K_60 with bad_prob <= gamma/2,
    # (2) tightness/non-vacuity on K_30: shrinking Delta by 5x violates gamma/2!
    def spem_planted_clique_exact(n: int, k: int, eps: float, gamma: float, slack_mult: float = 1.0):
        tau = (k - 1) / 2.0
        assert tau > 1.0 / eps
        s0 = math.ceil(tau)
        M_tau = min(n, math.e * n / s0)
        Delta = slack_mult * (4.0 / eps) * (math.log(2.0 * M_tau) + math.log(4.0 / gamma) / s0)
        log_w = []
        is_bad = []
        for a in range(k + 1):
            e_cnt = a * (a - 1) // 2
            for b in range(n - k + 1):
                s = a + b
                if s < s0:
                    continue
                lc = log_comb(k, a) + log_comb(n - k, b)
                sc = (eps / 4.0) * (e_cnt - tau * s)
                log_w.append(lc + sc)
                is_bad.append((e_cnt / s) <= tau - Delta)
        m_lw = max(log_w)
        ws = [math.exp(lw - m_lw) for lw in log_w]
        Z = sum(ws)
        bad_prob = sum(w for w, bad in zip(ws, is_bad) if bad) / Z
        bad_classes = sum(1 for bad in is_bad if bad)
        return bad_prob, bad_classes, Delta

    bp60, bc60, _ = spem_planted_clique_exact(200, 60, eps=0.6, gamma=0.1, slack_mult=1.0)
    assert bc60 > 500, "Bad set must be nonempty on K_60"
    assert bp60 <= 0.05 + 1e-12, f"Thm 1.3 violated on K_60: {bp60}"

    bp30_ok, _, _ = spem_planted_clique_exact(200, 30, eps=0.8, gamma=0.1, slack_mult=1.0)
    bp30_shrunk, bc30_shrunk, _ = spem_planted_clique_exact(200, 30, eps=0.8, gamma=0.1, slack_mult=0.2)
    assert bp30_ok <= 0.05 + 1e-12
    assert bc30_shrunk > 100 and bp30_shrunk > 0.5, (
        f"Expected shrunk Delta/5 to fail badly on K_30, got bad_prob={bp30_shrunk}"
    )

    # Part D: Verify sharp pure-DP small-eps regime (Counterexample B): eps = 10 ln(n)/n => err = o(n)
    n_big = 10**9
    eps_tiny = 10.0 * math.log(n_big) / n_big
    gamma_tiny = 1.0 / math.log(n_big)
    err_ub = (
        4.0 * math.log(2.0 * min(n_big, max(1.0, math.e * n_big * eps_tiny)))
        + 6.0 * math.log(4.0 / gamma_tiny)
    ) / eps_tiny
    assert err_ub < 0.3 * n_big, f"Sharp small-eps SPEM bound failed to be o(n): {err_ub} vs {n_big}"

    # Part E: End-to-end Stage 1 + Stage 2 test exercising BOTH branches (tau <= 1/eps "output V" & tau > 1/eps)
    # E1: Sparse graph (single edge on n=10, rho*=0.5) at eps=8.0, gamma=0.2 — exercises BOTH branches!
    edges_sparse = [(0, 1)]
    hist_sparse = subset_edge_histogram(n_u, edges_sparse)
    eps_sp, gamma_sp = 8.0, 0.2
    thm_ub_sp = (
        4.0 * math.log(2.0 * min(n_u, max(1.0, math.e * n_u * eps_sp)))
        + 6.0 * math.log(4.0 / gamma_sp)
    ) / eps_sp
    assert thm_ub_sp < (n_u - 1) / 2.0, "Sparse end-to-end bound must be non-trivial"
    v_hits_sp, spem_hits_sp, ok_sp = 0, 0, 0
    for _ in range(200):
        br, rho_out, _ = run_full_spem_from_hist(rng, n_u, len(edges_sparse), 0.5, hist_sparse, eps_sp, gamma_sp)
        if br == "V":
            v_hits_sp += 1
        else:
            spem_hits_sp += 1
        if 0.5 - rho_out <= thm_ub_sp + 1e-12:
            ok_sp += 1
    assert v_hits_sp >= 30 and spem_hits_sp >= 30, (
        f"Expected both branches to fire on sparse n=10: V={v_hits_sp}, SPEM={spem_hits_sp}"
    )
    assert ok_sp >= 175, f"End-to-end sparse SPEM failed HP bound: {ok_sp}/200"

    # E2: Sparse graph with deterministic-majority "output V" branch (n=10, single edge, eps=0.5, gamma=0.1)
    v_hits_low = 0
    for _ in range(100):
        br, rho_out, tau_v = run_full_spem_from_hist(rng, n_u, len(edges_sparse), 0.5, hist_sparse, 0.5, 0.1)
        if br == "V":
            v_hits_low += 1
            assert abs(rho_out - 0.1) < 1e-12
            assert tau_v <= 2.0 + 1e-12
    assert v_hits_low >= 90, f"Expected output-V branch at eps=0.5, got {v_hits_low}/100"

    # E3: Dense graph (n=10, K_8, rho*=3.5) at eps=12.0, gamma=0.2 — full Stage 1 + Stage 2 non-vacuous test!
    hist_k8 = subset_edge_histogram(n_u, edges_u)
    thm_ub_k8 = (
        4.0 * math.log(2.0 * min(n_u, max(1.0, math.e * n_u * eps_u)))
        + 6.0 * math.log(4.0 / gamma_u)
    ) / eps_u
    assert thm_ub_k8 < rho_star_u, f"K_8 full bound must be < rho*: {thm_ub_k8} vs {rho_star_u}"
    ok_k8, spem_hits_k8 = 0, 0
    for _ in range(200):
        br, rho_out, _ = run_full_spem_from_hist(rng, n_u, len(edges_u), rho_star_u, hist_k8, eps_u, gamma_u)
        if br == "SPEM":
            spem_hits_k8 += 1
        if rho_star_u - rho_out <= thm_ub_k8 + 1e-12:
            ok_k8 += 1
    assert spem_hits_k8 >= 190, f"Expected SPEM branch on K_8: {spem_hits_k8}/200"
    assert ok_k8 >= 175, f"End-to-end K_8 Stage 1+2 failed HP bound: {ok_k8}/200"

    print(
        f"       PASS (exact DP verified; n=10 bad_sets={len(bad_indices)} bad_prob={bad_prob_u:.2e}; "
        f"n=200 K_30 Delta/5 fail={bp30_shrunk:.3f}; e2e Stage 1+2: V={v_hits_sp}/SPEM={spem_hits_sp}, K_8={ok_k8}/200)"
    )


# ---------------------------------------------------------------------------
# Check 5: Proposition 2.1 (Explicit Matching / Kernel Impossibility)
# ---------------------------------------------------------------------------

def test_proposition_2_1_explicit_matching() -> None:
    print("[5/10] Testing Proposition 2.1 (Central Explicit Matching / Kernel Impossibility)...")

    for n, k, b in [(12, 3, 1), (16, 4, 2), (20, 5, 3)]:
        r = n - 2 * k + 2
        H_edges = set()
        if b < r:
            for u in range(r):
                for step in range(1, b // 2 + 1):
                    v = (u + step) % r
                    H_edges.add((min(u, v), max(u, v)))
                if b % 2 == 1 and r % 2 == 0:
                    v = (u + r // 2) % r
                    H_edges.add((min(u, v), max(u, v)))
        prob_hit = len(H_edges) / (r * (r - 1) / 2.0)
        assert prob_hit <= b / (n - 2 * k + 1) + 1e-12
        if (b * r) % 2 == 0 and b < r:
            assert abs(prob_hit - b / (n - 2 * k + 1)) < 1e-12

    print("       PASS (exact tightness of b / (n - 2k + 1) verified)")


# ---------------------------------------------------------------------------
# Check 6: Theorem 2.2 (Zero-No-Op Alternating-Path & 5-Vertex Dynamic Gadgets)
# ---------------------------------------------------------------------------

def test_theorem_2_2_continual_lower_bound(rng: random.Random) -> None:
    print("[6/10] Testing Theorem 2.2 (Alternating-Path, 5-Vertex Dynamic, & Hadamard Reduction)...")

    # Part A: Exact formula (7) for ell = 0..10 and x in {0, 1}
    for ell in range(11):
        for x in [0, 1]:
            n_comp = 4 + ell
            edges = [(2, 3)] if x == 1 else [(0, 1)]
            for j in range(ell):
                edges.append((3 + j, 3 + j + 1))
            nu = exact_max_matching_bipartite_or_forest(n_comp, edges)
            expected = (1 + (ell + 1) // 2) - x * (ell % 2)
            assert nu == expected, f"Formula (7) failed: ell={ell}, x={x}: {nu} != {expected}"

    # Part B: Full insertion-only zero-no-op stream (M=4, r=2)
    M, r = 4, 2
    H = sylvester_hadamard(M)
    A = [[(H[j][i] + 1) // 2 for i in range(M)] for j in range(M)]
    x = [rng.randint(0, 1) for _ in range(M)]
    n_comp = M + 4
    n_tot = r * M * n_comp

    def vid(i: int, c: int, local: int) -> int:
        return (i * r + c) * n_comp + local

    seen_edges = set()
    edges = []
    for i in range(M):
        for c in range(r):
            e = (vid(i, c, 2), vid(i, c, 3)) if x[i] == 1 else (vid(i, c, 0), vid(i, c, 1))
            e = (min(e), max(e))
            assert e not in seen_edges
            seen_edges.add(e)
            edges.append(e)

    ell = [0] * M
    for j in range(M):
        for i in range(M):
            if (ell[i] % 2) != A[j][i]:
                for c in range(r):
                    e = (vid(i, c, 3 + ell[i]), vid(i, c, 3 + ell[i] + 1))
                    e = (min(e), max(e))
                    assert e not in seen_edges
                    seen_edges.add(e)
                    edges.append(e)
                ell[i] += 1
        assert max(ell) <= M
        nu_now = exact_max_matching_bipartite_or_forest(n_tot, edges)
        B_j = r * sum(1 + (l_i + 1) // 2 for l_i in ell)
        Ax_j = sum(A[j][i] * x[i] for i in range(M))
        assert nu_now == B_j - r * Ax_j
    assert len(edges) <= r * M * (M + 1)

    # Part C: Full 5-vertex fully dynamic toggle stream (zero no-ops, exact 5*r*M vertices)
    n_dyn_comp = 5  # {a=0, b=1, v=2, w0=3, w1=4}
    n_dyn_tot = r * M * n_dyn_comp

    def vid_dyn(i: int, c: int, local: int) -> int:
        return (i * r + c) * n_dyn_comp + local

    active_edges: set[tuple[int, int]] = set()
    for i in range(M):
        for c in range(r):
            e = (vid_dyn(i, c, 2), vid_dyn(i, c, 3)) if x[i] == 1 else (vid_dyn(i, c, 0), vid_dyn(i, c, 1))
            active_edges.add((min(e), max(e)))
    ell_dyn = [0] * M
    dyn_updates = r * M
    for j in range(M):
        for i in range(M):
            if ell_dyn[i] != A[j][i]:
                for c in range(r):
                    e = (vid_dyn(i, c, 3), vid_dyn(i, c, 4))
                    if ell_dyn[i] == 0:
                        assert e not in active_edges
                        active_edges.add(e)
                    else:
                        assert e in active_edges
                        active_edges.remove(e)
                    dyn_updates += 1
                ell_dyn[i] = 1 - ell_dyn[i]
        nu_dyn = exact_max_matching_bipartite_or_forest(n_dyn_tot, list(active_edges))
        B_j = r * sum(1 + (l_i + 1) // 2 for l_i in ell_dyn)
        Ax_j = sum(A[j][i] * x[i] for i in range(M))
        assert nu_dyn == B_j - r * Ax_j
    assert dyn_updates <= r * M * (M + 1)

    # Part D: Hadamard reconstruction inequality ||x~ - x||_2^2 <= 9 * ||y~ - Ax||_inf^2
    for M_h in [2, 4, 8, 16]:
        Hm = sylvester_hadamard(M_h)
        Am = [[(Hm[j][i] + 1) / 2.0 for i in range(M_h)] for j in range(M_h)]
        for _ in range(40):
            xv = [float(rng.randint(0, 1)) for _ in range(M_h)]
            y_true = [sum(Am[j][i] * xv[i] for i in range(M_h)) for j in range(M_h)]
            noise = [rng.gauss(0.0, 1.5) for _ in range(M_h)]
            y_hat = [yt + nz for yt, nz in zip(y_true, noise)]
            z_hat = [2.0 * yh - y_hat[0] for yh in y_hat]
            x_tilde = [
                min(1.0, max(0.0, sum(Hm[j][i] * z_hat[j] for j in range(M_h)) / M_h))
                for i in range(M_h)
            ]
            lhs = sum((a - b) ** 2 for a, b in zip(x_tilde, xv))
            rhs = 9.0 * (max(abs(nz) for nz in noise) ** 2)
            assert lhs <= rhs + 1e-10

    print("       PASS (formula (7), insertion-only, 5-vertex dynamic, & Hadamard verified)")


# ---------------------------------------------------------------------------
# Check 7: Theorem 2.3 (Hardened SVT & Repaired Hybrid Part 2 Verification)
# ---------------------------------------------------------------------------

def test_theorem_2_3_continual_upper_bounds(rng: random.Random) -> None:
    print("[7/10] Testing Theorem 2.3 (Uniform SVT, Repaired Hybrid Part 2, & Periodic Checkpoints)...")

    def run_svt_thresholds(
        rng_local: random.Random,
        nu_seq: list[int],
        thresholds: list[float],
        eps0: float,
    ) -> list[float]:
        """Standard sequential AboveThreshold on thresholds[1..K] (thresholds[0] == 0)."""
        K = len(thresholds) - 1
        rand = rng_local.random
        log = math.log
        t_scale = 2.0 / eps0
        q_scale = 4.0 / eps0
        j = 0
        if K >= 1:
            u = rand() - 0.5
            tau_noisy = thresholds[1] + (-t_scale if u >= 0.0 else t_scale) * log(max(1e-300, 1.0 - 2.0 * abs(u)))
        else:
            tau_noisy = float("inf")
        cur_out = thresholds[0]
        outputs = [0.0] * len(nu_seq)
        for idx, nu in enumerate(nu_seq):
            if j < K:
                u = rand() - 0.5
                q_noisy = nu + (-q_scale if u >= 0.0 else q_scale) * log(max(1e-300, 1.0 - 2.0 * abs(u)))
                if q_noisy >= tau_noisy:
                    j += 1
                    cur_out = thresholds[j]
                    if j < K:
                        u2 = rand() - 0.5
                        tau_noisy = thresholds[j + 1] + (
                            (-t_scale if u2 >= 0.0 else t_scale) * log(max(1e-300, 1.0 - 2.0 * abs(u2)))
                        )
                    else:
                        tau_noisy = float("inf")
            outputs[idx] = cur_out
        return outputs

    # --- Part 1: Uniform-threshold SVT (non-vacuous: catches noise*1e6 AND never-fires) ---
    n1, T1 = 100000, 30000
    eps1, delta1, gamma_p1 = 1.0, 1e-6, 0.05
    nu_seq1 = list(range(1, T1 + 1))
    # Solve B1_exact = ceil(2*E1 + 2), K1_exact = ceil((n1 // 2) / B1_exact) via fixed-point iteration
    B1_exact = 5000
    for _ in range(4):
        K1_exact = math.ceil((n1 // 2) / B1_exact)
        eps0_1 = eps1 / (2.0 * math.sqrt(2.0 * K1_exact * math.log(1.0 / delta1)))
        E1 = 6.0 * math.log(4.0 * (T1 + K1_exact) / gamma_p1) / eps0_1
        B1_exact = math.ceil(2.0 * E1 + 2.0)
    K1_exact = math.ceil((n1 // 2) / B1_exact)
    eps0_1 = eps1 / (2.0 * math.sqrt(2.0 * K1_exact * math.log(1.0 / delta1)))
    eps_comp1 = K1_exact * eps0_1 * math.expm1(eps0_1) + eps0_1 * math.sqrt(2.0 * K1_exact * math.log(1.0 / delta1))
    assert eps_comp1 <= eps1 + 1e-12
    E1 = 6.0 * math.log(4.0 * (T1 + K1_exact) / gamma_p1) / eps0_1
    assert B1_exact >= 2.0 * E1 + 2.0
    theo_ub1 = B1_exact + E1
    assert theo_ub1 < 0.6 * max(nu_seq1), "Uniform SVT check must beat trivial never-fires bound"
    thresholds1 = [float(j * B1_exact) for j in range(K1_exact + 1)]
    pass1 = 0
    for _ in range(25):
        outs1 = run_svt_thresholds(rng, nu_seq1, thresholds1, eps0_1)
        max_e1 = max(abs(o - v) for o, v in zip(outs1, nu_seq1))
        if max_e1 <= theo_ub1:
            pass1 += 1
    assert pass1 >= 23, f"Part 1 uniform SVT failed high-prob check: {pass1}/25"

    # --- Part 2A: Repaired Hybrid SVT — schedule, DRV composition, & j=0 plateau boundary (4 gammas) ---
    n2 = 10**9
    eps2 = 1.0
    delta2 = 1e-6
    gamma_p2 = 0.05
    T2 = 20000
    plateau_D_by_gamma = {}

    for gamma in [0.2, 0.1, 0.05, 0.02]:
        K_max = math.ceil((2.0 * math.log(n2) + 4.0) / gamma)
        eps0 = eps2 / (2.0 * math.sqrt(2.0 * K_max * math.log(1.0 / delta2)))
        eps_comp = K_max * eps0 * math.expm1(eps0) + eps0 * math.sqrt(2.0 * K_max * math.log(1.0 / delta2))
        assert eps_comp <= eps2, f"DRV composition exceeded eps2: {eps_comp} > {eps2}"

        E = 6.0 * math.log(4.0 * (T2 + K_max) / gamma_p2) / eps0
        D = 2.0 * E + 2.0

        taus = [0.0]
        while taus[-1] <= n2 / 2.0:
            taus.append(taus[-1] + max(D, gamma * taus[-1]))
        K_actual = len(taus) - 1
        assert K_actual <= K_max, f"Threshold count {K_actual} > K_max={K_max}"

        claimed_add = (3.0 + gamma) * E + 2.0
        B_old_target = min(n2 // 2, int(D / gamma) - 1)
        plateau_val = int(taus[1]) - 1
        ramp_len = min(T2 - 1000, plateau_val)
        start_v = plateau_val - ramp_len
        nu_adv = [start_v + i for i in range(ramp_len)] + [plateau_val] * (T2 - ramp_len)

        violations = 0
        for _ in range(25):
            outs = run_svt_thresholds(rng, nu_adv, taus, eps0)
            max_excess = max(abs(o - v) - gamma * v for o, v in zip(outs, nu_adv))
            if max_excess > claimed_add:
                violations += 1
        assert violations == 0, f"Repaired Part 2 plateau violated at gamma={gamma}: {violations}/25"
        plateau_D_by_gamma[gamma] = D

        # Contrast with the old broken initial threshold B_old = D/gamma (error B_old - 1 >> claimed_add)
        assert B_old_target > claimed_add, "Sanity: old broken schedule would fail at B_old - 1"

    # Schedule-formula check: D(0.02)/D(0.2) matches 1/sqrt(gamma) (~sqrt(10) = 3.16), not 1/gamma (10)
    schedule_ratio = plateau_D_by_gamma[0.02] / plateau_D_by_gamma[0.2]
    assert 2.5 < schedule_ratio < 4.5, (
        f"Part 2 schedule ratio D(0.02)/D(0.2) = {schedule_ratio:.2f} does not match 1/sqrt(gamma)"
    )

    # --- Part 2B: Full +0/+1 rising & random monotone streams crossing DEEP into the geometric phase ---
    # Crossing past 5 * D / gamma catches deleting the geometric phase OR inflating geometric steps!
    geo_summaries = []
    for gamma_c, n_c, T_c, n_trials, stream_kind in [
        (0.5, 2_000_000, 200_000, 4, "rising"),
        (0.25, 2_000_000, 420_000, 3, "rising"),
        (0.5, 2_000_000, 240_000, 3, "random"),
    ]:
        eps_c, delta_c, gp_c = 1.0, 1e-4, 0.05
        K_max_c = math.ceil((2.0 * math.log(n_c) + 4.0) / gamma_c)
        eps0_c = eps_c / (2.0 * math.sqrt(2.0 * K_max_c * math.log(1.0 / delta_c)))
        eps_comp_c = K_max_c * eps0_c * math.expm1(eps0_c) + eps0_c * math.sqrt(2.0 * K_max_c * math.log(1.0 / delta_c))
        assert eps_comp_c <= eps_c
        E_c = 6.0 * math.log(4.0 * (T_c + K_max_c) / gp_c) / eps0_c
        D_c = 2.0 * E_c + 2.0
        taus_c = [0.0]
        while taus_c[-1] <= n_c / 2.0:
            taus_c.append(taus_c[-1] + max(D_c, gamma_c * taus_c[-1]))
        K_act_c = len(taus_c) - 1
        assert K_act_c <= K_max_c, f"Hybrid threshold count {K_act_c} > K_max={K_max_c}"
        # Find first index where the geometric phase (gamma * tau_j > D) takes over
        j_geo = next((j for j in range(K_act_c) if gamma_c * taus_c[j] > D_c), None)
        assert j_geo is not None, "Hybrid schedule never entered geometric phase"

        if stream_kind == "rising":
            nu_stream = list(range(1, T_c + 1))
        else:
            nu_stream = []
            cur_v = 0
            for _ in range(T_c):
                if rng.random() < 0.85:
                    cur_v += 1
                nu_stream.append(cur_v)

        max_nu = nu_stream[-1]
        assert max_nu > 5.0 * D_c / gamma_c, (
            f"Stream peak {max_nu} did not exceed 5*D/gamma = {5.0*D_c/gamma_c:.1f}"
        )
        claimed_add_c = (3.0 + gamma_c) * E_c + 2.0
        assert max_nu > gamma_c * max_nu + claimed_add_c, "Stream must exceed never-fires bound"

        pass_geo = 0
        min_geo_halts = K_act_c
        for _ in range(n_trials):
            outs_c = run_svt_thresholds(rng, nu_stream, taus_c, eps0_c)
            # Count halts fired strictly inside the geometric phase
            final_idx = taus_c.index(outs_c[-1])
            geo_halts_fired = max(0, final_idx - j_geo)
            min_geo_halts = min(min_geo_halts, geo_halts_fired)
            assert geo_halts_fired >= 3, (
                f"Expected >= 3 geometric halts for gamma={gamma_c} ({stream_kind}), got {geo_halts_fired}"
            )
            if all(abs(o - v) <= gamma_c * v + claimed_add_c for o, v in zip(outs_c, nu_stream)):
                pass_geo += 1
        assert pass_geo == n_trials, (
            f"Part 2B geometric-phase check failed for gamma={gamma_c} ({stream_kind}): {pass_geo}/{n_trials}"
        )
        geo_summaries.append(f"g={gamma_c}({stream_kind}):{pass_geo}/{n_trials}[>={min_geo_halts} geo]")

    # --- Part 3: Fully dynamic periodic Gaussian checkpoints (replacement sensitivity = 2) ---
    n3, T3 = 2000, 1000
    nu_dyn = []
    cur = 300
    for _ in range(T3):
        cur = max(0, min(n3 // 2, cur + rng.choice([-1, 0, 1])))
        nu_dyn.append(cur)
    eps3, delta3 = 0.5, 1e-4
    B_dyn = max(1, int(round((T3 * math.log(T3) * math.log(1.25 / delta3) / (eps3 * eps3)) ** (1.0 / 3.0))))
    K_dyn = math.ceil(T3 / B_dyn)
    sigma = 2.0 * math.sqrt(2.0 * K_dyn * math.log(1.25 / delta3)) / eps3
    theo_bound3 = B_dyn + sigma * math.sqrt(2.0 * math.log(2.0 * K_dyn / 0.1))
    successes3 = 0
    for _ in range(100):
        max_e = 0.0
        cur_est = 0.0
        for t in range(T3):
            if t % B_dyn == 0:
                cur_est = nu_dyn[t] + rng.gauss(0.0, sigma)
            max_e = max(max_e, abs(cur_est - nu_dyn[t]))
        if max_e <= theo_bound3:
            successes3 += 1
    assert successes3 >= 85, f"Periodic Gaussian success rate too low: {successes3}/100"

    print(
        f"       PASS (Part 1: {pass1}/25; Part 2 plateau: 0/100, D(0.02)/D(0.2)={schedule_ratio:.2f}, "
        f"geo-phase [{', '.join(geo_summaries)}]; Part 3: {successes3}/100)"
    )


# ---------------------------------------------------------------------------
# Check 8: Theorem 3.1 (Cut Averaging with Leftover Vertices & Grothendieck)
# ---------------------------------------------------------------------------

def test_theorem_3_1_cut_lower_bounds(rng: random.Random) -> None:
    print("[8/10] Testing Theorem 3.1 (Cut-Averaging w/ Leftover Vertices & Grothendieck Step)...")

    # Part A: Exact E_z[w_{G~}(S(I,z))] = C_cross + r * sum_{i in I} x~_i WITH n > 2*K*s leftovers!
    K, s, d = 4, 3, 2
    r = s * d
    rem = 5  # nonzero leftover vertices (P2-7)
    n = 2 * K * s + rem
    W = [[0.0] * n for _ in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            val = rng.gauss(0.0, 2.0)  # arbitrary signed real weights
            W[u][v] = W[v][u] = val

    L_blocks = [list(range(2 * i * s, 2 * i * s + s)) for i in range(K)]
    R_blocks = [list(range(2 * i * s + s, 2 * i * s + 2 * s)) for i in range(K)]
    R_rem = list(range(2 * K * s, n))
    x_tilde = [sum(W[u][v] for u in L_blocks[i] for v in R_blocks[i]) / r for i in range(K)]

    inter_sum = 0.0
    for i in range(K):
        Bi = L_blocks[i] + R_blocks[i]
        for j in range(i + 1, K):
            Bj = L_blocks[j] + R_blocks[j]
            inter_sum += sum(W[u][v] for u in Bi for v in Bj)
        # Edges between block i and leftover vertices R_rem also cross w.p. 1/2
        inter_sum += sum(W[u][v] for u in Bi for v in R_rem)
    C_cross = 0.5 * inter_sum

    for mask_I in range(1 << K):
        I_set = {i for i in range(K) if (mask_I >> i) & 1}
        total = 0.0
        for mask_z in range(1 << K):
            S = [0] * n
            for i in range(K):
                zi = (mask_z >> i) & 1
                if i in I_set:
                    verts = L_blocks[i] if zi == 0 else R_blocks[i]
                else:
                    verts = (L_blocks[i] + R_blocks[i]) if zi == 0 else []
                for v in verts:
                    S[v] = 1
            # Leftover vertices R_rem stay 0 (excluded from S(I,z))
            total += cut_value(n, W, S)
        avg = total / (1 << K)
        expected = C_cross + r * sum(x_tilde[i] for i in I_set)
        assert abs(avg - expected) < 1e-11, f"Cut-averaging mismatch: {avg} != {expected}"

    # Part B: Exact 3-cut bipartite identity, column norms, AND direct Grothendieck step verification
    B_cnt, Delta = 2, 4
    N = B_cnt * Delta  # 8 => exact ||.||_{inf->1} enumeration over 2^8 x 2^8 is fast
    n_b = 2 * N
    X_mat = [[0.0] * N for _ in range(N)]
    A_mat = [[0.0] * N for _ in range(N)]
    X_tilde = [[0.0] * N for _ in range(N)]
    for b in range(B_cnt):
        off = b * Delta
        for i in range(Delta):
            for j in range(Delta):
                bit = float(rng.randint(0, 1))
                X_mat[off + i][off + j] = bit
                A_mat[off + i][off + j] = bit - 0.5
                X_tilde[off + i][off + j] = rng.random()

    for j in range(N):
        col_norm = math.sqrt(sum(A_mat[i][j] ** 2 for i in range(N)))
        assert abs(col_norm - math.sqrt(Delta) / 2.0) < 1e-14

    W_bip = [[0.0] * n_b for _ in range(n_b)]
    for i in range(N):
        for j in range(N):
            W_bip[i][N + j] = W_bip[N + j][i] = X_mat[i][j]
    for _ in range(40):
        sL = [rng.randint(0, 1) for _ in range(N)]
        sR = [rng.randint(0, 1) for _ in range(N)]
        lhs = 2.0 * sum(X_mat[i][j] for i in range(N) for j in range(N) if sL[i] == 1 and sR[j] == 1)
        rhs = (
            cut_value(n_b, W_bip, sL + [0] * N)
            + cut_value(n_b, W_bip, [0] * N + sR)
            - cut_value(n_b, W_bip, sL + sR)
        )
        assert abs(lhs - rhs) < 1e-12

    # Direct Grothendieck step verification: |<A, X - X~>| <= (sqrt(Delta)/2) * K_G^R * ||X - X~||_{inf->1}
    K_G_R = math.pi / (2.0 * math.log(1.0 + math.sqrt(2.0)))
    D_mat = [[X_mat[i][j] - X_tilde[i][j] for j in range(N)] for i in range(N)]
    inner_prod = abs(sum(A_mat[i][j] * D_mat[i][j] for i in range(N) for j in range(N)))
    inf_to_1 = 0.0
    for mask_y in range(1 << N):
        y = [1.0 if ((mask_y >> i) & 1) else -1.0 for i in range(N)]
        # max_{z in {+-1}^N} y^T D z = sum_j |sum_i y_i D_{i,j}|
        val = sum(abs(sum(y[i] * D_mat[i][j] for i in range(N))) for j in range(N))
        if val > inf_to_1:
            inf_to_1 = val
    grot_ub = 0.5 * math.sqrt(Delta) * K_G_R * inf_to_1
    assert inner_prod <= grot_ub + 1e-12, f"Grothendieck inequality failed: {inner_prod} > {grot_ub}"

    print("       PASS (leftover-vertex averaging, 3-cut identity, & Grothendieck step verified)")


# ---------------------------------------------------------------------------
# Check 9: Theorem 3.2 (Tightened Degree-Sum Synthetic Graph Spectral Bound)
# ---------------------------------------------------------------------------

def test_theorem_3_2_spectral_upper_bound(rng: random.Random) -> None:
    print("[9/10] Testing Theorem 3.2 (Exact Cancellation Identity, (2+3*sqrt(2))*sqrt(a*Delta), & 2*Delta / 2*Z_max)...")

    C_ARB = 2.0 + 3.0 * math.sqrt(2.0)

    def degree_sum_error(n: int, edges: list[tuple[int, int]], Z: list[float]) -> tuple[float, float, int]:
        L_G = graph_laplacian(n, edges)
        deg = [L_G[i][i] for i in range(n)]
        two_m = sum(deg)
        A_G = [[(0.0 if i == j else -L_G[i][j]) for j in range(n)] for i in range(n)]
        Delta = int(round(max(deg))) if n > 0 else 0
        op_A = sym_operator_norm(A_G)
        # Verify exact cancellation identity: L_ds(d) - L_G == (2m/n)*I - (1/n)*(d*1^T + 1*d^T) + A_G
        W_d = [[(0.0 if i == j else (deg[i] + deg[j]) / float(n)) for j in range(n)] for i in range(n)]
        deg_ds = [sum(W_d[i]) for i in range(n)]
        for i in range(n):
            for j in range(n):
                lhs_ij = (deg_ds[i] if i == j else -W_d[i][j]) - L_G[i][j]
                rhs_ij = ((two_m / float(n)) if i == j else 0.0) - (deg[i] + deg[j]) / float(n) + A_G[i][j]
                assert abs(lhs_ij - rhs_ij) < 1e-11, f"Cancellation identity failed at ({i},{j})"
        d_tilde = [max(deg[i] + Z[i], 0.0) for i in range(n)]
        W = [[(0.0 if i == j else (d_tilde[i] + d_tilde[j]) / float(n)) for j in range(n)] for i in range(n)]
        deg_t = [sum(W[i]) for i in range(n)]
        diff = [
            [(deg_t[i] if i == j else -W[i][j]) - L_G[i][j] for j in range(n)]
            for i in range(n)
        ]
        return sym_operator_norm(diff), op_A, Delta

    def run_check(n: int, edges: list[tuple[int, int]], arboricity_ub: int, eps: float) -> None:
        if n == 1:
            return
        Z = [sample_laplace(rng, 2.0 / eps) for _ in range(n)]
        Z_max = max(abs(z) for z in Z)
        err, op_A, Delta = degree_sum_error(n, edges, Z)
        assert op_A <= Delta + 1e-8
        if Delta >= 1:
            assert op_A <= 2.0 * math.sqrt(arboricity_ub * Delta) + 1e-8, (
                f"Simultaneous Schur bound failed: {op_A} > 2*sqrt({arboricity_ub}*{Delta})"
            )
        bound = min(2.0 * Delta, C_ARB * math.sqrt(arboricity_ub * Delta)) + 2.0 * Z_max
        assert err <= bound + 1e-7, f"Theorem 3.2 violated: err={err} > bound={bound}"

    # Edge cases & structured graphs
    run_check(1, [], 0, 1.0)
    run_check(2, [], 0, 1.0)
    run_check(2, [(0, 1)], 1, 0.5)
    run_check(25, [], 0, 0.2)
    run_check(26, [(2 * i, 2 * i + 1) for i in range(13)], 1, 0.5)
    run_check(35, [(0, i) for i in range(1, 35)], 1, 0.1)
    run_check(35, [(0, i) for i in range(1, 18)] + [(18, i) for i in range(19, 28)], 1, 0.2)

    # K_{a, 40 - a} for a in {1, 2, 4, 6} (tests exact sqrt(a*Delta) tightening!)
    for a in [1, 2, 4, 6]:
        n_k = 40
        edges_k = [(u, v) for u in range(a) for v in range(a, n_k)]
        run_check(n_k, edges_k, a, 0.5)

    # Random a-forest unions
    for a in [1, 2, 3, 5]:
        for eps in [0.05, 0.5, 5.0]:
            edge_set = set()
            for _ in range(a):
                perm = list(range(30))
                rng.shuffle(perm)
                for idx in range(1, 30):
                    u = perm[idx]
                    v = perm[rng.randrange(idx)]
                    edge_set.add((min(u, v), max(u, v)))
            run_check(30, list(edge_set), a, eps)

    # EXACT TIGHTNESS CHECKS (catches ANY reduction in the 2*Z_max or 2*Delta constants!)
    Z_const = [7.5] * 12
    err_noise, _, _ = degree_sum_error(12, [], Z_const)
    bound_noise = 2.0 * 7.5
    assert err_noise <= bound_noise + 1e-9
    assert err_noise >= 0.999 * bound_noise, f"2*Z_max constant should be tight: {err_noise} vs {bound_noise}"

    # Perfect matching on 20 vertices (Delta=1) attains ||L_ds(d) - L_G||_op = 2*Delta EXACTLY!
    err_delta, _, Delta_pm = degree_sum_error(20, [(2 * i, 2 * i + 1) for i in range(10)], [0.0] * 20)
    bound_delta = 2.0 * Delta_pm
    assert err_delta <= bound_delta + 1e-9
    assert err_delta >= 0.999 * bound_delta, f"2*Delta constant should be exact: {err_delta} vs {bound_delta}"

    # High-probability empirical check on 40-star
    n_star = 40
    star_edges = [(0, i) for i in range(1, n_star)]
    eps_small = 0.2
    theo_hp = min(2.0 * (n_star - 1), C_ARB * math.sqrt(n_star - 1)) + 4.0 * math.log(n_star / 0.1) / eps_small
    errs = []
    for _ in range(25):
        Z = [sample_laplace(rng, 2.0 / eps_small) for _ in range(n_star)]
        e_val, _, _ = degree_sum_error(n_star, star_edges, Z)
        errs.append(e_val)
    pass_star = sum(1 for e_val in errs if e_val <= theo_hp)
    assert pass_star >= 22, f"40-star empirical HP check failed: {pass_star}/25"
    print(f"       PASS (sqrt(a*Delta), K_{{a,40-a}}, exact 2*Z_max & 2*Delta tightness, 40-star {pass_star}/25)")


# ---------------------------------------------------------------------------
# Check 10: Theorem 3.3 (Planted K_{a',W} with |W|=Delta & d-Star Packing)
# ---------------------------------------------------------------------------

def test_theorem_3_3_spectral_lower_bound(rng: random.Random) -> None:
    print("[10/10] Testing Theorem 3.3 (Planted K_{{a',W}} strictly in class Delta & d-Star Packing)...")

    # Part 1: |W| = Delta so max degree <= Delta strictly!
    for a_prime, Delta in [(1, 8), (3, 10), (5, 8)]:
        n = a_prime + Delta + 4
        C = list(range(a_prime))
        W = list(range(a_prime, a_prime + Delta))
        v_C = [0.0] * n
        for c in C:
            v_C[c] = 1.0 / math.sqrt(a_prime)

        for _ in range(15):
            x = [rng.randint(0, 1) for _ in range(Delta)]
            edges = [(c, W[j]) for c in C for j in range(Delta) if x[j] == 1]
            L_G = graph_laplacian(n, edges)
            # Verify max degree strictly <= Delta
            assert max(L_G[i][i] for i in range(n)) <= Delta
            Lv = [sum(L_G[i][j] * v_C[j] for j in range(n)) for i in range(n)]
            for j in range(Delta):
                assert abs(Lv[W[j]] + math.sqrt(a_prime) * x[j]) < 1e-13

            L_tilde = [[0.0] * n for _ in range(n)]
            for i in range(n):
                L_tilde[i][i] = rng.gauss(0.0, 2.0)
                for j in range(i + 1, n):
                    val = rng.gauss(0.0, 2.0)
                    L_tilde[i][j] = L_tilde[j][i] = val
            Ltv = [sum(L_tilde[i][j] * v_C[j] for j in range(n)) for i in range(n)]
            x_tilde = [min(1.0, max(0.0, -Ltv[W[j]] / math.sqrt(a_prime))) for j in range(Delta)]
            diff = [[L_tilde[i][j] - L_G[i][j] for j in range(n)] for i in range(n)]
            op_err = sym_operator_norm(diff)
            lb = math.sqrt(a_prime) * math.sqrt(sum((x_tilde[j] - x[j]) ** 2 for j in range(Delta)))
            assert op_err >= lb - 1e-9

    # Part 2: Unknown-center d-star packing contradiction check (pure, approx, & eps << delta sanity)
    for n, Delta, eps, delta in [
        (10**6, 100, 0.2, 0.0),
        (10**6, 100, 0.2, 1e-5),
        (10**6, 100, 1e-4, 1e-2),  # eps << delta: K must be 0 (vacuous, NOT false log(1/delta)/eps!)
    ]:
        K = n if delta == 0.0 else min(n, int(math.expm1(eps) // delta))
        if delta > 0.0 and eps < delta:
            assert K == 0, f"Expected K=0 when eps << delta, got K={K}"
            continue
        d = min(Delta, int(math.log(K / 4.0) / eps))
        assert d >= 4
        # Verify strict contradiction RHS < K / 2
        if delta == 0.0:
            rhs = math.exp(eps * d)
        else:
            rhs = math.exp(eps * d) + K * (math.expm1(eps * d) / math.expm1(eps)) * delta
        assert rhs < K / 2.0, f"Thm 3.3(2) packing contradiction failed: {rhs} >= {K/2.0}"

    print("       PASS (strict class-Delta K_{a',W} reduction & d-star packing verified)")


def main() -> None:
    rng = random.Random(20261216)

    test_foundational_lemmas(rng)
    test_theorem_1_1_one_vertex_removal()
    test_theorem_1_2_beta_fingerprinting(rng)
    test_theorem_1_3_spem(rng)
    test_proposition_2_1_explicit_matching()
    test_theorem_2_2_continual_lower_bound(rng)
    test_theorem_2_3_continual_upper_bounds(rng)
    test_theorem_3_1_cut_lower_bounds(rng)
    test_theorem_3_2_spectral_upper_bound(rng)
    test_theorem_3_3_spectral_lower_bound(rng)

    print("\nALL 10 VERIFICATION SUITES PASSED WITH EXIT CODE 0.")


if __name__ == "__main__":
    main()
