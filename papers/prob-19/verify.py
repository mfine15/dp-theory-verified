#!/usr/bin/env python3
"""
Verification script for Open Problem #19:
  Part (1): Instance-Optimal Node-DP Triangle & k-Clique Counting
            (Asi-Duchi local minimax via Smooth Sensitivity + Down-Neighborhood
             optimality via SVT-R2T and LP duality)
  Part (2): Minimax Node-DP All-Cuts & Spectral Graph Release
            (Exact labeled lower bounds, exact small-n DP LP, Hadamard-Talagrand
             cut-norm packing, and high-eps Gaussian + Laplacian projection)
"""

import itertools
import math
import random
from typing import Dict, List, Set, Tuple

import numpy as np
from scipy.optimize import linprog

RNG = np.random.default_rng(42)
random.seed(42)


# =============================================================================
# Graph Utilities
# =============================================================================

def graph_cliques(adj: np.ndarray, k: int) -> List[Tuple[int, ...]]:
    """Enumerate all k-cliques in undirected simple graph given by 0/1 adj matrix."""
    n = adj.shape[0]
    if k == 0:
        return [()]
    if k == 1:
        return [(i,) for i in range(n)]
    if k == 2:
        return [(i, j) for i in range(n) for j in range(i + 1, n) if adj[i, j] > 0.5]
    cliques = []
    # Recursive Bron-Kerbosch-like fixed-size clique enumeration
    nbrs = [set(np.where(adj[i] > 0.5)[0]) for i in range(n)]

    def backtrack(curr: List[int], candidates: List[int]):
        need = k - len(curr)
        if need == 0:
            cliques.append(tuple(curr))
            return
        if len(candidates) < need:
            return
        for idx, v in enumerate(candidates):
            if len(candidates) - idx < need:
                break
            next_cands = [u for u in candidates[idx + 1:] if u in nbrs[v]]
            curr.append(v)
            backtrack(curr, next_cands)
            curr.pop()

    backtrack([], list(range(n)))
    return cliques


def count_cliques(adj: np.ndarray, k: int) -> int:
    return len(graph_cliques(adj, k))


def per_vertex_cliques(adj: np.ndarray, k: int) -> np.ndarray:
    n = adj.shape[0]
    counts = np.zeros(n, dtype=int)
    for c in graph_cliques(adj, k):
        for v in c:
            counts[v] += 1
    return counts


def exact_down_sensitivity(adj: np.ndarray, k: int, t: int) -> int:
    """Exact max_{|W| <= t} (f_k(G) - f_k(G \\ W))."""
    n = adj.shape[0]
    t = min(t, n)
    cliques = graph_cliques(adj, k)
    if not cliques or t == 0:
        return 0
    best = 0
    for W in itertools.combinations(range(n), t):
        Wset = set(W)
        hit = sum(1 for c in cliques if any(v in Wset for v in c))
        if hit > best:
            best = hit
    return best


def exact_fractional_down_sensitivity(adj: np.ndarray, k: int, lam: float) -> float:
    """
    Exact LP value of Delta^{-,frac}_k(G, lam) =
      max_{y >= 0, sum y_v <= lam} sum_{C} min(1, sum_{v in C} y_v).
    Variables: y_0..y_{n-1} >= 0, u_0..u_{M-1} in [0, 1] with u_C <= sum_{v in C} y_v.
    """
    n = adj.shape[0]
    cliques = graph_cliques(adj, k)
    M = len(cliques)
    if M == 0 or lam <= 0:
        return 0.0
    # Maximize sum u_C -> minimize -sum u_C
    c = np.zeros(n + M)
    c[n:] = -1.0
    # Constraints:
    # 1) sum y_v <= lam
    # 2) u_C - sum_{v in C} y_v <= 0 for each C
    A_ub = np.zeros((1 + M, n + M))
    b_ub = np.zeros(1 + M)
    A_ub[0, :n] = 1.0
    b_ub[0] = lam
    for idx, clq in enumerate(cliques):
        A_ub[1 + idx, n + idx] = 1.0
        for v in clq:
            A_ub[1 + idx, v] = -1.0
    bounds = [(0.0, 1.0)] * n + [(0.0, 1.0)] * M
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    assert res.success, f"LP failed: {res.message}"
    return float(-res.fun)


def solve_Qk(adj: np.ndarray, k: int, tau: float) -> Tuple[float, np.ndarray]:
    """
    Solve R2T LP: Q_k(G, tau) = max sum_{C} x_C
    s.t. sum_{C ni v} x_C <= tau (all v), 0 <= x_C <= 1.
    """
    n = adj.shape[0]
    cliques = graph_cliques(adj, k)
    M = len(cliques)
    if M == 0 or tau <= 0:
        return 0.0, np.zeros(M)
    c = -np.ones(M)
    A_ub = np.zeros((n, M))
    for idx, clq in enumerate(cliques):
        for v in clq:
            A_ub[v, idx] = 1.0
    b_ub = np.full(n, float(tau))
    bounds = [(0.0, 1.0)] * M
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    assert res.success, f"LP failed: {res.message}"
    return float(-res.fun), res.x


def make_cycle(n: int) -> np.ndarray:
    A = np.zeros((n, n), dtype=int)
    for i in range(n):
        j = (i + 1) % n
        A[i, j] = A[j, i] = 1
    return A


def make_wheel(n: int) -> np.ndarray:
    A = make_cycle(n)
    # Connect vertex 0 to all others, and make cycle on 1..n-1
    A = np.zeros((n, n), dtype=int)
    for i in range(1, n):
        A[0, i] = A[i, 0] = 1
        j = 1 + (i % (n - 1))
        if i != j:
            A[i, j] = A[j, i] = 1
    return A


def make_er(n: int, p: float) -> np.ndarray:
    A = np.zeros((n, n), dtype=int)
    for i in range(n):
        for j in range(i + 1, n):
            if RNG.random() < p:
                A[i, j] = A[j, i] = 1
    return A


def make_clique(n: int) -> np.ndarray:
    A = np.ones((n, n), dtype=int)
    np.fill_diagonal(A, 0)
    return A


def make_hub_plus_sparse(n: int, num_hubs: int, deg_bulk: int) -> np.ndarray:
    A = np.zeros((n, n), dtype=int)
    # Hubs 0..num_hubs-1 connected to everything
    for h in range(num_hubs):
        for u in range(n):
            if u != h:
                A[h, u] = A[u, h] = 1
    # Bulk vertices form a circulant graph of degree deg_bulk
    bulk = list(range(num_hubs, n))
    m = len(bulk)
    for idx, u in enumerate(bulk):
        for step in range(1, deg_bulk // 2 + 1):
            v = bulk[(idx + step) % m]
            if u != v:
                A[u, v] = A[v, u] = 1
    return A


def random_node_neighbor(adj: np.ndarray, substitution: bool = True) -> np.ndarray:
    """Create a random 1-step node-neighbor (rewire 1 vertex or delete 1 vertex)."""
    n = adj.shape[0]
    v = int(RNG.integers(0, n))
    A2 = adj.copy()
    if substitution:
        # Arbitrary new neighborhood for v (including full star or empty)
        mode = int(RNG.integers(0, 4))
        if mode == 0:
            new_row = np.zeros(n, dtype=int)
        elif mode == 1:
            new_row = np.ones(n, dtype=int)
        else:
            p = float(RNG.uniform(0.0, 1.0))
            new_row = (RNG.random(n) < p).astype(int)
        new_row[v] = 0
        A2[v, :] = new_row
        A2[:, v] = new_row
        return A2
    else:
        # Delete vertex v
        mask = np.arange(n) != v
        return A2[np.ix_(mask, mask)]


# =============================================================================
# TEST 1: Part (1) - Local Sensitivity, Smooth Sensitivity & Admissibility
# =============================================================================

def test_part1_smooth_sensitivity():
    print("=" * 76)
    print("TEST 1: Part (1) - Exact Local Sensitivity, Smooth Sensitivity & Cauchy(3)")
    print("=" * 76)

    graphs = {
        "empty_10": np.zeros((10, 10), dtype=int),
        "cycle_10": make_cycle(10),
        "wheel_10": make_wheel(10),
        "er_10_0.5": make_er(10, 0.5),
        "clique_8": make_clique(8),
        "hub2_sparse_12": make_hub_plus_sparse(12, 2, 2),
    }

    for k in [3, 4]:
        for name, G in graphs.items():
            f_vals = [count_cliques(G, r) for r in range(k + 1)]
            pv = per_vertex_cliques(G, k)
            max_pv = int(pv.max()) if len(pv) > 0 else 0
            # Verify max_v clq_k(G, v) <= f_{k-1}(G)
            assert max_pv <= f_vals[k - 1], f"Violation on {name}, k={k}"
            # Verify Delta^-_k(G, t) <= Delta^+_k(G, t) for t=1,2,3
            for t in [1, 2, 3]:
                d_minus = exact_down_sensitivity(G, k, t)
                d_plus = sum(math.comb(t, j) * f_vals[k - j] for j in range(1, min(k, t) + 1))
                assert d_minus <= d_plus, f"d_minus > d_plus on {name}, k={k}, t={t}"
                # Also verify double-counting: (1/k) sum_{i<=t} c_(i) <= d_minus <= sum_{i<=t} c_(i)
                top_t_sum = int(np.sort(pv)[::-1][:t].sum())
                assert top_t_sum <= k * d_minus + 1e-9 and d_minus <= top_t_sum

    # Verify exact beta-smoothness of S*_{k, beta}(G) = max_{t>=0} e^{-beta t} sum_{j=0}^{k-1} C(t, j) f_{k-1-j}(G)
    def S_star(G: np.ndarray, k: int, beta: float) -> float:
        f_vals = [count_cliques(G, r) for r in range(k)]
        best = 0.0
        # Peak of e^{-beta t} t^{k-1} is at t = (k-1)/beta; check up to max(50, 10*k/beta)
        tmax = int(max(50, math.ceil(10 * k / beta)))
        for t in range(tmax + 1):
            val = math.exp(-beta * t) * sum(
                math.comb(t, j) * f_vals[k - 1 - j] for j in range(min(k - 1, t) + 1)
            )
            if val > best:
                best = val
        return best

    max_ratio = 0.0
    for eps in [0.2, 0.5, 1.0]:
        beta = eps / 8.0
        for _ in range(40):
            G = make_er(9, float(RNG.uniform(0.1, 0.9)))
            G_del = random_node_neighbor(G, substitution=False)
            for k in [3, 4]:
                s1 = S_star(G, k, beta)
                s2 = S_star(G_del, k, beta)
                # Must satisfy s1 <= e^beta s2 and s2 <= e^beta s1
                ratio = max(s1 / max(s2, 1e-12), s2 / max(s1, 1e-12))
                assert ratio <= math.exp(beta) + 1e-9, f"Smoothness failed: {ratio} > {math.exp(beta)}"
                max_ratio = max(max_ratio, ratio / math.exp(beta))
                # Also verify local sensitivity <= S_star
                assert abs(count_cliques(G, k) - count_cliques(G_del, k)) <= s1 + 1e-9
                assert abs(count_cliques(G, k) - count_cliques(G_del, k)) <= s2 + 1e-9

    # Numerically verify admissibility of p(z) \propto 1/(1 + |z|^3) with beta=eps/8, alpha=eps/6
    z_grid = np.linspace(-50.0, 50.0, 20001)
    for eps in [0.1, 0.5, 1.0, 2.0]:
        beta = eps / 8.0
        alpha = eps / 6.0
        worst_log_ratio = 0.0
        for s_ratio in [math.exp(-beta), math.exp(beta)]:
            for eta in [-alpha, alpha]:
                zp = s_ratio * (z_grid + eta)
                # Density ratio: (1/s_ratio) * (1 + |zp|^3) / (1 + |z|^3)
                log_r = -math.log(s_ratio) + np.log(1.0 + np.abs(zp) ** 3) - np.log(1.0 + np.abs(z_grid) ** 3)
                worst_log_ratio = max(worst_log_ratio, float(log_r.max()))
        assert worst_log_ratio <= eps + 1e-9, f"Admissibility violated: {worst_log_ratio} > {eps}"
        print(f"  eps={eps:4.1f}: max log density ratio = {worst_log_ratio:.4f} <= {eps:.4f} [PASS]")

    print(f"  All smoothness checks passed (max normalized ratio = {max_ratio:.4f} <= 1.0000) [PASS]")


# =============================================================================
# TEST 2: Part (1) - LP Q_k(G, tau), Sensitivity of h_j, Duality & SVT-R2T
# =============================================================================

def test_part1_r2t_and_svt():
    print("\n" + "=" * 76)
    print("TEST 2: Part (1) - Q_k Sensitivity, h_j Sensitivity, LP Duality & SVT-R2T")
    print("=" * 76)

    # 2A: Exhaustive sensitivity verification for Q_k and h_j (NO degree cap!)
    max_q_addrem = 0.0
    max_q_sub = 0.0
    max_h_addrem = 0.0
    max_h_sub = 0.0

    for trial in range(40):
        n = int(RNG.integers(7, 13))
        if trial % 4 == 0:
            G = make_hub_plus_sparse(n, int(RNG.integers(1, 3)), 2)
        elif trial % 4 == 1:
            G = make_wheel(n)
        else:
            G = make_er(n, float(RNG.uniform(0.2, 0.9)))
        G_del = random_node_neighbor(G, substitution=False)
        G_sub = random_node_neighbor(G, substitution=True)

        for k in [3, 4]:
            if k == 4 and n > 10:
                continue
            taus = [1, 2, 4, 8, 16]
            qG = [solve_Qk(G, k, t)[0] for t in taus]
            qD = [solve_Qk(G_del, k, t)[0] for t in taus]
            qS = [solve_Qk(G_sub, k, t)[0] for t in taus]

            # Check concavity of Q_k(G, tau): slopes h_j = (Q(2^{j+1}) - Q(2^j)) / 2^j non-increasing
            hG = [(qG[j + 1] - qG[j]) / taus[j] for j in range(len(taus) - 1)]
            hD = [(qD[j + 1] - qD[j]) / taus[j] for j in range(len(taus) - 1)]
            hS = [(qS[j + 1] - qS[j]) / taus[j] for j in range(len(taus) - 1)]

            for j in range(len(hG) - 1):
                assert hG[j] >= hG[j + 1] - 1e-6, f"Concavity violated: {hG}"

            for j, t in enumerate(taus):
                r_del = abs(qG[j] - qD[j]) / t
                r_sub = abs(qG[j] - qS[j]) / t
                assert r_del <= 1.0 + 1e-6, f"Q_k add/rem sensitivity > tau: {r_del}"
                assert r_sub <= 1.0 + 1e-6, f"Q_k sub sensitivity > tau: {r_sub}"
                max_q_addrem = max(max_q_addrem, r_del)
                max_q_sub = max(max_q_sub, r_sub)

            for j in range(len(hG)):
                hd = abs(hG[j] - hD[j])
                hs = abs(hG[j] - hS[j])
                assert hd <= 2.0 + 1e-6, f"h_j add/rem sensitivity > 2: {hd}"
                assert hs <= 3.0 + 1e-6, f"h_j sub sensitivity > 3: {hs}"
                max_h_addrem = max(max_h_addrem, hd)
                max_h_sub = max(max_h_sub, hs)

    print(f"  Max |Q_k(G,tau)-Q_k(G',tau)|/tau: add/rem={max_q_addrem:.4f} (<=1), sub={max_q_sub:.4f} (<=1) [PASS]")
    print(f"  Max |h_j(G)-h_j(G')|:             add/rem={max_h_addrem:.4f} (<=2), sub={max_h_sub:.4f} (<=3) [PASS]")

    # 2B: Verify exact LP duality: min_{tau >= 0} [(f_k(G) - Q_k(G, tau)) + lam * tau] == Delta^{-,frac}_k(G, lam)
    #     AND integrality gap <= e/(e-1)
    max_gap = 1.0
    max_duality_err = 0.0
    for trial in range(25):
        n = 10
        G = make_er(n, float(RNG.uniform(0.35, 0.85)))
        k = 3
        fk = count_cliques(G, k)
        for lam in [1, 2, 3]:
            d_int = exact_down_sensitivity(G, k, lam)
            d_frac = exact_fractional_down_sensitivity(G, k, float(lam))
            # Check integrality gap <= e/(e-1)
            if d_int > 0:
                gap = d_frac / d_int
                max_gap = max(max_gap, gap)
                assert gap <= math.e / (math.e - 1.0) + 1e-6, f"Gap {gap} > e/(e-1)"
            # Check duality via dense grid + candidate slopes
            tau_grid = np.concatenate([[0.0], np.linspace(0.0, max(1, fk), 200)])
            best_primal = min((fk - solve_Qk(G, k, t)[0]) + lam * t for t in tau_grid)
            # Since tau_grid is discrete, best_primal >= d_frac; refine around argmin
            idx_min = int(np.argmin([(fk - solve_Qk(G, k, t)[0]) + lam * t for t in tau_grid]))
            lo = tau_grid[max(0, idx_min - 1)]
            hi = tau_grid[min(len(tau_grid) - 1, idx_min + 1)]
            for _ in range(25):
                m1 = lo + (hi - lo) / 3.0
                m2 = hi - (hi - lo) / 3.0
                v1 = (fk - solve_Qk(G, k, m1)[0]) + lam * m1
                v2 = (fk - solve_Qk(G, k, m2)[0]) + lam * m2
                if v1 < v2:
                    hi = m2
                else:
                    lo = m1
            t_opt = 0.5 * (lo + hi)
            v_opt = (fk - solve_Qk(G, k, t_opt)[0]) + lam * t_opt
            duality_err = abs(v_opt - d_frac)
            max_duality_err = max(max_duality_err, duality_err)
            assert duality_err <= 1e-3, f"Duality mismatch: {v_opt} vs {d_frac}"

    print(f"  LP duality max |min_tau(bias+lam*tau) - Delta_frac| = {max_duality_err:.2e} [PASS]")
    print(f"  Max integrality gap Delta_frac / Delta_int = {max_gap:.4f} <= e/(e-1)={math.e/(math.e-1):.4f} [PASS]")

    # 2B-extra: Verify the |S|-counting lemma directly on random graphs
    for trial in range(20):
        G = make_er(10, float(RNG.uniform(0.4, 0.85)))
        k = 3
        pv = per_vertex_cliques(G, k)
        for tau in [1, 2, 4, 8]:
            q_hi, _ = solve_Qk(G, k, 2 * tau)
            q_lo, _ = solve_Qk(G, k, tau)
            h_val = (q_hi - q_lo) / tau
            if h_val > 1e-6:
                T_eff = 2.0 * h_val  # so h_val == T_eff / 2
                t_int = max(1, math.ceil(T_eff / 2.0))
                d_minus = exact_down_sensitivity(G, k, t_int)
                # Lemma asserts: T_eff * (2 * tau) <= 4 * k * Delta^-_k(G, ceil(T_eff/2))
                assert T_eff * (2 * tau) <= 4 * k * d_minus + 1e-6, (
                    f"|S|-counting lemma failed: {T_eff * 2 * tau} > {4 * k * d_minus}"
                )
    print("  |S|-counting lemma T * (2*tau) <= 4*k*Delta^-_k(G, ceil(T/2)) verified [PASS]")

    # 2C: Large-scale exact comparison (n up to 10^6) on symmetric union of cliques r * K_d
    #     For G = r disjoint copies of K_d (n = r*d), every vertex lies in c_v = C(d-1, 2) triangles
    #     and every triangle contains 3 vertices, so Q_3(G, tau) = min(r*C(d, 3), (r*d/3)*tau) EXACTLY!
    print("\n  Large-scale comparison on G = r disjoint K_d (k=3, eps=1.0, gamma=0.1, 200 trials):")
    for r_clq, d_clq in [(200, 6), (2000, 6), (50000, 6), (200000, 10)]:
        n_big = r_clq * d_clq
        f3_big = r_clq * math.comb(d_clq, 3)
        L_big = max(1, math.ceil(math.log2(math.comb(n_big - 1, 2))))
        taus = [2 ** j for j in range(L_big + 1)]
        q_vals = [min(float(f3_big), (n_big / 3.0) * t) for t in taus]
        h_vals = [(q_vals[j + 1] - q_vals[j]) / taus[j] for j in range(L_big)]

        svt_errs = []
        r2t_errs = []
        eps = 1.0
        gamma = 0.1
        Delta_h = 2.0  # add/remove node-DP
        for _ in range(200):
            # SVT-R2T
            eps1 = eps / 2.0
            eps2 = eps / 2.0
            T_thr = (16.0 * Delta_h / eps1) * math.log(4.0 * L_big / gamma)
            nu_hat = RNG.laplace(0.0, 2.0 * Delta_h / eps1)
            j_hat = -1
            for j in range(L_big - 1, -1, -1):
                nu_j = RNG.laplace(0.0, 4.0 * Delta_h / eps1)
                if h_vals[j] + nu_j >= T_thr + nu_hat:
                    j_hat = j
                    break
            tau_hat = taus[j_hat + 1] if j_hat >= 0 else 1
            q_hat = q_vals[j_hat + 1] if j_hat >= 0 else q_vals[0]
            est_svt = max(0.0, q_hat + RNG.laplace(0.0, tau_hat / eps2) - (tau_hat / eps2) * math.log(2.0 / gamma))
            svt_errs.append(abs(est_svt - f3_big))

            # Naive R2T
            best_r2t = 0.0
            for tau, q in zip(taus, q_vals):
                sc = (L_big + 1) * tau / eps
                val = q + RNG.laplace(0.0, sc) - sc * math.log((L_big + 1) / gamma)
                if val > best_r2t:
                    best_r2t = val
            r2t_errs.append(abs(best_r2t - f3_big))

        med_svt = float(np.median(svt_errs))
        med_r2t = float(np.median(r2t_errs))
        speedup = med_r2t / max(med_svt, 1e-9)
        print(
            f"    n={n_big:7d} (K_{d_clq:2d} x {r_clq:6d}), f3={f3_big:8d}, L={L_big:2d} | "
            f"SVT-R2T={med_svt:7.1f} vs R2T={med_r2t:8.1f} ({speedup:5.1f}x better)"
        )

    # 2D: Small-graph exact LP test of SVT-R2T vs Naive R2T on n=18 graphs
    def run_svt_r2t(G: np.ndarray, k: int, eps: float, gamma: float = 0.1, Delta_h: float = 3.0) -> float:
        n = G.shape[0]
        max_deg_clq = max(1, math.comb(n - 1, k - 1))
        L = max(1, math.ceil(math.log2(max_deg_clq)))
        taus = [2 ** j for j in range(L + 1)]
        q_vals = [solve_Qk(G, k, t)[0] for t in taus]
        h_vals = [(q_vals[j + 1] - q_vals[j]) / taus[j] for j in range(L)]

        eps1 = eps / 2.0
        eps2 = eps / 2.0
        T = (16.0 * Delta_h / eps1) * math.log(4.0 * L / gamma)
        nu_hat = RNG.laplace(0.0, 2.0 * Delta_h / eps1)
        j_hat = -1
        for j in range(L - 1, -1, -1):
            nu_j = RNG.laplace(0.0, 4.0 * Delta_h / eps1)
            if h_vals[j] + nu_j >= T + nu_hat:
                j_hat = j
                break
        tau_hat = taus[j_hat + 1] if j_hat >= 0 else 1
        q_hat = q_vals[j_hat + 1] if j_hat >= 0 else q_vals[0]
        shift = (tau_hat / eps2) * math.log(2.0 / gamma)
        noise = RNG.laplace(0.0, tau_hat / eps2)
        return max(0.0, q_hat + noise - shift)

    def run_naive_r2t(G: np.ndarray, k: int, eps: float, gamma: float = 0.1) -> float:
        n = G.shape[0]
        max_deg_clq = max(1, math.comb(n - 1, k - 1))
        L = max(1, math.ceil(math.log2(max_deg_clq)))
        taus = [2 ** j for j in range(L + 1)]
        q_vals = [solve_Qk(G, k, t)[0] for t in taus]
        best = 0.0
        for tau, q in zip(taus, q_vals):
            scale = (L + 1) * tau / eps
            val = q + RNG.laplace(0.0, scale) - scale * math.log((L + 1) / gamma)
            if val > best:
                best = val
        return best

    print("\n  Empirical median error comparison (k=3 triangles, eps=1.0, 50 trials):")
    bench_graphs = {
        "cycle_18 (f=0)": make_cycle(18),
        "wheel_18 (f=17)": make_wheel(18),
        "hub1+C17 (f=17)": make_hub_plus_sparse(18, 1, 2),
        "er_18_0.4": make_er(18, 0.4),
        "clique_10": make_clique(10),
    }
    for name, G in bench_graphs.items():
        fk = count_cliques(G, 3)
        e_svt = np.median([abs(run_svt_r2t(G, 3, 1.0) - fk) for _ in range(50)])
        e_r2t = np.median([abs(run_naive_r2t(G, 3, 1.0) - fk) for _ in range(50)])
        print(f"    {name:18s}: f_3={fk:4d} | SVT-R2T med err={e_svt:6.1f} | Naive R2T med err={e_r2t:6.1f}")


# =============================================================================
# TEST 3: Part (2) - Node-DP Cut & Spectral Release Bounds
# =============================================================================

def test_part2_cut_and_spectral():
    print("\n" + "=" * 76)
    print("TEST 3: Part (2) - Node-DP Cut/Spectral Lower Bound LP & Upper Bound Check")
    print("=" * 76)

    # 3A: Verify bipartite block construction G(z) properties
    for n, D in [(16, 1), (16, 2), (20, 4), (24, 6), (30, 10)]:
        B = n // (2 * D)
        m = B * D
        z = RNG.integers(0, 2, size=m)

        def build_Gz(z_vec: np.ndarray) -> np.ndarray:
            A = np.zeros((n, n), dtype=int)
            for b in range(B):
                L_b = range(b * 2 * D, b * 2 * D + D)
                R_b = range(b * 2 * D + D, b * 2 * D + 2 * D)
                for idx_in_b, u in enumerate(L_b):
                    if z_vec[b * D + idx_in_b] == 1:
                        for v in R_b:
                            A[u, v] = A[v, u] = 1
            return A

        A = build_Gz(z)
        assert A.sum(axis=1).max() <= D, f"Degree exceeded D={D}"
        # Check single-bit flip changes only 1 vertex's edges
        u_flip = int(RNG.integers(0, m))
        z2 = z.copy()
        z2[u_flip] ^= 1
        A2 = build_Gz(z2)
        diff = np.abs(A - A2)
        b_f, off_f = divmod(u_flip, D)
        v_node = b_f * 2 * D + off_f
        # Every nonzero entry in diff must be in row v_node or col v_node
        diff_copy = diff.copy()
        diff_copy[v_node, :] = 0
        diff_copy[:, v_node] = 0
        assert diff_copy.sum() == 0, "Flip changed edges not incident to v_node!"
        # Check cut(S_I) == D * sum_{u in I} z_u for random I
        L_nodes = [b * 2 * D + off for b in range(B) for off in range(D)]
        for _ in range(10):
            I = RNG.choice(m, size=max(1, m // 3), replace=False)
            S = np.zeros(n, dtype=int)
            for idx in I:
                S[L_nodes[idx]] = 1
            cut_val = int(S @ A @ (1 - S))
            assert cut_val == D * int(z[I].sum())

    print("  Bipartite block family G(z) degree, node-distance=1, and exact cut identity [PASS]")

    # 3B: Exact LP minimax solver for the selector game on small m (m=6, s=2)
    #     Find the MINIMUM possible E[sum_{u in I_hat} z_u] over ALL (eps, delta)-DP mechanisms!
    m = 6
    s = 2
    p_one = 0.5
    Z_all = list(itertools.product([0, 1], repeat=m))
    I_all = list(itertools.combinations(range(m), s))
    num_Z = len(Z_all)
    num_I = len(I_all)
    # Variable x[zi, ii] = Pr[hat_I = I_all[ii] | z = Z_all[zi]]
    # Objective: min (1/num_Z) sum_{zi, ii} x[zi, ii] * sum_{u in I_all[ii]} Z_all[zi][u]
    c = np.zeros(num_Z * num_I)
    for zi, z in enumerate(Z_all):
        for ii, I in enumerate(I_all):
            c[zi * num_I + ii] = sum(z[u] for u in I) / num_Z

    # Equality: sum_ii x[zi, ii] == 1 for each zi
    A_eq = np.zeros((num_Z, num_Z * num_I))
    b_eq = np.ones(num_Z)
    for zi in range(num_Z):
        A_eq[zi, zi * num_I:(zi + 1) * num_I] = 1.0

    # DP constraints (pure eps-DP, delta=0): x[zi, ii] - e^eps x[zj, ii] <= 0 for adjacent z, z'
    z_to_idx = {z: idx for idx, z in enumerate(Z_all)}
    print("\n  Exact LP minimax expected errors E[sum_{u in I_hat} z_u] (m=6, s=2, p=0.5):")
    for eps in [0.5, 1.0, 2.0]:
        rows = []
        rhs = []
        e_eps = math.exp(eps)
        for zi, z in enumerate(Z_all):
            for u in range(m):
                z_nb = list(z)
                z_nb[u] ^= 1
                zj = z_to_idx[tuple(z_nb)]
                for ii in range(num_I):
                    row = np.zeros(num_Z * num_I)
                    row[zi * num_I + ii] = 1.0
                    row[zj * num_I + ii] = -e_eps
                    rows.append(row)
                    rhs.append(0.0)
        res = linprog(c, A_ub=np.array(rows), b_ub=np.array(rhs), A_eq=A_eq, b_eq=b_eq, bounds=(0, 1), method="highs")
        assert res.success
        exact_opt = float(res.fun)
        our_lb = s / (1.0 + e_eps)
        assert exact_opt >= our_lb - 1e-6, f"LB violated: {exact_opt} < {our_lb}"
        print(f"    eps={eps:3.1f}: exact DP LP opt = {exact_opt:.4f} >= theoretical LB s/(1+e^eps) = {our_lb:.4f} [PASS]")

    # 3C: Verify Hadamard + Talagrand cut-norm bound: f(M) = (1/k) sum_r ||M h_r||_1 <= 4 ||M||_square
    def hadamard(k: int) -> np.ndarray:
        if k == 1:
            return np.array([[1.0]])
        H = hadamard(k // 2)
        return np.block([[H, H], [H, -H]])

    print("\n  Hadamard-Talagrand cut-norm verification (D=8, k=4):")
    D_ht, k_ht = 8, 4
    H = hadamard(k_ht)
    ratios = []
    f_vals = []
    for _ in range(30):
        X1 = RNG.integers(0, 2, size=(D_ht, k_ht)).astype(float)
        X2 = RNG.integers(0, 2, size=(D_ht, k_ht)).astype(float)
        M = X1 - X2
        fM = sum(np.abs(M @ H[r]).sum() for r in range(k_ht)) / k_ht
        # Exact cut norm of M (max_{S, T} |1_S^T M 1_T|)
        cut_norm = 0.0
        for t_mask in range(1, 1 << k_ht):
            t_vec = np.array([(t_mask >> j) & 1 for j in range(k_ht)], dtype=float)
            row_sums = M @ t_vec
            val = max(row_sums[row_sums > 0].sum(), (-row_sums[row_sums < 0]).sum())
            if val > cut_norm:
                cut_norm = val
        assert fM <= 4.0 * cut_norm + 1e-9, f"f(M)={fM} > 4*cut_norm={4*cut_norm}"
        if cut_norm > 0:
            ratios.append(fM / cut_norm)
        f_vals.append(fM)
    print(f"    mean f(X-X') = {np.mean(f_vals):.2f} (scale D*sqrt(k)={D_ht*math.sqrt(k_ht):.1f}), max f(M)/||M||_sq = {max(ratios):.3f} <= 4.0 [PASS]")

    # 3D: Verify Gaussian perturbation spectral error scaling for high eps
    print("\n  High-eps Gaussian mechanism spectral error scaling (dense n=30, D=15):")
    n = 30
    A = make_er(n, 0.5)
    L_G = np.diag(A.sum(axis=1)) - A
    Delta2 = math.sqrt(n - 1)
    for eps in [2.0, 8.0, 32.0]:
        # High-eps Gaussian sigma = Delta2 / sqrt(2 eps) (Balle-Wang scaling for eps >> ln(1/delta))
        sigma = Delta2 / math.sqrt(2.0 * eps)
        errs = []
        for _ in range(30):
            Z_up = RNG.normal(0.0, sigma, size=(n, n))
            Z = np.triu(Z_up, 1)
            Z = Z + Z.T
            L_Z = np.diag(Z.sum(axis=1)) - Z
            errs.append(float(np.linalg.norm(L_Z, ord=2)))
        med_err = float(np.median(errs))
        theory = sigma * math.sqrt(n * math.log(n))
        print(f"    eps={eps:4.1f}: sigma={sigma:.2f} | med ||L_Z||_op = {med_err:6.2f} | O(sigma*sqrt(n ln n)) = {theory:6.2f}")


if __name__ == "__main__":
    test_part1_smooth_sensitivity()
    test_part1_r2t_and_svt()
    test_part2_cut_and_spectral()
    print("\nALL VERIFICATION TESTS PASSED!")
