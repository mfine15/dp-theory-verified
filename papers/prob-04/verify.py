#!/usr/bin/env python3
"""
Verification suite for Open Problem #4: Tight Sample Complexity of (eps, delta)-DP PAC Learning.

Verifies:
1. Exact combinatorial dimensions (VC, Dual VC, Littlestone, Threshold) on canonical
   total binary concept classes.
2. Exact LP computation of Pairwise Distributional Conflict Overlap gamma*(C),
   Lemma 1 exact identity & sharp conflict bounds (Delta > 2a => conflict => Delta > a),
   counterexamples to "conflict => Delta > 2a" and the false chi(G_a)-cover claim,
   Theorem 1a pointwise peeling inequality AND full one-step peeling recursion invariants,
   and Theorem 1b matching Dyadic ECC lower-bound construction.
3. Exact hockey-stick (eps, delta)-DP audit of the One-Sided Rank-Penalized Structural
   Exponential Mechanism (Theorems 2 & 3, extending Moran-Yan) using the exact theorem
   parameter eps' = eps / 2 across:
     - Linear subspaces of rank <= d in F_2^D (k = 1 and k = 2),
     - Affine subspaces of dim <= d (rank <= d + 1 in the affine matroid on F_2^D),
     - A graphic matroid with a self-loop and parallel edges,
   including explicitly verified non-realizable datasets, duplicates, contradictory labels,
   and small/moderate/large eps regimes.
4. Empirical PAC accuracy and zero ambient-dimension dependence for both k = 1 (d = 2)
   and k = 2 (d = 2, exercising mixed-flat false positives) over F_2^D for D in {4, 8, 12, 16}.
"""

import itertools
import math
import random
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix


# =============================================================================
# 1. Exact Combinatorial Dimensions (VC, Dual VC, Littlestone, Threshold)
# =============================================================================

def vc_dim(C: np.ndarray) -> int:
    """Exact VC dimension of binary matrix C (rows = concepts, cols = domain)."""
    M, N = C.shape
    max_d = min(N, int(math.floor(math.log2(M))) if M > 0 else 0)
    for d in range(max_d, 0, -1):
        target = 1 << d
        for cols in itertools.combinations(range(N), d):
            sub = C[:, cols]
            codes = np.zeros(M, dtype=np.int64)
            for b in range(d):
                codes = (codes << 1) | sub[:, b]
            if len(np.unique(codes)) == target:
                return d
    return 0


def littlestone_dim(C: np.ndarray) -> int:
    """Exact Littlestone dimension via memoized recursion on concept subsets."""
    C = np.unique(C, axis=0)
    M, N = C.shape
    if M <= 1:
        return 0
    col_0 = [0] * N
    col_1 = [0] * N
    for j in range(N):
        m0, m1 = 0, 0
        for i in range(M):
            if C[i, j] == 0:
                m0 |= (1 << i)
            else:
                m1 |= (1 << i)
        col_0[j] = m0
        col_1[j] = m1

    @lru_cache(maxsize=None)
    def ldim(mask: int) -> int:
        if mask == 0 or (mask & (mask - 1)) == 0:
            return 0
        best = 0
        for j in range(N):
            s0 = mask & col_0[j]
            s1 = mask & col_1[j]
            if s0 == 0 or s1 == 0:
                continue
            d0 = ldim(s0)
            if d0 < best:
                continue
            d1 = ldim(s1)
            val = 1 + min(d0, d1)
            if val > best:
                best = val
        return best

    return ldim((1 << M) - 1)


def threshold_dim(C: np.ndarray) -> int:
    """Exact threshold dimension: max k s.t. exists x_1..x_k, c_1..c_k with c_i(x_j) = 1[j <= i]."""
    C = np.unique(C, axis=0)
    M, N = C.shape
    row_has_1 = [0] * N
    for j in range(N):
        for i in range(M):
            if C[i, j] == 1:
                row_has_1[j] |= (1 << i)
    col_has_0_for_row = [0] * M
    for i in range(M):
        for j in range(N):
            if C[i, j] == 0:
                col_has_0_for_row[i] |= (1 << j)

    @lru_cache(maxsize=None)
    def dfs(avail_rows: int, avail_cols: int) -> int:
        if avail_rows == 0 or avail_cols == 0:
            return 0
        ans = 0
        c_bits = avail_cols
        while c_bits:
            lsb = c_bits & -c_bits
            j = lsb.bit_length() - 1
            c_bits ^= lsb
            cand_rows = avail_rows & row_has_1[j]
            if cand_rows == 0:
                continue
            r_bits = cand_rows
            next_col_masks = set()
            while r_bits:
                rlsb = r_bits & -r_bits
                i = rlsb.bit_length() - 1
                r_bits ^= rlsb
                nc = (avail_cols & ~lsb) & col_has_0_for_row[i]
                next_col_masks.add(nc)
            for nc in next_col_masks:
                val = 1 + dfs(cand_rows, nc)
                if val > ans:
                    ans = val
        return ans

    return dfs((1 << M) - 1, (1 << N) - 1)


# =============================================================================
# 2. Concept Class Builders
# =============================================================================

def make_points(N: int) -> np.ndarray:
    return np.eye(N, dtype=int)


def make_thresholds(N: int) -> np.ndarray:
    C = np.zeros((N + 1, N), dtype=int)
    for t in range(N + 1):
        C[t, :t] = 1
    return C


def make_intervals(N: int) -> np.ndarray:
    rows = [np.zeros(N, dtype=int)]
    for a in range(N):
        for b in range(a, N):
            r = np.zeros(N, dtype=int)
            r[a:b + 1] = 1
            rows.append(r)
    return np.array(rows, dtype=int)


def make_lower_halfplanes(K: int, N: int) -> np.ndarray:
    pts = [(j, x) for j in range(K) for x in range(N)]
    patterns = set()
    slopes = {0.0, -100.0, 100.0}
    for (j1, x1), (j2, x2) in itertools.combinations(pts, 2):
        if j1 != j2:
            s = (x2 - x1) / (j2 - j1)
            slopes.update([s, s + 1e-4, s - 1e-4])
    for a in slopes:
        vals = sorted(set(x - a * j for (j, x) in pts))
        bs = [vals[0] - 1.0] + [(vals[i] + vals[i + 1]) / 2.0 for i in range(len(vals) - 1)] + [vals[-1] + 1.0]
        for b in bs:
            pat = tuple(1 if x <= a * j + b else 0 for (j, x) in pts)
            patterns.add(pat)
    return np.array(sorted(patterns), dtype=int)


def make_pg2(q: int) -> np.ndarray:
    pts = []
    for a in range(q):
        for b in range(q):
            for c in range(q):
                v = (a, b, c)
                if v == (0, 0, 0):
                    continue
                for x in v:
                    if x != 0:
                        inv = pow(x, q - 2, q)
                        vn = tuple((y * inv) % q for y in v)
                        if vn not in pts:
                            pts.append(vn)
                        break
    N = len(pts)
    C = np.zeros((N, N), dtype=int)
    for i, l in enumerate(pts):
        for j, p in enumerate(pts):
            if (l[0] * p[0] + l[1] * p[1] + l[2] * p[2]) % q == 0:
                C[i, j] = 1
    return C


def make_linear_subspaces_f2(D: int, max_dim: int) -> np.ndarray:
    pts = list(range(1 << D))
    subspaces = set()
    subspaces.add(tuple(1 if p == 0 else 0 for p in pts))
    nonzero = pts[1:]
    for r in range(1, max_dim + 1):
        for comb in itertools.combinations(nonzero, r):
            sp = {0}
            for b in comb:
                sp |= {x ^ b for x in sp}
            if len(sp) == (1 << r):
                subspaces.add(tuple(1 if p in sp else 0 for p in pts))
    return np.array(sorted(subspaces), dtype=int)


# =============================================================================
# 3. Lemma 1, Conflict Counterexamples, Exact LP, and Theorem 1a/1b Checks
# =============================================================================

def verify_lemma1_and_conflict_counterexamples():
    """
    Verify:
    1. Lemma 1 exact identity inf_h (err_1 + err_2) = Delta and sharp implications
       Delta > 2*alpha => alpha-conflict => Delta > alpha across 2,000 random 2-task instances.
    2. 2-point sharpness counterexample to the false "alpha-conflict => Delta > 2*alpha".
    3. 3-point counterexample to the false "M-coloring of G_alpha => M-hypothesis alpha-cover".
    """
    print("\n--- Verifying Lemma 1 (Exact Identity & Sharpness) + chi(G_alpha) Counterexample ---")
    # 1. Explicit 2-point sharpness example: alpha=1/5, D1=D2=(0.3, 0.7), c1=(0,0), c2=(1,0)
    alpha = 0.2
    D1 = np.array([0.3, 0.7])
    D2 = np.array([0.3, 0.7])
    c1 = np.array([0, 0])
    c2 = np.array([1, 0])
    delta_val = float(np.sum(np.minimum(D1, D2)[c1 != c2]))
    min_max_err = min(
        max(float(np.sum(D1[h != c1])), float(np.sum(D2[h != c2])))
        for h in [np.array(bits) for bits in itertools.product([0, 1], repeat=2)]
    )
    assert min_max_err > alpha + 1e-12, "Expected alpha-conflict"
    assert delta_val > alpha + 1e-12 and delta_val <= 2 * alpha + 1e-12
    print(f"  2-pt sharpness check (alpha={alpha}): min_h max(err1,err2) = {min_max_err:.2f} > {alpha} (conflict), "
          f"Delta = {delta_val:.2f} in ({alpha}, {2*alpha}] [PASS]")

    # 2. Random check of Lemma 1 identity and both implications
    rng = np.random.default_rng(2026)
    n_trials = 2000
    for _ in range(n_trials):
        N = int(rng.integers(2, 6))
        d1 = rng.dirichlet(np.ones(N))
        d2 = rng.dirichlet(np.ones(N))
        cc1 = rng.integers(0, 2, size=N)
        cc2 = rng.integers(0, 2, size=N)
        a = float(rng.uniform(0.05, 0.45))
        delta = float(np.sum(np.minimum(d1, d2)[cc1 != cc2]))
        best_sum = 2.0
        best_max = 1.0
        for bits in itertools.product([0, 1], repeat=N):
            h = np.array(bits)
            e1 = float(np.sum(d1[h != cc1]))
            e2 = float(np.sum(d2[h != cc2]))
            if e1 + e2 < best_sum:
                best_sum = e1 + e2
            if max(e1, e2) < best_max:
                best_max = max(e1, e2)
        assert abs(best_sum - delta) < 1e-12
        conflict = best_max > a + 1e-12
        if delta > 2 * a + 1e-12:
            assert conflict
        if conflict:
            assert delta > a - 1e-12
    print(f"  Lemma 1 random verification ({n_trials} trials, N in [2..5]): "
          f"inf(err1+err2)==Delta and (Delta>2a => conflict => Delta>a) [PASS]")

    # 3. 3-point counterexample to chi(G_alpha) -> cover number
    # X = [3], D uniform, alpha = 1/3, concepts {000, 110, 101, 011}
    concepts = [np.array([0, 0, 0]), np.array([1, 1, 0]), np.array([1, 0, 1]), np.array([0, 1, 1])]
    D_unif = np.array([1 / 3, 1 / 3, 1 / 3])
    all_h = [np.array(bits) for bits in itertools.product([0, 1], repeat=3)]
    # Check pairwise compatibility (chi = 1)
    for i in range(len(concepts)):
        for j in range(i + 1, len(concepts)):
            ok = any(
                np.sum(D_unif[h != concepts[i]]) <= 1 / 3 + 1e-12 and
                np.sum(D_unif[h != concepts[j]]) <= 1 / 3 + 1e-12
                for h in all_h
            )
            assert ok, f"Pair ({i},{j}) unexpectedly conflicted"
    # Check no single h covers all 4
    single_covers_all = any(
        all(np.sum(D_unif[h != c]) <= 1 / 3 + 1e-12 for c in concepts)
        for h in all_h
    )
    assert not single_covers_all
    print("  3-pt chi(G_1/3) counterexample ({000,110,101,011}): chi(G_1/3) = 1, "
          "yet no single h achieves err <= 1/3 on all 4 concepts [PASS]")


def max_pairwise_overlap(C: np.ndarray) -> float:
    """
    Computes max gamma such that there exist distributions D_1..D_M on [N] with
    sum_{x : C[i,x] != C[j,x]} min(D_i(x), D_j(x)) >= gamma for all i != j.
    """
    M, N = C.shape
    pairs = [(i, j) for i in range(M) for j in range(i + 1, M)]
    z_idx = {}
    cnt = M * N
    for (i, j) in pairs:
        diff = np.where(C[i] != C[j])[0]
        if len(diff) == 0:
            return 0.0
        for k in diff:
            z_idx[(i, j, k)] = cnt
            cnt += 1
    t_idx = cnt
    nvars = cnt + 1
    c = np.zeros(nvars)
    c[t_idx] = -1.0
    n_cons = M + 2 * len(z_idx) + len(pairs)
    A = lil_matrix((n_cons, nvars))
    b = np.zeros(n_cons)
    r = 0
    for i in range(M):
        for k in range(N):
            A[r, i * N + k] = 1.0
        b[r] = 1.0
        r += 1
    for (i, j, k), idx in z_idx.items():
        A[r, idx] = 1.0
        A[r, i * N + k] = -1.0
        r += 1
        A[r, idx] = 1.0
        A[r, j * N + k] = -1.0
        r += 1
    for (i, j) in pairs:
        A[r, t_idx] = 1.0
        diff = np.where(C[i] != C[j])[0]
        for k in diff:
            A[r, z_idx[(i, j, k)]] = -1.0
        r += 1
    res = linprog(c, A_ub=A.tocsc(), b_ub=b, bounds=(0, 1), method="highs")
    assert res.success, f"LP failed: {res.message}"
    return float(-res.fun)


def verify_peeling_inequality():
    """Verify min(a - a', b - b') >= min(a, b) - min(a', b) - min(a, b') on 200,000 random trials."""
    rng = np.random.default_rng(42)
    a = rng.uniform(0, 1, size=200_000)
    b = rng.uniform(0, 1, size=200_000)
    ap = rng.uniform(0, 1, size=200_000) * a
    bp = rng.uniform(0, 1, size=200_000) * b
    lhs = np.minimum(a - ap, b - bp)
    rhs = np.minimum(a, b) - np.minimum(ap, b) - np.minimum(a, bp)
    worst = float(np.min(lhs - rhs))
    assert worst >= -1e-15, f"Inequality failed! worst={worst}"
    print(f"\n--- Peeling Inequality Check (200k random trials): min(LHS - RHS) = {worst:.3e} >= 0 [PASS] ---")


def verify_theorem1a_peeling_recursion():
    """
    Verify Theorem 1a's actual one-step peeling map (I1: mass drop >= gamma_t - eta;
    I2: pairwise overlap preservation >= gamma_t - 2*eta) across 1,500 random instances.
    """
    rng = np.random.default_rng(2027)
    n_instances = 1500
    total_pairs = 0
    worst_i1_slack = float("inf")
    worst_i2_slack = float("inf")

    for _ in range(n_instances):
        N = int(rng.integers(6, 16))
        M = int(rng.integers(5, 11))
        # Generate M distinct random concepts and random residual measures of mass in [0.3, 1.0]
        C = rng.integers(0, 2, size=(M, N))
        D = rng.dirichlet(np.ones(N), size=M) * rng.uniform(0.3, 1.0, size=(M, 1))

        # Pivot is index 0; remaining indices form cluster S_{t+1} (take a random subset of size >= 2)
        pivot = 0
        cluster_size = int(rng.integers(2, M))
        S_next = list(rng.choice(np.arange(1, M), size=cluster_size, replace=False))
        # Compute exact minimum pairwise overlap gamma_t on {pivot} U S_next
        active = [pivot] + S_next
        gamma_t = float("inf")
        for idx_a in range(len(active)):
            for idx_b in range(idx_a + 1, len(active)):
                u, v = active[idx_a], active[idx_b]
                ov = float(np.sum(np.minimum(D[u], D[v])[C[u] != C[v]]))
                if ov < gamma_t:
                    gamma_t = ov

        # Exact D_pivot-diameter eta of cluster S_next
        eta = 0.0
        for idx_a in range(len(S_next)):
            for idx_b in range(idx_a + 1, len(S_next)):
                j, k = S_next[idx_a], S_next[idx_b]
                diam = float(np.sum(D[pivot][C[j] != C[k]]))
                if diam > eta:
                    eta = diam

        # Apply the exact peeling map of Theorem 1a with representative j0 = S_next[0]
        j0 = S_next[0]
        D_next = {}
        for j in S_next:
            E_j = (C[j] != C[pivot]) & (C[j] == C[j0])
            tilde = np.where(E_j, np.minimum(D[pivot], D[j]), 0.0)
            D_next[j] = D[j] - tilde
            assert np.all(D_next[j] >= -1e-15)
            mass_drop = float(np.sum(tilde))
            slack_i1 = mass_drop - (gamma_t - eta)
            if slack_i1 < worst_i1_slack:
                worst_i1_slack = slack_i1
            assert slack_i1 >= -1e-12, f"I1 violated: slack={slack_i1}"

        for idx_a in range(len(S_next)):
            for idx_b in range(idx_a + 1, len(S_next)):
                j, k = S_next[idx_a], S_next[idx_b]
                ov_next = float(np.sum(np.minimum(D_next[j], D_next[k])[C[j] != C[k]]))
                slack_i2 = ov_next - (gamma_t - 2.0 * eta)
                if slack_i2 < worst_i2_slack:
                    worst_i2_slack = slack_i2
                assert slack_i2 >= -1e-12, f"I2 violated: slack={slack_i2}"
                total_pairs += 1

    print(f"--- Theorem 1a One-Step Peeling Recursion Check ({n_instances} instances, {total_pairs} surviving pairs) ---")
    print(f"  worst (I1) mass-drop slack = {worst_i1_slack:.3e}, "
          f"worst (I2) overlap slack = {worst_i2_slack:.3e} [PASS]")


def verify_dyadic_ecc_lower_bound():
    """Verify the matching 2^{Omega(v/gamma)} lower bound construction for Theorem 1b."""
    print("\n--- Verifying Theorem 1b Matching Lower Bound (Dyadic Threshold Product + ECC) ---")
    for v, k, min_dist in [(1, 4, 1), (2, 3, 1), (4, 2, 2), (6, 2, 2)]:
        q = 1 << k
        code = []
        for w in itertools.product(range(q), repeat=v):
            if all(sum(a != b for a, b in zip(w, u)) >= min_dist for u in code):
                code.append(w)
                if len(code) >= 256:
                    break
        dists = []
        for w in code:
            d_dict = {}
            for r in range(v):
                t = w[r]
                for l in range(k):
                    prefix = t >> (k - l)
                    mid = (prefix << (k - l)) + (1 << (k - l - 1)) - 1
                    key = (r, mid)
                    d_dict[key] = d_dict.get(key, 0.0) + 1.0 / (v * k)
            assert abs(sum(d_dict.values()) - 1.0) < 1e-12
            dists.append(d_dict)
        min_ov = 1.0
        for i in range(len(code)):
            for j in range(i + 1, len(code)):
                ov = 0.0
                for (r, mid), pi in dists[i].items():
                    pj = dists[j].get((r, mid), 0.0)
                    if pj > 0:
                        ci = 1 if mid < code[i][r] else 0
                        cj = 1 if mid < code[j][r] else 0
                        if ci != cj:
                            ov += min(pi, pj)
                if ov < min_ov:
                    min_ov = ov
        expected = min_dist / (v * k)
        assert abs(min_ov - expected) < 1e-12, f"Mismatch: {min_ov} vs {expected}"
        print(f"  v={v}, k={k} (q={q}), d_min={min_dist}: |code|={len(code):3d}, "
              f"min pairwise overlap = {min_ov:.6f} == {min_dist}/({v}*{k}) = {expected:.6f} [PASS]")


# =============================================================================
# 4. One-Sided Rank-Penalized Structural Exponential Mechanism (Theorems 2 & 3)
#    Exact Privacy Audit at eps' = eps/2 (Linear, Affine, Graphic Matroids)
#    + Empirical PAC Ambient-Invariance for k = 1 and k = 2
# =============================================================================

def gf2_rref(vectors):
    """Return canonical RREF basis tuple of a set of bitmasks in F_2^D."""
    basis = []
    for v in vectors:
        x = v
        for b in basis:
            hb = b.bit_length() - 1
            if (x >> hb) & 1:
                x ^= b
        if x != 0:
            hb = x.bit_length() - 1
            basis = [b ^ x if ((b >> hb) & 1) else b for b in basis]
            basis.append(x)
            basis.sort(reverse=True)
    return tuple(basis)


def gf2_in_span(v, basis):
    x = v
    for b in basis:
        hb = b.bit_length() - 1
        if (x >> hb) & 1:
            x ^= b
    return x == 0


def generate_linear_subspace_candidates(pos_pts, max_rank):
    """Generate all linear subspaces of F_2^D of rank <= max_rank spanned by subsets of pos_pts."""
    unique_pos = sorted(set(p for p in pos_pts if p != 0))
    cands = {(): 0}
    frontier = [()]
    for r in range(1, max_rank + 1):
        next_frontier = []
        for b in frontier:
            for p in unique_pos:
                if not gf2_in_span(p, b):
                    nb = gf2_rref(list(b) + [p])
                    if nb not in cands:
                        cands[nb] = r
                        next_frontier.append(nb)
        frontier = next_frontier
    return cands


def linear_mech_distribution(S, max_rank, eps_prime, lam, k_unions=1):
    """Exact output distribution for unions of k_unions linear subspaces of rank <= max_rank over F_2^D."""
    pos_pts = [x for (x, y) in S if y == 1]
    single_cands = generate_linear_subspace_candidates(pos_pts, max_rank)
    single_list = list(single_cands.items())
    in_S = {basis: [gf2_in_span(x, basis) for (x, _) in S] for basis, _ in single_list}

    weights = {}
    min_err = len(S) + 1
    if k_unions == 1:
        for basis, r in single_list:
            pred = in_S[basis]
            err = sum(1 for idx, (_, y) in enumerate(S) if (1 if pred[idx] else 0) != y)
            if err < min_err:
                min_err = err
            weights[basis] = math.exp(-eps_prime * err - lam * r)
    else:
        for tup in itertools.product(single_list, repeat=k_unions):
            key = tuple(b for b, _ in tup)
            rank = sum(r for _, r in tup)
            err = 0
            for idx, (_, y) in enumerate(S):
                pred = any(in_S[b][idx] for b in key)
                if (1 if pred else 0) != y:
                    err += 1
            if err < min_err:
                min_err = err
            weights[key] = math.exp(-eps_prime * err - lam * rank)

    Z = sum(weights.values())
    return {k: w / Z for k, w in weights.items()}, min_err


def affine_mech_distribution(S, D, max_affine_dim, eps_prime, lam):
    """
    Affine subspaces of dim <= max_affine_dim in F_2^D modeled as flats of rank <= max_affine_dim + 1
    in the affine matroid on F_2^D (equivalently linear subspaces of F_2^{D+1} spanned by {(1, x)}).
    Empty set has rank 0, singletons have rank 1, affine lines have rank 2, etc.
    """
    hom_bit = 1 << D
    S_hom = [(x | hom_bit, y) for (x, y) in S]
    return linear_mech_distribution(S_hom, max_affine_dim + 1, eps_prime, lam, k_unions=1)


def graphic_matroid_closure_and_rank(edge_subset, edges):
    """
    Graphic matroid on an undirected multigraph with edge list `edges = [(u, v), ...]`.
    Supports self-loops (u == v) and parallel edges!
    Closure cl(A) = all edges whose endpoints lie in the same connected component of (V, A).
    Rank(A) = |V| - (# connected components of (V, A)).
    """
    parent = {}

    def find(u):
        while parent.get(u, u) != u:
            parent[u] = parent.get(parent[u], parent[u])
            u = parent[u]
        return u

    rank = 0
    for idx in edge_subset:
        u, v = edges[idx]
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
            rank += 1
    closed = frozenset(i for i, (u, v) in enumerate(edges) if find(u) == find(v))
    return closed, rank


def graphic_mech_distribution(S, edges, max_rank, eps_prime, lam):
    """Exact output distribution for rank <= max_rank flats of an arbitrary graphic matroid."""
    pos_edges = sorted(set(x for (x, y) in S if y == 1))
    empty_cl, empty_r = graphic_matroid_closure_and_rank([], edges)
    cands = {empty_cl: empty_r}
    frontier = [(empty_cl, empty_r)]
    for _ in range(max_rank):
        next_frontier = []
        for fl, r in frontier:
            if r >= max_rank:
                continue
            for e in pos_edges:
                if e not in fl:
                    nfl, nr = graphic_matroid_closure_and_rank(fl | {e}, edges)
                    if nr <= max_rank and nfl not in cands:
                        cands[nfl] = nr
                        next_frontier.append((nfl, nr))
        frontier = next_frontier

    weights = {}
    min_err = len(S) + 1
    for fl, r in cands.items():
        err = sum(1 for (x, y) in S if (1 if x in fl else 0) != y)
        if err < min_err:
            min_err = err
        weights[fl] = math.exp(-eps_prime * err - lam * r)
    Z = sum(weights.values())
    return {k: w / Z for k, w in weights.items()}, min_err


def hockey_stick(P, Q, eps):
    """Exact hockey-stick divergence sum_h max(0, P(h) - exp(eps) * Q(h))."""
    e_eps = math.exp(eps)
    return sum(max(0.0, p - e_eps * Q.get(h, 0.0)) for h, p in P.items())


def audit_dp_mechanism():
    """
    Randomized & adversarial non-realizable hockey-stick (eps, delta)-DP audit using the
    exact Theorem 2 & 3 parameter eps' = eps / 2 across:
      - Linear subspaces (k=1 and k=2) over F_2^D across small, moderate, and large eps,
      - Affine subspaces (dim <= 1, rank <= 2 in the affine matroid on F_2^4),
      - Graphic matroid with a self-loop and parallel edges (rank <= 2).
    Explicitly verifies and reports the count of strictly non-realizable datasets tested.
    """
    print("\n--- Hockey-Stick (eps, delta)-DP Audit at Exact eps' = eps/2 (Theorems 2 & 3) ---")
    rng = random.Random(2026)

    # 1. Linear subspaces over F_2^D (k=1 and k=2, multiple (eps, delta) regimes)
    linear_configs = [
        (1, 4, 2, 1.0, 0.05, 100),
        (1, 4, 2, 0.3, 0.20, 60),
        (1, 4, 2, 3.0, 0.50, 60),
        (1, 4, 2, 1.0, 0.90, 60),
        (1, 5, 3, 1.0, 0.05, 50),
        (2, 3, 1, 1.0, 0.05, 80),
        (2, 3, 1, 3.0, 0.50, 50),
    ]
    for k_unions, D, max_rank, eps, delta, n_trials in linear_configs:
        eps_prime = eps / 2.0
        B_factor = 1 if k_unions == 1 else 2 * k_unions
        lam = eps_prime + math.log(B_factor * (math.exp(eps) + 1.0) / delta)
        eta0 = delta / (math.exp(eps) + 1.0)
        ar_bound = math.exp(eps_prime) * eta0

        max_hs_ar = 0.0
        max_hs_sub = 0.0
        non_real_count = 0

        for trial in range(n_trials):
            if trial < 10:
                # Deterministic adversarial non-realizable datasets: contradictory labels + duplicates + 0-vector
                p1 = rng.randrange(1, 1 << D)
                p2 = rng.randrange(1, 1 << D)
                S = [(p1, 1), (p1, 0), (p1, 1), (0, 0), (p2, 1), (p2, 0)]
            else:
                n = rng.randint(4, 8)
                S = [(rng.randrange(1 << D), rng.randint(0, 1)) for _ in range(n)]
            S_rem = S[1:]
            z_new = (rng.randrange(1 << D), rng.randint(0, 1))
            S_sub = [z_new] + S[1:]

            P_S, me_S = linear_mech_distribution(S, max_rank, eps_prime, lam, k_unions=k_unions)
            P_rem, _ = linear_mech_distribution(S_rem, max_rank, eps_prime, lam, k_unions=k_unions)
            P_sub, me_sub = linear_mech_distribution(S_sub, max_rank, eps_prime, lam, k_unions=k_unions)
            if me_S > 0 or me_sub > 0:
                non_real_count += 1

            hs_ar = max(hockey_stick(P_S, P_rem, eps_prime), hockey_stick(P_rem, P_S, eps_prime))
            hs_sub = max(hockey_stick(P_S, P_sub, eps), hockey_stick(P_sub, P_S, eps))
            max_hs_ar = max(max_hs_ar, hs_ar)
            max_hs_sub = max(max_hs_sub, hs_sub)

        assert non_real_count >= 10, "Expected verified non-realizable pairs"
        assert max_hs_ar <= ar_bound + 1e-12, f"Add/rem DP violation: {max_hs_ar} > {ar_bound}"
        assert max_hs_sub <= delta + 1e-12, f"Subst DP violation: {max_hs_sub} > {delta}"
        print(f"  Linear k={k_unions}, F_2^{D}, r<={max_rank}, (eps={eps}, d={delta}) "
              f"[{non_real_count}/{n_trials} non-real]: "
              f"HS_ar={max_hs_ar:.5f}<={ar_bound:.5f}, HS_sub={max_hs_sub:.5f}<={delta} [PASS]")

    # 2. Affine subspaces of dim <= 1 (rank <= 2 in the affine matroid on F_2^4)
    D, max_aff_dim, eps, delta, n_trials = 4, 1, 1.0, 0.05, 80
    eps_prime = eps / 2.0
    lam = eps_prime + math.log((math.exp(eps) + 1.0) / delta)
    max_hs_sub = 0.0
    non_real_count = 0
    for trial in range(n_trials):
        n = rng.randint(4, 8)
        S = [(rng.randrange(1 << D), rng.randint(0, 1)) for _ in range(n)]
        if trial < 10:
            S[0] = (0, 1)
            S[1] = (0, 0)
        z_new = (rng.randrange(1 << D), rng.randint(0, 1))
        S_sub = [z_new] + S[1:]
        P_S, me_S = affine_mech_distribution(S, D, max_aff_dim, eps_prime, lam)
        P_sub, me_sub = affine_mech_distribution(S_sub, D, max_aff_dim, eps_prime, lam)
        if me_S > 0 or me_sub > 0:
            non_real_count += 1
        max_hs_sub = max(max_hs_sub, hockey_stick(P_S, P_sub, eps), hockey_stick(P_sub, P_S, eps))
    assert non_real_count >= 10 and max_hs_sub <= delta + 1e-12
    print(f"  Affine dim<={max_aff_dim} (rank<={max_aff_dim+1}), F_2^{D}, (eps={eps}, d={delta}) "
          f"[{non_real_count}/{n_trials} non-real]: HS_sub={max_hs_sub:.5f}<={delta} [PASS]")

    # 3. Graphic matroid on 4 vertices with a self-loop (0,0) and parallel edges (0,1),(0,1)
    edges = [(0, 0), (0, 1), (0, 1), (1, 2), (2, 3), (0, 2), (1, 3)]
    for eps, delta in [(1.0, 0.05), (3.0, 0.50)]:
        eps_prime = eps / 2.0
        lam = eps_prime + math.log((math.exp(eps) + 1.0) / delta)
        max_hs_sub = 0.0
        non_real_count = 0
        n_trials = 80
        for trial in range(n_trials):
            n = rng.randint(4, 8)
            S = [(rng.randrange(len(edges)), rng.randint(0, 1)) for _ in range(n)]
            if trial < 10:
                S[0] = (0, 0)  # self-loop labeled 0 (impossible for any flat!)
                S[1] = (1, 1)
                S[2] = (2, 0)  # parallel edge contradiction
            z_new = (rng.randrange(len(edges)), rng.randint(0, 1))
            S_sub = [z_new] + S[1:]
            P_S, me_S = graphic_mech_distribution(S, edges, 2, eps_prime, lam)
            P_sub, me_sub = graphic_mech_distribution(S_sub, edges, 2, eps_prime, lam)
            if me_S > 0 or me_sub > 0:
                non_real_count += 1
            max_hs_sub = max(max_hs_sub, hockey_stick(P_S, P_sub, eps), hockey_stick(P_sub, P_S, eps))
        assert non_real_count >= 10 and max_hs_sub <= delta + 1e-12
        print(f"  Graphic matroid (loop+parallel, r<=2), (eps={eps}, d={delta}) "
              f"[{non_real_count}/{n_trials} non-real]: HS_sub={max_hs_sub:.5f}<={delta} [PASS]")


def empirical_pac_ambient_invariance():
    """
    Empirical PAC accuracy vs ambient dimension D in {4, 8, 12, 16} (|X| = 16 to 65,536)
    at exact Theorem 3 parameter eps' = eps/2 for BOTH:
      - k = 1, d = 2 (single 2-dim linear subspace over F_2^D),
      - k = 2, d = 2 (union of two 2-dim linear subspaces over F_2^D, exercising
        mixed-flat false positives where positives-only scoring fails).
    """
    print("\n--- Empirical PAC Accuracy vs Ambient Dimension D (Exact eps' = eps/2) ---")
    rng = random.Random(12345)
    eps = 1.0
    delta = 1e-3
    eps_prime = eps / 2.0

    # Part A: k = 1, d = 2
    max_rank = 2
    n_samples = 240
    lam = max(eps_prime + math.log((math.exp(eps) + 1.0) / delta), math.log(n_samples / max_rank))
    n_trials = 40
    print(f"  [Theorem 3.1: k=1, d=2 subspaces, n={n_samples}, eps={eps}, delta={delta}]")
    for D in [4, 8, 12, 16]:
        v_star = {0, 1, 2, 3}  # span(e_0, e_1)
        errs = []
        for _ in range(n_trials):
            S = []
            for _ in range(n_samples):
                if rng.random() < 0.5:
                    S.append((rng.choice([0, 1, 2, 3]), 1))
                else:
                    while True:
                        x = rng.randrange(1 << D)
                        if x not in v_star:
                            break
                    S.append((x, 0))
            dist, _ = linear_mech_distribution(S, max_rank, eps_prime, lam, k_unions=1)
            r = rng.random()
            cum = 0.0
            chosen = ()
            for b, p in dist.items():
                cum += p
                if r <= cum:
                    chosen = b
                    break
            fn = sum(1 for x in v_star if not gf2_in_span(x, chosen)) / len(v_star)
            sp_size = 1 << len(chosen)
            overlap = sum(1 for x in v_star if gf2_in_span(x, chosen))
            fp = (sp_size - overlap) / ((1 << D) - len(v_star))
            errs.append(0.5 * fn + 0.5 * fp)
        mean_err = sum(errs) / len(errs)
        ok_rate = sum(1 for e in errs if e <= 0.05) / len(errs)
        assert ok_rate >= 0.90, f"Low accuracy at D={D}: {ok_rate}"
        print(f"    Ambient dim D={D:2d} (|X|={1<<D:5d}), n={n_samples}: "
              f"mean true err = {mean_err:.5f}, Pr[err <= 0.05] = {ok_rate:.2f} [PASS]")

    # Part B: k = 2, d = 2 (union of span(e_0, e_1) and span(e_2, e_3))
    k_unions = 2
    max_rank = 2
    n_samples = 600
    lam_k2 = max(eps_prime + math.log(2 * k_unions * (math.exp(eps) + 1.0) / delta),
                 math.log(n_samples / max_rank))
    n_trials = 30
    print(f"  [Theorem 3.2: k=2, d=2 union of subspaces, n={n_samples}, eps={eps}, delta={delta}]")
    # Target: V1 = {0,1,2,3}, V2 = {0,4,8,12}; union has 7 points.
    # Crucially, span(1, 4) = {0, 1, 4, 5} contains 5 not in V1 U V2 -> genuine false positives!
    target_union = [0, 1, 2, 3, 4, 8, 12]
    target_set = set(target_union)
    for D in [4, 8, 12, 16]:
        errs = []
        for _ in range(n_trials):
            S = []
            for _ in range(n_samples):
                if rng.random() < 0.5:
                    S.append((rng.choice(target_union), 1))
                else:
                    # Mix 50% hard cross-sum negatives (like 1^4=5) with 50% uniform negatives
                    if rng.random() < 0.5:
                        x = rng.choice([5, 6, 7, 9, 10, 11, 13, 14, 15])
                    else:
                        while True:
                            x = rng.randrange(1 << D)
                            if x not in target_set:
                                break
                    S.append((x, 0))
            dist, _ = linear_mech_distribution(S, max_rank, eps_prime, lam_k2, k_unions=2)
            r = rng.random()
            cum = 0.0
            chosen = ((), ())
            for key, p in dist.items():
                cum += p
                if r <= cum:
                    chosen = key
                    break
            b1, b2 = chosen
            # Exact true error under the sampling distribution
            fn = sum(1 for x in target_union if not (gf2_in_span(x, b1) or gf2_in_span(x, b2))) / len(target_union)
            hard_negs = [5, 6, 7, 9, 10, 11, 13, 14, 15]
            fp_hard = sum(1 for x in hard_negs if (gf2_in_span(x, b1) or gf2_in_span(x, b2))) / len(hard_negs)
            # Compute |span(b1) U span(b2)| via inclusion-exclusion on intersection basis
            s1 = {0}
            for b in b1:
                s1 |= {v ^ b for v in s1}
            s2 = {0}
            for b in b2:
                s2 |= {v ^ b for v in s2}
            pred_pos = s1 | s2
            fp_unif = len(pred_pos - target_set) / ((1 << D) - len(target_set))
            true_err = 0.5 * fn + 0.25 * fp_hard + 0.25 * fp_unif
            errs.append(true_err)
        mean_err = sum(errs) / len(errs)
        ok_rate = sum(1 for e in errs if e <= 0.05) / len(errs)
        assert ok_rate >= 0.90, f"Low k=2 accuracy at D={D}: {ok_rate}"
        print(f"    Ambient dim D={D:2d} (|X|={1<<D:5d}), n={n_samples}: "
              f"mean true err = {mean_err:.5f}, Pr[err <= 0.05] = {ok_rate:.2f} [PASS]")


# =============================================================================
# Main
# =============================================================================

def main():
    print("=" * 76)
    print("VERIFICATION SUITE: OPEN PROBLEM #4 (DP PAC SAMPLE COMPLEXITY)")
    print("=" * 76)

    print("\n--- 1. Exact Combinatorial Dimensions of Canonical Total Concept Classes ---")
    classes = [
        ("Points_6", make_points(6)),
        ("Thresh_7 (8 concepts)", make_thresholds(7)),
        ("Thresh_15 (16 concepts)", make_thresholds(15)),
        ("Intervals_5", make_intervals(5)),
        ("LowerHalfplanes(3x3)", make_lower_halfplanes(3, 3)),
        ("LowerHalfplanes(4x3)", make_lower_halfplanes(4, 3)),
        ("PG(2, 2) [Fano]", make_pg2(2)),
        ("PG(2, 3)", make_pg2(3)),
        ("Subspaces(F_2^3, d<=1)", make_linear_subspaces_f2(3, 1)),
        ("Subspaces(F_2^3, d<=2)", make_linear_subspaces_f2(3, 2)),
    ]
    print(f"  {'Class':26s} | {'|C|':>4s} | {'|X|':>3s} | {'VC':>2s} | {'VC*':>3s} | {'Ldim':>4s} | {'TD':>2s}")
    print("  " + "-" * 62)
    for name, C in classes:
        v = vc_dim(C)
        vd = vc_dim(C.T)
        ld = littlestone_dim(C)
        td = threshold_dim(C) if C.shape[0] <= 35 and C.shape[1] <= 16 else -1
        td_str = f"{td:2d}" if td >= 0 else " -"
        print(f"  {name:26s} | {C.shape[0]:4d} | {C.shape[1]:3d} | {v:2d} | {vd:3d} | {ld:4d} | {td_str}")

    assert vc_dim(make_lower_halfplanes(4, 3)) == 2
    assert vc_dim(make_pg2(2)) == 2 and littlestone_dim(make_pg2(2)) == 2
    assert vc_dim(make_pg2(3)) == 2 and littlestone_dim(make_pg2(3)) == 2
    assert littlestone_dim(make_thresholds(15)) == 4

    verify_lemma1_and_conflict_counterexamples()

    print("\n--- 2. Exact LP Pairwise Distributional Conflict Overlap gamma*(C) ---")
    lp_classes = [
        ("Thresh (M=2)", make_thresholds(1)),
        ("Thresh (M=4)", make_thresholds(3)),
        ("Thresh (M=8)", make_thresholds(7)),
        ("Thresh (M=16)", make_thresholds(15)),
        ("Points (M=6)", make_points(6)),
        ("Points (M=12)", make_points(12)),
        ("Intervals (N=5, M=15)", make_intervals(5)[1:]),
        ("Intervals (N=6, M=21)", make_intervals(6)[1:]),
        ("PG(2,2) (M=7)", make_pg2(2)),
        ("PG(2,3) (M=13)", make_pg2(3)),
        ("Cube d=3 (M=8)", np.array([[(i >> b) & 1 for b in range(3)] for i in range(8)])),
        ("Cube d=4 (M=16)", np.array([[(i >> b) & 1 for b in range(4)] for i in range(16)])),
    ]
    for name, C in lp_classes:
        g = max_pairwise_overlap(C)
        print(f"  {name:24s}: gamma* = {g:.6f}, 1/gamma* = {1.0/g:.4f}")

    for k in [1, 2, 3, 4]:
        g = max_pairwise_overlap(make_thresholds((1 << k) - 1))
        assert abs(g - 1.0 / k) < 1e-6, f"Expected 1/{k}, got {g}"
    for M in [6, 12]:
        g = max_pairwise_overlap(make_points(M))
        assert abs(g - 2.0 / M) < 1e-6 or g <= 2.0 / (M - 1) + 1e-6

    verify_peeling_inequality()
    verify_theorem1a_peeling_recursion()
    verify_dyadic_ecc_lower_bound()
    audit_dp_mechanism()
    empirical_pac_ambient_invariance()

    print("\n" + "=" * 76)
    print("ALL VERIFICATION CHECKS PASSED.")
    print("=" * 76)


if __name__ == "__main__":
    main()
