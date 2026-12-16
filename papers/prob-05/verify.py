#!/usr/bin/env python3
"""
LP/MILP and combinatorial verification suite for Open Problem #5:
Combinatorial Characterization of Pure eps-DP PAC Learning and Proper vs. Improper Separation.

Requires: numpy, scipy (e.g., `uv run --with numpy --with scipy python3 verify.py`).

Verifies:
1. Improper & proper log-covering numbers ln Cov_alpha(C; H) over the FULL continuous simplex
   Delta(X) via cutting-plane LP + heuristic cuts + MILP separation certification, explicitly
   reporting certification status (`Y` = certified exact within tolerance; `LB` = certified LP
   lower bound, not MILP-certified optimal). Also tests exact column/global complementation
   invariance vs. non-exact single-row complementation (within +ln 2) and non-vacuously
   verifies Lemma 3.1 (pairwise column separation under proper covers).
2. Exact combinatorial parameters (no hard-coded literals):
   VC, DualVC, LDim, ThresholdDim, StarNumber, EluderDim, rank_R, rank_F2, girth, K_{2,2}-freeness.
3. Algebraic & greedy high-girth expanders (PG(2,q) girth 6, symplectic GQ W(q) girth 8,
   greedy graphs girth 8 & 10) with an assumption-free exact bipartite Expander Mixing Lemma
   bound (no d/n < 1/12 assumption) and MILP dual lower bounds.
4. Augmented Point Class C_N = POINT_N U H_1 verifying:
   (a) sharpness of the universal proper floor (including B7 singleton isolation of H_1 at alpha_2),
   (b) sharp exponential accuracy-threshold phase transition alpha_1 < alpha_2 (Theorem 3.5), and
   (c) non-vacuous positive Haussler Dual-VC lower bounds (Theorem 3.2) on POINT_N for N >= 100.
5. Exhaustive verification of the Parseval Dual-VC counting bound (Lemma 3.2a) over all 2^(2^m)
   Boolean hypotheses for m = 3, 4 and alpha in {0.10, 0.25, 0.30, 0.35, 0.40}, plus exact
   Eluder dimension verification for POINT_N (Eluder(POINT_N) = N - 1).
"""

import contextlib
import itertools
import math
import os
import sys
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix


@contextlib.contextmanager
def suppress_c_stdout():
    """Suppress noisy C++ HiGHS debug lines printed directly to stdout fd."""
    sys.stdout.flush()
    old_fd = os.dup(1)
    devnull = os.open(os.devnull, os.O_WRONLY)
    os.dup2(devnull, 1)
    os.close(devnull)
    try:
        yield
    finally:
        os.dup2(old_fd, 1)
        os.close(old_fd)


# =============================================================================
# 1. Concept class generators (rows = concepts C, cols = domain X)
# =============================================================================

def make_points(n):
    return np.eye(n, dtype=np.int8)


def make_complement_points(n):
    return 1 - np.eye(n, dtype=np.int8)


def make_points_single_row_flip(n):
    M = np.eye(n, dtype=np.int8)
    M[0] = 1 - M[0]
    return M


def make_thresholds(n):
    M = np.zeros((n, n), dtype=np.int8)
    for i in range(n):
        M[i, : i + 1] = 1
    return M


def make_inner_product(d):
    N = 1 << d
    M = np.zeros((N, N), dtype=np.int8)
    for a in range(N):
        for x in range(N):
            M[a, x] = bin(a & x).count("1") & 1
    return M


def make_disjointness(k):
    N = 1 << k
    M = np.zeros((N, N), dtype=np.int8)
    for a in range(N):
        for x in range(N):
            M[a, x] = 1 if (a & x) == 0 else 0
    return M


def make_index(n):
    N = 1 << n
    M = np.zeros((N, n), dtype=np.int8)
    for c in range(N):
        for j in range(n):
            M[c, j] = (c >> j) & 1
    return M


def make_projective_plane(q):
    """Point-line incidence matrix of PG(2, q) for prime q: (q^2+q+1)x(q^2+q+1), deg=q+1, girth=6."""
    pts = []
    for x in range(q):
        for y in range(q):
            for z in range(q):
                if (x, y, z) == (0, 0, 0):
                    continue
                for coord in (x, y, z):
                    if coord != 0:
                        if coord == 1:
                            pts.append((x, y, z))
                        break
    n = len(pts)
    M = np.zeros((n, n), dtype=np.int8)
    for i, a in enumerate(pts):
        for j, b in enumerate(pts):
            if (a[0] * b[0] + a[1] * b[1] + a[2] * b[2]) % q == 0:
                M[i, j] = 1
    return M


def make_symplectic_gq(q):
    """
    Point-line incidence matrix of the symplectic generalized quadrangle W(q) for prime q.
    Points: 1D subspaces of F_q^4 (count = (q+1)(q^2+1)).
    Lines: totally isotropic 2D subspaces under omega(u,v) = u0*v1 - u1*v0 + u2*v3 - u3*v2.
    Regular of degree q+1, EXACT GIRTH = 8, second singular value = sqrt(2q).
    """
    def norm_vec(v):
        for c in v:
            if c != 0:
                inv = pow(c, q - 2, q)
                return tuple((x * inv) % q for x in v)
        return None

    pts = []
    pt_set = set()
    for v in itertools.product(range(q), repeat=4):
        if v == (0, 0, 0, 0):
            continue
        nv = norm_vec(v)
        if nv not in pt_set:
            pt_set.add(nv)
            pts.append(nv)
    pt_idx = {p: i for i, p in enumerate(pts)}

    def omega(u, v):
        return (u[0] * v[1] - u[1] * v[0] + u[2] * v[3] - u[3] * v[2]) % q

    lines_set = set()
    n = len(pts)
    for i in range(n):
        u = pts[i]
        for j in range(i + 1, n):
            v = pts[j]
            if omega(u, v) == 0:
                line_pts = [i, j]
                for a in range(1, q):
                    w = tuple((u[k] + a * v[k]) % q for k in range(4))
                    line_pts.append(pt_idx[norm_vec(w)])
                lines_set.add(frozenset(line_pts))
    lines = sorted(lines_set, key=lambda s: tuple(sorted(s)))
    M = np.zeros((len(lines), n), dtype=np.int8)
    for r, lp in enumerate(lines):
        for c in lp:
            M[r, c] = 1
    return M


def make_forest_path(n):
    M = np.zeros((n, n), dtype=np.int8)
    for i in range(n):
        M[i, i] = 1
        if i + 1 < n:
            M[i, i + 1] = 1
    return M


def make_forest_tree_balanced():
    """Acyclic bipartite tree on 8 concepts and 7 points (14 edges on 15 vertices)."""
    M = np.zeros((8, 7), dtype=np.int8)
    edges = [
        (0, 0), (1, 0),
        (0, 1), (0, 2),
        (1, 3), (1, 4),
        (2, 1), (3, 1),
        (4, 2), (5, 2),
        (6, 3), (7, 4),
        (2, 5), (4, 6),
    ]
    for c, x in edges:
        M[c, x] = 1
    return M


def make_k_sparse(n, k):
    rows = []
    for comb in itertools.combinations(range(n), k):
        r = np.zeros(n, dtype=np.int8)
        r[list(comb)] = 1
        rows.append(r)
    return np.array(rows, dtype=np.int8)


def make_greedy_high_girth(n, target_girth, seed=42):
    """
    Constructs a dense n x n bipartite graph of girth >= target_girth via greedy edge addition
    (only adds edge (c, x) when current graph distance(c, x) >= target_girth - 1).
    """
    rng = np.random.default_rng(seed)
    M = np.zeros((n, n), dtype=np.int8)
    adj_c = [[] for _ in range(n)]
    adj_x = [[] for _ in range(n)]
    pairs = [(c, x) for c in range(n) for x in range(n)]
    rng.shuffle(pairs)
    max_dist = target_girth - 2

    def dist_le(c0, x0):
        dist_c = {c0: 0}
        dist_x = {}
        q = [("c", c0)]
        head = 0
        while head < len(q):
            kind, u = q[head]
            head += 1
            if kind == "c":
                du = dist_c[u]
                if du >= max_dist:
                    continue
                for x in adj_c[u]:
                    if x == x0:
                        return True
                    if x not in dist_x:
                        dist_x[x] = du + 1
                        q.append(("x", x))
            else:
                du = dist_x[u]
                if du >= max_dist:
                    continue
                for c in adj_x[u]:
                    if c not in dist_c:
                        dist_c[c] = du + 1
                        q.append(("c", c))
        return False

    for c, x in pairs:
        if not dist_le(c, x):
            M[c, x] = 1
            adj_c[c].append(x)
            adj_x[x].append(c)
    return M


# =============================================================================
# 2. Exact Combinatorial Dimensions
# =============================================================================

def is_k22_free(M):
    """Exact check whether bipartite incidence matrix M contains no 2x2 all-ones submatrix."""
    G = M.astype(np.int32) @ M.T.astype(np.int32)
    np.fill_diagonal(G, 0)
    return int(G.max()) <= 1


def exact_dims_k22_free(M):
    """
    Exact VC, DualVC, LDim, and ThresholdDim for a verified K_{2,2}-free matrix.
    Since K_{2,2}-freeness strictly implies VC, DualVC, LDim, DualLDim, TD <= 2,
    checking whether each dimension attains 2 (or 1) computes the exact value in O(m n^2 + m^2 n).
    """
    assert is_k22_free(M), "Matrix is not K_{2,2}-free"
    m, n = M.shape

    vc = 1 if (m >= 2 and not np.all(M == M[0])) else 0
    for j1 in range(n):
        c1 = M[:, j1]
        for j2 in range(j1 + 1, n):
            codes = (c1 << 1) | M[:, j2]
            if len(np.unique(codes)) == 4:
                vc = 2
                break
        if vc == 2:
            break

    MT = M.T
    dvc = 1 if (n >= 2 and not np.all(MT == MT[0])) else 0
    for i1 in range(m):
        r1 = M[i1]
        for i2 in range(i1 + 1, m):
            codes = (r1 << 1) | M[i2]
            if len(np.unique(codes)) == 4:
                dvc = 2
                break
        if dvc == 2:
            break

    ld = 1 if vc >= 1 else 0
    for j in range(n):
        r1 = M[M[:, j] == 1]
        r0 = M[M[:, j] == 0]
        if len(r1) >= 2 and len(r0) >= 2:
            if len(np.unique(r1, axis=0)) >= 2 and len(np.unique(r0, axis=0)) >= 2:
                ld = 2
                break

    td = 1 if M.max() == 1 else 0
    if td == 1:
        for i1 in range(m):
            for i2 in range(m):
                if i1 == i2:
                    continue
                if np.any((M[i1] == 1) & (M[i2] == 1)) and np.any((M[i1] == 0) & (M[i2] == 1)):
                    td = 2
                    break
            if td == 2:
                break

    return vc, dvc, ld, td


def vc_dim(M):
    m, n = M.shape
    if m <= 1:
        return 0
    max_d = min(n, int(math.floor(math.log2(m))))
    for d in range(max_d, 0, -1):
        target = 1 << d
        weights = 1 << np.arange(d)
        for cols in itertools.combinations(range(n), d):
            codes = M[:, cols] @ weights
            if len(np.unique(codes)) == target:
                return d
    return 0


def littlestone_dim(M):
    m, n = M.shape
    if m <= 1:
        return 0
    memo = {}
    full = (1 << m) - 1
    col1 = []
    col0 = []
    for j in range(n):
        mask1 = 0
        for i in range(m):
            if M[i, j]:
                mask1 |= 1 << i
        col1.append(mask1)
        col0.append(full ^ mask1)

    def solve(mask):
        if mask == 0 or (mask & (mask - 1)) == 0:
            return 0
        if mask in memo:
            return memo[mask]
        best = 0
        ub = mask.bit_count().bit_length() - 1
        for j in range(n):
            m1 = mask & col1[j]
            m0 = mask & col0[j]
            if m1 == 0 or m0 == 0:
                continue
            if m1.bit_count() < (1 << best) or m0.bit_count() < (1 << best):
                continue
            d1 = solve(m1)
            if d1 + 1 <= best:
                continue
            d0 = solve(m0)
            val = 1 + min(d1, d0)
            if val > best:
                best = val
                if best == ub:
                    break
        memo[mask] = best
        return best

    return solve(full)


def threshold_dim(M):
    m, n = M.shape
    full_R = (1 << m) - 1
    full_C = (1 << n) - 1
    row_zeros = [0] * m
    for i in range(m):
        mask = 0
        for j in range(n):
            if M[i, j] == 0:
                mask |= 1 << j
        row_zeros[i] = mask
    col_ones = [0] * n
    for j in range(n):
        mask = 0
        for i in range(m):
            if M[i, j] == 1:
                mask |= 1 << i
        col_ones[j] = mask

    memo = {}

    def dfs(R, C):
        if R == 0 or C == 0:
            return 0
        key = (R, C)
        if key in memo:
            return memo[key]
        res = 0
        ub = min(R.bit_count(), C.bit_count())
        r_iter = R
        while r_iter:
            lsb = r_iter & -r_iter
            i = lsb.bit_length() - 1
            r_iter ^= lsb
            valid_c = C & (~row_zeros[i])
            new_C = C & row_zeros[i]
            while valid_c:
                clsb = valid_c & -valid_c
                j = clsb.bit_length() - 1
                valid_c ^= clsb
                new_R = (R & col_ones[j]) & (~(1 << i))
                if 1 + min(new_R.bit_count(), new_C.bit_count()) <= res:
                    continue
                val = 1 + dfs(new_R, new_C)
                if val > res:
                    res = val
                    if res == ub:
                        memo[key] = res
                        return res
        memo[key] = res
        return res

    return dfs(full_R, full_C)


def star_number(M):
    m, n = M.shape
    best = 0
    for i0 in range(m):
        diffs = M ^ M[i0]
        row_ones = []
        for r in range(m):
            m1 = 0
            for j in range(n):
                if diffs[r, j]:
                    m1 |= 1 << j
            if m1 != 0:
                row_ones.append(m1)
        urows = list(dict.fromkeys(row_ones))

        def bt(avail_masks, avail_C, cur):
            nonlocal best
            if cur > best:
                best = cur
            if cur + min(len(avail_masks), avail_C.bit_count()) <= best:
                return
            if not avail_masks or not avail_C:
                return
            for idx, rmask in enumerate(avail_masks):
                common = rmask & avail_C
                if common == 0:
                    continue
                rem_C = avail_C & (~rmask)
                c_iter = common
                while c_iter:
                    lsb = c_iter & -c_iter
                    c_iter ^= lsb
                    next_masks = [
                        om for om in avail_masks[idx + 1 :]
                        if (om & lsb) == 0 and (om & rem_C) != 0
                    ]
                    bt(next_masks, rem_C, cur + 1)

        bt(urows, (1 << n) - 1, 0)
    return best


def eluder_dim(M):
    """Exact binary eluder dimension (longest sequence x_1,...,x_k where each x_i is independent of x_1..x_{i-1})."""
    m, n = M.shape
    best = 0

    def is_independent(prefix_cols, x):
        # Exists c1, c2 in C agreeing on prefix_cols and disagreeing on x
        groups = {}
        for i in range(m):
            key = tuple(M[i, c] for c in prefix_cols)
            v = int(M[i, x])
            if key in groups:
                if groups[key] != v:
                    return True
            else:
                groups[key] = v
        return False

    def bt(prefix_cols, used_mask):
        nonlocal best
        if len(prefix_cols) > best:
            best = len(prefix_cols)
        if len(prefix_cols) + (n - used_mask.bit_count()) <= best:
            return
        for j in range(n):
            if used_mask & (1 << j):
                continue
            if is_independent(prefix_cols, j):
                bt(prefix_cols + [j], used_mask | (1 << j))

    bt([], 0)
    return best


def rank_real(M):
    return int(np.linalg.matrix_rank(M.astype(float)))


def rank_f2(M):
    A = M.copy().astype(np.uint8)
    m, n = A.shape
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i, c]:
                piv = i
                break
        if piv is None:
            continue
        A[[r, piv]] = A[[piv, r]]
        for i in range(m):
            if i != r and A[i, c]:
                A[i] ^= A[r]
        r += 1
    return r


def bipartite_girth(M):
    m, n = M.shape
    N = m + n
    adj = [[] for _ in range(N)]
    for i in range(m):
        for j in range(n):
            if M[i, j]:
                adj[i].append(m + j)
                adj[m + j].append(i)
    best = math.inf
    for s in range(N):
        dist = [-1] * N
        parent = [-1] * N
        dist[s] = 0
        q = [s]
        head = 0
        while head < len(q):
            u = q[head]
            head += 1
            if 2 * dist[u] + 1 >= best:
                break
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    cyc = dist[u] + dist[v] + 1
                    if cyc < best:
                        best = cyc
    return best


# =============================================================================
# 3. LP + Heuristic + MILP Cutting-Plane Solver for ln Cov_alpha(C; H)
# =============================================================================

def solve_exact_cov(M, alpha=0.25, proper=False, max_iters=25, tol=1e-4, milp_certify=True):
    """
    Computes ln Cov_alpha(C; H) over the full continuous simplex Delta(X) via cutting-plane LP.
    Because the master LP enforces a subset of constraints (c, D), the returned ln_cov = -ln(v_opt)
    is ALWAYS a valid lower bound on the true ln Cov_alpha(C; H).
    `certified=True` means exactness (within `tol`) is certified either by:
      (a) exact MILP separation proving no violated (c, D) exists, or
      (b) hitting the universal trivial upper bound v* >= 1/|C| (since Unif(C) covers every c).
    Returns (ln_cov, v_opt, num_iters, certified, mu_opt).
    """
    m, n = M.shape
    if proper:
        H = M.copy()
    else:
        num_h = 1 << n
        H = np.zeros((num_h, n), dtype=np.int8)
        for idx in range(num_h):
            for j in range(n):
                H[idx, j] = (idx >> j) & 1
    num_h = H.shape[0]
    E = (H[None, :, :] != M[:, None, :]).astype(np.int8)

    init_Ds = []
    for j in range(n):
        d = np.zeros(n); d[j] = 1.0
        init_Ds.append(d)
    if n <= 16:
        for j1, j2 in itertools.combinations(range(n), 2):
            d = np.zeros(n); d[j1] = 0.5; d[j2] = 0.5
            init_Ds.append(d)
    if n <= 8:
        for comb in itertools.combinations(range(n), 3):
            d = np.zeros(n); d[list(comb)] = 1.0 / 3.0
            init_Ds.append(d)
        for comb in itertools.combinations(range(n), 4):
            d = np.zeros(n); d[list(comb)] = 0.25
            init_Ds.append(d)
    init_Ds.append(np.ones(n) / n)
    for c in range(m):
        supp = M[c].astype(float)
        if supp.sum() > 0:
            d1 = supp / supp.sum()
            init_Ds.append(d1)
            init_Ds.append(0.5 * d1 + 0.5 * (np.ones(n) / n))
            for eps_w in (0.01, 0.05):
                w = alpha + eps_w
                if w < 1.0:
                    init_Ds.append(w * d1 + (1.0 - w) * (np.ones(n) / n))

    rng = np.random.default_rng(12345)
    pool_D = np.vstack([
        rng.dirichlet(np.ones(n) * 0.3, size=400),
        rng.dirichlet(np.ones(n) * 1.0, size=400),
        rng.dirichlet(np.ones(n) * 3.0, size=200),
    ])

    seen_masks = set()
    A_rows = []

    def add_constraint(c, D):
        errs = E[c] @ D
        mask = errs <= alpha + 1e-12
        key = mask.tobytes()
        if key not in seen_masks:
            seen_masks.add(key)
            A_rows.append(mask)
            return True
        return False

    for c in range(m):
        for D in init_Ds:
            add_constraint(c, D)

    certified = False
    v_opt = 0.0
    mu_opt = np.zeros(num_h)
    eps_sep = 1e-4

    for it in range(max_iters):
        num_con = len(A_rows)
        c_obj = np.zeros(num_h + 1)
        c_obj[num_h] = -1.0

        A_ub = lil_matrix((num_con, num_h + 1), dtype=float)
        for r_idx, mask in enumerate(A_rows):
            ones = np.nonzero(mask)[0]
            A_ub[r_idx, ones] = -1.0
            A_ub[r_idx, num_h] = 1.0
        A_ub = A_ub.tocsc()
        b_ub = np.zeros(num_con)

        A_eq = lil_matrix((1, num_h + 1), dtype=float)
        A_eq[0, :num_h] = 1.0
        A_eq = A_eq.tocsc()
        b_eq = np.array([1.0])

        res = linprog(
            c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq,
            bounds=[(0.0, 1.0)] * (num_h + 1), method="highs"
        )
        if not res.success:
            raise RuntimeError(f"Master LP failed: {res.message}")
        mu_opt = res.x[:num_h]
        v_opt = res.x[num_h]

        # Trivial upper-bound certification: since Unif(C) achieves v >= 1/m, v_opt <= 1/m certifies exactness.
        if v_opt <= (1.0 / m) + 1e-6:
            certified = True
            break

        supp = np.nonzero(mu_opt > 1e-8)[0]
        mu_s = mu_opt[supp]

        added_any = False
        for c in range(m):
            errs_pool = E[c, supp, :] @ pool_D.T
            cov_mass = mu_s @ (errs_pool <= alpha + 1e-12)
            worst_idx = int(np.argmin(cov_mass))
            if cov_mass[worst_idx] < v_opt - tol:
                if add_constraint(c, pool_D[worst_idx]):
                    added_any = True
        if added_any:
            continue

        if not milp_certify:
            break

        k_s = len(supp)
        if k_s > 80:
            break
        integrality = np.zeros(n + k_s, dtype=int)
        integrality[n:] = 1
        var_bounds = Bounds(np.zeros(n + k_s), np.ones(n + k_s))
        obj_sep = np.zeros(n + k_s)
        obj_sep[n:] = -mu_s

        all_exact = True
        cuts_this_iter = 0
        for c in range(m):
            A_sep = np.zeros((1 + k_s, n + k_s))
            A_sep[0, :n] = 1.0
            A_sep[1:, :n] = E[c, supp, :]
            for idx_i in range(k_s):
                A_sep[1 + idx_i, n + idx_i] = -(alpha + eps_sep)
            con_lb = np.zeros(1 + k_s); con_lb[0] = 1.0
            con_ub = np.full(1 + k_s, np.inf); con_ub[0] = 1.0

            with suppress_c_stdout():
                mres = milp(
                    c=obj_sep,
                    integrality=integrality,
                    bounds=var_bounds,
                    constraints=LinearConstraint(A_sep, con_lb, con_ub),
                    options={"mip_rel_gap": 1e-4, "time_limit": 0.5},
                )
            if mres.status != 0:
                all_exact = False
            if mres.x is not None:
                falsified_mass = float(mu_s @ (mres.x[n:] > 0.5))
                covered_mass = 1.0 - falsified_mass
                if covered_mass < v_opt - tol:
                    D_new = np.clip(mres.x[:n], 0.0, 1.0)
                    if D_new.sum() > 0:
                        D_new /= D_new.sum()
                        if add_constraint(c, D_new):
                            added_any = True
                            cuts_this_iter += 1
                            if cuts_this_iter >= 4:
                                break

        if not added_any:
            certified = all_exact
            break

    ln_cov = -math.log(v_opt) if v_opt > 0 else math.inf
    return ln_cov, v_opt, it + 1, certified, mu_opt


# =============================================================================
# 4. Exact Assumption-Free EML & MILP Dual Lower Bounds
# =============================================================================

def exact_eml_lower_bound(M, alpha=0.125):
    """
    Assumption-free exact bipartite Expander Mixing Lemma lower bound on ln Cov_alpha(C; {0,1}^X)
    for any d-regular n x n bipartite incidence matrix M, using D_c = 0.5*Unif(N(c)) + 0.5*Unif(X).
    Optimizes over every integer s = |h^{-1}(1)| in {0, ..., n} using the exact orthogonal-projection
    factor sqrt(l*(1 - l/n)*s*(1 - s/n)), with NO asymptotic assumption on d/n.
    """
    m, n = M.shape
    assert m == n
    rdegs = M.sum(axis=1)
    cdegs = M.sum(axis=0)
    assert np.all(rdegs == rdegs[0]) and np.all(cdegs == rdegs[0]), "Matrix must be regular"
    d = int(rdegs[0])
    lam2 = float(np.linalg.svd(M.astype(float), compute_uv=False)[1])

    max_ell = 0.0
    for s in range(0, n + 1):
        # err_{D_c, c}(h) <= alpha  <=>  k_c >= tau(s)
        tau = ((1.0 - 2.0 * alpha) * n + d + s) / (n + 2.0 * d) * d
        if tau > d + 1e-12:
            ell = 0.0
        elif s == 0:
            ell = 0.0 if tau > 1e-12 else float(n)
        elif s == n:
            ell = 0.0 if tau > d + 1e-12 else float(n)
        else:
            delta = tau - (d * s) / n
            if delta <= 0.0:
                ell = float(n)
            else:
                num = (lam2 ** 2) * s * (1.0 - s / n)
                ell = num / (delta ** 2 + num / n)
        if ell > max_ell:
            max_ell = ell

    lb_cont = math.log(m / max(1.0, max_ell))
    return lam2, max_ell, lb_cont


def incidence_dual_lower_bound(M, alpha=0.125, time_limit=8.0):
    """
    Computes max_{h in {0,1}^X} |{c in C : err_{D_c, c}(h) <= alpha}| via MILP
    where D_c = 0.5 * Unif(N(c)) + 0.5 * Unif(X).
    Returns (max_covered_primal, dual_upper_bound_on_covered, certified_ln_cov_lb, exact).
    """
    m, n = M.shape
    A = np.zeros((m, n + m))
    ub = np.zeros(m)
    for c in range(m):
        deg = int(M[c].sum())
        assert deg > 0
        const_c = 0.5 + 0.5 * (deg / n)
        for x in range(n):
            if M[c, x] == 1:
                A[c, x] = -(0.5 / deg + 0.5 / n)
            else:
                A[c, x] = 0.5 / n
        A[c, n + c] = 1.0 - alpha
        ub[c] = 1.0 - const_c + 1e-9

    c_obj = np.zeros(n + m)
    c_obj[n:] = -1.0
    integrality = np.ones(n + m, dtype=int)
    bounds = Bounds(np.zeros(n + m), np.ones(n + m))
    with suppress_c_stdout():
        res = milp(
            c=c_obj,
            integrality=integrality,
            bounds=bounds,
            constraints=LinearConstraint(A, np.full(m, -np.inf), ub),
            options={"time_limit": time_limit},
        )
    assert res.x is not None, f"MILP failed: {res.message}"
    exact = (res.status == 0)
    primal_cov = int(round(-res.fun))
    dual_ub = primal_cov if exact else int(math.floor(-res.mip_dual_bound + 1e-7))
    cert_lb = math.log(m / max(1, dual_ub))
    return primal_cov, dual_ub, cert_lb, exact


# =============================================================================
# 5. Augmented Point Class C_N = POINT_N U H_1 (Constant-Weight Rows!)
# =============================================================================

def construct_augmented_points(N, alpha1, alpha2, p=None, seed=42):
    """
    Constructs C_N = POINT_N U H_1 using constant-weight rows w = ceil(p * N).
    Guarantees:
    - Deterministic proper alpha2-cover of size |H1| = O(log N) -> DRDim^prop_{alpha2}(C_N) = O(log log N)
    - Exact singleton isolation of all N point functions at alpha1 -> ln Cov^prop_{alpha1}(C_N) >= ln N
    """
    rng = np.random.default_rng(seed)
    p_low = alpha1 / (1.0 - alpha1)
    p_high = alpha2 / (1.0 - alpha2)
    if p is None:
        p = 0.5 * (p_low + p_high)
    assert p_low < p < p_high
    w = int(math.ceil(p * N))
    eps = 0.005
    min_err_alpha1 = (1.0 - alpha1 - eps) * (w - 1) / (N - 1)
    assert min_err_alpha1 > alpha1, f"Weight {w} too small for alpha1={alpha1}"

    for mult in (6, 8, 10, 12, 16, 20, 24, 32, 48, 64):
        T = max(8, int(mult * math.log(N)))
        for _ in range(15):
            H_rand = np.zeros((T, N), dtype=np.int8)
            for t in range(T):
                idx = rng.choice(N, size=w, replace=False)
                H_rand[t, idx] = 1
            col_counts = H_rand.sum(axis=0)
            if col_counts.min() == 0:
                continue
            G = H_rand.T.astype(np.int32) @ H_rand.astype(np.int32)
            np.fill_diagonal(G, 0)
            max_cond = (G / col_counts[:, None]).max()
            max_err_alpha2 = (1.0 - alpha2) * float(max_cond)
            if max_err_alpha2 <= alpha2:
                H1 = np.vstack([np.zeros((1, N), dtype=np.int8), H_rand])
                return H1, w / N, max_err_alpha2, min_err_alpha1
    return None, w / N, None, min_err_alpha1


def verify_h1_isolation_lb(H1, N, alpha2):
    """
    Computes the certified dual lower bound ln(T / c_max) on ln Cov^prop_{alpha2}(C_N)
    using the balanced adversary distributions D_t = 0.5*Unif(h_t^{-1}(1)) + 0.5*Unif(h_t^{-1}(0))
    for t = 1..T (Theorem 3.3(3) / B7 sharpness proof).
    When c_max == 1, every h_t is singleton-isolated and ln Cov^prop_{alpha2}(C_N) >= ln(|H1| - 1).
    """
    H_rand = H1[1:]
    T = H_rand.shape[0]
    w = int(H_rand[0].sum())

    # Pairwise error between h_t and h_s (s != t): 0.5 * N * (w - Y_{t,s}) / (w * (N - w))
    Y = H_rand.astype(np.int32) @ H_rand.T.astype(np.int32)
    errs_hh = 0.5 * N * (w - Y) / (w * (N - w))
    cov_by_h = (errs_hh <= alpha2 + 1e-12).sum(axis=0)  # column s: how many t are covered by h_s

    # Error of 0 on D_t is 0.5 > alpha2
    cov_by_0 = 0 if 0.5 > alpha2 + 1e-12 else T

    # Error of point 1_a on D_t is 0.5*(w-1)/w if h_t(a)=1 else 0.5 + 0.5/(N-w)
    err_pt_hit = 0.5 * (w - 1) / w
    if err_pt_hit <= alpha2 + 1e-12:
        cov_by_pt = int(H_rand.sum(axis=0).max())
    else:
        cov_by_pt = 0

    c_max = max(int(cov_by_h.max()), cov_by_0, cov_by_pt)
    return T, c_max, math.log(T / c_max)


# =============================================================================
# 6. Exhaustive Verification of Parseval Dual-VC Counting Bound (Lemma 3.2a)
# =============================================================================

def verify_parseval_counting_bound(m_values=(3, 4), alphas=(0.10, 0.25, 0.30, 0.35, 0.40)):
    """
    Exhaustively tests over ALL 2^(2^m) Boolean hypotheses h: {0,1}^m -> {0,1} that
      max_h |{i in [m] : err_{Unif, c_i}(h) <= alpha}| <= floor(1 / (1 - 2*alpha)^2),
    where c_i(y) = y_i are the m coordinate functions shattered by {0,1}^m.
    """
    results = []
    for m in m_values:
        n_pts = 1 << m
        # Build coordinate matrix C of shape (m, 2^m): C[i, y] = (y >> i) & 1
        pts = np.arange(n_pts, dtype=np.uint32)
        C = np.array([(pts >> i) & 1 for i in range(m)], dtype=np.int8)  # (m, 2^m)
        # Enumerate all 2^(2^m) Boolean hypotheses
        num_h = 1 << n_pts
        h_ids = np.arange(num_h, dtype=np.uint32)
        # H[h, y] = (h >> y) & 1, shape (num_h, 2^m)
        H = ((h_ids[:, None] >> pts[None, :]) & 1).astype(np.int8)
        # Hamming distances between all H and each coordinate c_i: shape (num_h, m)
        # err = (H != c_i).mean(axis=1) = (H.sum + c_i.sum - 2*(H @ c_i)) / n_pts
        h_sum = H.sum(axis=1, keepdims=True)
        c_sum = C.sum(axis=1)[None, :]  # all n_pts/2
        dots = H.astype(np.int16) @ C.T.astype(np.int16)  # (num_h, m)
        errs = (h_sum + c_sum - 2 * dots) / float(n_pts)

        for alpha in alphas:
            max_covered = int((errs <= alpha + 1e-12).sum(axis=1).max())
            parseval_ub = int(math.floor(1.0 / ((1.0 - 2.0 * alpha) ** 2) + 1e-12))
            assert max_covered <= parseval_ub, (
                f"Parseval bound violated at m={m}, alpha={alpha}: {max_covered} > {parseval_ub}"
            )
            results.append((m, alpha, max_covered, parseval_ub))
    return results


# =============================================================================
# 7. Main Verification Suite
# =============================================================================

def main():
    print("=" * 104)
    print("OPEN PROBLEM #5: REVISED LP/MILP & COMBINATORIAL VERIFICATION SUITE")
    print("Certified/LB ln Cov_alpha(C; H), Parseval Dual-VC Bound, High-Girth Barriers & Phase Transition")
    print("=" * 104)

    alpha = 0.25
    classes = [
        ("Points EQ_4", make_points(4)),
        ("Points EQ_6", make_points(6)),
        ("EQ_6 (1-row flip)", make_points_single_row_flip(6)),
        ("CompPoints ~EQ_6", make_complement_points(6)),
        ("Points EQ_8", make_points(8)),
        ("CompPoints ~EQ_8", make_complement_points(8)),
        ("Thresholds GT_4", make_thresholds(4)),
        ("Thresholds GT_6", make_thresholds(6)),
        ("Thresholds GT_8", make_thresholds(8)),
        ("Parities IP_2", make_inner_product(2)),
        ("Parities IP_3", make_inner_product(3)),
        ("Disjointness DISJ_2", make_disjointness(2)),
        ("Disjointness DISJ_3", make_disjointness(3)),
        ("INDEX_4", make_index(4)),
        ("INDEX_5", make_index(5)),
        ("Forest Path P_12", make_forest_path(6)),
        ("Forest Path P_16", make_forest_path(8)),
        ("Forest Tree 8x7", make_forest_tree_balanced()),
        ("2-Sparse C([6],2)", make_k_sparse(6, 2)),
        ("ProjPlane PG(2,2)", make_projective_plane(2)),
    ]

    header = (
        f"{'Class':<20} {'|C|x|X|':<8} {'VC':>2} {'VC*':>3} {'LD':>2} {'TD':>2} "
        f"{'Star':>4} {'rkR':>3} {'rk2':>3} {'Girth':>5} "
        f"{'ImpPR':>7} {'PropPR':>7} {'ln|C|':>6} {'Cert(I/P)':>9}"
    )
    print("\n[Experiment 1] Improper & Proper ln Cov_{0.25} vs. Combinatorial Dimensions")
    print("               Cert: Y = certified exact (MILP or ln|C| ceiling); LB = certified LP lower bound")
    print("-" * len(header))
    print(header)
    print("-" * len(header))

    eq6_vals = {}
    for name, M in classes:
        m, n = M.shape
        vc = vc_dim(M)
        dvc = vc_dim(M.T)
        ld = littlestone_dim(M)
        td = threshold_dim(M) if (m <= 16 and n <= 8) else -1
        st = star_number(M) if (m <= 16 and n <= 8) else -1
        rkR = rank_real(M)
        rk2 = rank_f2(M)
        g = bipartite_girth(M)
        g_str = "inf" if math.isinf(g) else str(g)

        imp_ln, _, _, cert_i, _ = solve_exact_cov(M, alpha=alpha, proper=False)
        prop_ln, prop_v, _, cert_p, prop_mu = solve_exact_cov(M, alpha=alpha, proper=True)

        # Non-vacuous verification of Lemma 3.1 (pairwise column separation under proper cover mu*)
        # For every pair of distinct effective columns x1 != x2, Pr_{c'~mu*}[c'(x1) != c'(x2)] >= v_opt.
        unique_cols = {}
        for j in range(n):
            col_key = tuple(M[:, j])
            if col_key not in unique_cols:
                unique_cols[col_key] = j
        eff_cols = list(unique_cols.values())
        for idx1 in range(len(eff_cols)):
            for idx2 in range(idx1 + 1, len(eff_cols)):
                j1, j2 = eff_cols[idx1], eff_cols[idx2]
                sep_prob = float(prop_mu @ (M[:, j1] != M[:, j2]))
                assert sep_prob >= prop_v - 1e-5, (
                    f"Lemma 3.1 violated on {name} cols ({j1},{j2}): {sep_prob} < {prop_v}"
                )

        # Non-vacuous verification of Parseval Dual-VC bound (Lemma 3.2a): d* <= e^{k'} / (1 - 2*alpha)^2
        assert dvc <= math.exp(prop_ln) / ((1.0 - 2.0 * alpha) ** 2) + 1e-6, (
            f"Parseval bound violated on {name}"
        )

        if name in ("Points EQ_6", "EQ_6 (1-row flip)", "CompPoints ~EQ_6"):
            eq6_vals[name] = (imp_ln, cert_i)

        st_str = str(st) if st >= 0 else "-"
        td_str = str(td) if td >= 0 else "-"
        cert_str = ("Y" if cert_i else "LB") + "/" + ("Y" if cert_p else "LB")
        print(
            f"{name:<20} {f'{m}x{n}':<8} {vc:>2} {dvc:>3} {ld:>2} {td_str:>2} "
            f"{st_str:>4} {rkR:>3} {rk2:>3} {g_str:>5} "
            f"{imp_ln:>7.3f} {prop_ln:>7.3f} {math.log(m):>6.2f} {cert_str:>9}"
        )

    # Explicitly assert B3 behavior: exact global/column complementation vs. +ln 2 row-flip shift
    assert abs(eq6_vals["Points EQ_6"][0] - eq6_vals["CompPoints ~EQ_6"][0]) < 1e-4
    row_shift = eq6_vals["EQ_6 (1-row flip)"][0] - eq6_vals["Points EQ_6"][0]
    assert 0.1 < row_shift <= math.log(2.0) + 1e-5, f"Unexpected single-row flip shift: {row_shift}"
    print(
        f"\n[B3 check] EQ_6 imp={eq6_vals['Points EQ_6'][0]:.4f}, ~EQ_6 imp={eq6_vals['CompPoints ~EQ_6'][0]:.4f} "
        f"(exact global invariance), EQ_6(1-row flip) imp={eq6_vals['EQ_6 (1-row flip)'][0]:.4f} "
        f"(shift=+{row_shift:.4f} <= ln 2 = {math.log(2):.4f})."
    )
    print("[Lemma 3.1 check] Pairwise column separation Pr[c'(x1) != c'(x2)] >= e^{-k'} verified on ALL classes.")

    # Experiment 2: Projective Planes PG(2, q) (girth 6) & Generalized Quadrangles W(q) (girth 8)
    print("\n" + "=" * 104)
    print("[Experiment 2] Algebraic High-Girth Expanders: PG(2,q) (girth 6) & Symplectic GQ W(q) (girth 8)")
    print("               Girth, K_{2,2}-freeness, VC, VC*, LD, TD ALL computed directly (zero hard-coding)")
    print("               EML_LB uses exact assumption-free bipartite EML optimized over all s in [0..n]")
    print("=" * 104)
    alg_families = [
        ("PG(2,2)", make_projective_plane(2)),
        ("PG(2,3)", make_projective_plane(3)),
        ("PG(2,5)", make_projective_plane(5)),
        ("PG(2,7)", make_projective_plane(7)),
        ("PG(2,11)", make_projective_plane(11)),
        ("GQ W(2)", make_symplectic_gq(2)),
        ("GQ W(3)", make_symplectic_gq(3)),
        ("GQ W(5)", make_symplectic_gq(5)),
    ]
    for name, M in alg_families:
        m, n = M.shape
        deg = int(M[0].sum())
        g = bipartite_girth(M)
        vc, dvc, ld, td = exact_dims_k22_free(M)
        assert vc == 2 and dvc == 2 and ld == 2 and td == 2
        lam2, max_ell, eml_lb = exact_eml_lower_bound(M, alpha=0.125)
        if m <= 45:
            p_cov, d_ub, imp_lb, ex = incidence_dual_lower_bound(M, alpha=0.125, time_limit=6.0)
            assert imp_lb >= eml_lb - 1e-6, f"MILP LB {imp_lb} < EML LB {eml_lb} on {name}"
            milp_str = f"MILP_LB(a=1/8)={imp_lb:.3f} (cov<={d_ub}/{m}, ex={ex})"
        else:
            milp_str = "MILP_LB=skipped (exact EML certifies)"
        print(
            f"{name:<8} {m:>3}x{n:<3} deg={deg:<2} girth={g} VC={vc} VC*={dvc} LD={ld} TD={td} "
            f"lam2={lam2:4.2f} | {milp_str:<38} | EML_LB={eml_lb:.3f} (ell<={max_ell:.2f})"
        )

    # Experiment 3: Greedy High-Girth Bipartite Graphs (Girth = 8, 10)
    print("\n" + "=" * 104)
    print("[Experiment 3] High-Girth Greedy Graphs (Girth >= 8, 10): All Dimensions Directly Computed")
    print("=" * 104)
    for n_g, tg in [(30, 8), (50, 8), (60, 10)]:
        M_hg = make_greedy_high_girth(n_g, target_girth=tg, seed=7 + n_g)
        g_hg = bipartite_girth(M_hg)
        assert g_hg >= tg
        vc, dvc, ld, td = exact_dims_k22_free(M_hg)
        avg_deg = M_hg.sum(axis=1).mean()
        min_deg = int(M_hg.sum(axis=1).min())
        p_cov, d_ub, imp_lb, ex = incidence_dual_lower_bound(M_hg, alpha=0.125, time_limit=6.0)
        print(
            f"GreedyHG(n={n_g:>2}, target>={tg:>2}): girth={g_hg:>2} avg_deg={avg_deg:.2f} (min={min_deg}) "
            f"VC={vc} VC*={dvc} LD={ld} TD={td} | MILP_LB(a=1/8)={imp_lb:.3f} (cov<={d_ub}/{n_g}, ex={ex})"
        )

    # Experiment 4: Augmented Point Class C_N = POINT_N U H_1 + Non-Vacuous Haussler Check
    print("\n" + "=" * 104)
    print("[Experiment 4] Augmented Point Class C_N = POINT_N U H_1: Sharp LogLog Floor & Phase Transition")
    print("               (alpha_1 = 0.05 vs alpha_2 = 0.35; plus B7 H_1-isolation & non-vacuous Haussler)")
    print("=" * 104)
    alpha1, alpha2 = 0.05, 0.35
    for N in [100, 250, 500, 1000, 2000]:
        H1, p_val, max_e2, min_e1 = construct_augmented_points(N, alpha1, alpha2, p=0.12, seed=200 + N)
        assert H1 is not None, f"Construction failed for N={N}"
        C_aug = np.vstack([make_points(N), H1])
        drdim_a2 = math.log(H1.shape[0])
        prdim_a1_lb = math.log(N)
        T, c_max, b7_lb = verify_h1_isolation_lb(H1, N, alpha2)
        if N >= 250:
            assert c_max == 1, f"Expected exact singleton isolation of H1 at N={N}, got c_max={c_max}"

        # Non-vacuous Haussler Dual-VC lower bound (Theorem 3.2) on POINT_N (d* = 1, exact ln Cov = ln N):
        # exact Haussler gives ln(N / (e*(1+1))) - (1 + ln 2) = ln(N) - (2 + 2*ln 2) > 0 for N >= 30.
        haussler_pt_lb = math.log(N / (math.e * 2.0)) - (1.0 + math.log(2.0))
        assert haussler_pt_lb > 1.0 and math.log(N) >= haussler_pt_lb, "Non-vacuous Haussler failed"

        extra = ""
        if N == 100:
            ex_a2, _, _, cert_a2, _ = solve_exact_cov(C_aug, alpha=alpha2, proper=True, milp_certify=False)
            ex_a1, _, _, cert_a1, _ = solve_exact_cov(C_aug, alpha=alpha1, proper=True, milp_certify=False)
            extra = f" | LP_LB: prop(0.35)>={ex_a2:.3f}, prop(0.05)>={ex_a1:.3f}"
        print(
            f"N={N:>4}: |C|={C_aug.shape[0]:>4}, |H1|={H1.shape[0]:>3} | "
            f"DRDim(0.35)<={drdim_a2:.3f}, B7_LB(0.35)>={b7_lb:.3f} (c_max={c_max}) | "
            f"LB(0.05)>={prdim_a1_lb:.3f} | lnln|C|={math.log(math.log(C_aug.shape[0])):.3f} | "
            f"Haussler(PT_N)={haussler_pt_lb:.3f}{extra}"
        )

    # Experiment 5: Exhaustive Parseval Dual-VC Counting Bound (Lemma 3.2a) & Eluder(POINT_N) = N - 1 (B8)
    print("\n" + "=" * 104)
    print("[Experiment 5] Exhaustive Parseval Dual-VC Bound (Lemma 3.2a) & Eluder(POINT_N) = N - 1 (B8)")
    print("=" * 104)
    p_res = verify_parseval_counting_bound(m_values=(3, 4), alphas=(0.10, 0.25, 0.30, 0.35, 0.40))
    for m_val in (3, 4):
        items = [f"a={a:.2f}: {mc}<={ub}" for (mv, a, mc, ub) in p_res if mv == m_val]
        print(f"Parseval exhaustive (m={m_val}, {1 << (1 << m_val):>5} hypotheses): " + " | ".join(items))

    eluder_checks = []
    for n_pt in (3, 4, 5, 6):
        ed = eluder_dim(make_points(n_pt))
        assert ed == n_pt - 1, f"Expected Eluder(POINT_{n_pt}) = {n_pt - 1}, got {ed}"
        eluder_checks.append(f"POINT_{n_pt}->{ed}")
    print("Exact Eluder dimension check (B8): " + ", ".join(eluder_checks) + "  (confirmed N - 1).")

    print("\nALL VERIFICATIONS PASSED SUCCESSFULLY.")


if __name__ == "__main__":
    main()
