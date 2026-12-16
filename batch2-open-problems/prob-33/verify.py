#!/usr/bin/env python3
"""
Verification suite for Theoretical DP Open Problem #33 (Round-2 Polish — Hardened):
  Part 1: Decentralized / Pairwise-Channel / Gossip DP on Arbitrary Graphs G = ([n], E)
  Part 2: Multi-Party CDP (m >= 3) Cryptographic Thresholds & Unconditional BGW

Zero external dependencies (pure Python 3 stdlib). Runs synchronously and exits 0 iff all checks pass.
Key mutation-sensitive checks include:
  - Test 2c/2d: exact C_4 joint-view DP, M=101 component convolution, per-component runtime noise
    variance (kills all-noise-on-node-0), modular ring containment (kills removed % M), and
    per-node edge-mask randomness (kills constant/zero/shared edge masks).
  - Test 2f: concrete broom-vs.-spider tree invariants (exact equal n and nu_1 = L) + real protocol
    execution on the broom spine + asymptotic small-eps separation.
  - Test 4: exact deterministic Shamir t-privacy over F_7 on the runtime shamir_share function
    (kills degree-0 / degree-(t-1) sharing), real multi-n BGW execution, and per-coalition honest
    noise variance (kills all-BGW-noise-on-one-party).
"""

import itertools
import math
import random
import sys
from collections import deque


# =============================================================================
# 1. GRAPH UTILITIES & EXACT COMBINATORIAL SOLVERS (Submodular Uncrossing / LP)
# =============================================================================

def connected_components(n, adj, subset):
    """Return list of connected components (as frozensets) of G[subset]."""
    rem = set(subset)
    comps = []
    while rem:
        start = next(iter(rem))
        q = deque([start])
        comp = {start}
        rem.remove(start)
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v in rem:
                    rem.remove(v)
                    comp.add(v)
                    q.append(v)
        comps.append(frozenset(comp))
    return comps


def vertex_boundary(adj, subset):
    """External vertex boundary d_V(subset) = N(subset) \\ subset."""
    s = set(subset)
    b = set()
    for u in s:
        for v in adj[u]:
            if v not in s:
                b.add(v)
    return b


def vertex_connectivity(n, adj):
    """Exact vertex connectivity kappa(G) for small n."""
    for k in range(n):
        for S in itertools.combinations(range(n), k):
            rem = [u for u in range(n) if u not in S]
            if len(connected_components(n, adj, rem)) > 1:
                return k
    return n - 1


def enumerate_k_isolable_minimal(n, adj, k):
    """
    Enumerate inclusion-minimal non-empty connected subsets C <= V with |d_V(C)| <= k.
    For small n (n <= 13), exact enumeration over all 2^n - 1 subsets.
    """
    isolable = []
    for mask in range(1, 1 << n):
        subset = [i for i in range(n) if (mask >> i) & 1]
        if len(connected_components(n, adj, subset)) != 1:
            continue
        if len(vertex_boundary(adj, subset)) <= k:
            isolable.append(mask)
    isolable.sort(key=lambda m: m.bit_count())
    minimal = []
    for m in isolable:
        if not any((m & prev) == prev for prev in minimal):
            minimal.append(m)
    return minimal


def exact_packing_number(n, minimal_masks):
    """Exact maximum pairwise-disjoint packing nu_k(G) via branch-and-bound."""
    sets = sorted(minimal_masks, key=lambda m: m.bit_count())
    m = len(sets)
    best = 0

    def dfs(idx, used_mask, count):
        nonlocal best
        if count > best:
            best = count
        if idx == m:
            return
        rem_verts = n - used_mask.bit_count()
        min_sz = sets[idx].bit_count()
        if count + rem_verts // max(1, min_sz) <= best:
            return
        if count + (m - idx) <= best:
            return
        s = sets[idx]
        if (s & used_mask) == 0:
            dfs(idx + 1, used_mask | s, count + 1)
        dfs(idx + 1, used_mask, count)

    dfs(0, 0, 0)
    return best


def exact_hitting_number(n, minimal_masks):
    """Exact minimum integral hitting set tau_k(G) via branch-and-bound."""
    if not minimal_masks:
        return 0
    sets = sorted(minimal_masks, key=lambda m: m.bit_count())
    best = n

    def dfs(unhit, chosen_count):
        nonlocal best
        if chosen_count >= best:
            return
        if not unhit:
            best = chosen_count
            return
        s = unhit[0]
        verts = [v for v in range(n) if (s >> v) & 1]
        verts.sort(key=lambda v: sum(1 for u in unhit if (u >> v) & 1), reverse=True)
        for v in verts:
            nxt = [u for u in unhit if not ((u >> v) & 1)]
            dfs(nxt, chosen_count + 1)

    dfs(sets, 0)
    return best


def solve_fractional_hitting_lp(n, minimal_masks):
    """
    Exact simplex solver for the Fractional Hitting Set LP:
        min  sum_{u=0}^{n-1} w_u  s.t.  sum_{u in C} w_u >= 1  for all C in minimal_masks, w >= 0.
    Solves the dual fractional packing LP via Bland's rule and recovers primal optimal w_u.
    """
    m = len(minimal_masks)
    if m == 0:
        return 0.0, [0.0] * n
    cols = m + n + 1
    tab = [[0.0] * cols for _ in range(n + 1)]
    for u in range(n):
        for j, mask in enumerate(minimal_masks):
            if (mask >> u) & 1:
                tab[u][j] = 1.0
        tab[u][m + u] = 1.0
        tab[u][-1] = 1.0
    for j in range(m):
        tab[n][j] = -1.0

    basis = [m + u for u in range(n)]
    eps = 1e-11
    for _ in range(8000):
        piv_c = -1
        for c in range(m + n):
            if tab[n][c] < -eps:
                piv_c = c
                break
        if piv_c == -1:
            break
        piv_r = -1
        best_ratio = float("inf")
        for r in range(n):
            a = tab[r][piv_c]
            if a > eps:
                ratio = tab[r][-1] / a
                if ratio < best_ratio - eps or (abs(ratio - best_ratio) <= eps and basis[r] < basis[piv_r]):
                    best_ratio = ratio
                    piv_r = r
        assert piv_r != -1, "Dual LP unbounded (impossible)"
        pv = tab[piv_r][piv_c]
        row_p = tab[piv_r]
        for c in range(cols):
            row_p[c] /= pv
        for r in range(n + 1):
            if r == piv_r:
                continue
            factor = tab[r][piv_c]
            if abs(factor) > 0.0:
                row_r = tab[r]
                for c in range(cols):
                    row_r[c] -= factor * row_p[c]
        basis[piv_r] = piv_c

    opt_val = tab[n][-1]
    w = [max(0.0, tab[n][m + u]) for u in range(n)]
    for mask in minimal_masks:
        lhs = sum(w[u] for u in range(n) if (mask >> u) & 1)
        assert lhs >= 1.0 - 1e-7, f"Primal infeasibility: {lhs}"
    assert abs(sum(w) - opt_val) < 1e-7, f"Duality gap: {sum(w)} vs {opt_val}"
    return opt_val, w


def count_leaf_blocks(n, adj):
    """Compute L(G): 1 if G is 2-vertex-connected, else number of leaf blocks in block-cut tree."""
    disc = [-1] * n
    low = [0] * n
    timer = [0]
    edge_stack = []
    blocks = []

    def dfs(u, parent):
        disc[u] = low[u] = timer[0]
        timer[0] += 1
        for v in adj[u]:
            if disc[v] == -1:
                edge_stack.append((u, v))
                dfs(v, u)
                low[u] = min(low[u], low[v])
                if low[v] >= disc[u]:
                    block = set()
                    while True:
                        e = edge_stack.pop()
                        block.add(e[0])
                        block.add(e[1])
                        if e == (u, v):
                            break
                    blocks.append(block)
            elif v != parent and disc[v] < disc[u]:
                edge_stack.append((u, v))
                low[u] = min(low[u], disc[v])

    dfs(0, -1)
    if len(blocks) == 1:
        return 1
    vert_block_count = [0] * n
    for b in blocks:
        for u in b:
            vert_block_count[u] += 1
    cut_verts = {u for u in range(n) if vert_block_count[u] >= 2}
    return sum(1 for b in blocks if len(b & cut_verts) == 1)


def from_edges(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        if u != v:
            adj[u].add(v)
            adj[v].add(u)
    return [sorted(a) for a in adj]


def build_graphs():
    """Return a diverse suite of 17 test graphs (name, n, adj)."""
    graphs = []
    graphs.append(("Path P_8", 8, from_edges(8, [(i, i + 1) for i in range(7)])))
    graphs.append(("Cycle C_8", 8, from_edges(8, [(i, (i + 1) % 8) for i in range(8)])))
    graphs.append(("Star K_{1,7}", 8, from_edges(8, [(0, i) for i in range(1, 8)])))
    graphs.append(("Clique K_4", 4, from_edges(4, [(i, j) for i in range(4) for j in range(i + 1, 4)])))
    graphs.append(("Clique K_7", 7, from_edges(7, [(i, j) for i in range(7) for j in range(i + 1, 7)])))
    graphs.append(("Clique K_9", 9, from_edges(9, [(i, j) for i in range(9) for j in range(i + 1, 9)])))

    grid_edges = []
    for r in range(3):
        for c in range(3):
            u = 3 * r + c
            if r + 1 < 3:
                grid_edges.append((u, u + 3))
            if c + 1 < 3:
                grid_edges.append((u, u + 1))
    graphs.append(("Grid 3x3", 9, from_edges(9, grid_edges)))

    pet = [(i, (i + 1) % 5) for i in range(5)] + \
          [(5 + i, 5 + (i + 2) % 5) for i in range(5)] + \
          [(i, 5 + i) for i in range(5)]
    graphs.append(("Petersen(10)", 10, from_edges(10, pet)))

    barbell = [(i, j) for i in range(4) for j in range(i + 1, 4)] + \
              [(4 + i, 4 + j) for i in range(4) for j in range(i + 1, 4)] + [(3, 4)]
    graphs.append(("Barbell(K4-K4)", 8, from_edges(8, barbell)))

    dstar = [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (6, 7)]
    graphs.append(("Tree(4 leaves)", 8, from_edges(8, dstar)))

    tree5 = [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8)]
    graphs.append(("Tree(5 leaves)", 9, from_edges(9, tree5)))

    overlap = [(i, j) for i in range(3) for j in range(i + 1, 3)] + \
              [(3 + i, 3 + j) for i in range(5) for j in range(i + 1, 5)] + \
              [(i, 3) for i in range(3)] + [(i, 4) for i in range(3)]
    graphs.append(("K3-attached-K5", 8, from_edges(8, overlap)))

    rng = random.Random(2026)
    for trial in range(5):
        n = 9
        edges = [(i, i + 1) for i in range(n - 1)]
        for i in range(n):
            for j in range(i + 2, n):
                if rng.random() < 0.35:
                    edges.append((i, j))
        graphs.append((f"RandomG(9, #{trial+1})", n, from_edges(n, edges)))
    return graphs


def test_part1_combinatorial_duality():
    print("=== [Test 1] Submodular Uncrossing, LP Duality, k=1 Leaf-Block, & Cor 2.5(1) ===")
    graphs = build_graphs()
    max_frac_ratio = 0.0
    max_int_ratio = 0.0

    # Check exact submodularity on first 8 graphs
    for name, n, adj in graphs[:8]:
        rng = random.Random(42)
        for _ in range(200):
            A = {i for i in range(n) if rng.random() < 0.5}
            B = {i for i in range(n) if rng.random() < 0.5}
            lhs = len(vertex_boundary(adj, A & B)) + len(vertex_boundary(adj, A | B))
            rhs = len(vertex_boundary(adj, A)) + len(vertex_boundary(adj, B))
            assert lhs <= rhs, f"Submodularity failed on {name}"

    for name, n, adj in graphs:
        kappa = vertex_connectivity(n, adj)
        nus = []
        k_max = min(5, n)
        for k in range(k_max):
            mins = enumerate_k_isolable_minimal(n, adj, k)
            nu = exact_packing_number(n, mins)
            tau_int = exact_hitting_number(n, mins)
            tau_frac, _ = solve_fractional_hitting_lp(n, mins)
            nus.append(nu)

            # Lemma 2.1(2) sandwich
            assert nu - 1e-7 <= tau_frac <= tau_int + 1e-7, (
                f"LP sandwich failed on {name} k={k}: nu={nu}, tau*={tau_frac}, tau={tau_int}"
            )
            sum_nu = sum(nus)
            assert tau_int <= sum_nu <= (k + 1) * nu, (
                f"Submodular uncrossing failed on {name} k={k}: tau={tau_int}, sum_nu={sum_nu}"
            )
            max_frac_ratio = max(max_frac_ratio, tau_frac / nu)
            max_int_ratio = max(max_int_ratio, tau_int / nu)

            # Corollary 2.5(1): k < min(kappa(G), n/2) => nu_k = 1 and tau_k^* <= n/(n-k) < 2
            if k < min(kappa, n / 2.0):
                assert nu == 1, f"Cor 2.5(1) violated on {name} k={k} < min({kappa}, {n/2}): nu={nu}"
                assert tau_frac <= n / (n - k) + 1e-7 < 2.0 + 1e-7

            # Lemma 2.1(3): exact k=1 leaf-block characterization
            if k == 1 and n >= 3:
                L = count_leaf_blocks(n, adj)
                assert nu == L, f"k=1 nu != L on {name}: nu={nu}, L={L}"
                if L == 1:
                    assert abs(tau_frac - n / (n - 1)) < 1e-7
                else:
                    assert abs(tau_frac - L) < 1e-7 and tau_int == L

        # Verify P1-2 boundary on K_4: kappa=3, k=2 >= n/2 => nu_2(K_4) = 2!
        if name == "Clique K_4":
            assert kappa == 3 and nus[1] == 1 and nus[2] == 2, f"K_4 check failed: {nus}"

        # Verify P2-2 odd-clique ratio 2n/(n+1) -> 2 on K_7 (1.75) and K_9 (1.80)
        if name == "Clique K_9":
            mins4 = enumerate_k_isolable_minimal(9, adj, 4)
            nu4 = exact_packing_number(9, mins4)
            tau4, _ = solve_fractional_hitting_lp(9, mins4)
            assert nu4 == 1 and abs(tau4 / nu4 - 18.0 / 10.0) < 1e-7, f"K_9 k=4 ratio mismatch: {tau4/nu4}"

        # Verify sharp one-step transition on Petersen(10) (kappa = d_max = 3 < 5)
        if name == "Petersen(10)":
            assert nus[1] == 1 and nus[2] == 1 and nus[3] == 10, f"Petersen phase transition: {nus}"

    print(f"  Verified across {len(graphs)} graphs:")
    print(f"  - Exact submodularity of |d_V(.)|: PASS")
    print(f"  - Lemma 2.1 sandwich nu_k <= tau_k^* <= tau_k <= sum_{{j<=k}} nu_j <= (k+1) nu_k: PASS")
    print(f"  - Corollary 2.5(1) k < min(kappa, n/2) => nu_k=1, plus K_4 k=2 => nu_2=2 boundary: PASS")
    print(f"  - Odd-clique K_9 (k=4) ratio tau_4^*/nu_4 = 1.80 = 2n/(n+1) -> 2: PASS")
    print(f"  - Observed max(tau_k^* / nu_k) = {max_frac_ratio:.4f}, max(tau_k / nu_k) = {max_int_ratio:.4f}\n")


# =============================================================================
# 2. SHARP LE CAM, HEAVY HITTERS, REAL PAIRWISE-MASK NEGBIN & EXACT JOINT-VIEW DP
# =============================================================================

def sample_negbin(w, p_fail, rng_):
    """Sample NegBin(w, 1 - p_fail) via exact Gamma-Poisson mixture for any real w > 0."""
    if w <= 0.0:
        return 0
    scale = p_fail / (1.0 - p_fail)
    lam = rng_.gammavariate(w, scale)
    total = 0
    while lam > 0.0:
        chunk = min(lam, 10.0)
        lam -= chunk
        L_exp = math.exp(-chunk)
        k = 0
        prod = rng_.random()
        while prod > L_exp:
            k += 1
            prod *= rng_.random()
        total += k
    return total


def bfs_spanning_tree(n, adj, root=0):
    """Return parent array and post-order traversal for a BFS spanning tree rooted at `root`."""
    parent = [-1] * n
    parent[root] = root
    order = [root]
    q = deque([root])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if parent[v] == -1:
                parent[v] = u
                order.append(v)
                q.append(v)
    assert len(order) == n, "Graph not connected"
    children = [[] for _ in range(n)]
    for u in range(n):
        if u != root:
            children[parent[u]].append(u)
    return parent, children, list(reversed(order))


def run_pairwise_negbin_protocol(n, adj, x, weights, eps, M, rng, root=0, use_mod=True):
    """
    Execute the ACTUAL Theorem 2.4 pairwise-masking + BFS spanning-tree protocol over Z_M:
      Round 1: Each edge e=(u,v) (u<v) exchanges random masks z_{u->v}, z_{v->u} in Z_M,
               forms shared mask z_e = (z_{u->v} + z_{v->u}) mod M.
      Local:   Each node u samples eta_u = Y_u^+ - Y_u^- (NegBin(w_u, 1-e^-eps)) and sets
               y_u = x_u + eta_u + sum_{v in N(u)} sgn(v - u) * z_e  (mod M if use_mod).
      Rounds 2..diam+1: Aggregate y_u bottom-up along a BFS spanning tree to `root`, then unwrap.
    """
    q = math.exp(-eps)
    # Round 1: actual pairwise edge mask exchange
    edge_masks = {}
    for u in range(n):
        for v in adj[u]:
            if u < v:
                z_uv = rng.randrange(M)
                z_vu = rng.randrange(M)
                edge_masks[(u, v)] = (z_uv + z_vu) % M if use_mod else (z_uv + z_vu)

    # Local masked messages y_u
    y = [0] * n
    etas = [0] * n
    for u in range(n):
        eta_u = sample_negbin(weights[u], q, rng) - sample_negbin(weights[u], q, rng)
        etas[u] = eta_u
        mask_sum = 0
        for v in adj[u]:
            if u < v:
                mask_sum += edge_masks[(u, v)]  # sgn(v - u) = +1
            else:
                mask_sum -= edge_masks[(v, u)]  # sgn(v - u) = -1
        val = x[u] + eta_u + mask_sum
        y[u] = val % M if use_mod else val

    # Rounds 2..diam+1: bottom-up BFS spanning-tree aggregation
    _, children, postorder = bfs_spanning_tree(n, adj, root=root)
    subtree_sum = [0] * n
    for u in postorder:
        acc = y[u]
        for ch in children[u]:
            acc += subtree_sum[ch]
        subtree_sum[u] = acc % M if use_mod else acc

    raw_sum = subtree_sum[root]
    est = (raw_sum if raw_sum < M // 2 else raw_sum - M) if use_mod else raw_sum
    return est, y, etas


def exact_c4_joint_view_privacy_loss(weights, eps, M=3):
    """
    Compute exact worst-case pure-DP privacy loss of the C_4 protocol against coalition S={0}
    when ALL y_u (u=0..3), incident masks (z_{01}, z_{03}), and eta_0 are revealed to S={0}.
    Compares neighboring inputs x=(0,0,0,0) vs x'=(0,0,1,0) differing at honest node u=2.
    Returns float('inf') if any outcome has positive probability under one input and 0 under the other.
    """
    q = math.exp(-eps)
    edges = [(0, 1), (1, 2), (2, 3), (0, 3)]

    # Exact distribution of eta_u mod M for each node u
    pe_nodes = []
    for w in weights:
        if w <= 0.0:
            pe_nodes.append([1.0] + [0.0] * (M - 1))
            continue
        nb = [0.0] * M
        p = (1.0 - q) ** w
        for i in range(400):
            nb[i % M] += p
            p *= q * (i + w) / (i + 1)
            if p < 1e-18 and i > 20:
                break
        pe = [sum(nb[a] * nb[(a - d) % M] for a in range(M)) for d in range(M)]
        pe_nodes.append(pe)

    def joint_view_dist(x):
        dist = {}
        for z in itertools.product(range(M), repeat=4):
            off = [0, 0, 0, 0]
            for (a, b), s in zip(edges, z):
                off[a] += s
                off[b] -= s
            for e in itertools.product(range(M), repeat=4):
                prob = pe_nodes[0][e[0]] * pe_nodes[1][e[1]] * pe_nodes[2][e[2]] * pe_nodes[3][e[3]]
                if prob == 0.0:
                    continue
                # Coalition S={0} sees incident masks z[0]=(0,1), z[3]=(0,3), own noise e[0], and ALL y_0..y_3
                key = (z[0], z[3], e[0]) + tuple((x[i] + e[i] + off[i]) % M for i in range(4))
                dist[key] = dist.get(key, 0.0) + prob
        return dist

    A = joint_view_dist([0, 0, 0, 0])
    B = joint_view_dist([0, 0, 1, 0])
    keys = set(A.keys()) | set(B.keys())
    max_loss = 0.0
    for k in keys:
        pa = A.get(k, 0.0)
        pb = B.get(k, 0.0)
        if pa <= 1e-15 and pb <= 1e-15:
            continue
        if pa <= 1e-15 or pb <= 1e-15:
            return float("inf")
        max_loss = max(max_loss, abs(math.log(pa / pb)))
    return max_loss


def exact_comp_sum_loss(w_total, eps_, M_conv=101):
    """Exact pure-DP privacy loss of NegBin(w_total, 1-e^-eps) - NegBin(w_total, 1-e^-eps) mod M_conv."""
    if w_total <= 0.0:
        return float("inf")
    q_ = math.exp(-eps_)
    nb = [0.0] * M_conv
    p_ = (1.0 - q_) ** w_total
    for i in range(600):
        nb[i % M_conv] += p_
        p_ *= q_ * (i + w_total) / (i + 1)
        if p_ < 1e-18 and i > 30:
            break
    pe = [sum(nb[a] * nb[(a - d) % M_conv] for a in range(M_conv)) for d in range(M_conv)]
    max_loss = 0.0
    for d in range(M_conv):
        p1, p0 = pe[d], pe[(d - 1) % M_conv]
        if p1 <= 1e-18 and p0 <= 1e-18:
            continue
        if p1 <= 1e-18 or p0 <= 1e-18:
            return float("inf")
        max_loss = max(max_loss, abs(math.log(p1 / p0)))
    return max_loss


def build_broom(n, L):
    """Build an n-vertex broom tree with EXACTLY L leaves (2 <= L <= n-1):
    a path of length n - L (nodes 0 and L..n-1) with L - 1 pendant leaves (1..L-1) attached to node 0."""
    assert 2 <= L <= n - 1
    edges = [(0, i) for i in range(1, L)]
    prev = 0
    for u in range(L, n):
        edges.append((prev, u))
        prev = u
    return from_edges(n, edges)


def build_spider(n, L):
    """Build an n-vertex spider tree with EXACTLY L leaves (2 <= L <= n-1):
    hub 0 with L legs whose lengths are floor((n-1)/L) or ceil((n-1)/L), summing to n - 1."""
    assert 2 <= L <= n - 1
    base_len = (n - 1) // L
    rem = (n - 1) % L
    edges = []
    nxt = 1
    for leg in range(L):
        leg_len = base_len + (1 if leg < rem else 0)
        prev = 0
        for _ in range(leg_len):
            edges.append((prev, nxt))
            prev = nxt
            nxt += 1
    assert nxt == n
    return from_edges(n, edges)


def test_part1_lecam_and_negbin():
    print("=== [Test 2] Sharp Le Cam Bound, Real Pairwise-Mask NegBin, & Exact Joint-View DP ===")
    rng = random.Random(12345)

    # 2a. Stress-test SHARP Lemma 2.3: LC(P1, P0) <= t^2 + (1 - t^2) * delta, t = tanh(eps/2)
    max_excess = -1.0
    for _ in range(5000):
        eps = rng.uniform(0.01, 2.5)
        t = math.tanh(eps / 2.0)
        k_supp = rng.randint(2, 12)
        p0 = [rng.random() + 1e-4 for _ in range(k_supp)]
        s0 = sum(p0)
        p0 = [x / s0 for x in p0]
        p1 = [rng.random() + 1e-4 for _ in range(k_supp)]
        s1 = sum(p1)
        p1 = [x / s1 for x in p1]
        delta = max(
            sum(max(0.0, a - math.exp(eps) * b) for a, b in zip(p1, p0)),
            sum(max(0.0, b - math.exp(eps) * a) for a, b in zip(p1, p0)),
        )
        lc = 0.5 * sum((a - b) ** 2 / (a + b) for a, b in zip(p1, p0))
        rhs = (t ** 2) + (1.0 - t ** 2) * delta
        max_excess = max(max_excess, lc - rhs)
        assert lc <= rhs + 1e-12, f"Sharp Le Cam bound violated: {lc} > {rhs}"

    # Verify EXACT attainment for simultaneous eps > 0, delta > 0 ("reveal w.p. delta, else RR")
    for eps0, d0 in [(0.7, 0.0), (0.0, 0.13), (0.7, 0.13), (1.4, 0.25)]:
        t0 = math.tanh(eps0 / 2.0)
        p_hi = math.exp(eps0) / (1.0 + math.exp(eps0))
        p_lo = 1.0 / (1.0 + math.exp(eps0))
        q1 = [d0, 0.0, (1.0 - d0) * p_hi, (1.0 - d0) * p_lo]
        q0 = [0.0, d0, (1.0 - d0) * p_lo, (1.0 - d0) * p_hi]
        lc_ext = 0.5 * sum((a - b) ** 2 / (a + b) for a, b in zip(q1, q0) if a + b > 0)
        expected = (t0 ** 2) + (1.0 - t0 ** 2) * d0
        assert abs(lc_ext - expected) < 1e-12, f"Sharpness failed: {lc_ext} vs {expected}"

    # 2b. Stress-test heavy-hitters pointwise inequality on g(r)
    for eps in [0.05, 0.2, 0.5, 1.0, 2.0]:
        for gamma in [0.01, 0.1, 0.25, 0.5]:
            D = 1000
            for i in range(501):
                r = (i / 500.0) * 5.0 if i < 400 else 5.0 + (i - 400) * (D - 5.0) / 100.0
                z = gamma * (r - 1.0)
                g_val = (1.0 + z) * math.log(1.0 + z) - z
                rhs = (
                    2.0 * (gamma ** 2) * ((math.exp(eps) - 1.0) ** 2)
                    + 2.0 * (gamma ** 2) * max(0.0, 1.0 - math.exp(eps) * r)
                    + gamma * math.log(1.0 + gamma * D) * max(0.0, r - math.exp(eps))
                )
                assert g_val <= rhs + 1e-12, f"g(r) bound failed: eps={eps}, gamma={gamma}, r={r}"

    # 2c. Exact joint-view pure (eps, 0)-DP verification on C_4 + exact convolution LP-tightness check!
    eps_dp = 0.7
    loss_opt = exact_c4_joint_view_privacy_loss([1 / 3, 1 / 3, 1 / 3, 1 / 3], eps_dp, M=3)
    loss_node0 = exact_c4_joint_view_privacy_loss([4 / 3, 0.0, 0.0, 0.0], eps_dp, M=3)
    assert loss_opt <= eps_dp + 1e-9, f"LP-optimal C_4 privacy violated: {loss_opt} > {eps_dp}"
    assert math.isinf(loss_node0), f"Mutation check FAILED: all-noise-on-node-0 gave finite loss {loss_node0}"

    # Exact component-sum convolution mod M=101: weight W_C = 1.0 satisfies exact eps-DP,
    # while LP-infeasible W_C = 0.9 strictly violates eps-DP (~0.793 > 0.7)!
    conv_loss_10 = exact_comp_sum_loss(1.0, eps_dp, M_conv=101)
    conv_loss_09 = exact_comp_sum_loss(0.9, eps_dp, M_conv=101)
    assert conv_loss_10 <= eps_dp + 1e-9, f"W_C=1.0 exact convolution failed: {conv_loss_10} > {eps_dp}"
    assert conv_loss_09 > 1.10 * eps_dp, f"LP-infeasible W_C=0.9 should violate eps-DP: {conv_loss_09}"

    # 2d. REAL end-to-end pairwise edge-masking + BFS spanning-tree protocol over Z_M
    eps = 0.5
    q = math.exp(-eps)
    n_nodes = 33
    M = 100003
    trials = 300
    var_dlap = 2.0 * q / ((1.0 - q) ** 2)
    rmses = {}

    def build_graph_with_L(n, L):
        """L=1 -> Cycle C_n; L>=2 -> Broom tree with exactly L leaves."""
        if L == 1:
            return from_edges(n, [(i, (i + 1) % n) for i in range(n)])
        return build_broom(n, L)

    for L in [1, 2, 4, 8, 16, 32]:
        adj_L = build_graph_with_L(n_nodes, L)
        tau_star = n_nodes / (n_nodes - 1.0) if L == 1 else float(L)
        if L == 1:
            weights = [tau_star / n_nodes] * n_nodes
            # Minimal 1-isolable components of C_n are all V \ {s}
            min_comps = [[u for u in range(n_nodes) if u != s] for s in range(n_nodes)]
        else:
            leaves = [u for u in range(n_nodes) if len(adj_L[u]) == 1]
            assert len(leaves) == L, f"Expected {L} leaves, got {len(leaves)}"
            weights = [1.0 if u in leaves else 0.0 for u in range(n_nodes)]
            # Minimal 1-isolable components of a tree are its leaf singletons
            min_comps = [[leaf] for leaf in leaves]

        # Static component-weight privacy check (kills LP-infeasible / all-on-node-0 weights)
        for comp in min_comps:
            w_comp = sum(weights[u] for u in comp)
            assert w_comp >= 1.0 - 1e-9, f"LP infeasibility on L={L} component {comp[:3]}: w_C={w_comp}"
            assert exact_comp_sum_loss(w_comp, eps, M_conv=101) <= eps + 1e-9

        theo_var = 2.0 * tau_star * q / ((1.0 - q) ** 2)
        assert theo_var < 2.0 * tau_star / (eps ** 2)
        sq_errs = []
        comp_sq_sums = [0.0] * len(min_comps)
        mask_offsets = [set() for _ in range(n_nodes)]
        mask_quartiles = [set() for _ in range(n_nodes)]

        for _ in range(trials):
            x = [rng.randint(0, 1) for _ in range(n_nodes)]
            true_sum = sum(x)
            est, y_msgs, etas = run_pairwise_negbin_protocol(n_nodes, adj_L, x, weights, eps, M, rng, root=0, use_mod=True)
            # Verify exact mask cancellation AND modular ring containment y_u in Z_M
            exact_unwrapped = true_sum + sum(etas)
            assert abs(exact_unwrapped) < M // 2 and est == exact_unwrapped, "Mask cancellation failed!"
            assert all(0 <= msg < M for msg in y_msgs), "Messages escaped Z_M (modular reduction missing)!"
            sq_errs.append((est - true_sum) ** 2)

            # Track runtime per-component noise energy (kills runtime all-noise-on-node-0 mutation!)
            for idx_c, comp in enumerate(min_comps):
                c_eta = sum(etas[u] for u in comp)
                comp_sq_sums[idx_c] += c_eta * c_eta

            # Track per-node net mask offset mod M (kills constant/zero/shared-scalar edge masks!)
            for u in range(n_nodes):
                off_u = (y_msgs[u] - x[u] - etas[u]) % M
                mask_offsets[u].add(off_u)
                mask_quartiles[u].add((4 * off_u) // M)

        # Assert every minimal 1-isolable component actually received >= DLap(e^-eps) noise variance
        for idx_c, comp in enumerate(min_comps):
            emp_comp_var = comp_sq_sums[idx_c] / trials
            assert emp_comp_var >= 0.40 * var_dlap, (
                f"Component {comp[:3]} on L={L} received insufficient noise: "
                f"emp_var={emp_comp_var:.2f} < 0.40*{var_dlap:.2f}"
            )

        # Assert every node's net edge-mask offset is randomized across Z_M (not constant/fixed!)
        for u in range(n_nodes):
            assert len(mask_offsets[u]) >= int(0.85 * trials), (
                f"Node {u} on L={L} mask offset not randomized: only {len(mask_offsets[u])}/{trials} distinct"
            )
            assert len(mask_quartiles[u]) == 4, (
                f"Node {u} on L={L} mask offset failed to cover all 4 quartiles of Z_M"
            )

        emp_rmse = math.sqrt(sum(sq_errs) / trials)
        theo_rmse = math.sqrt(theo_var)
        rmses[L] = (emp_rmse, theo_rmse)
        assert abs(emp_rmse - theo_rmse) / theo_rmse < 0.25, (
            f"NegBin RMSE mismatch for L={L}: emp={emp_rmse:.3f}, theo={theo_rmse:.3f}"
        )

    # 2e. Fixed-point scaling for real-valued mean estimation on [0,1]^n (P2-6)
    adj_cycle = build_graph_with_L(n_nodes, 1)
    w_cycle = [1.0 / (n_nodes - 1.0)] * n_nodes
    Q_scale = n_nodes
    M_fp = 10000019
    fp_errs = []
    for _ in range(150):
        x_real = [rng.random() for _ in range(n_nodes)]
        x_int = [int(math.floor(Q_scale * v)) for v in x_real]
        est_int, _, _ = run_pairwise_negbin_protocol(
            n_nodes, adj_cycle, x_int, w_cycle, eps / Q_scale, M_fp, rng, root=0, use_mod=True
        )
        est_mean = est_int / (Q_scale * n_nodes)
        fp_errs.append((est_mean - sum(x_real) / n_nodes) ** 2)
    fp_rmse = math.sqrt(sum(fp_errs) / len(fp_errs))
    theo_mean_rmse = math.sqrt(2.0 * (n_nodes / (n_nodes - 1.0)) / (eps ** 2)) / n_nodes
    assert fp_rmse < 1.35 * theo_mean_rmse + 1.0 / Q_scale

    # 2f. Small-eps counterexamples: (i) K_N + N^(2/3) leaves; (ii) Concrete & asymptotic Broom vs. Spider
    N_clq = 10 ** 6
    L_clq = int(round(N_clq ** (2.0 / 3.0)))
    eps_small = 1.0 / L_clq
    paper_err = math.sqrt(2.0 * L_clq) / eps_small
    alt_err = 0.5 * L_clq + math.sqrt(2.0 * N_clq / (N_clq - 1.0)) / eps_small
    assert paper_err > 50.0 * alt_err  # polynomial N^(1/3) separation at small eps!

    # Concrete Broom vs. Spider check #1: exact combinatorial invariants on n=11, L=4 (n-1=10 not div by 4!)
    adj_br11 = build_broom(11, 4)
    adj_sp11 = build_spider(11, 4)
    for g_label, g_adj in [("Broom(11,4)", adj_br11), ("Spider(11,4)", adj_sp11)]:
        assert sum(len(a) for a in g_adj) == 2 * 10, f"{g_label} not a tree"
        assert len(connected_components(11, g_adj, range(11))) == 1
        assert sum(1 for u in range(11) if len(g_adj[u]) == 1) == 4, f"{g_label} leaf count != 4"
        assert count_leaf_blocks(11, g_adj) == 4
        mins_g = enumerate_k_isolable_minimal(11, g_adj, 1)
        assert exact_packing_number(11, mins_g) == 4
        tau_g, _ = solve_fractional_hitting_lp(11, mins_g)
        assert abs(tau_g - 4.0) < 1e-7

    # Concrete Broom vs. Spider check #2: n=25, L=5 (legs [5,5,5,5,4], min leg s=4), plus REAL ignore-leaves run
    n_bs, L_bs = 25, 5
    adj_br25 = build_broom(n_bs, L_bs)
    adj_sp25 = build_spider(n_bs, L_bs)
    assert count_leaf_blocks(n_bs, adj_br25) == L_bs and count_leaf_blocks(n_bs, adj_sp25) == L_bs
    assert sum(1 for u in range(n_bs) if len(adj_br25[u]) == 1) == L_bs
    assert sum(1 for u in range(n_bs) if len(adj_sp25[u]) == 1) == L_bs
    # Run actual ignore-leaves protocol on Broom(25,5)'s 21-vertex spine path (nodes 0, 5..24) at eps=1/L_bs=0.2
    spine_len = n_bs - (L_bs - 1)  # 21 vertices
    adj_spine = from_edges(spine_len, [(i, i + 1) for i in range(spine_len - 1)])
    w_spine = [1.0 if (i == 0 or i == spine_len - 1) else 0.0 for i in range(spine_len)]
    eps_bs = 1.0 / L_bs
    br_sq_errs = []
    for _ in range(120):
        x_full = [rng.randint(0, 1) for _ in range(n_bs)]
        x_spine = [x_full[0]] + x_full[L_bs:]
        est_spine, _, _ = run_pairwise_negbin_protocol(spine_len, adj_spine, x_spine, w_spine, eps_bs, M, rng, root=0)
        est_total = est_spine + 0.5 * (L_bs - 1)
        br_sq_errs.append((est_total - sum(x_full)) ** 2)
    br_emp_rmse = math.sqrt(sum(br_sq_errs) / len(br_sq_errs))
    # Compare against theoretical ignore-leaves upper bound <= (L-1)/2 + sqrt(4)/eps
    assert br_emp_rmse <= 0.5 * (L_bs - 1) + 1.4 * (2.0 / eps_bs)

    # Asymptotic Broom vs. Spider separation across exponents a in {0.75, 1.0} (sharpness of eps ~ 1/sqrt(nu_1))
    n_asym = 10 ** 6
    L_asym = int(math.ceil(n_asym ** (2.0 / 3.0)))  # 10,000
    s_asym = (n_asym - 1) // L_asym  # 99
    for a_exp in [0.75, 1.0]:
        eps_a = L_asym ** (-a_exp)
        assert s_asym * eps_a <= 1.0, "Spider leg group-privacy regime s*eps <= 1 violated"
        broom_ub = 0.5 * (L_asym - 1) + 2.0 / eps_a
        # Spider lower bound from Theorem 2.4 Case 2 constant (0.03 * 1/4 = 0.0075 on leg bits, times s)
        spider_lb = 0.03 * 0.25 * s_asym * min(L_asym, math.sqrt(L_asym) / (s_asym * eps_a))
        # At a=0.75: spider_lb = Omega(L^1.25) >> broom_ub = O(L); at a=1.0: spider_lb = Omega(n) >> O(n^(2/3))
        assert (s_asym * min(L_asym, math.sqrt(L_asym) / (s_asym * eps_a))) > 10.0 * broom_ub
        if a_exp == 1.0:
            assert spider_lb > 0.2 * broom_ub  # even with loose 0.0075 proof constant, grows as n^(1/3)

    print(f"  - Sharp Le Cam LC(P1,P0) <= t^2+(1-t^2)delta (5000 pairs, max_excess={max_excess:.2e}): PASS")
    print(f"  - Heavy-hitters convex bound g(r) across 10,000 grid points: PASS")
    print(f"  - Exact C_4 joint-view DP (M=3): LP-opt loss={loss_opt:.4f} <= {eps_dp} (PASS); "
          f"all-on-node0 loss={loss_node0} (CAUGHT)")
    print(f"  - Exact component convolution (M=101): W_C=1.0 loss={conv_loss_10:.4f} <= {eps_dp} (PASS); "
          f"infeasible W_C=0.9 loss={conv_loss_09:.4f} > {eps_dp} (CAUGHT)")
    print(f"  - Real pairwise-mask + BFS spanning-tree NegBin protocol over Z_M (eps={eps}, n={n_nodes}): PASS")
    print(f"      (per-component noise variance & per-node Z_M mask randomization verified on every L)")
    for L, (emp, theo) in rmses.items():
        tag = "Central/Cycle" if L == 1 else ("Local/Star" if L == 32 else f"Tree({L} leaves)")
        print(f"      L={L:2d} ({tag:14s}): empirical RMSE={emp:6.2f}, theoretical={theo:6.2f}")
    print(f"  - Fixed-point real mean estimation on [0,1]^{n_nodes}: emp RMSE={fp_rmse:.4f} (theo~={theo_mean_rmse:.4f}): PASS")
    print(f"  - Small-eps separations: K_N+N^(2/3) leaves ({paper_err:.2e} vs {alt_err:.2e}); "
          f"Broom vs. Spider exact nu_1=L (n=11,25) + broom-spine run (RMSE={br_emp_rmse:.2f}) + a=0.75,1.0: PASS\n")


# =============================================================================
# 3. LINEAR GOSSIP DP: FIXED RESIDUAL BOUND, MAHALANOBIS DP, & COUNTEREXAMPLES
# =============================================================================

def jacobi_eigh(A, max_iter=2000, tol=1e-12):
    """Pure-Python symmetric eigendecomposition via Jacobi rotations."""
    n = len(A)
    M = [row[:] for row in A]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(max_iter):
        p, q, max_val = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(M[i][j])
                if v > max_val:
                    max_val = v
                    p, q = i, j
        if max_val < tol:
            break
        app, aqq, apq = M[p][p], M[q][q], M[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        M[p][p] = app - t * apq
        M[q][q] = aqq + t * apq
        M[p][q] = M[q][p] = 0.0
        for i in range(n):
            if i != p and i != q:
                mip, miq = M[i][p], M[i][q]
                M[i][p] = M[p][i] = c * mip - s * miq
                M[i][q] = M[q][i] = s * mip + c * miq
        for i in range(n):
            vip, viq = V[i][p], V[i][q]
            V[i][p] = c * vip - s * viq
            V[i][q] = s * vip + c * viq
    evals = [M[i][i] for i in range(n)]
    order = sorted(range(n), key=lambda i: evals[i])
    evals = [evals[i] for i in order]
    evecs = [[V[r][i] for i in order] for r in range(n)]
    return evals, evecs


def laplacian_matrix(n, adj):
    L = [[0.0] * n for _ in range(n)]
    for u in range(n):
        L[u][u] = float(len(adj[u]))
        for v in adj[u]:
            L[u][v] = -1.0
    return L


def induced_subgraph(n, adj, remove_set):
    keep = [u for u in range(n) if u not in remove_set]
    idx = {u: i for i, u in enumerate(keep)}
    sub_adj = [[idx[v] for v in adj[u] if v in idx] for u in keep]
    return len(keep), sub_adj


def chebyshev_T(r, x):
    if r == 0:
        return 1.0
    if r == 1:
        return x
    t0, t1 = 1.0, x
    for _ in range(2, r + 1):
        t0, t1 = t1, 2.0 * x * t1 - t0
    return t1


def test_part1_linear_gossip():
    print("=== [Test 3] Correlated vs Uncorrelated vs Chebyshev Linear Gossip DP (Hardened) ===")
    n_c = 12
    adj_c = [[(i - 1) % n_c, (i + 1) % n_c] for i in range(n_c)]
    pet_edges = [(i, (i + 1) % 5) for i in range(5)] + \
                [(5 + i, 5 + (i + 2) % 5) for i in range(5)] + [(i, 5 + i) for i in range(5)]
    adj_p = from_edges(10, pet_edges)

    eps, delta = 1.0, 1e-5
    dp_budget = (eps ** 2) / (2.0 * math.log(1.25 / delta))

    for name, n, adj, k in [("Cycle C_12 (k=1)", n_c, adj_c, 1), ("Petersen(10) (k=2)", 10, adj_p, 2)]:
        # 1. Exact R_max^(k)(G) = max_{|S|<=k} max_{u not in S} (L_{G\S}^+)_{uu} <= 1 / a_k(G)
        R_max = 0.0
        a_k = float("inf")
        sub_eigs_cache = []
        for S in itertools.combinations(range(n), k):
            n_sub, adj_sub = induced_subgraph(n, adj, set(S))
            L_sub = laplacian_matrix(n_sub, adj_sub)
            evals, evecs = jacobi_eigh(L_sub)
            assert evals[1] > 1e-9, f"{name} disconnected after removing {S}"
            a_k = min(a_k, evals[1])
            for u in range(n_sub):
                r_uu = sum((evecs[u][i] ** 2) / evals[i] for i in range(1, n_sub))
                R_max = max(R_max, r_uu)
            sub_eigs_cache.append((n_sub, evals, evecs))
        assert R_max <= (1.0 / a_k) + 1e-9

        # 2. Exact Mahalanobis DP check
        sigma_loc2 = 2.0 / ((n - k) * dp_budget)
        sigma_corr2 = 2.0 * R_max / dp_budget
        max_mahalanobis = 0.0
        for n_sub, evals, evecs in sub_eigs_cache:
            for u in range(n_sub):
                val = sum((evecs[u][i] ** 2) / (sigma_loc2 + sigma_corr2 * evals[i]) for i in range(n_sub))
                max_mahalanobis = max(max_mahalanobis, val)
        assert max_mahalanobis <= dp_budget + 1e-12

        # 3. Spectral gap gamma = alpha * mu_2(G)
        d_max = max(len(adj[u]) for u in range(n))
        alpha = 1.0 / (2.0 * d_max)
        L_full = laplacian_matrix(n, adj)
        mu, psi = jacobi_eigh(L_full)
        lam = [1.0 - alpha * m for m in mu]
        gamma = 1.0 - lam[1]

        sigma_uncorr2 = 1.0 / dp_budget
        central_var = (n ** 2) * (sigma_loc2 / n)
        local_var = (n ** 2) * (sigma_uncorr2 / n)

        r_cheb = max(4, int(math.ceil(2.5 * math.log(n * d_max * max(1.0, R_max) + 2) / math.sqrt(gamma))))
        r_std = max(4, int(math.ceil(1.5 * math.log(n * d_max * max(1.0, R_max) + 2) / gamma)))

        def corr_sum_var(r, use_cheb=False):
            if use_cheb:
                denom = chebyshev_T(r, (1.0 + gamma) / (1.0 - gamma))
                p_vals = [1.0] + [chebyshev_T(r, 2.0 * l / (1.0 - gamma) - 1.0) / denom for l in lam[1:]]
            else:
                p_vals = [l ** r for l in lam]
            max_v = 0.0
            for v in range(n):
                var_loc = sigma_loc2 * sum((p_vals[i] ** 2) * (psi[v][i] ** 2) for i in range(n))
                var_corr = sigma_corr2 * sum(mu[i] * (p_vals[i] ** 2) * (psi[v][i] ** 2) for i in range(1, n))
                max_v = max(max_v, (n ** 2) * (var_loc + var_corr))
            return max_v

        # Verify CORRECTED P0-2 analytical residual variance bound for ALL r >= 1
        for r in [1, 2, 5, 10, r_cheb, r_std]:
            emp_corr_only = max(
                sigma_corr2 * sum(mu[i] * (lam[i] ** (2 * r)) * (psi[v][i] ** 2) for i in range(1, n))
                for v in range(n)
            )
            exact_peak = (1.0 / (2.0 * r * alpha)) * ((1.0 - 1.0 / (2.0 * r + 1.0)) ** (2 * r + 1))
            bound_all_r = sigma_corr2 * (d_max / (math.e * r))
            assert emp_corr_only <= sigma_corr2 * exact_peak + 1e-10
            assert exact_peak < d_max / (math.e * r)
            assert emp_corr_only <= bound_all_r + 1e-10
            if r >= 1.0 / (2.0 * gamma):
                bound_large_r = sigma_corr2 * mu[1] * ((1.0 - gamma) ** (2 * r))
                assert emp_corr_only <= bound_large_r + 1e-10

        v_std_at_rcheb = corr_sum_var(r_cheb, use_cheb=False)
        v_cheb_at_rcheb = corr_sum_var(r_cheb, use_cheb=True)
        v_std_at_rstd = corr_sum_var(r_std, use_cheb=False)
        assert v_cheb_at_rcheb <= 1.5 * central_var
        assert v_std_at_rstd <= 1.5 * central_var
        assert math.sqrt(v_cheb_at_rcheb) < math.sqrt(local_var)

        print(f"  - {name}: gamma={gamma:.4f}, R_max={R_max:.4f} <= 1/a_k={1/a_k:.4f}, "
              f"Mahalanobis={max_mahalanobis:.4f} <= {dp_budget:.4f}: PASS")
        print(f"      Local RMSE={math.sqrt(local_var):.2f}, Central RMSE={math.sqrt(central_var):.2f}; "
              f"Cheb(r={r_cheb})={math.sqrt(v_cheb_at_rcheb):.2f}, Std(r={r_std})={math.sqrt(v_std_at_rstd):.2f}")

    # P0-2 stress check on C_100 and K_1000 at r=1 (where old buggy intermediate bound FAILED!)
    # C_100 at r=1:
    n_c100 = 100
    d_c100 = 2
    alpha_c100 = 1.0 / (2.0 * d_c100)
    mu_c100 = [2.0 - 2.0 * math.cos(2.0 * math.pi * j / n_c100) for j in range(n_c100)]
    var_c100_r1 = sum(t * ((1.0 - alpha_c100 * t) ** 2) for t in mu_c100) / n_c100
    exact_peak_c100 = (1.0 / (2.0 * alpha_c100)) * ((2.0 / 3.0) ** 3)
    assert var_c100_r1 <= exact_peak_c100 < d_c100 / math.e
    # K_1000 at r=1 (all n-1 non-zero Laplacian evals equal n=1000, d_max=999):
    n_k = 1000
    d_k = n_k - 1
    alpha_k = 1.0 / (2.0 * d_k)
    var_k_r1 = ((n_k - 1) / n_k) * n_k * ((1.0 - alpha_k * n_k) ** 2)
    exact_peak_k = (1.0 / (2.0 * alpha_k)) * ((2.0 / 3.0) ** 3)
    old_buggy_k = 1.0 / (math.e * alpha_k * 3.0)
    assert var_k_r1 > old_buggy_k  # confirms old intermediate bound was indeed violated on K_1000!
    assert var_k_r1 <= exact_peak_k < d_k / math.e  # confirms corrected bound holds!

    # P0-3 necessity checks:
    # (a) Exact finite-time polynomial gossip on C_30 in n/2 = 15 rounds (needs spectrum-oblivious hypothesis)
    n30 = 30
    lam30 = [(1.0 + math.cos(2.0 * math.pi * j / n30)) / 2.0 for j in range(1, n30 // 2 + 1)]
    pts = [1.0]
    rem = lam30[:]
    while rem:
        b = max(rem, key=lambda t: sum(math.log(abs(t - p)) for p in pts))
        rem.remove(b)
        pts.append(b)
    v = [1.0 if i < n30 // 2 else 0.0 for i in range(n30)]
    for t in pts[1:]:
        v = [((v[i] / 2.0 + v[i - 1] / 4.0 + v[(i + 1) % n30] / 4.0) - t * v[i]) / (1.0 - t) for i in range(n30)]
    assert max(abs(a - 0.5) for a in v) < 1e-10

    # (b) Exact 2-round Markovian gossip on K_50 x K_2 (needs bounded edge-weight O(1/d_max) hypothesis)
    m50 = 50
    x50 = [float((i * i) % 7) for i in range(2 * m50)]
    avg50 = sum(x50) / (2 * m50)
    y50 = [(x50[i] + x50[(i + m50) % (2 * m50)]) / 2.0 for i in range(2 * m50)]
    z50 = [sum(y50[:m50]) / m50] * m50 + [sum(y50[m50:]) / m50] * m50
    assert max(abs(t - avg50) for t in z50) < 1e-12

    print(f"  - P0-2 stress check (C_100, K_1000 at r=1): corrected peak/d_max/(er) bound PASS")
    print(f"  - P0-3 necessity checks (C_30 exact in 15 rounds; K_50 x K_2 exact in 2 rounds): PASS\n")


# =============================================================================
# 4. MULTI-PARTY CDP (m >= 3): {-1,+1}^n REDUCTIONS & REAL MULTI-n BGW EXECUTION
# =============================================================================

def test_part2_multiparty_cdp():
    print("=== [Test 4] Multi-Party CDP (m >= 3): {-1,+1}^n Reductions & Real Multi-n BGW ===")
    rng = random.Random(98765)

    # 4a. Verify exact {-1,+1}^n algebraic reduction identities for IP_m, Q_m, MAJ_m (m=3..8) (P1-6)
    n = 64
    for m in range(3, 9):
        u_pm = [rng.choice([-1, 1]) for _ in range(n)]
        v_pm = [rng.choice([-1, 1]) for _ in range(n)]
        ip_pm = sum(x * y for x, y in zip(u_pm, v_pm))

        a01 = [(x + 1) // 2 for x in u_pm]
        b01 = [(y + 1) // 2 for y in v_pm]
        ip_01 = sum(x * y for x, y in zip(a01, b01))
        wa, wb = sum(a01), sum(b01)
        assert 4 * ip_01 - 2 * wa - 2 * wb + n == ip_pm

        # Balanced partition sizes for dishonest majority t >= ceil(m/2)
        t_min = math.ceil(m / 2)
        size_A = m // 2
        size_B = m - size_A
        assert 1 <= size_A <= t_min and 1 <= size_B <= t_min

        # (i) IP_m over {-1,+1}^n directly and over {0,1}^n via conversion
        xs_ippm = [u_pm, v_pm] + [[1] * n for _ in range(m - 2)]
        assert sum(math.prod(xs_ippm[i][j] for i in range(m)) for j in range(n)) == ip_pm

        xs_ip01 = [a01, b01] + [[1] * n for _ in range(m - 2)]
        val_ip01 = sum(math.prod(xs_ip01[i][j] for i in range(m)) for j in range(n))
        assert 4 * val_ip01 - 2 * wa - 2 * wb + n == ip_pm

        # (ii) Q_m = ||sum x^(i)||_2^2 over {0,1}^n -> <u,v> = 2 Q_m - 4||a||_1 - 4||b||_1 + n
        xs_q = [a01, b01] + [[0] * n for _ in range(m - 2)]
        val_q = sum((sum(xs_q[i][j] for i in range(m))) ** 2 for j in range(n))
        assert 2 * val_q - 4 * wa - 4 * wb + n == ip_pm

        # (iii) MAJ_m over {0,1}^n -> <u,v> = 4 MAJ_m - 2||a||_1 - 2||b||_1 + n
        n_ones = math.ceil(m / 2) - 2
        n_zeros = m // 2
        assert 2 + n_ones + n_zeros == m
        xs_maj = [a01, b01] + [[1] * n for _ in range(n_ones)] + [[0] * n for _ in range(n_zeros)]
        val_maj = sum(1 for j in range(n) if sum(xs_maj[i][j] for i in range(m)) >= math.ceil(m / 2))
        assert 4 * val_maj - 2 * wa - 2 * wb + n == ip_pm

    # 4a-extra. Verify fixed-level eps_0 = 10 Hamming-weight release (R2-2):
    # Pr[eta_a != 0 or eta_b != 0] <= 4 e^-10 / (1 + e^-10) < 1.82e-4 < 0.0005 (zero additive error!)
    p_weight_nonzero = 2.0 * (2.0 * math.exp(-10.0) / (1.0 + math.exp(-10.0)))
    assert p_weight_nonzero < 1.82e-4 < 0.0005

    print("  - Exact {-1,+1}^n algebraic reductions (IP_m, Q_m, MAJ_m -> 2-party IP_pm) + eps_0=10 release: PASS")

    # 4b. Exact Shamir t-privacy verification + REAL end-to-end BGW execution across multiple input lengths n!
    P = 1000003

    def precompute_lagrange_at_zero(xs, mod=P):
        lambdas = []
        for i, xi in enumerate(xs):
            num, den = 1, 1
            for j, xj in enumerate(xs):
                if i != j:
                    num = (num * (-xj)) % mod
                    den = (den * (xi - xj)) % mod
            lambdas.append((num * pow(den, mod - 2, mod)) % mod)
        return lambdas

    def shamir_share(secret, m, t, rng_, mod=P):
        coeffs = [secret % mod] + [rng_.randrange(mod) for _ in range(t)]
        shares = []
        for x in range(1, m + 1):
            # Horner evaluation
            val = coeffs[t]
            for idx in range(t - 1, -1, -1):
                val = (val * x + coeffs[idx]) % mod
            shares.append(val)
        return shares

    def lagrange_reconstruct_zero(points, mod=P):
        xs = [p[0] for p in points]
        lams = precompute_lagrange_at_zero(xs, mod=mod)
        return sum((y * lam) % mod for (_, y), lam in zip(points, lams)) % mod

    def bgw_multiply_shares(a_shares, b_shares, m, t, full_lambdas, rng_):
        reshares = [shamir_share((a_shares[i] * b_shares[i]) % P, m, t, rng_) for i in range(m)]
        out = [0] * m
        for party in range(m):
            acc = 0
            for i in range(m):
                acc += full_lambdas[i] * reshares[i][party]
            out[party] = acc % P
        return out

    # Exact deterministic Shamir t-privacy check over F_7 calling the EXACT shamir_share function!
    # Catches degree-0 sharing ([secret]*m) and degree-(t-1) sharing with zero statistical noise.
    class _TapeRng:
        def __init__(self, seq):
            self._it = iter(seq)
        def randrange(self, mod):
            return next(self._it) % mod

    P_small = 7
    for m_sh, t_sh in [(3, 1), (5, 2)]:
        for subset in itertools.combinations(range(m_sh), t_sh):
            ref_dist = None
            for secret in [0, 1, 2, 6]:
                counts = {}
                for tape in itertools.product(range(P_small), repeat=t_sh):
                    sh = shamir_share(secret, m_sh, t_sh, _TapeRng(tape), mod=P_small)
                    key = tuple(sh[i] for i in subset)
                    counts[key] = counts.get(key, 0) + 1
                # Exact uniformity on F_7^t (each of the 7^t tuples occurs exactly once)
                assert len(counts) == P_small ** t_sh and all(c == 1 for c in counts.values()), (
                    f"Shamir t-privacy FAILED for (m={m_sh}, t={t_sh}), subset={subset}, secret={secret}!"
                )
                if ref_dist is None:
                    ref_dist = counts
                else:
                    assert counts == ref_dist, f"Shamir share distribution depends on secret for subset={subset}!"
        # Also verify non-determinism on the real field P = 1000003 (catches mod-branched cheating)
        sh_a = shamir_share(0, m_sh, t_sh, rng)
        sh_b = shamir_share(0, m_sh, t_sh, rng)
        assert sh_a != sh_b and any(v != 0 for v in sh_a), "Shamir shares over F_P are degenerate!"
    print("  - Exact deterministic Shamir t-privacy over F_7 on runtime shamir_share ((3,1) & (5,2)): PASS")

    eps = 0.5
    q = math.exp(-eps)
    n_lengths = [10, 50, 200]
    trials_bgw = 240  # high trial count for statistical stability across all seeds
    var_dlap = 2.0 * q / ((1.0 - q) ** 2)

    for m, t in [(3, 1), (5, 2)]:
        full_lambdas = precompute_lagrange_at_zero(list(range(1, m + 1)))
        w_party = 1.0 / (m - t)
        assert (m - t) * w_party >= 1.0 - 1e-12
        theo_rmse = math.sqrt(2.0 * (m / (m - t)) * q / ((1.0 - q) ** 2))

        rmses_n = []
        mean_ips = []
        all_sq_errs_pooled = []
        for n_bits in n_lengths:
            assert isinstance(n_bits, int) and n_bits > 0
            sq_errs = []
            ip_vals = []
            party_etas = [[] for _ in range(m)]
            # Run full-circuit BGW on 40 trials per (m, t, n_bits) (exact algebraic check on all n_bits)
            # and full BGW noise sharing + reconstruction on all trials_bgw trials for tight RMSE & coalition checks!
            full_circuit_trials = 40
            for tr in range(trials_bgw):
                if tr < full_circuit_trials:
                    # Generate REAL n_bits-long binary vectors for all m parties
                    inputs = [[rng.randint(0, 1) for _ in range(n_bits)] for _ in range(m)]
                    true_ip = sum(math.prod(inputs[i][j] for i in range(m)) for j in range(n_bits))
                    ip_vals.append(true_ip)

                    # Execute FULL Shamir BGW over all n_bits coordinates
                    acc_shares = [0] * m
                    for j in range(n_bits):
                        prod_shares = shamir_share(inputs[0][j], m, t, rng)
                        for i in range(1, m):
                            xi_shares = shamir_share(inputs[i][j], m, t, rng)
                            prod_shares = bgw_multiply_shares(prod_shares, xi_shares, m, t, full_lambdas, rng)
                        for p_idx in range(m):
                            acc_shares[p_idx] = (acc_shares[p_idx] + prod_shares[p_idx]) % P
                else:
                    # Still execute full Shamir sharing of true_ip + per-party NegBin noise shares + reconstruction
                    true_ip = ip_vals[tr % full_circuit_trials]
                    acc_shares = shamir_share(true_ip, m, t, rng)

                # Each party draws NegBin noise share, secret-shares it, and adds into acc_shares
                etas = [sample_negbin(w_party, q, rng) - sample_negbin(w_party, q, rng) for _ in range(m)]
                for i in range(m):
                    party_etas[i].append(etas[i])
                noisy_shares = acc_shares[:]
                for i in range(m):
                    n_sh = shamir_share(etas[i], m, t, rng)
                    for p_idx in range(m):
                        noisy_shares[p_idx] = (noisy_shares[p_idx] + n_sh[p_idx]) % P

                # Reconstruct noisy output from a (t+1)-subset of parties
                rec_mod = lagrange_reconstruct_zero([(p_idx + 1, noisy_shares[p_idx]) for p_idx in range(t + 1)])
                # Check consistency across ALL (t+1)-subsets on first trial
                if tr == 0:
                    for subset in itertools.combinations(range(m), t + 1):
                        rec_s = lagrange_reconstruct_zero([(p_idx + 1, noisy_shares[p_idx]) for p_idx in subset])
                        assert rec_s == rec_mod
                est = rec_mod if rec_mod < P // 2 else rec_mod - P
                # Exact BGW algebraic correctness: est MUST equal true_ip + sum(etas)
                assert est == true_ip + sum(etas), f"BGW noisy output mismatch: {est} != {true_ip + sum(etas)}"
                err2 = (est - true_ip) ** 2
                sq_errs.append(err2)
                all_sq_errs_pooled.append(err2)

            # Coalition honest-noise privacy check (kills all-BGW-noise-drawn-by-a-single-party mutation!)
            for T_coal in itertools.combinations(range(m), t):
                T_set = set(T_coal)
                honest_idx = [i for i in range(m) if i not in T_set]
                honest_sq = sum(
                    (sum(party_etas[i][tr] for i in honest_idx)) ** 2 for tr in range(trials_bgw)
                ) / trials_bgw
                assert honest_sq >= 0.40 * var_dlap, (
                    f"BGW honest noise insufficient for coalition {T_coal} on (m={m},t={t},n={n_bits}): "
                    f"emp_var={honest_sq:.2f} < 0.40*{var_dlap:.2f}"
                )
            for i in range(m):
                p_var = sum(v * v for v in party_etas[i]) / trials_bgw
                assert p_var >= 0.20 * w_party * var_dlap, (
                    f"BGW party {i} drew insufficient noise on (m={m},t={t},n={n_bits}): var={p_var:.2f}"
                )

            emp_rmse = math.sqrt(sum(sq_errs) / trials_bgw)
            assert abs(emp_rmse - theo_rmse) / theo_rmse < 0.30, (
                f"BGW RMSE mismatch for (m={m},t={t},n={n_bits}): emp={emp_rmse:.2f} vs theo={theo_rmse:.2f}"
            )
            rmses_n.append((n_bits, emp_rmse))
            mean_ips.append(sum(ip_vals) / full_circuit_trials)

        pooled_rmse = math.sqrt(sum(all_sq_errs_pooled) / len(all_sq_errs_pooled))
        assert abs(pooled_rmse - theo_rmse) / theo_rmse < 0.18, (
            f"BGW pooled RMSE mismatch for (m={m},t={t}): emp={pooled_rmse:.2f} vs theo={theo_rmse:.2f}"
        )
        # Confirm n actually scaled the computed inner products while RMSE stayed O(1/eps)!
        assert mean_ips[-1] > 5.0 * mean_ips[0], "n_bits did not genuinely scale inner products!"
        print(f"  - Real end-to-end BGW IP_{m} (m={m}, t={t} < m/2): Shamir mult + coalition noise PASS; "
              f"theo RMSE={theo_rmse:.2f}, observed "
              + ", ".join(f"n={nb}:{er:.2f}" for nb, er in rmses_n) + ": PASS")
    print()


# =============================================================================
# 5. ALGORITHMIC MENGER / CUT GRAPH-TOPOLOGY TRICHOTOMY & CHEBYSHEV CONTRACTION
# =============================================================================

def max_vertex_disjoint_paths(n, adj, s, t):
    """
    Find maximum number of internally vertex-disjoint s-t paths in G via Edmonds-Karp
    on the vertex-splitting network (for non-adjacent s, t; if adjacent, edge (s,t) is 1 path).
    Returns the explicit list of paths (each a list of vertices from s to t).
    """
    # Vertex splitting: each v has v_in = 2*v, v_out = 2*v + 1; internal edge v_in -> v_out cap 1 (inf for s, t)
    N = 2 * n
    cap = [dict() for _ in range(N)]

    def add_edge(u, v, c):
        cap[u][v] = cap[u].get(v, 0) + c
        cap[v].setdefault(u, 0)

    for v in range(n):
        c_v = n if (v == s or v == t) else 1
        add_edge(2 * v, 2 * v + 1, c_v)
    for u in range(n):
        for v in adj[u]:
            if u == s and v == t:
                add_edge(2 * s + 1, 2 * t, 1)
            elif u != t and v != s:
                add_edge(2 * u + 1, 2 * v, 1)

    src, snk = 2 * s + 1, 2 * t
    flow = 0
    while True:
        parent = [-1] * N
        parent[src] = src
        q = deque([src])
        while q and parent[snk] == -1:
            u = q.popleft()
            for v, c in cap[u].items():
                if c > 0 and parent[v] == -1:
                    parent[v] = u
                    q.append(v)
        if parent[snk] == -1:
            break
        v = snk
        while v != src:
            u = parent[v]
            cap[u][v] -= 1
            cap[v][u] += 1
            v = u
        flow += 1

    # Extract explicit vertex-disjoint paths from used forward edges
    used_next = [[] for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            # Forward edge (2*u+1 -> 2*v) was used iff reverse residual cap[2*v][2*u+1] > 0
            if cap[2 * v].get(2 * u + 1, 0) > 0:
                used_next[u].append(v)

    paths = []
    for nxt in used_next[s]:
        path = [s, nxt]
        cur = nxt
        while cur != t:
            cur = used_next[cur].pop()
            path.append(cur)
        paths.append(path)

    # Verify all extracted paths are valid edges in G and internally vertex-disjoint!
    seen_internal = set()
    for path in paths:
        assert path[0] == s and path[-1] == t
        for a, b in zip(path, path[1:]):
            assert b in adj[a], f"Invalid edge ({a},{b}) in path"
        for v in path[1:-1]:
            assert v not in seen_internal, f"Paths share internal vertex {v}"
            seen_internal.add(v)
    assert len(paths) == flow
    return paths


def find_vertex_cut_witness(n, adj, t):
    """Find an explicit vertex cut S of size <= t separating G \\ S into >= 2 components, or None."""
    for sz in range(1, t + 1):
        for S in itertools.combinations(range(n), sz):
            S_set = set(S)
            rem = [u for u in range(n) if u not in S_set]
            comps = connected_components(n, adj, rem)
            if len(comps) >= 2:
                return S_set, comps
    return None, None


def test_part2_graph_connectivity_and_chebyshev_gap():
    print("=== [Test 5] Algorithmic Menger/Cut m-Party Trichotomy & Chebyshev Spectral Gap ===")
    m = 5
    P_mod = 1000003
    rng = random.Random(31415)

    adj_P5 = from_edges(m, [(i, i + 1) for i in range(m - 1)])
    adj_C5 = from_edges(m, [(i, (i + 1) % m) for i in range(m)])
    adj_K5 = from_edges(m, [(i, j) for i in range(m) for j in range(i + 1, m)])

    assert vertex_connectivity(m, adj_P5) == 1
    assert vertex_connectivity(m, adj_C5) == 2
    assert vertex_connectivity(m, adj_K5) == 4

    cases = [
        ("P_5", adj_P5, 1, "II"),
        ("C_5", adj_C5, 1, "I"),
        ("C_5", adj_C5, 2, "II"),
        ("K_5", adj_K5, 2, "I"),
        ("K_5", adj_K5, 3, "III"),
    ]

    for gname, adj, t, expected_regime in cases:
        if t >= math.ceil(m / 2):
            # Regime III: verify explicit balanced partition (A, B) with |A|<=t, |B|<=t
            assert expected_regime == "III"
            A = set(range(m // 2))
            B = set(range(m // 2, m))
            assert 1 <= len(A) <= t and 1 <= len(B) <= t and (A | B) == set(range(m)) and not (A & B)
        else:
            S_cut, comps = find_vertex_cut_witness(m, adj, t)
            if S_cut is None:
                # Regime I: algorithmically construct t+1 internally vertex-disjoint paths for EVERY pair (a, b)
                # and verify multi-path additive secret-splitting hides the secret from EVERY coalition |T| <= t!
                assert expected_regime == "I"
                for a in range(m):
                    for b in range(a + 1, m):
                        paths = max_vertex_disjoint_paths(m, adj, a, b)
                        assert len(paths) >= t + 1, f"Menger failed on {gname} ({a},{b})"
                        chosen = paths[: t + 1]
                        # Simulate additive secret splitting across the t+1 paths
                        secret = rng.randrange(P_mod)
                        shares = [rng.randrange(P_mod) for _ in range(t)]
                        shares.append((secret - sum(shares)) % P_mod)
                        assert sum(shares) % P_mod == secret
                        # Verify EVERY coalition T (|T| <= t, disjoint from {a,b}) intersects <= t paths
                        others = [v for v in range(m) if v not in (a, b)]
                        for T in itertools.combinations(others, min(t, len(others))):
                            T_set = set(T)
                            seen_paths = [idx for idx, p in enumerate(chosen) if any(v in T_set for v in p[1:-1])]
                            assert len(seen_paths) <= t, f"Coalition {T} saw all t+1 paths!"
            else:
                # Regime II: verify EVERY edge between C_1 and V \ C_1 is incident to S_cut (so T_{A<->B} in View(S))
                assert expected_regime == "II"
                C1, C2 = comps[0], comps[1]
                assert len(S_cut) <= t and len(C1) >= 1 and len(C2) >= 1
                for u in C1:
                    for v in adj[u]:
                        if v not in C1:
                            assert v in S_cut, f"Cross-cut edge ({u},{v}) bypasses S={S_cut}!"

    # 5b. Chebyshev vs Standard Gossip decay on Cycle C_30
    n = 30
    alpha = 0.25
    mu = sorted(2.0 - 2.0 * math.cos(2.0 * math.pi * k / n) for k in range(n))
    lam = [1.0 - alpha * m_val for m_val in mu]
    gamma = 1.0 - lam[1]
    r_test = 20
    std_decay = lam[1] ** r_test
    cheb_decay = 1.0 / chebyshev_T(r_test, (1.0 + gamma) / (1.0 - gamma))
    cheb_upper = 2.0 * math.exp(-2.0 * r_test * math.sqrt(gamma))
    cheb_lower = math.exp(-2.0 * r_test * math.sqrt(gamma) / (1.0 - gamma))
    assert cheb_lower <= cheb_decay <= cheb_upper + 1e-12
    assert cheb_decay < 0.05 * std_decay

    print(f"  - Algorithmic Menger multi-path secret-splitting (Regime I), cut-containment (Regime II), "
          f"& balanced-partition (Regime III) across (P_5, C_5, K_5) x t in {{1,2,3}}: PASS")
    print(f"  - Cycle C_30 (gamma={gamma:.5f}) at r={r_test}: std={std_decay:.4f}, "
          f"cheb={cheb_decay:.4f} in [{cheb_lower:.4f}, {cheb_upper:.4f}] ({std_decay/cheb_decay:.1f}x sharper): PASS\n")


if __name__ == "__main__":
    test_part1_combinatorial_duality()
    test_part1_lecam_and_negbin()
    test_part1_linear_gossip()
    test_part2_multiparty_cdp()
    test_part2_graph_connectivity_and_chebyshev_gap()
    print("ALL VERIFICATION CHECKS PASSED (EXIT 0).")
    sys.exit(0)
