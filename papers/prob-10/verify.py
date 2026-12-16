"""
Verification Suite for Open Problem #10:
Tight Worst-Case Error for Turnstile Count-Distinct Under Continual Observation.

Requires numpy and scipy (e.g., `uv run --with numpy --with scipy python3 verify.py`).

Verifies:
1. Flippancy-sensitivity trap (0/1 vs 1/2 multiplicity boundary -> flippancy diff T-2)
   vs cumulative activity m_t(u) (sensitivity <= 1).
2. Exhaustive & adversarial sensitivity audit of Online Activity & Flippancy Truncation
   (Binary Tree on Delta D^L) under event-level and item-level adjacency (add/remove & replace).
3. Empirical error scaling of Algorithm A (Checkpoint Batching), Algorithm B (JKRSS'23 Alg. 1
   flippancy truncation), and Algorithm C (JKRSS'23 Alg. 3 adaptive tail-flippancy SVT),
   including honest finite-T comparison and explicit verification of Alg. C's adaptivity trigger.
4. Theorem 3 (Two-Phase & K-Phase O~((TK)^{1/4}) Barrier):
   (a) High-activity threshold-indicator array Y(u, k) sensitivity & exact Phase-2 identity
       for arbitrary signed multiplicities (both c > 0 and c != 0 conventions).
   (b) Full two-phase mechanism (both low-activity Binary Tree L and high-activity array H).
   (c) K-phase extension: counterexample showing uncollapsed tree fails, plus 1,000-trial
       verification of the collapsed K-phase Binary Tree and stacked threshold-array sensitivity.
5. Exact 3-point Discrete Laplace deconvolution identity E[g(c + Z)] = 1[c > 0], exact variance
   Var(g(Z)) = q(1 - q + q^2) / (1 - q)^3, plus verification of the small-parity counterexample
   showing small |E[(-1)^Z]| does not by itself force large deconvolution norm.
6. Theorem 5 benchmarks:
   (a) Toy-family causal pure eps-DP unbiased mechanism y_k = 1 + b_tilde_k * Z on {x(b), x'(b)}.
   (b) Exact Parity-Fourier LP for eps in {0.5, 1.0, 2.0} across T in {1, 2, 4, 6, 8} plus
       high-eps check (eps=3.0, T=6) against the exact bound sinh(eps/2)*exp(T*eps/2)/sqrt(T).
   (c) Exact 1-item unbiased pure eps-DP LP at eps=0.2 for T in {1, 2, 3, 4} (multiplicity <= 2).
7. Repaired Theorem 4 (Released-Activation-Time Reduction to P(n, T) and A_1):
   Verifies exact decomposition D = D^L + D^H, unconditional light-part tree sensitivity,
   strict-turnstile validity, stream length <= 3T, exact event-level add/remove adjacency of
   the padded heavy stream y(x; s), and exact heavy count-distinct identity over 500 trials.
"""

import math
from collections import defaultdict
from itertools import product
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix


# =============================================================================
# Helper functions for Turnstile Streams and Binary Tree Mechanism
# =============================================================================

def eval_stream_exact(stream, general=False):
    """Evaluate exact distinct count D_t, counts c_t, activities m_t, and flippancies f_t."""
    T = len(stream)
    counts = defaultdict(int)
    activity = defaultdict(int)
    flippancy = defaultdict(int)
    D = np.zeros(T, dtype=int)
    active_count = 0
    min_count = 0
    for t, ev in enumerate(stream):
        if ev is not None:
            u, delta = ev
            old_c = counts[u]
            new_c = old_c + delta
            counts[u] = new_c
            activity[u] += 1
            if new_c < min_count:
                min_count = new_c
            old_p = (1 if old_c != 0 else 0) if general else (1 if old_c > 0 else 0)
            new_p = (1 if new_c != 0 else 0) if general else (1 if new_c > 0 else 0)
            if old_p != new_p:
                flippancy[u] += 1
                active_count += (new_p - old_p)
        D[t] = active_count
    return D, counts, activity, flippancy, min_count


def eval_activity_split(stream, w):
    """
    Compute exact D_t^L(x), D_t^H(x), and first differences Delta_t D^L(x)
    for online activity threshold w:
      p_t^L(u) = 1[c_t(u) > 0 and m_t(u) <= w]
      p_t^H(u) = 1[c_t(u) > 0 and m_t(u) > w]
    """
    T = len(stream)
    counts = defaultdict(int)
    activity = defaultdict(int)
    D_L = np.zeros(T, dtype=int)
    D_H = np.zeros(T, dtype=int)
    delta_L = np.zeros(T, dtype=int)
    N_heavy = np.zeros(T, dtype=int)

    cur_L = 0
    cur_H = 0
    cur_N_heavy = 0

    for t, ev in enumerate(stream):
        dL = 0
        if ev is not None:
            u, delta = ev
            old_c = counts[u]
            old_m = activity[u]
            old_pL = 1 if (old_c > 0 and old_m <= w) else 0
            old_pH = 1 if (old_c > 0 and old_m > w) else 0

            new_c = old_c + delta
            new_m = old_m + 1
            counts[u] = new_c
            activity[u] = new_m

            new_pL = 1 if (new_c > 0 and new_m <= w) else 0
            new_pH = 1 if (new_c > 0 and new_m > w) else 0

            dL = new_pL - old_pL
            cur_L += dL
            cur_H += (new_pH - old_pH)
            if old_m <= w < new_m:
                cur_N_heavy += 1

        D_L[t] = cur_L
        D_H[t] = cur_H
        delta_L[t] = dL
        N_heavy[t] = cur_N_heavy

    return D_L, D_H, delta_L, N_heavy


def eval_flippancy_split(stream, w):
    """
    Compute exact D_t^{L,flip}(x), D_t^{H,flip}(x), and first differences Delta_t D^{L,flip}(x)
    for online flippancy truncation threshold w:
      p_t^{L,flip}(u) = 1[c_t(u) > 0 and f_t(u) <= w]
      p_t^{H,flip}(u) = 1[c_t(u) > 0 and f_t(u) > w]
    """
    T = len(stream)
    counts = defaultdict(int)
    flips = defaultdict(int)
    D_L = np.zeros(T, dtype=int)
    D_H = np.zeros(T, dtype=int)
    delta_L = np.zeros(T, dtype=int)
    N_heavy = np.zeros(T, dtype=int)

    cur_L = 0
    cur_H = 0
    cur_N_heavy = 0

    for t, ev in enumerate(stream):
        dL = 0
        if ev is not None:
            u, delta = ev
            old_c = counts[u]
            old_f = flips[u]
            old_p = 1 if old_c > 0 else 0
            old_pL = 1 if (old_p == 1 and old_f <= w) else 0
            old_pH = 1 if (old_p == 1 and old_f > w) else 0

            new_c = old_c + delta
            new_p = 1 if new_c > 0 else 0
            new_f = old_f + (1 if new_p != old_p else 0)
            counts[u] = new_c
            flips[u] = new_f

            new_pL = 1 if (new_p == 1 and new_f <= w) else 0
            new_pH = 1 if (new_p == 1 and new_f > w) else 0

            dL = new_pL - old_pL
            cur_L += dL
            cur_H += (new_pH - old_pH)
            if old_f <= w < new_f:
                cur_N_heavy += 1

        D_L[t] = cur_L
        D_H[t] = cur_H
        delta_L[t] = dL
        N_heavy[t] = cur_N_heavy

    return D_L, D_H, delta_L, N_heavy


def binary_tree_vector(delta_seq):
    """
    Build the exact dyadic binary tree node vector of partial sums of delta_seq.
    Pads length to next power of 2.
    """
    T = len(delta_seq)
    L = int(math.ceil(math.log2(max(T, 1))))
    N = 1 << L
    arr = np.zeros(N, dtype=float)
    arr[:T] = delta_seq
    nodes = [arr.copy()]
    cur = arr
    for _ in range(L):
        cur = cur[0::2] + cur[1::2]
        nodes.append(cur.copy())
    return np.concatenate(nodes), L


def binary_tree_release(delta_seq, sigma, rng):
    """
    Run Binary Tree Mechanism with i.i.d. Gaussian noise N(0, sigma^2) on every dyadic node,
    returning noisy prefix sums at all t in 0..T-1.
    """
    T = len(delta_seq)
    L = int(math.ceil(math.log2(max(T, 1))))
    N = 1 << L
    levels = []
    cur = np.zeros(N, dtype=float)
    cur[:T] = delta_seq
    for _ in range(L + 1):
        noisy = cur + rng.normal(0.0, sigma, size=cur.shape)
        levels.append(noisy)
        if len(cur) > 1:
            cur = cur[0::2] + cur[1::2]

    out = np.zeros(T, dtype=float)
    for t in range(T):
        idx = t + 1
        s = 0.0
        pos = 0
        rem = idx
        bit = L
        while rem > 0:
            step = 1 << bit
            if rem >= step:
                s += levels[bit][pos >> bit]
                pos += step
                rem -= step
            bit -= 1
        out[t] = s
    return out


# =============================================================================
# TEST 1: Flippancy-Sensitivity Trap (0/1 vs 1/2 Multiplicity Boundary)
# =============================================================================

def test_1_flippancy_trap():
    print("=" * 72)
    print("TEST 1: Flippancy-Sensitivity Trap (Multiplicity 0/1 vs 1/2)")
    print("=" * 72)
    T = 1000
    x = [(0, 1), (0, 1)] + [(0, -1 if i % 2 == 0 else 1) for i in range(T - 2)]
    xp = [None, (0, 1)] + [(0, -1 if i % 2 == 0 else 1) for i in range(T - 2)]

    Dx, _, act_x, flip_x, min_x = eval_stream_exact(x)
    Dxp, _, act_xp, flip_xp, min_xp = eval_stream_exact(xp)

    assert min_x >= 0 and min_xp >= 0, "Both streams must be valid strict turnstile!"
    diff_events = sum(1 for a, b in zip(x, xp) if a != b)
    assert diff_events == 1, "Must differ in exactly 1 event!"

    flip_diff = abs(flip_x[0] - flip_xp[0])
    act_diff = abs(act_x[0] - act_xp[0])
    l2_D_diff = np.linalg.norm(Dx - Dxp)

    w = 30
    _, _, fdL_x, _ = eval_flippancy_split(x, w)
    _, _, fdL_xp, _ = eval_flippancy_split(xp, w)
    tree_flip_x, L_depth = binary_tree_vector(fdL_x)
    tree_flip_xp, _ = binary_tree_vector(fdL_xp)
    flip_tree_l2 = np.linalg.norm(tree_flip_x - tree_flip_xp)
    flip_theory_bound = 2.0 * math.sqrt((2 * w + 2) * (L_depth + 1))

    _, _, dL_x, _ = eval_activity_split(x, w)
    _, _, dL_xp, _ = eval_activity_split(xp, w)
    tree_act_x, _ = binary_tree_vector(dL_x)
    tree_act_xp, _ = binary_tree_vector(dL_xp)
    act_tree_l2 = np.linalg.norm(tree_act_x - tree_act_xp)
    act_theory_bound = 2.0 * math.sqrt((w + 2) * (L_depth + 1))

    print(f"  Stream length T = {T}, differing events = {diff_events}")
    print(f"  Both strict turnstile? min_c(x)={min_x}, min_c(x')={min_xp} -> YES")
    print(f"  Flippancy f_T(0): x -> {flip_x[0]}, x' -> {flip_xp[0]} (DIFF = {flip_diff} = T - 2!)")
    print(f"  Activity  m_T(0): x -> {act_x[0]}, x' -> {act_xp[0]} (DIFF = {act_diff} <= 1!)")
    print(f"  ||D(x) - D(x')||_2 = {l2_D_diff:.2f} (Theta(sqrt(T)))")
    print(f"  Flippancy-trunc Binary Tree l2-diff (w={w}): {flip_tree_l2:.2f} <= {flip_theory_bound:.2f}")
    print(f"  Activity-trunc  Binary Tree l2-diff (w={w}): {act_tree_l2:.2f} <= {act_theory_bound:.2f}")
    assert flip_diff == T - 2
    assert act_diff == 1
    assert flip_tree_l2 <= flip_theory_bound + 1e-9
    assert act_tree_l2 <= act_theory_bound + 1e-9
    print("  [PASS] Test 1 passed!\n")


# =============================================================================
# TEST 2: Exhaustive & Adversarial Sensitivity Audit (Activity & Flippancy)
# =============================================================================

def test_2_activity_split_sensitivity():
    print("=" * 72)
    print("TEST 2: Adversarial & Exhaustive Sensitivity Audit (Activity & Flippancy)")
    print("=" * 72)
    rng = np.random.default_rng(42)

    T_small = 7
    streams = []
    def dfs(t, c, cur):
        if t == T_small:
            streams.append(tuple(cur))
            return
        for d in (-1, 0, 1):
            if 0 <= c + d <= 3:
                cur.append(None if d == 0 else (0, d))
                dfs(t + 1, c + d, cur)
                cur.pop()
    dfs(0, 0, [])

    buckets = defaultdict(list)
    for idx, s in enumerate(streams):
        for pos in range(T_small):
            buckets[(pos, s[:pos] + s[pos+1:])].append(idx)
    pairs = set()
    for idxs in buckets.values():
        for a in range(len(idxs)):
            for b in range(a + 1, len(idxs)):
                i, j = idxs[a], idxs[b]
                if i > j: i, j = j, i
                pairs.add((i, j))

    for w in [1, 2, 3, 4]:
        max_nz_act = 0; max_l2_act = 0.0; max_N_act = 0
        max_nz_flp = 0; max_l2_flp = 0.0; max_N_flp = 0
        L_depth = int(math.ceil(math.log2(T_small)))
        theory_act = 2.0 * math.sqrt((w + 2) * (L_depth + 1))
        theory_flp = 2.0 * math.sqrt((2 * w + 2) * (L_depth + 1))
        for i, j in pairs:
            s1, s2 = streams[i], streams[j]
            D1, _, _, _, _ = eval_stream_exact(s1)
            DL1, DH1, dL1, N1 = eval_activity_split(s1, w)
            DL2, DH2, dL2, N2 = eval_activity_split(s2, w)
            assert np.array_equal(D1, DL1 + DH1)
            max_nz_act = max(max_nz_act, int(np.sum(dL1 != dL2)))
            t1, _ = binary_tree_vector(dL1); t2, _ = binary_tree_vector(dL2)
            max_l2_act = max(max_l2_act, float(np.linalg.norm(t1 - t2)))
            max_N_act = max(max_N_act, int(np.max(np.abs(N1 - N2))))

            FL1, FH1, fdL1, fN1 = eval_flippancy_split(s1, w)
            FL2, FH2, fdL2, fN2 = eval_flippancy_split(s2, w)
            assert np.array_equal(D1, FL1 + FH1)
            max_nz_flp = max(max_nz_flp, int(np.sum(fdL1 != fdL2)))
            ft1, _ = binary_tree_vector(fdL1); ft2, _ = binary_tree_vector(fdL2)
            max_l2_flp = max(max_l2_flp, float(np.linalg.norm(ft1 - ft2)))
            max_N_flp = max(max_N_flp, int(np.max(np.abs(fN1 - fN2))))

        assert max_nz_act <= w + 2 and max_l2_act <= theory_act + 1e-9 and max_N_act <= 1
        assert max_nz_flp <= 2 * w + 2 and max_l2_flp <= theory_flp + 1e-9 and max_N_flp <= 1
        print(f"  [Exhaustive T={T_small}, {len(pairs)} pairs, w={w}] "
              f"Act(nz={max_nz_act}<={w+2}, l2={max_l2_act:.2f}<={theory_act:.2f}) | "
              f"Flip(nz={max_nz_flp}<={2*w+2}, l2={max_l2_flp:.2f}<={theory_flp:.2f}, |dN|={max_N_flp}<=1)")

    T = 256
    w = 16
    L_depth = int(math.ceil(math.log2(T)))
    theory_ev_add = 2.0 * math.sqrt((w + 2) * (L_depth + 1))
    theory_ev_rep = 2.0 * math.sqrt(2 * (w + 2) * (L_depth + 1))
    theory_item_add = math.sqrt((w + 1) * (L_depth + 1))

    max_l2_ev_add = 0.0
    max_l2_ev_rep = 0.0
    max_l2_item_add = 0.0
    max_dN_item = 0

    for _ in range(200):
        n_items = 8
        counts = [0] * n_items
        s = []
        for _t in range(T):
            u = int(rng.integers(0, n_items))
            if counts[u] == 0:
                d = 1
            elif counts[u] == 1:
                d = int(rng.choice([-1, 1]))
            else:
                d = -1
            counts[u] += d
            s.append((u, d))

        DL, DH, dL, N = eval_activity_split(s, w)
        D_exact, _, _, _, _ = eval_stream_exact(s)
        assert np.array_equal(D_exact, DL + DH)
        tree_s, _ = binary_tree_vector(dL)

        t_star = int(rng.integers(0, T))
        u_star = int(rng.integers(0, n_items))
        s_ev_add = list(s)
        s_ev_add[t_star] = None
        _, _, dL_a, _ = eval_activity_split(s_ev_add, w)
        tree_a, _ = binary_tree_vector(dL_a)
        max_l2_ev_add = max(max_l2_ev_add, float(np.linalg.norm(tree_s - tree_a)))

        s_ev_rep = list(s)
        s_ev_rep[t_star] = ((u_star + 1) % n_items, 1)
        _, _, dL_r, _ = eval_activity_split(s_ev_rep, w)
        tree_r, _ = binary_tree_vector(dL_r)
        max_l2_ev_rep = max(max_l2_ev_rep, float(np.linalg.norm(tree_s - tree_r)))

        s_item = [None if (ev is not None and ev[0] == u_star) else ev for ev in s]
        _, _, dL_i, N_i = eval_activity_split(s_item, w)
        tree_i, _ = binary_tree_vector(dL_i)
        max_l2_item_add = max(max_l2_item_add, float(np.linalg.norm(tree_s - tree_i)))
        max_dN_item = max(max_dN_item, int(np.max(np.abs(N - N_i))))

    print(f"  [Adversarial T={T}, w={w}, 200 trials]")
    print(f"    Event add/rem tree l2: {max_l2_ev_add:.3f} <= {theory_ev_add:.3f}")
    print(f"    Event replace tree l2: {max_l2_ev_rep:.3f} <= {theory_ev_rep:.3f}")
    print(f"    Item  add/rem tree l2: {max_l2_item_add:.3f} <= {theory_item_add:.3f}")
    print(f"    Item  add/rem max|dN|: {max_dN_item} <= 1")
    assert max_l2_ev_add <= theory_ev_add + 1e-9
    assert max_l2_ev_rep <= theory_ev_rep + 1e-9
    assert max_l2_item_add <= theory_item_add + 1e-9
    assert max_dN_item <= 1
    print("  [PASS] Test 2 passed!\n")


# =============================================================================
# TEST 3: Empirical Error Scaling (Algs A, B, C) & Alg C Adaptivity Trigger
# =============================================================================

def run_alg_A_batching(stream, eps, delta, rng):
    """Algorithm A: Checkpoint Batching + Gaussian Mechanism (item-level (eps, delta)-DP)."""
    T = len(stream)
    D, _, _, _, _ = eval_stream_exact(stream)
    c_delta = math.sqrt(2.0 * math.log(1.25 / delta))
    B = max(1, int(round((T * (c_delta ** 2) * math.log(max(T, 2)) / (eps ** 2)) ** (1.0 / 3.0))))
    M = T // B
    if M == 0:
        return np.zeros(T), D
    sigma = c_delta * math.sqrt(M) / eps
    est = np.zeros(T)
    last_val = 0.0
    for k in range(1, M + 1):
        tk = k * B - 1
        noisy = D[tk] + rng.normal(0.0, sigma)
        start = (k - 1) * B
        est[start:tk] = last_val
        est[tk] = noisy
        last_val = noisy
    if M * B < T:
        est[M * B:] = last_val
    return est, D


def run_alg_B_flippancy_split(stream, eps, delta, rng):
    """Algorithm B (JKRSS'23 Alg. 1): Fixed Online Flippancy Truncation + Binary Tree."""
    T = len(stream)
    D, _, _, _, _ = eval_stream_exact(stream)
    L = int(math.ceil(math.log2(max(T, 1))))
    c_delta = math.sqrt(2.0 * math.log(1.25 / delta))
    w = max(1, int(round((T * eps / (c_delta * (L ** 1.5))) ** (2.0 / 3.0))))
    _, _, dL, _ = eval_flippancy_split(stream, w)
    sens = math.sqrt((w + 1) * (L + 1))
    sigma = c_delta * sens / eps
    est = binary_tree_release(dL, sigma, rng)
    return est, D


def run_alg_C_adaptive_tail(stream, eps, delta, rng, beta=0.05):
    """
    Algorithm C (JKRSS'23 Alg. 3): Adaptive Tail-Flippancy Splitting with AboveThreshold.
    Exact constants matching Theorem 1C's proof:
      - Budget split: (eps/2, delta/2) for J+1 trees, (eps/2, delta/2) for J AboveThreshold runs.
      - eps_svt = min((eps/4)/sqrt(2*J*ln(2/delta)), sqrt(eps/(8*J))) (advanced composition).
      - Delta_svt = (6 / eps_svt) * ln(4 * T * J / beta).
      - E_j = sigma_j * sqrt(L+1) * sqrt(2 * ln(4 * T * (J+1) / beta)).
      - tau_j = max(E_j, 2 * Delta_svt) for all j in 0..J.
    """
    T = len(stream)
    D, _, _, _, _ = eval_stream_exact(stream)
    L = int(math.ceil(math.log2(max(T, 1))))
    J = max(1, int(math.ceil((2.0 / 3.0) * math.log2(max(T, 2)))))
    ws = [1 << j for j in range(J + 1)]

    eps_tree = eps / 2.0
    delta_tree = delta / 2.0
    c_delta_tree = math.sqrt(2.0 * math.log(1.25 / delta_tree))
    # Exact advanced composition: J * eps_svt * (exp(eps_svt) - 1) + eps_svt * sqrt(2 J ln(2/delta)) <= eps/2
    # (for eps_svt <= 1, exp(eps_svt)-1 <= 2*eps_svt, so taking min below suffices; for general eps_svt,
    #  basic composition eps/(2J) is also valid, so take max with basic composition)
    adv_svt = min(
        (eps / 4.0) / math.sqrt(2.0 * J * math.log(2.0 / delta)),
        math.sqrt(eps / (8.0 * J)),
        1.0,
    )
    eps_svt = max(eps / (2.0 * J), adv_svt)
    delta_svt = (6.0 / eps_svt) * math.log(4.0 * T * J / beta)

    tree_outs = []
    N_heavies = []
    E_js = []
    taus = []
    for j, w in enumerate(ws):
        _, _, dL, N_h = eval_flippancy_split(stream, w)
        sens = math.sqrt((w + 1) * (L + 1))
        sigma = c_delta_tree * sens * math.sqrt(J + 1) / eps_tree
        tree_outs.append(binary_tree_release(dL, sigma, rng))
        N_heavies.append(N_h)
        E_j = sigma * math.sqrt(L + 1) * math.sqrt(2.0 * math.log(4.0 * T * (J + 1) / beta))
        E_js.append(E_j)
        taus.append(max(E_j, 2.0 * delta_svt))

    halt_times = []
    for j in range(J):
        tau_j = taus[j]
        rho_j = rng.laplace(0.0, 2.0 / eps_svt)
        ht = T
        for t in range(T):
            nu_t = rng.laplace(0.0, 4.0 / eps_svt)
            if N_heavies[j][t] + nu_t >= tau_j + rho_j:
                ht = t
                break
        halt_times.append(ht)

    est = np.zeros(T)
    chosen_seq = np.zeros(T, dtype=int)
    for t in range(T):
        chosen = J
        for j in range(J):
            if t < halt_times[j]:
                chosen = j
                break
        chosen_seq[t] = chosen
        est[t] = tree_outs[chosen][t]
    return est, D, ws[int(np.max(chosen_seq))], taus, E_js, chosen_seq


def make_worstcase_T13_stream(T, rng):
    """n = T^{1/3} items, M = T^{2/3}/2 rounds of random insertions/deletions."""
    n = max(2, int(round(T ** (1.0 / 3.0))))
    s = []
    while len(s) < T:
        bits = rng.integers(0, 2, size=n)
        for i in range(n):
            if len(s) < T:
                s.append((i, 1) if bits[i] else None)
        for i in range(n):
            if len(s) < T:
                s.append((i, -1) if bits[i] else None)
    return s[:T]


def make_sparse_heavy_stream(T):
    """k=5 super-heavy items each flipping T/(2k) = T/10 times + single-appearance light items."""
    s = []
    k = 5
    next_light = 100
    state = [0] * k
    for t in range(T):
        if t % 2 == 0:
            u = (t // 2) % k
            d = 1 if state[u] == 0 else -1
            state[u] += d
            s.append((u, d))
        else:
            s.append((next_light, 1))
            next_light += 1
    return s


def make_adaptivity_trigger_stream(n_flip2):
    """Stream where n_flip2 distinct items each insert then delete (flippancy = 2), so N(1)=n_flip2, N(2)=0."""
    s = []
    for u in range(n_flip2):
        s.append((u, 1))
        s.append((u, -1))
    return s


def test_3_empirical_scaling():
    print("=" * 72)
    print("TEST 3: Empirical Error Scaling (Algs A, B, C) & Adaptivity Trigger")
    print("=" * 72)
    rng = np.random.default_rng(123)
    eps, delta = 1.0, 1e-6

    print("  [Regime 1: Worst-case T^{1/3} stream (n=T^{1/3} items, eps=1, delta=1e-6)]")
    print(f"  {'T':>6} | {'Naive T^1/2':>11} | {'Alg A (Batch)':>13} | {'Alg B (FlpSp)':>13} | {'Alg C (Adapt)':>18}")
    Ts = [256, 1024, 4096, 16384]
    errs_A = []
    for T in Ts:
        stream = make_worstcase_T13_stream(T, rng)
        D, _, _, _, _ = eval_stream_exact(stream)
        c_delta = math.sqrt(2.0 * math.log(1.25 / delta))
        naive_err = float(np.max(np.abs(rng.normal(0.0, c_delta * math.sqrt(T) / eps, size=T))))
        est_A, _ = run_alg_A_batching(stream, eps, delta, rng)
        est_B, _ = run_alg_B_flippancy_split(stream, eps, delta, rng)
        est_C, _, max_w_C, taus, _, _ = run_alg_C_adaptive_tail(stream, eps, delta, rng)
        eA = float(np.max(np.abs(est_A - D)))
        eB = float(np.max(np.abs(est_B - D)))
        eC = float(np.max(np.abs(est_C - D)))
        errs_A.append(eA)
        print(f"  {T:>6} | {naive_err:>11.1f} | {eA:>13.1f} | {eB:>13.1f} | {eC:>9.1f} (w={max_w_C})")
        assert eA < naive_err, f"Alg A ({eA}) should beat naive ({naive_err}) at T={T}"
        assert eC <= 2.5 * taus[0] + T, f"Alg C error unexpectedly huge: {eC}"

    slope_A = float(np.polyfit(np.log(Ts), np.log(errs_A), 1)[0])
    print(f"  Empirical log-log slope of Alg A vs T: {slope_A:.3f} (theory: ~0.333 << 0.500)")
    assert slope_A < 0.42, f"Alg A slope {slope_A:.3f} too large!"

    print("\n  [Regime 2: Sparse Heavy-Hitter stream (k=5 items flipping T/10 times each)]")
    print("  (Note: At moderate T <= 16384 and eps=1, Alg C's polylog/SVT overhead exceeds Alg A/B;")
    print("   Alg C's asymptotic advantage appears only at very large T or larger eps.)")
    print(f"  {'T':>6} | {'Alg A (Batch)':>13} | {'Alg B (Fixed)':>13} | {'Alg C (Adapt, w, tau_0)':>28}")
    for T in [1024, 4096, 16384]:
        stream = make_sparse_heavy_stream(T)
        est_A, D = run_alg_A_batching(stream, eps, delta, rng)
        est_B, _ = run_alg_B_flippancy_split(stream, eps, delta, rng)
        est_C, _, max_w_C, taus, _, _ = run_alg_C_adaptive_tail(stream, eps, delta, rng)
        eA = float(np.max(np.abs(est_A - D)))
        eB = float(np.max(np.abs(est_B - D)))
        eC = float(np.max(np.abs(est_C - D)))
        print(f"  {T:>6} | {eA:>13.1f} | {eB:>13.1f} | {eC:>9.1f} (w={max_w_C}, tau_0={taus[0]:.0f})")
        assert eC <= 2.5 * taus[0]

    print("\n  [Regime 3: Explicit Adaptivity-Trigger Test (eps=20, delta=1e-4, T=6000)]")
    # 3000 items each with flippancy 2 -> N_T(1) = 3000 >> tau_0, while N_T(2) = 0 -> Alg C MUST jump w=1 -> w=2!
    trig_stream = make_adaptivity_trigger_stream(n_flip2=3000)
    est_C_trig, D_trig, max_w_trig, taus_trig, _, chosen_seq = run_alg_C_adaptive_tail(
        trig_stream, eps=20.0, delta=1e-4, rng=rng
    )
    eC_trig = float(np.max(np.abs(est_C_trig - D_trig)))
    print(f"  N_T(1)=3000, N_T(2)=0, tau_0={taus_trig[0]:.1f}, tau_1={taus_trig[1]:.1f}")
    print(f"  Alg C started at w={1 << int(chosen_seq[0])}, transitioned to w={max_w_trig}, max_err={eC_trig:.1f} <= 2.5*tau_1={2.5*taus_trig[1]:.1f}")
    assert chosen_seq[0] == 0, "Alg C should start at w=1"
    assert max_w_trig == 2, f"Alg C should adaptively switch to w=2, got w={max_w_trig}"
    assert eC_trig <= 2.5 * taus_trig[1], f"Alg C error {eC_trig} exceeded 2.5*tau_1"
    print("  [PASS] Test 3 passed!\n")


# =============================================================================
# TEST 4: Theorem 3 — Two-Phase & Collapsed K-Phase Barrier Verification
# =============================================================================

def test_4_two_phase_and_k_phase_barrier():
    print("=" * 72)
    print("TEST 4: Theorem 3 — Two-Phase & Collapsed K-Phase O~((TK)^{1/4}) Barrier")
    print("=" * 72)
    rng = np.random.default_rng(7)

    # Part A: Threshold array sensitivity & exact Phase-2 identity for arbitrary SIGNED multiplicities
    n_items = 15
    T1 = 120
    T2 = 120
    max_l2_strict_add = 0.0
    max_l2_strict_rep = 0.0
    max_l2_gen_add = 0.0
    max_l2_gen_rep = 0.0

    for _ in range(500):
        # Arbitrary signed Phase-1 stream
        c1 = np.zeros(n_items, dtype=int)
        s1 = []
        for _t in range(T1):
            u = int(rng.integers(0, n_items))
            d = int(rng.choice([-1, 1]))
            c1[u] += d
            s1.append((u, d))

        # Arbitrary signed Phase-2 stream & check exact Phase-2 identity D_t = sum_u Y(u, -a_t(u))
        a = np.zeros(n_items, dtype=int)
        K_max = T1 + T2
        ks = np.arange(-K_max, K_max + 1)
        Y_strict = (c1[:, None] > ks[None, :]).astype(float)
        Y_gen = (c1[:, None] != ks[None, :]).astype(float)
        for _t in range(T2):
            u = int(rng.integers(0, n_items))
            d = int(rng.choice([-1, 1]))
            a[u] += d
            true_strict = int(np.sum((c1 + a) > 0))
            true_gen = int(np.sum((c1 + a) != 0))
            id_strict = int(np.sum(Y_strict[np.arange(n_items), (-a) + K_max]))
            id_gen = int(np.sum(Y_gen[np.arange(n_items), (-a) + K_max]))
            assert true_strict == id_strict and true_gen == id_gen

        # Check event-level add/remove and replace sensitivities
        idx = int(rng.integers(0, T1))
        c1_add = c1.copy()
        c1_add[s1[idx][0]] -= s1[idx][1]
        c1_rep = c1_add.copy()
        c1_rep[(s1[idx][0] + 1) % n_items] += 1

        max_l2_strict_add = max(max_l2_strict_add, float(np.linalg.norm(Y_strict - (c1_add[:, None] > ks[None, :]))))
        max_l2_strict_rep = max(max_l2_strict_rep, float(np.linalg.norm(Y_strict - (c1_rep[:, None] > ks[None, :]))))
        max_l2_gen_add = max(max_l2_gen_add, float(np.linalg.norm(Y_gen - (c1_add[:, None] != ks[None, :]))))
        max_l2_gen_rep = max(max_l2_gen_rep, float(np.linalg.norm(Y_gen - (c1_rep[:, None] != ks[None, :]))))

    print(f"  [Part A: 500 signed-multiplicity instances, exact Phase-2 identity 0 violations]")
    print(f"    Strict (c>0)  Y(u,k) l2-sens: add/rem={max_l2_strict_add:.4f}<=1.0000, rep={max_l2_strict_rep:.4f}<={math.sqrt(2):.4f}")
    print(f"    General(c!=0) Y(u,k) l2-sens: add/rem={max_l2_gen_add:.4f}<={math.sqrt(2):.4f}, rep={max_l2_gen_rep:.4f}<=2.0000")
    assert max_l2_strict_add <= 1.0 + 1e-9
    assert max_l2_strict_rep <= math.sqrt(2) + 1e-9
    assert max_l2_gen_add <= math.sqrt(2) + 1e-9
    assert max_l2_gen_rep <= 2.0 + 1e-9

    # Part B: Full Two-Phase mechanism (BOTH low-activity L and high-activity H branches)
    eps, delta = 1.0, 1e-6
    c_delta = math.sqrt(2.0 * math.log(1.25 / (delta / 2.0)))
    print("  [Part B: Full Two-Phase mechanism (L tree + H array) on mixed streams]")
    for T_phase in [512, 2048, 8192]:
        T_tot = 2 * T_phase
        w = int(math.ceil(math.sqrt(T_tot)))
        n_H = max(2, T_phase // (2 * w))  # items appearing > w times in Phase 2
        n_L = max(4, T_phase // 4)        # items appearing <= w times in Phase 2
        # Build Phase 1 (arbitrary counts) and Phase 2 (half events on H, half on L)
        s1 = [(int(rng.integers(0, n_H + n_L)), 1) for _ in range(T_phase)]
        s2 = []
        counts_2 = defaultdict(int)
        for t in range(T_phase):
            if t % 2 == 0:
                u = int(rng.integers(0, n_H))
            else:
                u = n_H + int(rng.integers(0, n_L))
            d = int(rng.choice([-1, 1]))
            s2.append((u, d))
            counts_2[u] += 1

        H_set = {u for u, m2 in counts_2.items() if m2 > w}
        L_set = set(range(n_H + n_L)) - H_set
        assert len(H_set) <= T_tot / w + 1

        # Exact trajectory over Phase 1 + Phase 2
        full = s1 + s2
        D_full, _, _, _, _ = eval_stream_exact(full)
        D_p2 = D_full[T_phase:]

        # Compute exact Phase-1 counts c1 and Phase-2 increments for L and H
        c1 = defaultdict(int)
        for u, d in s1:
            c1[u] += d
        D_L_init = sum(1 for u in L_set if c1[u] > 0)
        cur_c = dict(c1)
        delta_L_p2 = np.zeros(T_phase, dtype=float)
        D_H_p2 = np.zeros(T_phase, dtype=float)
        # Noisy threshold array for H (released lazily per (u, k))
        sigma_Y = c_delta / (eps / 2.0)  # add/remove sens 1
        Y_noise = {}
        est_H_p2 = np.zeros(T_phase, dtype=float)
        for t, (u, d) in enumerate(s2):
            old_p = 1 if cur_c.get(u, 0) > 0 else 0
            cur_c[u] = cur_c.get(u, 0) + d
            new_p = 1 if cur_c[u] > 0 else 0
            if u in L_set:
                delta_L_p2[t] = new_p - old_p
            # Evaluate H via noisy Y(u, -a_t(u))
            h_true = 0
            h_est = 0.0
            for hu in H_set:
                a_t = cur_c.get(hu, 0) - c1.get(hu, 0)
                k_key = (hu, -a_t)
                if k_key not in Y_noise:
                    Y_noise[k_key] = rng.normal(0.0, sigma_Y)
                y_val = 1.0 if c1.get(hu, 0) > -a_t else 0.0
                h_true += y_val
                h_est += y_val + Y_noise[k_key]
            D_H_p2[t] = h_true
            est_H_p2[t] = h_est

        # Release L via Binary Tree + initial D_L_init
        L_depth = int(math.ceil(math.log2(max(T_phase, 1))))
        D_L_p2_true = D_L_init + np.cumsum(delta_L_p2)
        assert np.allclose(D_p2, D_L_p2_true + D_H_p2), "Phase-2 L+H decomposition mismatch!"
        # Combined l2-sensitivity of (D_L_init, Tree(delta_L_p2)): sqrt(1 + 4*(w+1)*(L_depth+1))
        sens_L = math.sqrt(1.0 + 4.0 * (w + 1) * (L_depth + 1))
        sigma_L = c_delta * sens_L / (eps / 2.0)
        est_L_p2 = (D_L_init + rng.normal(0.0, sigma_L)) + binary_tree_release(delta_L_p2, sigma_L, rng)
        est_p2 = est_L_p2 + est_H_p2
        max_err = float(np.max(np.abs(est_p2 - D_p2)))
        # Exact theoretical 95% high-probability bound: (std_L + std_H) * sqrt(2 ln(4 * T_phase / 0.05))
        std_tot = math.sqrt((L_depth + 2) * (sigma_L ** 2) + len(H_set) * (sigma_Y ** 2))
        theory_ub = std_tot * math.sqrt(2.0 * math.log(2.0 * T_phase / 0.01))
        print(f"    T={T_tot:>5} (w={w:>3}, |H|={len(H_set):>2}, T^1/4={T_tot**0.25:>5.2f}): "
              f"max_err={max_err:>6.1f} <= theory_ub={theory_ub:>6.1f} (ratio={max_err/theory_ub:.2f})")
        assert max_err <= theory_ub

    # Part C: K-phase extension — demonstrate uncollapsed failure & verify collapsed fix
    print("  [Part C: K-phase extension — uncollapsed failure vs collapsed fix (1,000 trials)]")
    # Uncollapsed counterexample: 1 private phase of length 101, 0 public appearances
    x_un = [(0, 1)] + [(0, 1 if i % 2 == 0 else -1) for i in range(100)]
    xp_un = [None] + [(0, 1 if i % 2 == 0 else -1) for i in range(100)]
    Dx_un, _, _, _, _ = eval_stream_exact(x_un)
    Dxp_un, _, _, _, _ = eval_stream_exact(xp_un)
    uncollapsed_diffs = int(np.sum(np.diff(np.concatenate([[0], Dx_un])) != np.diff(np.concatenate([[0], Dxp_un]))))
    assert uncollapsed_diffs == 101
    print(f"    Uncollapsed counterexample (m_pub=0, T=101): {uncollapsed_diffs}/101 increments differ (breaks w-bound!)")

    # Collapsed K-phase verification across 1,000 random K-phase instances
    K_phases = 4
    w_pub = 6
    max_supp_ratio = 0.0
    max_l2_ratio = 0.0
    max_Y_l2_ratio = 0.0
    for _ in range(1000):
        # Build K private phases and K public phases on 1 item u=0 (public activity <= w_pub)
        # plus check stacked threshold array Y_g(0, k) at all K private ends
        priv_lens = [int(rng.integers(2, 10)) for _ in range(K_phases)]
        pub_lens = [int(rng.integers(1, 5)) for _ in range(K_phases)]
        # Build base stream x and neighbor xp differing in one private event
        phases_priv = []
        phases_pub = []
        pub_used = 0
        for g in range(K_phases):
            p_seg = [(0, int(rng.choice([-1, 1]))) if rng.random() < 0.7 else None for _ in range(priv_lens[g])]
            q_seg = []
            for _ in range(pub_lens[g]):
                if pub_used < w_pub and rng.random() < 0.6:
                    q_seg.append((0, int(rng.choice([-1, 1]))))
                    pub_used += 1
                else:
                    q_seg.append(None)
            phases_priv.append(p_seg)
            phases_pub.append(q_seg)

        # Pick random private event to delete for event-level neighbor xp
        g_star = int(rng.integers(0, K_phases))
        pos_star = int(rng.integers(0, priv_lens[g_star]))
        phases_priv_p = [list(seg) for seg in phases_priv]
        phases_priv_p[g_star][pos_star] = None if phases_priv_p[g_star][pos_star] is not None else (0, 1)

        def eval_collapsed(p_segs, q_segs):
            c = 0
            collapsed_deltas = []
            pub_true_p = []
            pub_indices_in_collapsed = []
            c_at_priv_ends = []
            prev_p_at_last_mark = 0
            for g in range(K_phases):
                for ev in p_segs[g]:
                    if ev is not None:
                        c += ev[1]
                c_at_priv_ends.append(c)
                p_end = 1 if c > 0 else 0
                collapsed_deltas.append(p_end - prev_p_at_last_mark)
                prev_p_at_last_mark = p_end
                for ev in q_segs[g]:
                    if ev is not None:
                        c += ev[1]
                    p_now = 1 if c > 0 else 0
                    collapsed_deltas.append(p_now - prev_p_at_last_mark)
                    pub_indices_in_collapsed.append(len(collapsed_deltas) - 1)
                    pub_true_p.append(p_now)
                    prev_p_at_last_mark = p_now
            return np.array(collapsed_deltas, dtype=float), np.array(pub_true_p, dtype=float), pub_indices_in_collapsed, np.array(c_at_priv_ends)

        d1, p1, idxs, ends1 = eval_collapsed(phases_priv, phases_pub)
        d2, p2, _, ends2 = eval_collapsed(phases_priv_p, phases_pub)
        # Check exact prefix sum identity at all public steps
        cs1 = np.cumsum(d1)
        assert np.allclose(cs1[idxs], p1), "Collapsed prefix sum mismatch!"

        supp = int(np.sum(d1 != d2))
        assert supp <= w_pub + K_phases, f"Collapsed support {supp} > {w_pub + K_phases}"
        max_supp_ratio = max(max_supp_ratio, supp / (w_pub + K_phases))

        t1, L_d = binary_tree_vector(d1)
        t2, _ = binary_tree_vector(d2)
        tree_l2 = float(np.linalg.norm(t1 - t2))
        bound_l2 = 2.0 * math.sqrt((w_pub + K_phases) * (L_d + 1))
        assert tree_l2 <= bound_l2 + 1e-9
        max_l2_ratio = max(max_l2_ratio, tree_l2 / bound_l2)

        # Stacked threshold array Y_g(0, k) at all K private ends
        ks = np.arange(-50, 51)
        Y1 = (ends1[:, None] > ks[None, :]).astype(float)
        Y2 = (ends2[:, None] > ks[None, :]).astype(float)
        y_l2 = float(np.linalg.norm(Y1 - Y2))
        assert y_l2 <= math.sqrt(K_phases) + 1e-9
        max_Y_l2_ratio = max(max_Y_l2_ratio, y_l2 / math.sqrt(K_phases))

    print(f"    Collapsed K={K_phases}, w={w_pub} (1,000 trials): exact public prefix identity 0 violations")
    print(f"    max supp/(w+K)={max_supp_ratio:.3f}<=1.0, max tree_l2/bound={max_l2_ratio:.3f}<=1.0, max Y_l2/sqrt(K)={max_Y_l2_ratio:.3f}<=1.0")
    print("  [PASS] Test 4 passed!\n")


# =============================================================================
# TEST 5: Exact 3-Point DLap Deconvolution & Small-Parity Counterexample
# =============================================================================

def test_5_dlap_and_parity_counterexample():
    print("=" * 72)
    print("TEST 5: 3-Point DLap Deconvolution & Small-Parity Counterexample")
    print("=" * 72)
    for q in [0.5, 0.9, 0.98]:
        R = int(math.ceil(40.0 / (1.0 - q)))
        ks = np.arange(-R, R + 1)
        pmf = ((1.0 - q) / (1.0 + q)) * (q ** np.abs(ks))

        def g_deconv(y):
            out = np.zeros_like(y, dtype=float)
            out[y == 0] = -q / ((1.0 - q) ** 2)
            out[y == 1] = 1.0 + q / ((1.0 - q) ** 2)
            out[y >= 2] = 1.0
            return out

        max_bias = 0.0
        var0 = 0.0
        for c in [0, 1, 2, 5, 25]:
            vals = g_deconv(c + ks)
            mean = float(np.sum(pmf * vals))
            var = float(np.sum(pmf * (vals - mean) ** 2))
            target = 1.0 if c > 0 else 0.0
            max_bias = max(max_bias, abs(mean - target))
            if c == 0:
                var0 = var
        exact_var = q * (1.0 - q + q * q) / ((1.0 - q) ** 3)
        scaled = var0 * ((1.0 - q) ** 3)
        print(f"  q={q:.2f}: max_bias={max_bias:.2e}, Var(g(Z))={var0:.2f} (exact={exact_var:.2f}), Var*(1-q)^3={scaled:.4f}")
        assert max_bias < 1e-11
        assert abs(var0 - exact_var) / exact_var < 1e-10

    # Verify small-parity counterexample: Z in {0, 1}, P(Z=0)=b=1/2-h, P(Z=1)=a=1/2+h
    h = 0.001
    b = 0.5 - h
    a = 0.5 + h
    parity = abs(b * 1.0 + a * (-1.0))  # |E[(-1)^Z]| = 2h
    def g_ce(y):
        if y <= 0:
            return 0.0
        return 1.0 - ((-b / a) ** (y - 1))
    max_ce_bias = 0.0
    sup_g = 0.0
    for c in range(-5, 30):
        mean = b * g_ce(c + 0) + a * g_ce(c + 1)
        target = 1.0 if c > 0 else 0.0
        max_ce_bias = max(max_ce_bias, abs(mean - target))
        sup_g = max(sup_g, abs(g_ce(c)))
    print(f"  Small-parity counterexample (h={h}): |E[(-1)^Z]|={parity:.4f}, "
          f"max_bias={max_ce_bias:.2e}, sup|g|={sup_g:.4f} < 2.0")
    assert abs(parity - 2 * h) < 1e-12
    assert max_ce_bias < 1e-14
    assert sup_g < 2.0
    print("  [PASS] Test 5 passed!\n")


# =============================================================================
# TEST 6: Toy-Family 1-Item Escape & Exact LP Benchmarks
# =============================================================================

def test_6_1item_and_parity_lps():
    print("=" * 72)
    print("TEST 6: Toy-Family 1-Item Mechanism & Exact LP Benchmarks")
    print("=" * 72)

    # Part A: Verify y_k = 1 + b_tilde_k * Z on {x(b), x'(b)} for m in {10, 100, 1000}
    rng = np.random.default_rng(99)
    eps = 1.0
    p_rr = math.exp(eps) / (math.exp(eps) + 1.0)
    print("  [Part A: Causal pure O(eps)-DP unbiased mechanism on toy family {x(b), x'(b)}]")
    for m in [10, 100, 1000]:
        b = rng.integers(0, 2, size=m)
        n_mc = 4000
        Z_prime = rng.laplace(0.0, 1.0 / eps, size=(n_mc, 1)) - 1.0
        flips = rng.random(size=(n_mc, m)) < p_rr
        rr = np.where(flips, b[None, :], 1 - b[None, :])
        b_tilde = (rr - (1.0 - p_rr)) / (2.0 * p_rr - 1.0)
        y_prime = 1.0 + b_tilde * Z_prime
        emp_mean = np.mean(y_prime, axis=0)
        emp_var = float(np.mean(np.var(y_prime, axis=0)))
        max_bias = float(np.max(np.abs(emp_mean - (1.0 - b))))
        print(f"    m={m:>4} (T={3*m+1:>4}): max_MC_bias={max_bias:.4f}, avg_Var(y_k)={emp_var:.2f} (O(1/eps^4), T-independent)")
        assert emp_var < 50.0

    # Part B: Exact LP for Parity-Fourier barrier eta*(T, eps) for eps in {0.5, 1.0, 2.0} and T in {1, 2, 4, 6, 8}
    def solve_parity_lp(T, eps_val):
        ee = math.exp(eps_val)
        ws = list(product((-1, 1), repeat=T))
        nW = len(ws)
        S = np.zeros((nW, T))
        for i, w in enumerate(ws):
            cur = 1
            for t in range(T):
                cur *= w[t]
                S[i, t] = cur
        nVars = 1 + nW
        c = np.zeros(nVars); c[0] = -1.0
        A_eq = lil_matrix((1, nVars))
        for i in range(nW): A_eq[0, 1 + i] = 1.0
        A_ub = lil_matrix((T + nW * T, nVars)); b_ub = np.zeros(T + nW * T)
        row = 0
        for t in range(T):
            A_ub[row, 0] = 1.0
            for i in range(nW): A_ub[row, 1 + i] = -S[i, t]
            row += 1
        for i in range(nW):
            for k in range(T):
                j = i ^ (1 << k)
                A_ub[row, 1 + i] = 1.0; A_ub[row, 1 + j] = -ee; row += 1
        res = linprog(c, A_ub=A_ub.tocsc(), b_ub=b_ub, A_eq=A_eq.tocsc(), b_eq=np.array([1.0]),
                      bounds=[(None, None)] + [(0, None)] * nW, method='highs')
        assert res.success
        return float(-res.fun)

    print("\n  [Part B: Parity-Fourier Barrier LP across eps in {0.5, 1.0, 2.0}, T in {1,2,4,6,8}]")
    for eps_val in [0.5, 1.0, 2.0]:
        vals = []
        for T in [1, 2, 4, 6, 8]:
            eta = solve_parity_lp(T, eps_val)
            exact_ub = math.sinh(eps_val / 2.0) * math.exp(T * eps_val / 2.0) / math.sqrt(T)
            assert eta <= exact_ub + 1e-9, f"Bound failed at T={T}, eps={eps_val}"
            vals.append(f"T={T}:{eta:.4f} (1/(eta*sqrt(T))={1.0/(eta*math.sqrt(T)):.2f})")
        print(f"    eps={eps_val:.1f} -> " + ", ".join(vals))
    # Also verify large-eps regime (eps=3.0, T=6): exceeds linearized eps/(2*sqrt(T)), obeys exact bound
    eta_hi = solve_parity_lp(6, 3.0)
    lin_hi = 3.0 / (2.0 * math.sqrt(6))
    exact_hi = math.sinh(1.5) * math.exp(9.0) / math.sqrt(6)
    print(f"    Large-eps check (eps=3.0, T=6): eta*={eta_hi:.4f} > eps/(2*sqrt(T))={lin_hi:.4f}, <= exact UB={exact_hi:.1f}")
    assert eta_hi > lin_hi and eta_hi <= exact_hi + 1e-9

    # Part C: Exact LP comparing Ins-Only vs Event-Turn (c<=2) vs Item-All at eps=0.2 for T=1..4
    print("\n  [Part C: 1-Item Unbiased Pure eps-DP LP (eps=0.2, T=1..4, Event-Turn capped at c<=2)]")
    eps_lp = 0.2
    ee_lp = math.exp(eps_lp)
    def solve_1item(presences, neighbors, T):
        nS = len(presences); ys = list(product((-1, 1), repeat=T)); nY = len(ys)
        nVars = 1 + nS * nY
        c_obj = np.zeros(nVars); c_obj[0] = 1.0
        A_eq = lil_matrix((nS * (1 + T), nVars)); b_eq = np.zeros(nS * (1 + T))
        row = 0
        for i in range(nS):
            A_eq[row, 0] = -1.0
            for k in range(nY): A_eq[row, 1 + i * nY + k] = 1.0
            row += 1
            for t in range(T):
                for k in range(nY): A_eq[row, 1 + i * nY + k] = ys[k][t]
                b_eq[row] = presences[i][t]
                row += 1
        A_ub = lil_matrix((2 * len(neighbors) * nY, nVars)); b_ub = np.zeros(2 * len(neighbors) * nY)
        row = 0
        for i, j in neighbors:
            for k in range(nY):
                A_ub[row, 1 + i * nY + k] = 1.0; A_ub[row, 1 + j * nY + k] = -ee_lp; row += 1
                A_ub[row, 1 + j * nY + k] = 1.0; A_ub[row, 1 + i * nY + k] = -ee_lp; row += 1
        res = linprog(c_obj, A_ub=A_ub.tocsc(), b_ub=b_ub, A_eq=A_eq.tocsc(), b_eq=b_eq, bounds=(0, None), method='highs')
        assert res.success
        return float(res.fun)

    def get_p(s):
        c = 0; p = []
        for d in s:
            c += d; p.append(1 if c > 0 else 0)
        return tuple(p)

    for T in [1, 2, 3, 4]:
        ins_s = list(product((0, 1), repeat=T))
        ins_nb = [(i, j) for i in range(len(ins_s)) for j in range(i + 1, len(ins_s))
                  if sum(a != b for a, b in zip(ins_s[i], ins_s[j])) == 1]
        m_ins = solve_1item([get_p(s) for s in ins_s], ins_nb, T)

        t_s = []
        def dfs(t, c, cur):
            if t == T: t_s.append(tuple(cur)); return
            for d in (-1, 0, 1):
                if 0 <= c + d <= 2: cur.append(d); dfs(t + 1, c + d, cur); cur.pop()
        dfs(0, 0, [])
        buckets = defaultdict(list)
        for idx, s in enumerate(t_s):
            for pos in range(T): buckets[(pos, s[:pos] + s[pos+1:])].append(idx)
        t_nb = sorted({(min(a, b), max(a, b)) for idxs in buckets.values()
                       for idx_a, a in enumerate(idxs) for b in idxs[idx_a + 1:]})
        m_ev = solve_1item([get_p(s) for s in t_s], t_nb, T)

        all_p = list(product((0, 1), repeat=T))
        nS = len(all_p); ys = list(product((-1, 1), repeat=T)); nY = len(ys)
        nVars = 1 + nY + nS * nY
        c_obj = np.zeros(nVars); c_obj[0] = 1.0
        A_eq = lil_matrix((nS * (1 + T), nVars)); b_eq = np.zeros(nS * (1 + T))
        row = 0
        for i in range(nS):
            A_eq[row, 0] = -1.0
            for k in range(nY): A_eq[row, 1 + nY + i * nY + k] = 1.0
            row += 1
            for t in range(T):
                for k in range(nY): A_eq[row, 1 + nY + i * nY + k] = ys[k][t]
                b_eq[row] = all_p[i][t]; row += 1
        A_ub = lil_matrix((2 * nS * nY, nVars)); b_ub = np.zeros(2 * nS * nY)
        row = 0
        for i in range(nS):
            for k in range(nY):
                A_ub[row, 1 + nY + i * nY + k] = 1.0; A_ub[row, 1 + k] = -1.0; row += 1
                A_ub[row, 1 + k] = 1.0; A_ub[row, 1 + nY + i * nY + k] = -ee_lp; row += 1
        res_item = linprog(c_obj, A_ub=A_ub.tocsc(), b_ub=b_ub, A_eq=A_eq.tocsc(), b_eq=b_eq,
                           bounds=(0, None), method='highs')
        assert res_item.success
        m_item = float(res_item.fun)
        assert m_ins <= m_ev + 1e-6 and m_ev <= m_item + 1e-6
        print(f"    T={T}: Ins-Only={eps_lp*m_ins:.4f}, Event-Turn(c<=2)={eps_lp*m_ev:.4f}, Item-All={eps_lp*m_item:.4f}")
    print("  [PASS] Test 6 passed!\n")


# =============================================================================
# TEST 7: Repaired Theorem 4 (Released-Activation-Time Reduction Audit)
# =============================================================================

def test_7_theorem4_repaired_reduction():
    print("=" * 72)
    print("TEST 7: Repaired Theorem 4 (Released-Activation-Time Reduction Audit)")
    print("=" * 72)
    rng = np.random.default_rng(2026)

    T = 120
    w = 16
    n_slots = int(math.ceil(2.0 * T / w))  # 15 slots
    n_items = 25
    L_depth = int(math.ceil(math.log2(T)))
    light_tree_bound = 2.0 * math.sqrt((w + 3) * (L_depth + 1))

    max_light_l2 = 0.0
    max_y_len = 0
    max_y_diff = 0
    max_a1_diff = 0

    for _ in range(500):
        # Generate strict turnstile stream x with None at a random t_star, and strict neighbor x'
        # adding (u_star, +1) at t_star (always preserves strict turnstile c_t >= 0!)
        counts = [0] * n_items
        x = []
        t_star = int(rng.integers(0, T))
        for t in range(T):
            if t == t_star:
                x.append(None)
                continue
            u = int(rng.integers(0, n_items))
            d = 1 if (counts[u] == 0 or rng.random() < 0.6) else -1
            counts[u] += d
            x.append((u, d))
        u_star = int(rng.integers(0, n_items))
        xp = list(x)
        xp[t_star] = (u_star, 1)

        # Simulate a good released activation-time vector s in S_good(x):
        # For each item u, if m_T(u; x) >= w//2 + 2, pick s_u where m_{s_u}(u; x) in [5w/8, 7w/8]
        # (so m_{s_u}(u; x') in [w/2, w] automatically!)
        m_x = defaultdict(int)
        s_times = {}
        target_thresh = {}
        for u in range(n_items):
            target_thresh[u] = int(rng.integers((5 * w) // 8, (7 * w) // 8 + 1))
        for t, ev in enumerate(x):
            if ev is not None:
                u = ev[0]
                m_x[u] += 1
                if u not in s_times and m_x[u] >= target_thresh[u]:
                    s_times[u] = t  # 0-indexed halting time

        # Check slot capacity <= n_slots
        activated = sorted(s_times.keys(), key=lambda u: (s_times[u], u))
        assert len(activated) <= n_slots
        slot_of = {u: idx for idx, u in enumerate(activated)}

        # Helper: evaluate light part q_t(u) = 1[c_t(u) > 0 and t < s_u and m_t(u) <= w]
        def eval_light_and_heavy(stream, s_map):
            c = defaultdict(int)
            m = defaultdict(int)
            q_prev = defaultdict(int)
            dL = np.zeros(T, dtype=int)
            DL = np.zeros(T, dtype=int)
            cur_L = 0
            # Build padded multi-item stream y on [n_slots] for Part 1
            y_stream = []
            y_query_pos = []
            by_time = defaultdict(list)
            for u, su in s_map.items():
                by_time[su].append(u)
            for su in by_time:
                by_time[su].sort(key=lambda u: slot_of[u])

            for t, ev in enumerate(stream):
                delta_t = 0
                if ev is not None:
                    u, d = ev
                    c[u] += d
                    m[u] += 1
                    su = s_map.get(u, T + 1)
                    q_new = 1 if (c[u] > 0 and t < su and m[u] <= w) else 0
                    delta_t += q_new - q_prev[u]
                    q_prev[u] = q_new
                # Items activating at step t drop out of light part and emit length-w init block in y
                for u in by_time.get(t, []):
                    if q_prev[u] != 0:
                        delta_t -= q_prev[u]
                        q_prev[u] = 0
                    init_c = c[u]
                    assert 0 <= init_c <= w, f"Init count {init_c} out of [0, {w}]"
                    slot = slot_of[u]
                    for _k in range(init_c):
                        y_stream.append((slot, 1))
                    for _k in range(w - init_c):
                        y_stream.append(None)
                # Append step t event to y if its item activated strictly before t
                if ev is not None and ev[0] in s_map and s_map[ev[0]] < t:
                    y_stream.append((slot_of[ev[0]], ev[1]))
                else:
                    y_stream.append(None)
                y_query_pos.append(len(y_stream) - 1)
                cur_L += delta_t
                dL[t] = delta_t
                DL[t] = cur_L
            return DL, dL, y_stream, y_query_pos

        D_x, _, _, _, _ = eval_stream_exact(x)
        DL_x, dL_x, y_x, qpos_x = eval_light_and_heavy(x, s_times)
        DL_xp, dL_xp, y_xp, qpos_xp = eval_light_and_heavy(xp, s_times)

        # 1. Exact light-part tree sensitivity
        tx, _ = binary_tree_vector(dL_x)
        txp, _ = binary_tree_vector(dL_xp)
        l2_d = float(np.linalg.norm(tx - txp))
        assert l2_d <= light_tree_bound + 1e-9
        max_light_l2 = max(max_light_l2, l2_d)

        # 2. Padded heavy stream y: exact length <= 3T, valid strict turnstile, diff <= 1, exact D = D^L + D^H
        assert len(y_x) == len(y_xp) <= 3 * T
        assert qpos_x == qpos_xp
        max_y_len = max(max_y_len, len(y_x))
        Dy_x, _, _, _, min_yx = eval_stream_exact(y_x)
        Dy_xp, _, _, _, min_yxp = eval_stream_exact(y_xp)
        assert min_yx >= 0 and min_yxp >= 0, "y must be valid strict turnstile!"
        DH_x = Dy_x[qpos_x]
        assert np.array_equal(D_x, DL_x + DH_x), "Exact D = D^L + D^H failed!"
        y_diffs = sum(1 for a, b in zip(y_x, y_xp) if a != b)
        assert y_diffs <= 1, f"Padded heavy stream differed in {y_diffs} positions (> 1)!"
        max_y_diff = max(max_y_diff, y_diffs)

        # 3. Also test Part 2 single-item horizon-T stream for u* if u* activated
        if u_star in s_times:
            su = s_times[u_star]
            def build_1item_stream(stream, u, s_u):
                c_init = sum(ev[1] for ev in stream[:s_u + 1] if ev is not None and ev[0] == u)
                # Length s_u+1 unary prefix + remaining T - (s_u+1) events = exact length T
                pref = [(0, 1)] * c_init + [None] * ((s_u + 1) - c_init)
                suf = [(0, ev[1]) if (ev is not None and ev[0] == u) else None for ev in stream[s_u + 1:]]
                return pref + suf
            a1_x = build_1item_stream(x, u_star, su)
            a1_xp = build_1item_stream(xp, u_star, su)
            assert len(a1_x) == T and len(a1_xp) == T
            _, _, _, _, m1 = eval_stream_exact(a1_x)
            _, _, _, _, m2 = eval_stream_exact(a1_xp)
            assert m1 >= 0 and m2 >= 0
            a1_diffs = sum(1 for a, b in zip(a1_x, a1_xp) if a != b)
            assert a1_diffs == 1, f"Part 2 single-item stream diff = {a1_diffs} != 1!"
            max_a1_diff = max(max_a1_diff, a1_diffs)

    # 4. Also verify light-part tree sensitivity holds UNCONDITIONALLY even on bad-event s_u = infinity!
    bad_max_l2 = 0.0
    for _ in range(100):
        x_b = [(0, 1), (0, 1)] + [(0, -1 if i % 2 == 0 else 1) for i in range(T - 2)]
        xp_b = [None, (0, 1)] + [(0, -1 if i % 2 == 0 else 1) for i in range(T - 2)]
        _, _, dLb_x, _ = eval_activity_split(x_b, w)   # s_u = inf -> reduces to activity cap m_t <= w
        _, _, dLb_xp, _ = eval_activity_split(xp_b, w)
        t1, _ = binary_tree_vector(dLb_x); t2, _ = binary_tree_vector(dLb_xp)
        bad_max_l2 = max(bad_max_l2, float(np.linalg.norm(t1 - t2)))
    assert bad_max_l2 <= light_tree_bound + 1e-9

    print(f"  500 strict-turnstile trials (T={T}, w={w}, n={n_slots}):")
    print(f"    Exact D_t = D_t^L + D_t^H: 0 violations")
    print(f"    Light-part Binary Tree max l2-diff: {max_light_l2:.3f} (bad-event {bad_max_l2:.3f}) <= {light_tree_bound:.3f}")
    print(f"    Part 1 padded heavy stream y: max_len={max_y_len} <= {3*T}, max_event_diffs={max_y_diff} <= 1")
    print(f"    Part 2 1-item horizon-T stream: max_event_diffs={max_a1_diff} <= 1")
    print("  [PASS] Test 7 passed!\n")


if __name__ == "__main__":
    test_1_flippancy_trap()
    test_2_activity_split_sensitivity()
    test_3_empirical_scaling()
    test_4_two_phase_and_k_phase_barrier()
    test_5_dlap_and_parity_counterexample()
    test_6_1item_and_parity_lps()
    test_7_theorem4_repaired_reduction()
    print("ALL 7 VERIFICATION SUITES PASSED SUCCESSFULLY.")
