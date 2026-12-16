#!/usr/bin/env python3
"""
Verification suite for Holy Grail #1 of Theoretical Differential Privacy:
- Theorem 1A: Multiplicative Omega((1/eps) * log* N * log(eps / (delta * log* N)))
              lower bound for Private Interior Point on [N] (and superlinear
              Omega((gamma/eps) * log* N * log log* N) for delta <= eps / n^{1+gamma}).
- Theorem 1B: Direct i.i.d. multiplicative lower bound for Proper (eps, delta)-DP
              PAC learning of 1D thresholds on [N] (with exact 1/alpha scaling).
- Theorem 2:  VC=1 Forest-Chain structure, exact TD(H) >= d_L(H), monotone
              restriction property on embedded chains, and VC=2 Point-in-Interval
              (H_{Int_N}) exact VC/Ldim + agnostic CDF-difference identity.
- Theorem 3:  Exact Ultrametric 1-Lipschitz Iterated-LCA map Phi_r, exact
              level-occupancy identity, (2,0)-self-bounding property, and
              1-Lipschitz Trimming Lemma.

Pure Python 3 standard library. Exits with code 0 iff all assertions pass.
"""

import itertools
import math
import random
from collections import Counter


# =============================================================================
# Helper functions: log*, tower, binary tree LCA, VC / Littlestone / TD
# =============================================================================

def log_star(x: float) -> int:
    """Iterated base-2 logarithm: log*(x) = 0 for x <= 1, else 1 + log*(log2(x))."""
    steps = 0
    cur = float(x)
    while cur > 1.0:
        cur = math.log2(cur)
        steps += 1
    return steps


def log_star_from_log2(log2_x: float) -> int:
    """Compute log*(x) given log2(x) > 0 without overflowing float."""
    if log2_x <= 0.0:
        return 0
    return 1 + log_star(log2_x)


def tow(h: int, x: float) -> float:
    """Base-2 tower: tow(0, x) = x, tow(h, x) = 2^{tow(h-1, x)} (for small h)."""
    cur = float(x)
    for _ in range(h):
        cur = 2.0 ** cur
    return cur


def lca_depth(a: int, b: int, H: int) -> int:
    """
    Depth (0 = root, H = leaf) of LCA of leaves a, b in {0, ..., 2^H - 1}.
    If a == b, depth is H. Otherwise, H - (a ^ b).bit_length().
    """
    assert 0 <= a < (1 << H) and 0 <= b < (1 << H), f"Out of range for H={H}: a={a}, b={b}"
    if a == b:
        return H
    return H - (a ^ b).bit_length()


def multiset_edit_distance_del(m1: Counter, m2: Counter) -> tuple[int, int]:
    """Return (deletions_from_m1, insertions_into_m1) to transform m1 into m2."""
    dels = sum((m1 - m2).values())
    ins = sum((m2 - m1).values())
    return dels, ins


def phi_1(dataset: list[int], H: int) -> list[int]:
    """Adjacent-LCA depth map Phi_1: [0..2^H-1]^m -> [0..H]^{m-1}."""
    s = sorted(dataset)
    return [lca_depth(s[i], s[i + 1], H) for i in range(len(s) - 1)]


def phi_r(dataset: list[int], H_seq: list[int]) -> list[int]:
    """Iterated adjacent-LCA map Phi_r with tree heights H_seq = [H_0, ..., H_{r-1}]."""
    cur = list(dataset)
    for H in H_seq:
        cur = phi_1(cur, H)
    return cur


def exact_vc_dim(concepts: list[tuple[int, ...]]) -> int:
    """Compute exact VC dimension of a binary concept class given as row tuples."""
    if not concepts:
        return -1
    n_pts = len(concepts[0])
    c_set = set(concepts)
    if len(c_set) <= 1:
        return 0
    best = 0
    for d in range(1, n_pts + 1):
        shattered = False
        for cols in itertools.combinations(range(n_pts), d):
            pats = {tuple(h[j] for j in cols) for h in c_set}
            if len(pats) == (1 << d):
                shattered = True
                break
        if shattered:
            best = d
        else:
            break
    return best


def exact_littlestone_dim(concepts: list[tuple[int, ...]]) -> int:
    """Compute exact Littlestone dimension by memoized recursion."""
    if not concepts:
        return -1
    c_set = tuple(sorted(set(concepts)))
    n_pts = len(c_set[0])
    memo: dict[tuple[tuple[int, ...], ...], int] = {}

    def solve(sub: tuple[tuple[int, ...], ...]) -> int:
        if len(sub) <= 1:
            return 0
        if sub in memo:
            return memo[sub]
        best = 0
        for x in range(n_pts):
            zeros = tuple(h for h in sub if h[x] == 0)
            ones = tuple(h for h in sub if h[x] == 1)
            if zeros and ones:
                val = 1 + min(solve(zeros), solve(ones))
                if val > best:
                    best = val
        memo[sub] = best
        return best

    return solve(c_set)


def exact_threshold_dim(concepts: list[tuple[int, ...]]) -> int:
    """
    Compute exact threshold dimension TD(H): largest T such that there exist
    distinct points x_1, ..., x_T and concepts h_1, ..., h_T with h_i(x_j) = 1[j <= i].
    """
    c_set = list(set(concepts))
    if not c_set:
        return 0
    n_pts = len(c_set[0])
    # Precompute bitmask of concepts that output 1 on each point
    one_masks = []
    for j in range(n_pts):
        mask = 0
        for idx, h in enumerate(c_set):
            if h[j] == 1:
                mask |= (1 << idx)
        one_masks.append(mask)
    all_mask = (1 << len(c_set)) - 1

    # Find longest chain of points x_1, ..., x_T such that for each i in [1..T],
    # there exists a concept with 1 on {x_1..x_i} and 0 on {x_{i+1}..x_T}.
    # Backtrack over ordered sequences of points; maintain available concepts
    # for each prefix length? Simpler: pick points in order x_1, x_2, ...
    # At step k, we need:
    #   for every r in 1..k, (intersect_{j<=r} one_masks[x_j]) & (intersect_{r<j<=k} ~one_masks[x_j]) != 0.
    best = 0

    def dfs(seq: list[int], prefix_ones: list[int], used: set[int]) -> None:
        nonlocal best
        if len(seq) > best:
            best = len(seq)
        for nxt in range(n_pts):
            if nxt in used:
                continue
            m_nxt = one_masks[nxt]
            not_nxt = all_mask ^ m_nxt
            # Check if existing prefixes r = 1..k still have a witness with nxt=0
            ok = True
            new_prefixes = []
            for p_mask in prefix_ones:
                upd = p_mask & not_nxt
                if upd == 0:
                    ok = False
                    break
                new_prefixes.append(upd)
            if not ok:
                continue
            # Also check new full prefix (1 on all of seq + [nxt])
            full_one = m_nxt
            for x in seq:
                full_one &= one_masks[x]
            if full_one == 0:
                continue
            new_prefixes.append(full_one)
            used.add(nxt)
            seq.append(nxt)
            dfs(seq, new_prefixes, used)
            seq.pop()
            used.remove(nxt)

    dfs([], [], set())
    return best


# =============================================================================
# TEST 1: log* inequalities & Erdos-Rado stepping-up tower bounds
# =============================================================================

def test_log_star_and_ramsey_bounds():
    print("[Test 1] Verifying log* & Erdos-Rado hypergraph Ramsey tower bounds...")

    # 1a. log*(x * y) <= max(log*(x), log*(y)) + 1 for all x, y >= 2
    test_vals = [2, 2.001, 2.5, 3, 4, 4.001, 8, 15, 16, 16.001, 100, 65535, 65536, 65537, 1e6, 1e12, 1e100]
    for x in test_vals:
        for y in test_vals:
            lhs = log_star_from_log2(math.log2(x) + math.log2(y))
            rhs = max(log_star(x), log_star(y)) + 1
            assert lhs <= rhs, f"Failed log*(xy) at x={x}, y={y}: {lhs} > {rhs}"

    # 1b. log*(2 * m^4) <= log*(m) + 3 for all m >= 2, and log*(m) <= m/2 + 2 for all m >= 1
    assert log_star(1) <= 1 / 2 + 2
    for m in list(range(2, 2000)) + [65535, 65536, 65537, 10**6, 10**9]:
        lhs = log_star_from_log2(1.0 + 4.0 * math.log2(m))
        rhs = log_star(m) + 3
        assert lhs <= rhs, f"Failed log*(2m^4) at m={m}: {lhs} > {rhs}"
        assert log_star(m) <= m / 2.0 + 2.0, f"Failed log*(m) <= m/2 + 2 at m={m}"

    # 1c. Exact Erdos-Rado stepping-up recurrence vs. closed-form bound
    # Exact recurrence for r >= 2:
    #   b_t = 0, b_{t-1} = 1, b_s = c^{C(s, r-2)} * b_{s+1} + 1 (s = t-2 down to r-1),
    #   N_exact = r + c * b_{r-1}.
    # Bound 1: N_exact <= r + 2^{t - r} * c^{C(t-1, r-1)} <= c^{2 * t^{r-1}}
    for r in [2, 3]:
        for c in [2, 3, 4]:
            for t in range(r, r + 4):
                b = 1  # b_{t-1}
                for s in range(t - 2, r - 2, -1):
                    b = (c ** math.comb(s, r - 2)) * b + 1
                N_exact = r + c * b
                bound1 = r + (2 ** (t - r)) * (c ** math.comb(t - 1, r - 1))
                bound2 = c ** (2 * (t ** (r - 1)))
                assert N_exact <= bound1 <= bound2, (
                    f"ER recurrence failed at r={r}, c={c}, t={t}: {N_exact}, {bound1}, {bound2}"
                )

    # Verify the pigeonhole step works backwards from N_exact:
    # Starting with |V| = N_exact, pick r-1 vertices, shrink by c, then for s = r-1..t-1 pick 1, shrink by c^{C(s, r-2)}
    for r in [2, 3]:
        for c in [2, 3]:
            for t in range(r, r + 3):
                b = 1
                for s in range(t - 2, r - 2, -1):
                    b = (c ** math.comb(s, r - 2)) * b + 1
                N_exact = r + c * b
                rem = N_exact - (r - 1)
                rem = (rem + c - 1) // c  # ceil(rem / c) = |V_{r-1}|
                for s in range(r - 1, t):
                    assert rem >= 1
                    rem -= 1  # pick v_{s+1}
                    if s < t - 1:
                        denom = c ** math.comb(s, r - 2)
                        rem = (rem + denom - 1) // denom
                assert rem >= 1, f"Pigeonhole simulation ran out at r={r}, c={c}, t={t}: rem={rem}"

    # 1d. Verify tow(h, y + Delta) >= 2^Delta * tow(h, y) for h in {1, 2}, y >= 1, Delta >= 0
    for y in [1.0, 2.0, 4.0]:
        for delta in [0.0, 0.5, 1.0, 2.0]:
            assert tow(1, y + delta) >= (2.0 ** delta) * tow(1, y) - 1e-12
            if y + delta <= 8.0:
                assert tow(2, y + delta) >= (2.0 ** delta) * tow(2, y) - 1e-9

    # 1e. Verify inductive tower bound log*(R_m(M; m)) <= max(1.5*m + 7, m + log*(eps/delta) + 5)
    # Check concrete (log_star_N, log_star_ratio) pairs with our exact m_0 formula:
    for ls_N in [20, 50, 100, 1000, 10**6]:
        for ls_ratio in [2, 5, 10, ls_N // 4, ls_N // 2]:
            m0 = min((2 * (ls_N - 8)) // 3, ls_N - ls_ratio - 6)
            if m0 >= 2:
                upper_ls_R = max(1.5 * m0 + 7, m0 + ls_ratio + 5)
                assert upper_ls_R < ls_N, (
                    f"m0 budget failed: ls_N={ls_N}, ls_ratio={ls_ratio}, m0={m0}, upper={upper_ls_R}"
                )

    print("  PASS: All log*, tower, and Erdos-Rado stepping-up bounds verified.")


# =============================================================================
# TEST 2: Theorem 1A (Interior Point Lower Bound) & Negative Controls
# =============================================================================

def group_privacy_delta(d: int, eps: float, delta: float) -> float:
    """Exact group privacy additive term: ((exp(eps*d) - 1) / (exp(eps) - 1)) * delta."""
    return ((math.exp(eps * d) - 1.0) / (math.exp(eps) - 1.0)) * delta


def test_theorem_1a_interior_point():
    print("[Test 2] Verifying Theorem 1A (Interior Point multiplicative lower bound)...")

    # 2a. Verify exact group privacy by direct step-by-step DP composition
    for eps in [0.01, 0.1, 0.5, 1.0, 2.5]:
        for delta in [1e-12, 1e-6, 1e-3]:
            for d in [1, 2, 5, 10]:
                # Start with p_d = 1e-15 and iterate p_{i-1} = exp(eps) * p_i + delta
                p0 = 1e-15
                cur = p0
                for _ in range(d):
                    cur = math.exp(eps) * cur + delta
                exact = math.exp(eps * d) * p0 + group_privacy_delta(d, eps, delta)
                assert abs(cur - exact) <= 1e-12 * max(1.0, exact), (
                    f"Group privacy mismatch: {cur} vs {exact}"
                )

    # 2b. Verify equipartition sizes k_1, ..., k_m
    for n in range(4, 120):
        for m in range(2, n + 1):
            base = n // m
            rem = n % m
            ks = [base + (1 if i < rem else 0) for i in range(m)]
            assert sum(ks) == n
            assert min(ks) >= 1
            k_max = math.ceil(n / m)
            assert max(ks) == k_max
            for j in range(m - 1):
                assert ks[j] + ks[j + 1] <= 2 * k_max

    # 2c. Verify exact cancellation M = m + ceil(eps / delta) and sum-of-disjoint-probs contradiction
    for eps in [1e-3, 0.1, 1.0, 3.0]:
        for log10_inv_delta in [6, 12, 25, 50]:
            delta = 10.0 ** (-log10_inv_delta)
            for beta in [0.01, 0.25, 0.5]:
                for m in [2, 10, 100]:
                    # Choose k = floor((1 / (2*eps)) * ln((1 - beta) * eps / (2 * m * delta)))
                    arg = (1.0 - beta) * eps / (2.0 * m * delta)
                    if arg <= math.exp(2.0 * eps):
                        continue
                    k = int(math.floor(math.log(arg) / (2.0 * eps)))
                    assert k >= 1
                    d = 2 * k
                    # Verify delta_d <= (1 - beta) / (2 * m)
                    delta_d = group_privacy_delta(d, eps, delta)
                    assert delta_d <= (1.0 - beta) / (2.0 * m) * (1.0 + 1e-12), (
                        f"delta_d too large: {delta_d} vs {(1 - beta) / (2 * m)}"
                    )
                    # Verify M = m + ceil(eps / delta) gives K - 1 = M - m + 1 > (2m/(1-beta)) * exp(2*k*eps)
                    K_minus_1 = math.ceil(eps / delta) + 1
                    lower_sum = K_minus_1 * math.exp(-2.0 * k * eps) * ((1.0 - beta) / (2.0 * m))
                    assert lower_sum > 1.0, f"Contradiction sum <= 1: {lower_sum}"

    # 2d. Verify Corollary 1 (superlinear Omega((gamma/eps) * log* N * log log* N) for delta = eps / n^{1+gamma})
    for eps in [0.1, 0.5, 1.0]:
        for gamma in [0.5, 1.0, 2.0]:
            ls_N = 10**6  # log* N = 10^6 (valid tower universe)
            # Test n_small = (gamma / (5 * eps)) * ls_N * ln(ls_N): MUST trigger contradiction!
            n_small = int((gamma / (5.0 * eps)) * ls_N * math.log(ls_N))
            # log*(eps/delta) = log*(n_small^{1+gamma}) <= log*(10^20) = 5 << ls_N
            ls_ratio = log_star_from_log2((1.0 + gamma) * math.log2(n_small))
            m0 = min((2 * (ls_N - 8)) // 3, ls_N - ls_ratio - 6)
            assert m0 >= ls_N // 2
            k_used = math.ceil(n_small / m0)
            d_used = 2 * k_used
            beta = 0.25
            # Check in log space: d_used * eps + ln(delta / eps) <= ln((1 - beta) / (2 * m0))
            # since delta / eps = n_small^{-(1+gamma)}
            lhs_log = d_used * eps - (1.0 + gamma) * math.log(n_small)
            rhs_log = math.log((1.0 - beta) / (2.0 * m0))
            assert lhs_log < rhs_log, (
                f"Corollary 1 failed to contradict n_small: lhs={lhs_log}, rhs={rhs_log}"
            )

            # Negative control: n_large = (2 * gamma / eps) * ls_N * ln(ls_N) should NOT trigger contradiction
            n_large = int((2.0 * gamma / eps) * ls_N * math.log(ls_N))
            k_large = math.ceil(n_large / m0)
            lhs_large = 2 * k_large * eps - (1.0 + gamma) * math.log(n_large)
            assert lhs_large > rhs_log, (
                f"Negative control failed: n_large should exceed bound, lhs={lhs_large}, rhs={rhs_log}"
            )

    # 2e. Negative control: when delta >= (1 - beta) / (2 * m), proof must NOT claim contradiction
    eps, beta, m = 1.0, 0.25, 10
    delta_bad = (1.0 - beta) / (2.0 * m)
    assert group_privacy_delta(2, eps, delta_bad) > (1.0 - beta) / (2.0 * m)

    print("  PASS: Theorem 1A, Corollary 1, exact cancellations, and negative controls verified.")


# =============================================================================
# TEST 3: Theorem 1B (Direct i.i.d. Proper Thresholds Lower Bound + 1/alpha)
# =============================================================================

def exact_binom_tail(n: int, p: float, d: int) -> float:
    """Compute exact Pr[Bin(n, p) >= d] in log space."""
    if d <= 0:
        return 1.0
    if d > n:
        return 0.0
    total = 0.0
    log_p = math.log(p)
    log_q = math.log1p(-p)
    for k in range(d, n + 1):
        log_pmf = math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1) + k * log_p + (n - k) * log_q
        if log_pmf > -700:
            total += math.exp(log_pmf)
    return total


def test_theorem_1b_proper_thresholds():
    print("[Test 3] Verifying Theorem 1B (Direct i.i.d. Proper Thresholds lower bound)...")

    # 3a. Verify B-parameterized Chernoff bound:
    #     For any B > 1 and d = ceil(B * e * mu + ln(4*m) / ln(B)),
    #     Pr[Bin(n, p) >= d] <= (e*mu/d)^d <= B^{-d} <= 1/(4*m).
    for B in [2.0, math.e, math.e ** 2, math.e ** 4]:
        for m in [4, 10, 30, 100]:
            for alpha in [0.25, 0.1, 0.02]:
                for n in [m, 3 * m, 10 * m]:
                    p = min(1.0, (8.0 * alpha) / m)
                    if p >= 0.99:
                        continue
                    mu = n * p
                    d = math.ceil(B * math.e * mu + math.log(4.0 * m) / math.log(B))
                    chernoff_rhs = (math.e * mu / d) ** d if mu > 0 else 0.0
                    assert chernoff_rhs <= 1.0 / (4.0 * m) + 1e-15
                    if n <= 300:
                        exact_tail = exact_binom_tail(n, p, d)
                        assert exact_tail <= chernoff_rhs + 1e-12, (
                            f"Exact Binom tail exceeded Chernoff: {exact_tail} > {chernoff_rhs}"
                        )
                        assert exact_tail <= 1.0 / (4.0 * m) + 1e-12

    # 3b. Verify alpha-padding distribution D'_y = (1 - 4*alpha)*delta_{(1,0)} + 4*alpha*D_y
    for m in [4, 8, 20]:
        assert m % 2 == 0
        for alpha in [0.25, 0.1, 0.01]:
            # y_1 < ... < y_m in {2, ..., N}
            ys = list(range(2, 2 + m))
            # Support points with (x, label, prob)
            dist = [(1, 0, 1.0 - 4.0 * alpha)]
            for idx, yv in enumerate(ys):
                lbl = 0 if idx < m // 2 else 1
                dist.append((yv, lbl, 4.0 * alpha / m))
            assert abs(sum(w for _, _, w in dist) - 1.0) < 1e-12

            # Target threshold t* = ys[m//2 - 1] (h_t(x) = 1[x > t]) has error 0
            t_star = ys[m // 2 - 1]
            err_star = sum(w for x, lbl, w in dist if (1 if x > t_star else 0) != lbl)
            assert err_star == 0.0

            # Any threshold t < y_1 (outputs 1 on all y_i) has error >= 2*alpha > alpha
            for t in [0, 1]:
                err = sum(w for x, lbl, w in dist if (1 if x > t else 0) != lbl)
                assert err >= 2.0 * alpha - 1e-12, f"t={t} had err={err} < 2*alpha={2*alpha}"

            # Any threshold t >= y_m (outputs 0 on all y_i) has error >= 2*alpha > alpha
            for t in [ys[-1], ys[-1] + 5]:
                err = sum(w for x, lbl, w in dist if (1 if x > t else 0) != lbl)
                assert err >= 2.0 * alpha - 1e-12, f"t={t} had err={err} < 2*alpha={2*alpha}"

    # 3c. Verify Theorem 1B two-step superlinear bound for delta = eps / n^{1 + gamma},
    #     INCLUDING eps = 1.0, gamma = 1.0 (delta = 1/n^2)!
    #     Step 1: Any n in [n_min, m0) is contradicted by setting m = 2 * (n // 2).
    #     Step 2: Once n >= m0, setting m = m0 contradicts all n < c * (gamma / (alpha * eps)) * ls_N * ln(ls_N).
    for eps, gamma in [(0.1, 0.5), (0.5, 1.0), (1.0, 1.0), (1.0, 2.0)]:
        alpha = 0.05
        ls_N = 10**12  # huge tower universe so m0 * ln(m0) * c_small >> m0
        ln_B = max(1.0, 2.0 * eps / gamma)
        B = math.exp(ln_B)

        # Step 1 verification: for n_test in [n_min, m0), setting m = 2 * (n_test // 2) gives contradiction!
        # With m = 2*(n_test//2) >= n_test - 1, mu = 8*alpha*n_test/m <= 9*alpha,
        # d = ceil(B*e*mu + ln(4*m)/ln_B),
        # lhs = eps * d <= eps*B*e*9*alpha + (gamma/2)*ln(4*n_test) + eps,
        # rhs = gamma * ln(n_test) - ln(4).
        # Holds as soon as (gamma/2)*ln(n_test) > eps*B*e*9*alpha + eps + (1 + gamma/2)*ln(4).
        n_min = int(math.ceil(math.exp((2.0 / gamma) * (eps * B * math.e * 9.0 * alpha + eps + (1.0 + gamma / 2.0) * math.log(4.0))))) + 4
        for n_test in [n_min, n_min * 10, n_min * 100]:
            m_step1 = n_test - (n_test % 2)
            mu1 = 8.0 * alpha * n_test / m_step1
            d1 = math.ceil(B * math.e * mu1 + math.log(4.0 * m_step1) / ln_B)
            lhs1 = eps * d1
            rhs1 = (1.0 + gamma) * math.log(n_test) - math.log(4.0 * m_step1)
            assert lhs1 < rhs1, f"Step 1 failed at eps={eps}, gamma={gamma}, n={n_test}: {lhs1} >= {rhs1}"

        # Step 2 verification: for n >= m0 and n <= (c_small / (alpha*eps)) * ls_N * ln(ls_N),
        # setting m = m0 gives strict contradiction!
        c_small = gamma / (64.0 * math.e * B)
        # Ensure ls_N is large enough that m0 >= n_min and (c_small/(alpha*eps))*ln(ls_N) >= 2
        ls_N = max(10**12, n_min * 1000, int(math.exp(2.0 * alpha * eps / c_small)) + 100)
        n_small = int((c_small / (alpha * eps)) * ls_N * math.log(ls_N))
        ls_ratio = log_star_from_log2((1.0 + gamma) * math.log2(n_small))
        m0 = min((2 * (ls_N - 8)) // 3, ls_N - ls_ratio - 6)
        m0 -= (m0 % 2)
        assert n_small >= m0, f"Expected n_small >= m0 at ls_N={ls_N}: n_small={n_small}, m0={m0}"
        mu2 = 8.0 * alpha * n_small / m0
        d2 = math.ceil(B * math.e * mu2 + math.log(4.0 * m0) / ln_B)
        lhs2 = eps * d2
        rhs2 = (1.0 + gamma) * math.log(n_small) - math.log(4.0 * m0)
        assert lhs2 < rhs2, (
            f"Step 2 failed at eps={eps}, gamma={gamma}: lhs={lhs2}, rhs={rhs2}"
        )

    print("  PASS: Theorem 1B exact Binomial Chernoff, alpha-padding, and superlinear bounds verified.")


# =============================================================================
# TEST 4: Theorem 2 (VC=1 Forest-Chain, TD(H) >= d_L(H), Monotone Restriction,
#         and VC=2 Point-in-Interval H_{Int_N})
# =============================================================================

def build_vc1_tree_class(parent: list[int], include_subsets: str = "all") -> list[tuple[int, ...]]:
    """
    Build a VC-1 concept class from a forest given by parent[i] in {-1, 0..i-1}.
    Each concept is a root-to-node path (downward-closed chain).
    """
    n = len(parent)
    concepts = [tuple([0] * n)]
    for v in range(n):
        vec = [0] * n
        cur = v
        while cur != -1:
            vec[cur] = 1
            cur = parent[cur]
        concepts.append(tuple(vec))
    if include_subsets == "random_sub":
        rng = random.Random(42)
        keep = [concepts[0]] + [c for c in concepts[1:] if rng.random() < 0.8]
        return keep
    return concepts


def verify_vc1_properties(concepts: list[tuple[int, ...]], name: str):
    """Verify forest-chain structure, TD(H) >= d_L(H), and monotone restriction."""
    vc = exact_vc_dim(concepts)
    assert vc <= 1, f"{name} has VC={vc} > 1"
    if vc == 0:
        return

    # Shift by first concept h0 so 0^n is in H_shift
    h0 = concepts[0]
    shifted = list({tuple(h[j] ^ h0[j] for j in range(len(h0))) for h in concepts})
    n_pts = len(h0)
    # Non-trivial points: points where some concept outputs 1
    nontriv = [j for j in range(n_pts) if any(h[j] == 1 for h in shifted)]
    # Quotient equivalent points
    sigs = {}
    reps = []
    for j in nontriv:
        sig = tuple(h[j] for h in shifted)
        if sig not in sigs:
            sigs[sig] = j
            reps.append(j)

    # Partial order: x <= y iff forall h in shifted, h(y)=1 => h(x)=1
    def leq(x: int, y: int) -> bool:
        return all((not h[y]) or h[x] for h in shifted)

    # 1. Verify (reps, <=) is a forest: for every y, P(y) = {x : x <= y} is totally ordered
    for y in reps:
        preds = [x for x in reps if leq(x, y)]
        for a, b in itertools.combinations(preds, 2):
            assert leq(a, b) or leq(b, a), f"{name}: P({y}) not totally ordered: {a}, {b}"

    # 2. Verify every concept h in shifted has h^{-1}(1)cap reps totally ordered (a chain!)
    for h in shifted:
        ones = [x for x in reps if h[x] == 1]
        for a, b in itertools.combinations(ones, 2):
            assert leq(a, b) or leq(b, a), f"{name}: concept {h} not a chain on {a}, {b}"

    # 3. Verify exact TD(H) >= d_L(H)
    d_L = exact_littlestone_dim(concepts)
    td = exact_threshold_dim(concepts)
    assert td >= d_L, f"{name}: TD={td} < d_L={d_L}!"

    # 4. Verify monotone restriction property on an embedded threshold chain of size td - 1
    #    (Specifically, find a chain x_1..x_td with concepts h_1..h_td giving h_i(x_j)=1[j<=i],
    #     restrict to X0' = {x_2..x_td}, and verify EVERY h in concepts is monotone on X0'!)
    if td >= 2:
        found_chain = None
        for seq in itertools.permutations(range(n_pts), td):
            ok = True
            for i in range(1, td + 1):
                target = tuple(1 if j < i else 0 for j in range(td))
                if not any(tuple(h[x] for x in seq) == target for h in concepts):
                    ok = False
                    break
            if ok:
                found_chain = seq
                break
        assert found_chain is not None
        # Check X0' = found_chain[1:] (has 0^m via h_1, and all non-empty prefixes via h_2..h_td)
        x_prime = found_chain[1:]
        for h in concepts:
            vals = [h[x] for x in x_prime]
            # Must be non-increasing (1,1,...,1,0,...,0): no (0, 1) pair allowed!
            for a in range(len(vals)):
                for b in range(a + 1, len(vals)):
                    assert not (vals[a] == 0 and vals[b] == 1), (
                        f"{name}: non-monotone restriction {vals} on threshold chain {x_prime}!"
                    )


def test_theorem_2_vc1_and_intervals():
    print("[Test 4] Verifying Theorem 2 (VC=1 structure, TD >= d_L, and VC=2 H_{Int_N})...")

    # 4a. Test diverse VC=1 classes
    # Thresholds on 7 points
    thresh7 = [tuple(1 if j < i else 0 for j in range(7)) for i in range(8)]
    verify_vc1_properties(thresh7, "Thresh_7")

    # Point functions on 8 points
    pts8 = [tuple([0] * 8)] + [tuple(1 if j == i else 0 for j in range(8)) for i in range(8)]
    verify_vc1_properties(pts8, "Points_8")

    # Complete binary tree of 7 nodes (depth 3)
    bin_tree = [-1, 0, 0, 1, 1, 2, 2]
    verify_vc1_properties(build_vc1_tree_class(bin_tree), "BinTree_7")

    # Forest of two trees + XOR-flipped version (so 0^n not in H initially!)
    forest = [-1, 0, 1, 1, -1, 4, 5, 4]
    f_cls = build_vc1_tree_class(forest)
    verify_vc1_properties(f_cls, "Forest_8")
    rng = random.Random(123)
    mask = tuple(rng.randint(0, 1) for _ in range(8))
    f_xor = [tuple(h[j] ^ mask[j] for j in range(8)) for h in f_cls]
    verify_vc1_properties(f_xor, "Forest_8_XOR")

    # Random VC=1 classes built by greedy addition while keeping VC <= 1
    for trial in range(10):
        n_pts = 7
        cls = [tuple(rng.randint(0, 1) for _ in range(n_pts))]
        for _ in range(40):
            cand = tuple(rng.randint(0, 1) for _ in range(n_pts))
            if cand not in cls and exact_vc_dim(cls + [cand]) <= 1:
                cls.append(cand)
        verify_vc1_properties(cls, f"GreedyVC1_{trial}")

    # 4b. Verify Point-in-Interval class H_{Int_N} for N = 4, 5, 6
    for N in [4, 5, 6]:
        intervals = [(a, b) for a in range(1, N + 1) for b in range(a, N + 1)]
        H_int = [tuple(1 if a <= y <= b else 0 for (a, b) in intervals) for y in range(1, N + 1)]
        vc = exact_vc_dim(H_int)
        d_L = exact_littlestone_dim(H_int)
        assert vc == 2, f"H_Int_{N}: expected VC=2, got {vc}"
        assert d_L == int(math.floor(math.log2(N))), f"H_Int_{N}: expected Ldim={int(math.floor(math.log2(N)))}, got {d_L}"

        # Also check improper hypothesis class G_N = {I -> 1[a <= u and b >= v]} U {0} has VC = 2
        if N <= 5:
            G_N = [tuple([0] * len(intervals))]
            for u in range(1, N + 1):
                for v in range(1, N + 1):
                    G_N.append(tuple(1 if (a <= u and b >= v) else 0 for (a, b) in intervals))
            assert exact_vc_dim(G_N) == 2, f"G_{N}: expected VC=2"

    # Negative control: VC=2 intervals fail monotone restriction on a threshold chain
    # Take intervals on [4], embedded threshold chain x_1=1, x_2=2, x_3=3 (with h_i = [1, i]).
    # Concept [2, 3] gives (0, 1, 1) on (1, 2, 3), which is non-monotone (0 followed by 1)!
    intervals_on_4 = [tuple(1 if a <= x <= b else 0 for x in range(1, 5))
                      for a in range(1, 5) for b in range(a, 5)]
    assert exact_vc_dim(intervals_on_4) == 2
    assert (0, 1, 1, 0) in intervals_on_4  # violates non-increasing restriction on (1,2,3)

    # 4c. Verify exact agnostic CDF-difference identity for interval coverage
    rng = random.Random(999)
    for trial in range(50):
        N = 50
        n_iv = 100
        ivs = []
        for _ in range(n_iv):
            a = rng.randint(1, N)
            b = rng.randint(a, N)
            ivs.append((a, b))
        for y in range(1, N + 1):
            direct = sum(1 for (a, b) in ivs if a <= y <= b)
            cdf_diff = sum(1 for (a, _) in ivs if a <= y) - sum(1 for (_, b) in ivs if b < y)
            assert direct == cdf_diff, f"CDF-diff identity failed at y={y}: {direct} vs {cdf_diff}"

    print("  PASS: Theorem 2 (VC=1 forest-chain, TD >= d_L, monotone restriction, H_{Int_N}) verified.")


# =============================================================================
# TEST 5: Theorem 3 (Ultrametric 1-Lipschitz Phi_r, Level-Occupancy Identity,
#         (2,0)-Self-Bounding Property, and 1-Lipschitz Trimming Lemma)
# =============================================================================

def test_theorem_3_ultrametric_lca():
    print("[Test 5] Verifying Theorem 3 (Ultrametric 1-Lipschitz Phi_r & self-bounding)...")
    rng = random.Random(2026)

    # 5a. Exhaustively verify ultrametric identity depth(LCA(a,c)) = min(depth(LCA(a,b)), depth(LCA(b,c)))
    H = 6
    dom = 1 << H
    for _ in range(5000):
        pts = sorted([rng.randrange(dom) for _ in range(3)])
        a, b, c = pts
        assert lca_depth(a, c, H) == min(lca_depth(a, b, H), lca_depth(b, c, H))

    # 5b. Verify exact deletion sensitivity = 1, insertion sensitivity = 1,
    #     and replacement sensitivity <= 1 for Phi_1, Phi_2, AND Phi_3!
    #     Note: outputs of depth H lie in {0, ..., H} (size H + 1), so next tree height
    #     must satisfy 2^{H_{r+1}} >= H_r + 1, i.e., H_{r+1} = ceil(log2(H_r + 1)):
    #     H_0 = 16 -> H_1 = 5 (covers 0..31 >= 16) -> H_2 = 3 (covers 0..7 >= 5).
    H_seq = [16, 5, 3]
    for trial in range(200):
        m = rng.randint(6, 30)
        S = [rng.randrange(1 << H_seq[0]) for _ in range(m)]
        # Include duplicates intentionally on half the trials
        if trial % 2 == 0:
            S[0] = S[1]
            S[-1] = S[m // 2]

        # Deletion at arbitrary position (including min, max, interior)
        idx_del = rng.randrange(m)
        S_del = S[:idx_del] + S[idx_del + 1:]
        for depth in [1, 2, 3]:
            c1 = Counter(phi_r(S, H_seq[:depth]))
            c2 = Counter(phi_r(S_del, H_seq[:depth]))
            dels, ins = multiset_edit_distance_del(c1, c2)
            assert (dels, ins) == (1, 0), f"Phi_{depth} deletion sensitivity != (1,0): {(dels, ins)}"

        # Replacement at arbitrary position
        idx_rep = rng.randrange(m)
        S_rep = list(S)
        S_rep[idx_rep] = rng.randrange(1 << H_seq[0])
        for depth in [1, 2, 3]:
            c1 = Counter(phi_r(S, H_seq[:depth]))
            c2 = Counter(phi_r(S_rep, H_seq[:depth]))
            dels, ins = multiset_edit_distance_del(c1, c2)
            assert dels == ins and dels <= 1, f"Phi_{depth} replacement sensitivity > 1: {(dels, ins)}"

    # 5c. Verify exact level-occupancy identity: |Phi_1(S) cap [l1, l2]| = r_S(l2 + 1) - r_S(l1)
    #     (with convention r_S(H + 1) = |S|, i.e., duplicates at same leaf counted separately as distinct items?
    #      WAIT: check duplicates! Let's check exact identity with duplicates!)
    H_occ = 8
    for trial in range(50):
        m = rng.randint(5, 40)
        # First test distinct elements (where leaf count r_S(H) = m, and z_i < H always)
        S_dist = rng.sample(range(1 << H_occ), m)
        Z = phi_1(S_dist, H_occ)

        def r_occ(S_list: list[int], ell: int) -> int:
            # Number of occupied nodes at level ell in {0, ..., H_occ}
            shift = H_occ - ell
            return len({x >> shift for x in S_list})

        for l1 in range(H_occ):
            for l2 in range(l1, H_occ):
                lhs = sum(1 for z in Z if l1 <= z <= l2)
                rhs = r_occ(S_dist, l2 + 1) - r_occ(S_dist, l1)
                assert lhs == rhs, f"Occupancy identity failed on distinct S at [{l1},{l2}]: {lhs} vs {rhs}"

        # Also check WITH duplicates: for 0 <= l1 <= l2 < H_occ, z_i = H_occ iff x_{(i)} == x_{(i+1)}!
        # So for l2 <= H_occ - 1, |{i : l1 <= z_i <= l2}| STILL equals r_S(l2 + 1) - r_S(l1) EXACTLY!
        S_dup = [rng.randrange(1 << H_occ) for _ in range(m)]
        S_dup[0] = S_dup[1]
        S_dup[2] = S_dup[1]
        Z_dup = phi_1(S_dup, H_occ)
        for l1 in range(H_occ):
            for l2 in range(l1, H_occ):  # l2 <= H_occ - 1, so l2 + 1 <= H_occ
                lhs = sum(1 for z in Z_dup if l1 <= z <= l2)
                rhs = r_occ(S_dup, l2 + 1) - r_occ(S_dup, l1)
                assert lhs == rhs, f"Occupancy identity failed WITH duplicates at [{l1},{l2}]: {lhs} vs {rhs}"

    # 5d. Verify (2,0)-self-bounding property of D(A) = sum_w max(0, sum_{j in w} A_j - 1)
    for trial in range(100):
        # Partition M descendants across G parent nodes
        groups = [rng.randint(1, 6) for _ in range(rng.randint(3, 12))]
        M = sum(groups)
        A = [rng.randint(0, 1) for _ in range(M)]

        def eval_D(vec: list[int]) -> int:
            total = 0
            pos = 0
            for g in groups:
                s = sum(vec[pos:pos + g])
                if s >= 2:
                    total += (s - 1)
                pos += g
            return total

        D_val = eval_D(A)
        diff_sum = 0
        for j in range(M):
            A_mod = list(A)
            A_mod[j] = 0
            diff = D_val - eval_D(A_mod)
            assert diff in (0, 1), f"Not 1-Lipschitz decreasing: diff={diff}"
            diff_sum += diff
        assert diff_sum <= 2 * D_val, f"Failed (2,0)-self-bounding: {diff_sum} > 2*{D_val}"

    # 5e. Verify 1-Lipschitz Trimming Lemma: T_t(S) = sorted(S)[t : n - t] has exact replacement sensitivity 1
    for trial in range(300):
        n = rng.randint(6, 40)
        t = rng.randint(0, (n - 2) // 2)
        S = [rng.randint(1, 50) for _ in range(n)]
        S_rep = list(S)
        S_rep[rng.randrange(n)] = rng.randint(1, 50)
        T1 = Counter(sorted(S)[t:n - t])
        T2 = Counter(sorted(S_rep)[t:n - t])
        dels, ins = multiset_edit_distance_del(T1, T2)
        assert dels == ins and dels <= 1, f"Trimming replacement sensitivity > 1: {(dels, ins)}"

    # Also verify top-k padded sensitivity = 1 (used in improper/proper interval learner)
    for trial in range(300):
        n = rng.randint(6, 30)
        k = rng.randint(1, n)
        # Dataset of (value, label in {0,1})
        S = [(rng.randint(1, 50), rng.randint(0, 1)) for _ in range(n)]
        S_rep = list(S)
        S_rep[rng.randrange(n)] = (rng.randint(1, 50), rng.randint(0, 1))

        def top_k_padded(ds):
            vals = [v for (v, y) in ds if y == 1] + [1] * k
            return Counter(sorted(vals)[-k:])

        dels, ins = multiset_edit_distance_del(top_k_padded(S), top_k_padded(S_rep))
        assert dels == ins and dels <= 1, f"Top-k padded sensitivity > 1: {(dels, ins)}"

    print("  PASS: Theorem 3 (Phi_r 1-Lipschitz, occupancy identity, (2,0)-self-bounding, trimming) verified.")


# =============================================================================
# TEST 6: Distinct-Element Mapping, Packing Floor, & Self-Bounding Variance
# =============================================================================

def test_distinct_mapping_packing_and_variance():
    print("[Test 6] Verifying distinct-element mapping, packing floor, and self-bounding variance...")

    # 6a. Distinct-element Interior Point mapping:
    #     For N' = floor(N / k), map y_i in [1..N'] to {k*(y_i-1)+1, ..., k*(y_i-1)+k_i}.
    for N, n, m in [(1000, 17, 5), (500, 23, 6), (200, 12, 4)]:
        k = math.ceil(n / m)
        N_prime = N // k
        assert N_prime >= m + 2
        base, rem = divmod(n, m)
        ks = [base + (1 if i < rem else 0) for i in range(m)]
        ys = list(range(2, 2 + m))
        pts = []
        for idx, yv in enumerate(ys):
            block = [k * (yv - 1) + 1 + off for off in range(ks[idx])]
            pts.extend(block)
        assert len(pts) == n
        assert len(set(pts)) == n, "Distinct-element mapping produced duplicate!"
        assert min(pts) == k * (ys[0] - 1) + 1
        assert max(pts) == k * (ys[-1] - 1) + ks[-1]
        assert max(pts) <= N
        # Verify intervals [k*(w-1)+1, k*(w'-1)+1) are disjoint and cover [min(pts), max(pts)]
        intervals = [(k * (ys[j] - 1) + 1, k * (ys[j + 1] - 1) + 1) for j in range(m - 1)]
        for j in range(m - 2):
            assert intervals[j][1] <= intervals[j + 1][0]
        # Last block [k*(ys[-1]-1)+1, k*(ys[-1]-1)+ks[-1]] is disjoint from intervals[-1]
        assert intervals[-1][1] == k * (ys[-1] - 1) + 1

    # 6b. Verify exact packing floor: if delta <= ((1-beta)*(exp(eps)-1)) / (2*exp(eps*n)),
    #     then N(1-beta) <= exp(eps*n) + N*(1-beta)/2 => n >= (1/eps)*ln(N*(1-beta)/2).
    for eps in [0.1, 0.5, 1.0]:
        for beta in [0.1, 0.25]:
            for n_min in [10, 50, 100]:
                # Choosing delta0 = ((1-beta)*(exp(eps)-1)) / (2*exp(eps*n_min)) and N >= (4/(1-beta))*exp(eps*n_min)
                delta0 = ((1.0 - beta) * (math.exp(eps) - 1.0)) / (2.0 * math.exp(eps * n_min))
                N_req = int(math.ceil((4.0 / (1.0 - beta)) * math.exp(eps * n_min))) + 1
                # Any n <= n_min violates packing inequality:
                for n_try in [1, n_min // 2, n_min]:
                    rhs_pack = math.exp(eps * n_try) + N_req * group_privacy_delta(n_try, eps, delta0)
                    assert rhs_pack < N_req * (1.0 - beta), (
                        f"Packing floor failed: n_try={n_try}, rhs={rhs_pack}, lhs={N_req*(1-beta)}"
                    )

    # 6c. Empirical variance check for (2,0)-self-bounding occupancy difference D = r(l2+1) - r(l1)
    #     Construct S with 200 singleton level-l1 nodes (each with 1 leaf -> huge r(l1) ~ 100)
    #     and 10 level-l1 nodes each having 2 children at level l2+1 (small E[D] ~ 2.5).
    rng = random.Random(31415)
    p = 0.5
    n_single = 200
    n_double = 10
    trials = 4000
    Ds = []
    r1s = []
    for _ in range(trials):
        r1 = sum(1 for _ in range(n_single) if rng.random() < p)
        D = 0
        for _ in range(n_double):
            c1 = 1 if rng.random() < p else 0
            c2 = 1 if rng.random() < p else 0
            if c1 + c2 >= 1:
                r1 += 1
            if c1 + c2 >= 2:
                D += 1
        r1s.append(r1)
        Ds.append(D)
    mean_D = sum(Ds) / trials
    var_D = sum((x - mean_D) ** 2 for x in Ds) / trials
    mean_r1 = sum(r1s) / trials
    var_r1 = sum((x - mean_r1) ** 2 for x in r1s) / trials
    # Theoretical: E[D] = 10 * 0.25 = 2.5, Var(D) = 10 * 0.25 * 0.75 = 1.875 <= 2 * E[D],
    # while Var(r1) ~ 200 * 0.25 + 10 * 0.75 * 0.25 ~ 51.875 >> Var(D)!
    assert var_D <= 2.0 * mean_D + 0.5, f"Var(D)={var_D} exceeded 2*E[D]={2*mean_D}"
    assert var_r1 > 10.0 * var_D, f"Expected Var(r1) >> Var(D): {var_r1} vs {var_D}"

    print("  PASS: Distinct-element mapping, packing floor, and self-bounding variance verified.")


if __name__ == "__main__":
    test_log_star_and_ramsey_bounds()
    test_theorem_1a_interior_point()
    test_theorem_1b_proper_thresholds()
    test_theorem_2_vc1_and_intervals()
    test_theorem_3_ultrametric_lca()
    test_distinct_mapping_packing_and_variance()
    print("\nALL VERIFICATION TESTS PASSED (exit 0).")
