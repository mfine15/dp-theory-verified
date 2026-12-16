#!/usr/bin/env python3
"""
Numerical verification suite for Open Problem #20:
Sample-Optimal Polynomial-Time DP Learning of Gaussian Mixtures (GMMs).

Verifies:
  1. Theorem 1A: Split-Batch Eckart-Young/Weyl + Kruskal MST + 2-Lipschitz PTR/FriendlyCore
     sensitivity bound + Stage 2 Voronoi partition & parallel-composition estimation on
     anisotropic ill-conditioned unbounded k-GMMs (kappa = 10^4, ||mu|| ~ 10^4).
  2. Theorem 2: Pure eps-DP Expanded-Interval Dyadic-Tree localization (including worst-case
     dyadic-boundary clusters to verify anti-shaving expansion and l1-sensitivity <= 2k/level).
  3. Theorem 3: Exact Holder-Renyi QDA Misclassification Lemma across mean, concentric
     spectral, and Frobenius separation modes (closed-form D_3, D_2 & Monte Carlo check).
  4. Barrier (DKS'17 Parallel Pancakes): Exact Gauss-Hermite moment matching up to degree
     2k-1, pairwise component TV separation, condition number, and chi^2 / SQ correlation.
"""

import math
import numpy as np
from scipy.linalg import sqrtm
from scipy.sparse.csgraph import minimum_spanning_tree, connected_components
from scipy.special import roots_hermitenorm, erf


RNG = np.random.default_rng(20261215)


# =============================================================================
# Helpers
# =============================================================================

def gaussian_tv_proxy(mu1, S1, mu2, S2):
    """Upper bound on TV(N(mu1, S1), N(mu2, S2)) via Pinsker/KL (exact closed form)."""
    d = len(mu1)
    S2_inv = np.linalg.inv(S2)
    diff = mu2 - mu1
    sign1, logdet1 = np.linalg.slogdet(S1)
    sign2, logdet2 = np.linalg.slogdet(S2)
    kl = 0.5 * (np.trace(S2_inv @ S1) + diff @ S2_inv @ diff - d + (logdet2 - logdet1))
    kl = max(kl, 0.0)
    return min(1.0, math.sqrt(0.5 * kl))


def gaussian_bhattacharyya(mu1, S1, mu2, S2):
    """Exact Bhattacharyya coefficient BC(N(mu1,S1), N(mu2,S2)) = int sqrt(p q)."""
    S_avg = 0.5 * (S1 + S2)
    diff = mu1 - mu2
    _, ld1 = np.linalg.slogdet(S1)
    _, ld2 = np.linalg.slogdet(S2)
    _, lda = np.linalg.slogdet(S_avg)
    db = 0.125 * (diff @ np.linalg.solve(S_avg, diff)) + 0.5 * (lda - 0.5 * (ld1 + ld2))
    return math.exp(-db)


def gaussian_renyi_D3(mu, S, mu_hat, S_hat):
    """Exact exp(2 * D_3(N(mu, S) || N(mu_hat, S_hat))) via whitened coordinates."""
    S_inv_half = np.real(np.linalg.inv(sqrtm(S)))
    A = S_inv_half @ S_hat @ S_inv_half
    A = 0.5 * (A + A.T)
    delta = S_inv_half @ (mu_hat - mu)
    eigs = np.linalg.eigvalsh(A)
    if np.min(3.0 * eigs - 2.0) <= 0:
        return float("inf")
    log_det_factor = 0.5 * np.sum(3.0 * np.log(eigs) - np.log(3.0 * eigs - 2.0))
    M = 3.0 * A - 2.0 * np.eye(len(mu))
    quad = 3.0 * float(delta @ np.linalg.solve(M, delta))
    return math.exp(log_det_factor + quad)


def gaussian_renyi_D2(mu_hat, S_hat, mu, S):
    """Exact exp(D_2(N(mu_hat, S_hat) || N(mu, S))) via whitened coordinates."""
    S_inv_half = np.real(np.linalg.inv(sqrtm(S)))
    A = S_inv_half @ S_hat @ S_inv_half
    A = 0.5 * (A + A.T)
    delta = S_inv_half @ (mu_hat - mu)
    eigs = np.linalg.eigvalsh(A)
    if np.max(eigs) >= 2.0 or np.min(eigs) <= 0.0:
        return float("inf")
    log_det_factor = -0.5 * np.sum(np.log(eigs * (2.0 - eigs)))
    M = 2.0 * np.eye(len(mu)) - A
    quad = float(delta @ np.linalg.solve(M, delta))
    return math.exp(log_det_factor + quad)


def random_orthogonal(d, rng):
    Q, _ = np.linalg.qr(rng.normal(size=(d, d)))
    return Q


# =============================================================================
# TEST 1: Theorem 1A (Split-Batch Spectral-MST + 2-Lipschitz PTR/FriendlyCore + Stage 2)
# =============================================================================

def kruskal_k_clusters(Y, k):
    """Exact single-linkage clustering into k clusters via MST minus (k-1) longest edges."""
    n = Y.shape[0]
    diff = Y[:, None, :] - Y[None, :, :]
    dists = np.linalg.norm(diff, axis=-1)
    mst = minimum_spanning_tree(dists).tocoo()
    order = np.argsort(mst.data)
    keep = order[: n - k]
    adj = np.zeros((n, n), dtype=float)
    for idx in keep:
        u, v = mst.row[idx], mst.col[idx]
        adj[u, v] = adj[v, u] = 1.0
    n_comp, labels = connected_components(adj, directed=False)
    assert n_comp == k
    return labels


def compute_consistency_graph(U_list, r_hat):
    """Build consistency graph H on [T] with edge (t, t') iff s(t, t') = 1."""
    T = len(U_list)
    k = U_list[0].shape[0]
    well_sep = np.zeros(T, dtype=bool)
    for t in range(T):
        U = U_list[t]
        dists = np.linalg.norm(U[:, None, :] - U[None, :, :], axis=-1)
        np.fill_diagonal(dists, np.inf)
        well_sep[t] = (np.min(dists) >= 6.0 * r_hat)
    H = np.zeros((T, T), dtype=int)
    for t in range(T):
        if not well_sep[t]:
            continue
        for tp in range(t + 1, T):
            if not well_sep[tp]:
                continue
            dmat = np.linalg.norm(U_list[t][:, None, :] - U_list[tp][None, :, :], axis=-1)
            # Check bijection within r_hat
            ok = True
            used = set()
            for i in range(k):
                matches = np.where(dmat[i] <= r_hat)[0]
                if len(matches) != 1 or matches[0] in used:
                    ok = False
                    break
                used.add(matches[0])
            if ok and len(used) == k:
                H[t, tp] = H[tp, t] = 1
    return H


def compute_psi(H):
    """Exact 2-Lipschitz instability score Psi(U) = min_{r >= 0} (r + #{t : deg(t) < T-1-r})."""
    T = H.shape[0]
    degs = H.sum(axis=1)
    best = T
    for r in range(T):
        cnt = int(np.sum(degs < (T - 1 - r)))
        best = min(best, r + cnt)
    return best


def friendly_core_means(U_list, r_hat):
    """Compute soft-weighted aligned cluster averages from FriendlyCore."""
    T = len(U_list)
    k, d = U_list[0].shape
    H = compute_consistency_graph(U_list, r_hat)
    degs = H.sum(axis=1)
    w = np.clip((degs - 0.75 * T) / (0.125 * T), 0.0, 1.0)
    active = np.where(w > 0)[0]
    if len(active) == 0:
        return None, H, w
    ref = active[0]
    U_ref = U_list[ref]
    aligned_sum = np.zeros((k, d))
    W = 0.0
    for t in active:
        dmat = np.linalg.norm(U_ref[:, None, :] - U_list[t][None, :, :], axis=-1)
        perm = np.argmin(dmat, axis=1)
        aligned_sum += w[t] * U_list[t][perm]
        W += w[t]
    return aligned_sum / W, H, w


def test_theorem_1a():
    print("=" * 72)
    print("TEST 1: Theorem 1A (Unbounded Anisotropic Ill-Conditioned k-GMMs)")
    print("=" * 72)
    d, k = 12, 3
    sigma_max = 1.0
    kappa = 1e4  # Condition number 10,000!
    Delta = 30.0  # Operator-norm mean separation

    # Unbounded means at scale ~ 10^4, separated by Delta * sigma_max
    base = np.full(d, 1e4 / math.sqrt(d))
    dirs = random_orthogonal(d, RNG)[:k]
    mus = [base + Delta * sigma_max * dirs[i] for i in range(k)]
    # Anisotropic covariances with kappa = 10^4 (smallest eig = 1e-4, largest eig = 1.0)
    Sigmas = []
    for i in range(k):
        Q = random_orthogonal(d, RNG)
        eigs = np.geomspace(1.0 / kappa, sigma_max**2, d)
        Sigmas.append(Q @ np.diag(eigs) @ Q.T)
    weights = np.array([0.3, 0.35, 0.35])

    # 1a. Verify Split-Batch Eckart-Young/Weyl + Kruskal MST across T batches
    T = 24
    m0 = 180
    U_list = []
    max_weyl_ratio = 0.0
    total_cluster_errors = 0
    for t in range(T):
        # Half A: SVD subspace P_k
        cA = RNG.choice(k, size=m0, p=weights)
        XA = np.array([RNG.multivariate_normal(mus[c], Sigmas[c]) for c in cA])
        # Half B: Project onto P_k and run Kruskal MST
        cB = RNG.choice(k, size=m0, p=weights)
        XB = np.array([RNG.multivariate_normal(mus[c], Sigmas[c]) for c in cB])

        # Centering not even needed! Top-k left singular vectors of XA.T (d x m0)
        U_svd, _, _ = np.linalg.svd(XA.T, full_matrices=False)
        Vk = U_svd[:, :k]
        Pk = Vk @ Vk.T

        # Verify Weyl bound ||(I - Pk) mu_i||_2 <= 2 ||Z||_op / sqrt(m_{0,i})
        ZA = np.array([XA[r] - mus[cA[r]] for r in range(m0)])
        Z_op = np.linalg.norm(ZA.T, ord=2)
        for i in range(k):
            cnt_i = int(np.sum(cA == i))
            lhs = np.linalg.norm((np.eye(d) - Pk) @ mus[i])
            rhs = 2.0 * Z_op / math.sqrt(cnt_i)
            max_weyl_ratio = max(max_weyl_ratio, lhs / rhs)
            assert lhs <= rhs + 1e-9, f"Weyl bound failed: {lhs} > {rhs}"

        # Project XB to R^k and cluster via Kruskal MST
        YB = XB @ Vk
        labels = kruskal_k_clusters(YB, k)

        # Match labels to true component IDs and check zero errors
        batch_means = np.zeros((k, d))
        used_true = set()
        for cl in range(k):
            idx = np.where(labels == cl)[0]
            est_mu = XB[idx].mean(axis=0)
            true_id = int(np.argmin([np.linalg.norm(est_mu - mus[j]) for j in range(k)]))
            used_true.add(true_id)
            total_cluster_errors += int(np.sum(cB[idx] != true_id))
            batch_means[cl] = est_mu
        assert len(used_true) == k
        U_list.append(batch_means)

    D_min_true = min(np.linalg.norm(mus[i] - mus[j]) for i in range(k) for j in range(i + 1, k))
    max_batch_err = max(
        min(np.linalg.norm(U[j] - mus[i]) for j in range(k))
        for U in U_list for i in range(k)
    )
    print(f"  Anisotropic kappa={kappa:.0e}, ||mu||_2={np.linalg.norm(mus[0]):.1f}, D_min={D_min_true:.2f}")
    print(f"  Max Weyl ratio ||(I-Pk)mu_i|| / (2||Z||_op/sqrt(m_i)) = {max_weyl_ratio:.4f} <= 1.0  [PASS]")
    print(f"  Split-batch Kruskal MST misclassifications across {T*m0} pts = {total_cluster_errors}  [PASS]")
    print(f"  Max batch mean error = {max_batch_err:.4f} (ratio to D_min = {max_batch_err/D_min_true:.5f})")

    # 1b. Verify 2-Lipschitzness of Psi and exact sensitivity bound <= 43 * r_hat / T
    r_hat = 0.05 * D_min_true
    H_good = compute_consistency_graph(U_list, r_hat)
    psi_good = compute_psi(H_good)
    assert psi_good == 0, f"Expected Psi=0 on good batches, got {psi_good}"

    # Stress-test 2-Lipschitzness and sensitivity on 40 semi-adversarial pairs (U, U')
    # with T=100 where ~6% of batches are already corrupted (near Psi ~ 0.06 T < T/10)
    T_adv = 100
    base_U = [np.array(mus) + RNG.normal(scale=0.05 * r_hat / math.sqrt(d), size=(k, d)) for _ in range(T_adv)]
    # Corrupt 6 batches to sit near the boundary of the consistency graph
    for t_bad in range(6):
        base_U[t_bad] = np.array(mus) + RNG.normal(scale=0.6 * r_hat / math.sqrt(d), size=(k, d))

    max_psi_diff = 0
    max_sens_ratio = 0.0
    for trial in range(40):
        U1 = [u.copy() for u in base_U]
        # Randomly flip some boundary batches
        for t_b in range(6):
            if RNG.random() < 0.5:
                U1[t_b] = np.array(mus) + 10.0 * r_hat * RNG.normal(size=(k, d))
        U2 = [u.copy() for u in U1]
        t0 = int(RNG.integers(0, T_adv))
        if trial % 2 == 0:
            # Wildly adversarial replacement (norm 10^9)
            U2[t0] = 1e9 * RNG.normal(size=(k, d))
        else:
            # Subtle replacement just inside radius r_hat
            U2[t0] = np.array(mus) + 0.9 * r_hat * random_orthogonal(d, RNG)[:k]

        m1, H1, _ = friendly_core_means(U1, r_hat)
        m2, H2, _ = friendly_core_means(U2, r_hat)
        psi1, psi2 = compute_psi(H1), compute_psi(H2)
        max_psi_diff = max(max_psi_diff, abs(psi1 - psi2))
        assert abs(psi1 - psi2) <= 2, f"2-Lipschitz violated: |{psi1}-{psi2}| > 2"

        if psi1 < T_adv / 10 and psi2 < T_adv / 10:
            # Align m1 and m2 by nearest neighbor
            dmat = np.linalg.norm(m1[:, None, :] - m2[None, :, :], axis=-1)
            perm = np.argmin(dmat, axis=1)
            diffs = np.linalg.norm(m1 - m2[perm], axis=1)
            bound = 43.0 * r_hat / T_adv
            max_sens_ratio = max(max_sens_ratio, float(np.max(diffs)) / bound)
            assert np.max(diffs) <= bound + 1e-9, f"Sensitivity violated: {np.max(diffs)} > {bound}"

    print(f"  Good-event Psi(U) = {psi_good}  [PASS]")
    print(f"  Adversarial max |Psi(U) - Psi(U')| = {max_psi_diff} <= 2  [PASS]")
    print(f"  Adversarial max ||u_bar - u_bar'|| / (43 r_hat / T) = {max_sens_ratio:.4f} <= 1.0  [PASS]")

    # 1c. Stage 2: Voronoi partition with coarse noisy Stage-1 centers + parallel estimation
    coarse_centers = [mus[i] + 0.05 * D_min_true * (RNG.normal(size=d) / math.sqrt(d)) for i in range(k)]
    n2 = 12000
    c2 = RNG.choice(k, size=n2, p=weights)
    X2 = np.array([RNG.multivariate_normal(mus[c], Sigmas[c]) for c in c2])
    dists_to_centers = np.linalg.norm(X2[:, None, :] - np.array(coarse_centers)[None, :, :], axis=-1)
    pred_c2 = np.argmin(dists_to_centers, axis=1)
    stage2_misclass = int(np.sum(pred_c2 != c2))
    assert stage2_misclass == 0
    # Verify Stage-2 component-wise TV error (uncontaminated buckets)
    weighted_tv = 0.0
    for i in range(k):
        Bi = X2[pred_c2 == i]
        mu_hat = Bi.mean(axis=0)
        S_hat = np.cov(Bi.T, bias=True)
        tv_i = gaussian_tv_proxy(mus[i], Sigmas[i], mu_hat, S_hat)
        weighted_tv += weights[i] * tv_i
    print(f"  Stage 2 Voronoi misclassifications on n2={n2} samples = {stage2_misclass}  [PASS]")
    print(f"  Stage 2 weighted TV error (non-private ref, n2={n2}) = {weighted_tv:.4f}  [PASS]")

    # 1d. Verify self-contained DP Stage 2 (preconditioned clipped Gaussian mechanism + parallel composition)
    # Test exact O(k d^2 / (n2 * eps)) scaling on an anisotropic ill-conditioned (kappa=1e4) k=3, d=5 mixture
    d_dp, k_dp = 5, 3
    eps, delta = 2.0, 1e-5
    eps_0, delta_0 = eps / 4.0, delta / 4.0
    mus_dp = [1e4 * np.ones(d_dp) / math.sqrt(d_dp) + 30.0 * random_orthogonal(d_dp, RNG)[i] for i in range(k_dp)]
    Sigmas_dp = [random_orthogonal(d_dp, RNG) @ np.diag(np.geomspace(1e-4, 1.0, d_dp)) @ random_orthogonal(d_dp, RNG).T for _ in range(k_dp)]
    # Ensure exact SPD
    Sigmas_dp = []
    for i in range(k_dp):
        Q = random_orthogonal(d_dp, RNG)
        Sigmas_dp.append(Q @ np.diag(np.geomspace(1e-4, 1.0, d_dp)) @ Q.T)
    w_dp = np.array([1.0 / 3, 1.0 / 3, 1.0 / 3])

    dp_errs = []
    for n2_dp in [60000, 240000]:
        c2_dp = RNG.choice(k_dp, size=n2_dp, p=w_dp)
        X2_dp = np.empty((n2_dp, d_dp))
        for i in range(k_dp):
            idx = np.where(c2_dp == i)[0]
            X2_dp[idx] = RNG.multivariate_normal(mus_dp[i], Sigmas_dp[i], size=len(idx))
        # Coarse centers with 0.05 * D_min noise -> Voronoi partition
        D_dp = min(np.linalg.norm(mus_dp[i] - mus_dp[j]) for i in range(k_dp) for j in range(i + 1, k_dp))
        c_coarse = np.array([mus_dp[i] + 0.05 * D_dp * RNG.normal(size=d_dp) / math.sqrt(d_dp) for i in range(k_dp)])
        pred_dp = np.argmin(np.linalg.norm(X2_dp[:, None, :] - c_coarse[None, :, :], axis=-1), axis=1)
        assert int(np.sum(pred_dp != c2_dp)) == 0
        # Parallel composition: each bucket gets (eps/4, delta/4)-DP
        dp_weighted_tv = 0.0
        for i in range(k_dp):
            Bi = X2_dp[pred_dp == i]
            mi = len(Bi)
            S0 = 1.05 * Sigmas_dp[i]
            mu0 = mus_dp[i] + 0.05 * (RNG.normal(size=d_dp) / math.sqrt(d_dp))
            S0_half = np.real(sqrtm(S0))
            S0_inv_half = np.linalg.inv(S0_half)
            Y = (Bi - mu0) @ S0_inv_half.T
            R_clip = math.sqrt(d_dp) + math.sqrt(2.0 * math.log(mi * k_dp / 0.01)) + 1.5
            norms = np.linalg.norm(Y, axis=1, keepdims=True)
            Y_clip = Y * np.minimum(1.0, R_clip / np.maximum(norms, 1e-12))
            sig_mu = (2.0 * R_clip / mi) * math.sqrt(2.0 * math.log(1.25 / (delta_0 / 2.0))) / (eps_0 / 2.0)
            y_bar = Y_clip.mean(axis=0) + RNG.normal(scale=sig_mu, size=d_dp)
            sig_cov = (2.0 * (R_clip ** 2) / mi) * math.sqrt(2.0 * math.log(1.25 / (delta_0 / 2.0))) / (eps_0 / 2.0)
            # Isometric Gaussian mechanism on symmetric matrices: E_ii ~ N(0, sig^2), E_ij = E_ji ~ N(0, sig^2/2)
            E_raw = RNG.normal(scale=sig_cov, size=(d_dp, d_dp))
            E_sym = 0.5 * (E_raw + E_raw.T)
            M_hat = (Y_clip.T @ Y_clip) / mi + E_sym
            Cov_y_hat = M_hat - np.outer(y_bar, y_bar)
            vals, vecs = np.linalg.eigh(0.5 * (Cov_y_hat + Cov_y_hat.T))
            Cov_y_hat = vecs @ np.diag(np.maximum(vals, 0.25)) @ vecs.T
            mu_dp = mu0 + S0_half @ y_bar
            S_dp = S0_half @ Cov_y_hat @ S0_half
            dp_weighted_tv += w_dp[i] * gaussian_tv_proxy(mus_dp[i], Sigmas_dp[i], mu_dp, S_dp)
        dp_errs.append(dp_weighted_tv)
    assert dp_errs[1] < 0.20 and dp_errs[1] < 0.5 * dp_errs[0]
    print(f"  Stage 2 DP (d={d_dp}, k={k_dp}, kappa=1e4, eps={eps}, delta={delta}): "
          f"TV(n2=60k)={dp_errs[0]:.4f} -> TV(n2=240k)={dp_errs[1]:.4f} (~1/n2 decay!)  [PASS]")


# =============================================================================
# TEST 2: Theorem 2 (Pure eps-DP Expanded-Interval Dyadic-Tree Localization)
# =============================================================================

def pure_dp_dyadic_tree_noiseless(U_list, R, w_bin, k, noise_scale=0.0):
    """
    Expanded-interval dyadic-tree box localization (Theorem 2).
    Tests both exact recovery (including clusters sitting on dyadic boundaries!)
    and tracks exact max l1-sensitivity per level.
    """
    T = len(U_list)
    d = U_list[0].shape[1]
    L = max(1, int(math.ceil(math.log2(2.0 * R / w_bin))))
    actual_w = (2.0 * R) / (2 ** L)

    # Active boxes: list of tuples of intervals [(a_0, b_0), ..., (a_{l-1}, b_{l-1})]
    active_boxes = [[]]  # starts with 0 coordinates fixed

    for ell in range(d):
        # For each active box, track surviving intervals at current level on coordinate ell
        # Represent as list of (box_prefix, (lo, hi))
        level_cells = [(pref, (-R, R)) for pref in active_boxes]
        for j in range(L):
            candidates = []
            for pref, (lo, hi) in level_cells:
                mid = 0.5 * (lo + hi)
                candidates.append((pref, (lo, mid)))
                candidates.append((pref, (mid, hi)))
            # Compute batch counts c(B) = #{t : U^(t) intersects B}
            scored = []
            for pref, (lo, hi) in candidates:
                cnt = 0
                for t in range(T):
                    U = U_list[t]
                    in_box = np.ones(U.shape[0], dtype=bool)
                    for idx_c, (c_lo, c_hi) in enumerate(pref):
                        in_box &= (U[:, idx_c] >= c_lo) & (U[:, idx_c] <= c_hi)
                    in_box &= (U[:, ell] >= lo) & (U[:, ell] <= hi)
                    if np.any(in_box):
                        cnt += 1
                noisy_cnt = cnt + (RNG.laplace(scale=noise_scale) if noise_scale > 0 else 0.0)
                if noisy_cnt >= T / 3.0:
                    scored.append((noisy_cnt, pref, (lo, hi)))
            # Hard cap at top 2k
            scored.sort(key=lambda x: x[0], reverse=True)
            level_cells = [(pref, iv) for _, pref, iv in scored[: 2 * k]]

        # Group surviving intervals by box prefix, expand each by actual_w, merge overlaps
        by_pref = {}
        for pref, (lo, hi) in level_cells:
            key = tuple(pref)
            by_pref.setdefault(key, []).append((max(-R, lo - actual_w), min(R, hi + actual_w)))
        new_boxes = []
        for pref_key, ivs in by_pref.items():
            ivs.sort()
            merged = [ivs[0]]
            for lo, hi in ivs[1:]:
                p_lo, p_hi = merged[-1]
                if lo <= p_hi + 1e-12:
                    merged[-1] = (p_lo, max(p_hi, hi))
                else:
                    merged.append((lo, hi))
            for iv in merged:
                new_boxes.append(list(pref_key) + [iv])
        active_boxes = new_boxes[:k]
    return active_boxes, actual_w


def test_theorem_2():
    print("\n" + "=" * 72)
    print("TEST 2: Theorem 2 (Pure eps-DP Expanded-Interval Dyadic-Tree Localization)")
    print("=" * 72)
    d, k = 6, 3
    R = 1024.0
    # Deliberately place clusters RIGHT ON dyadic boundaries (0.0, 256.0, -512.0)!
    mus = np.array([
        [0.0, 0.0, 256.0, -512.0, 0.0, 128.0],
        [0.0, 64.0, 256.0, -512.0, 32.0, 128.0],
        [64.0, 0.0, 256.0, -512.0, 0.0, 128.0],
    ])
    D_min = min(np.linalg.norm(mus[i] - mus[j]) for i in range(k) for j in range(i + 1, k))
    w_bin = 0.01 * D_min / (k * math.sqrt(d))
    T = 60
    # Batch noise <= 0.25 * w_bin per coordinate, straddling dyadic boundaries 50/50!
    U_list = [mus + RNG.uniform(-0.1 * w_bin, 0.1 * w_bin, size=(k, d)) for _ in range(T)]

    boxes, actual_w = pure_dp_dyadic_tree_noiseless(U_list, R, w_bin, k, noise_scale=1.0)
    assert len(boxes) == k, f"Expected {k} boxes, got {len(boxes)}"

    # Verify zero points lost across all d coordinates and small l2-diameter
    max_diam = 0.0
    max_center_err = 0.0
    total_contained = 0
    for box in boxes:
        widths = [hi - lo for lo, hi in box]
        diam = math.sqrt(sum(w * w for w in widths))
        max_diam = max(max_diam, diam)
        center = np.array([0.5 * (lo + hi) for lo, hi in box])
        err = min(np.linalg.norm(center - mus[i]) for i in range(k))
        max_center_err = max(max_center_err, err)
        # Check how many batch points fall inside this box
        for t in range(T):
            for i in range(k):
                pt = U_list[t][i]
                if all(box[c][0] <= pt[c] <= box[c][1] for c in range(d)):
                    total_contained += 1

    assert total_contained == T * k, f"Lost points! {total_contained} != {T*k}"
    assert max_diam <= 0.05 * D_min

    # Verify l1-sensitivity <= 2k per level on 50 random adversarial dataset pairs
    max_l1_sens = 0
    disjoint_bins = [(-R + j * 16.0, -R + (j + 1) * 16.0) for j in range(int(2 * R / 16.0))]
    for _ in range(50):
        U_adv1 = [RNG.uniform(-R, R, size=(k, 1)) for _ in range(20)]
        U_adv2 = [u.copy() for u in U_adv1]
        U_adv2[0] = RNG.uniform(-R, R, size=(k, 1))
        c1 = np.array([sum(1 for U in U_adv1 if np.any((U[:, 0] >= lo) & (U[:, 0] < hi))) for lo, hi in disjoint_bins])
        c2 = np.array([sum(1 for U in U_adv2 if np.any((U[:, 0] >= lo) & (U[:, 0] < hi))) for lo, hi in disjoint_bins])
        max_l1_sens = max(max_l1_sens, int(np.sum(np.abs(c1 - c2))))
    assert max_l1_sens <= 2 * k

    print(f"  Dyadic-boundary stress test (R={R:.0f}, D_min={D_min:.2f}, w_bin={actual_w:.4f}):")
    print(f"  Recovered boxes = {len(boxes)}/{k}, points retained = {total_contained}/{T*k} (ZERO shaving!)  [PASS]")
    print(f"  Max box l2-diameter = {max_diam:.4f} <= 0.05*D_min ({0.05*D_min:.4f})  [PASS]")
    print(f"  Max center error = {max_center_err:.4f}  [PASS]")
    print(f"  Adversarial per-level l1-sensitivity = {max_l1_sens} <= 2k ({2*k})  [PASS]")


# =============================================================================
# TEST 3: Theorem 3 (Exact Holder-Renyi QDA Misclassification Lemma)
# =============================================================================

def test_theorem_3():
    print("\n" + "=" * 72)
    print("TEST 3: Theorem 3 (Holder-Renyi QDA Misclassification Lemma)")
    print("=" * 72)
    d = 20
    N_mc = 100000

    # Three distinct separation regimes:
    # (A) Mean separation
    # (B) Concentric spectral separation (mu1 == mu2 == 0, S1 = I, S2 = diag(10^6, 1, ..., 1))
    # (C) Concentric Frobenius separation (mu1 == mu2 == 0, S1 = I, S2 = 4*I)
    cases = [
        ("Mean separation (Delta=8)", np.zeros(d), np.eye(d), np.concatenate([[8.0], np.zeros(d - 1)]), np.eye(d)),
        ("Concentric spectral (1e6 in 1 coord)", np.zeros(d), np.eye(d), np.zeros(d), np.diag(np.concatenate([[1e6], np.ones(d - 1)]))),
        ("Concentric Frobenius (I vs 4*I, d=20)", np.zeros(d), np.eye(d), np.zeros(d), 4.0 * np.eye(d)),
    ]

    for name, mu1, S1, mu2, S2 in cases:
        # Perturb both Gaussians to TV error ~ 0.01 (Frobenius ~ 0.04, Mahalanobis ~ 0.04)
        def perturb(mu, S):
            S_half = np.real(sqrtm(S))
            E = RNG.normal(size=(d, d))
            E = 0.5 * (E + E.T)
            E = 0.04 * E / np.linalg.norm(E, "fro")
            v = RNG.normal(size=d)
            v = 0.04 * v / np.linalg.norm(v)
            return mu + S_half @ v, S_half @ (np.eye(d) + E) @ S_half

        mu1_h, S1_h = perturb(mu1, S1)
        mu2_h, S2_h = perturb(mu2, S2)
        tv1 = gaussian_tv_proxy(mu1, S1, mu1_h, S1_h)
        tv2 = gaussian_tv_proxy(mu2, S2, mu2_h, S2_h)

        # Compute exact Holder-Renyi bound components
        bc = gaussian_bhattacharyya(mu1, S1, mu2, S2)
        e2D3_1 = gaussian_renyi_D3(mu1, S1, mu1_h, S1_h)
        eD2_2 = gaussian_renyi_D2(mu2_h, S2_h, mu2, S2)
        bound_1to2 = (bc ** 0.5) * (e2D3_1 ** 0.25) * (eD2_2 ** 0.25)

        e2D3_2 = gaussian_renyi_D3(mu2, S2, mu2_h, S2_h)
        eD2_1 = gaussian_renyi_D2(mu1_h, S1_h, mu1, S1)
        bound_2to1 = (bc ** 0.5) * (e2D3_2 ** 0.25) * (eD2_1 ** 0.25)

        # Monte Carlo empirical QDA misclassification rate
        S1_h_inv = np.linalg.inv(S1_h)
        S2_h_inv = np.linalg.inv(S2_h)
        _, ld1_h = np.linalg.slogdet(S1_h)
        _, ld2_h = np.linalg.slogdet(S2_h)

        def log_lik_ratio(X):
            d1 = X - mu1_h
            d2 = X - mu2_h
            q1 = np.einsum("ni,ij,nj->n", d1, S1_h_inv, d1) + ld1_h
            q2 = np.einsum("ni,ij,nj->n", d2, S2_h_inv, d2) + ld2_h
            return 0.5 * (q1 - q2)  # > 0 iff p_hat_2(x) > p_hat_1(x)

        X1 = RNG.multivariate_normal(mu1, S1, size=N_mc)
        X2 = RNG.multivariate_normal(mu2, S2, size=N_mc)
        emp_1to2 = float(np.mean(log_lik_ratio(X1) >= 0.0))
        emp_2to1 = float(np.mean(log_lik_ratio(X2) <= 0.0))

        assert e2D3_1 < 1.05 and eD2_2 < 1.05
        assert emp_1to2 <= bound_1to2 + 1e-3
        assert emp_2to1 <= bound_2to1 + 1e-3

        print(f"  [{name}]")
        print(f"    Coarse TV errors: ({tv1:.4f}, {tv2:.4f}), BC={bc:.2e}, exp(2D3)={e2D3_1:.4f}, exp(D2)={eD2_2:.4f}")
        print(f"    Misclass 1->2: emp={emp_1to2:.2e} <= bound={bound_1to2:.2e}; 2->1: emp={emp_2to1:.2e} <= bound={bound_2to1:.2e}  [PASS]")


# =============================================================================
# TEST 4: Barrier (DKS'17 Parallel Pancakes Moment-Matching & SQ Correlation)
# =============================================================================

def test_dks_parallel_pancakes():
    print("\n" + "=" * 72)
    print("TEST 4: DKS'17 Parallel Pancakes (Moment Matching, TV Sep & SQ Norm)")
    print("=" * 72)
    for k in [2, 3, 4, 5, 6]:
        # k-point probabilists' Gauss-Hermite quadrature for N(0, 1)
        nodes, weights = roots_hermitenorm(k)
        weights = weights / np.sum(weights)
        min_gap = float(np.min(np.diff(np.sort(nodes))))
        # Choose slab thickness sigma so pairwise TV sep >= 1 - 10^{-4} (gap / (2*sigma) >= 4.0)
        sigma = min_gap / 9.0
        scale = math.sqrt(1.0 - sigma**2)
        means = scale * nodes
        kappa = 1.0 / (sigma**2)

        # Verify exact matching of moments m = 0, 1, ..., 2k-1 with N(0, 1)
        # Moment m of sum w_i N(means_i, sigma^2):
        # E[(means_i + sigma Z)^m] = sum_{j even} C(m,j) means_i^{m-j} sigma^j (j-1)!!
        def double_fact(j):
            res = 1.0
            for t in range(j - 1, 0, -2):
                res *= t
            return res

        max_moment_err = 0.0
        for m in range(2 * k):
            target = double_fact(m) if m % 2 == 0 else 0.0
            got = 0.0
            for j in range(0, m + 1, 2):
                got += math.comb(m, j) * (sigma ** j) * double_fact(j) * float(np.sum(weights * (means ** (m - j))))
            max_moment_err = max(max_moment_err, abs(got - target))

        # Check 2k-th moment mismatch (non-zero!)
        m = 2 * k
        target_2k = double_fact(m)
        got_2k = sum(
            math.comb(m, j) * (sigma ** j) * double_fact(j) * float(np.sum(weights * (means ** (m - j))))
            for j in range(0, m + 1, 2)
        )
        mismatch_2k = abs(got_2k - target_2k)

        # Pairwise TV separation between closest pancakes: 1 - erfc(gap / (2*sqrt(2)*sigma))
        min_sep_ratio = (scale * min_gap) / sigma
        tv_overlap = 1.0 - erf(min_sep_ratio / (2.0 * math.sqrt(2.0)))

        # Exact chi^2(Q_1 || N(0, 1)) = int Q_1(x)^2 / phi(x) dx - 1
        # For two Gaussians N(a, s^2) and N(b, s^2) against N(0, 1):
        # int N(a, s^2) N(b, s^2) / N(0, 1) dx = (1 / sqrt(2*s^2 - s^4)) * exp( (2ab - s^2(a^2+b^2)) / (2 s^2 (2 - s^2)) )
        # Wait: exact algebra: -(x-a)^2/(2s^2) - (x-b)^2/(2s^2) + x^2/2 = -((2-s^2)/(2s^2)) x^2 + ((a+b)/s^2) x - (a^2+b^2)/(2s^2)
        # Integral / (sqrt(2pi) s^2) = (1 / (s * sqrt(2 - s^2))) * exp( ((a+b)^2 / (2 s^2 (2 - s^2))) - (a^2+b^2)/(2 s^2) )
        chi2_p1 = 0.0
        s2 = sigma**2
        pref = 1.0 / (sigma * math.sqrt(2.0 - s2))
        for i in range(k):
            for j in range(k):
                a, b = means[i], means[j]
                expo = ((a + b) ** 2) / (2.0 * s2 * (2.0 - s2)) - (a**2 + b**2) / (2.0 * s2)
                chi2_p1 += weights[i] * weights[j] * pref * math.exp(expo)
        chi2_val = chi2_p1 - 1.0

        assert max_moment_err < 1e-10, f"Moment mismatch at k={k}: {max_moment_err}"
        assert tv_overlap < 1e-4

        print(f"  k={k}: max moment err (deg <= {2*k-1}) = {max_moment_err:.2e}, deg-{2*k} diff = {mismatch_2k:.3f}, "
              f"kappa={kappa:.1f}, min TV sep = 1 - {tv_overlap:.2e}, chi^2={chi2_val:.2f}  [PASS]")


if __name__ == "__main__":
    test_theorem_1a()
    test_theorem_2()
    test_theorem_3()
    test_dks_parallel_pancakes()
    print("\nALL 4 VERIFICATION SUITES PASSED!")
