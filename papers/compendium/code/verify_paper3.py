#!/usr/bin/env python3
"""
Reproducible verification and public-dataset benchmark suite for:
  "Uncertainty Preservation in Differentially Private Synthetic Data:
   Exact Calibration, Unmeasured Sampling Conservatism, and Empirical Diagnostics"

Runs:
  0. Exact replace-one sensitivity verification (500 adversarial neighbor checks,
     including tight orthogonal pairs for the Gram matrix sensitivity sqrt(2)*C^2/n).
  1. Experiment 1 (50,000 Monte Carlo trials): Exact Z + U dichotomy verification
     for n in {400, 4000}, B = 20:
       (a) Full measurement (Z and U measured, lambda_perp = 0) -> exact 95.0% coverage
       (b) Partial measurement (only Z measured, exact pop. U, lambda_perp = 0.5) -> 99.07%
       (c) DP-noise interpolation sigma_DP = r / sqrt(n) for r in {0, 0.5, 1, 2, 4}
       (d) Bias-dominated non-central t under-coverage verification (Mechanism 2)
  1B. Experiment 1B (20,000 Monte Carlo trials each + 200,000-trial asymptotic limit):
      Bounded, fully-measured (Z, U) nonlinear unequal/anisotropic DP-noise counterexample
      (Mechanism 3: theta_1 = E[Z], theta_2 = E[U] + E[Z]^2, sigma_Z = n^{-0.15},
      sigma_U = 2/n, B = 20) for n in {10^4, 10^6, 10^8} plus limiting (G_0 + G_b)^2 law,
      reporting nominal 95% two-sided, nominal 50% two-sided, and nominal 70% one-sided
      lower-bound coverage.
  1C. Experiment 1C (20,000 Monte Carlo trials, B = 20):
      Mechanism 4 (Heteroskedastic Score-Covariance Mismatch): Y = X * e with X, e ~ N(0,1),
      all first/second moments measured with zero bias and lambda_perp = 0 (rho_unrep = 0),
      showing Gaussian-generator under-coverage (~76.6% at nominal 95%, r_DP = 0) and
      exact agreement with sqrt((gamma_cov + 1/B)/(1 + 1/B)) * t_{B-1}.
  2. Experiment 2 (10 fresh random seeds, Mean +/- SE): Public-dataset benchmarks on
     sklearn.datasets.load_diabetes (OLS inference) and
     sklearn.datasets.load_breast_cancer (OLS + Logistic Regression inference & AUC),
     across eps in {0.5, 1.0, 2.0, 5.0} at delta = 1e-5, comparing:
       (i)   Naive Single-Table DP Synthetic Data (NaiveSingle)
       (ii)  Single-Pass Binned-Histogram DP Synthetic Ensemble (BinnedHist-Ens, K=8 bins
             on continuous columns only, leaving binary columns such as sex and binary y
             unbinned, B = 20)
       (iii) Unbinned Standardized-Moment Gaussian-DP Matched-Size Ensemble (UnbinnedGDP-Ens, B = 20)
     Plus zero-DP-noise Gaussian generator bias check & synthetic-draw rho_unrep_LogReg on
     BreastCancer-7, and small-n / collinearity boundary stress tests.
  3. Experiment 3 (10 fresh seeds): Static importance reweighting AND exact optimal-weight
     static reweighting on M = 10,000 draws from N(0, I_d) vs. private pushforward flow
     transport on the exact same M particles for d in {10, 25, 50, 100}.

Reproducibility: exact JSON results were generated with
  numpy==2.4.6, scipy==1.17.1, scikit-learn==1.9.1.
"""

from __future__ import annotations

import json
import math
import platform
import time
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np
import scipy
import sklearn
from scipy import optimize, stats
from sklearn.datasets import load_breast_cancer, load_diabetes
from sklearn.linear_model import LogisticRegression
from sklearn.metrics import roc_auc_score


# ---------------------------------------------------------------------------
# Exact Gaussian-DP calibration: convert (eps, delta) -> exact mu_DP
# ---------------------------------------------------------------------------

def gdp_delta(mu: float, eps: float) -> float:
    """Exact (eps, delta)-DP profile of G_mu-DP (Dong-Roth-Su 2022, Cor. 2.13)."""
    if mu <= 0.0:
        return 0.0
    t1 = -eps / mu + 0.5 * mu
    t2 = -eps / mu - 0.5 * mu
    return float(stats.norm.cdf(t1) - math.exp(eps) * stats.norm.cdf(t2))


def calibrate_gdp_mu(eps: float, delta: float) -> float:
    """Solve gdp_delta(mu, eps) = delta for mu > 0 by bisection."""
    lo, hi = 1e-9, 1.0
    while gdp_delta(hi, eps) < delta:
        hi *= 2.0
    return float(optimize.brentq(lambda m: gdp_delta(m, eps) - delta, lo, hi, xtol=1e-12))


def svec(M: np.ndarray) -> np.ndarray:
    """Symmetric vectorization with ||svec(M)||_2 == ||M||_F."""
    idx = np.triu_indices(M.shape[0])
    v = M[idx].copy()
    v[idx[0] != idx[1]] *= math.sqrt(2.0)
    return v


def inv_svec(v: np.ndarray, d: int) -> np.ndarray:
    """Inverse of svec."""
    M = np.zeros((d, d), dtype=np.float64)
    idx = np.triu_indices(d)
    vals = v.copy()
    vals[idx[0] != idx[1]] /= math.sqrt(2.0)
    M[idx] = vals
    M[(idx[1], idx[0])] = vals
    return M


def verify_replace_one_sensitivity() -> Dict[str, float]:
    """
    Empirical adversarial sensitivity check for the clipped moment oracle under
    replace-one adjacency (kappa = 2):
      - Mean sensitivity: 2 * C / n (attained by antipodal vectors z' = -z)
      - Gram sensitivity: sqrt(2) * C^2 / n (attained by orthogonal vectors z' perp z)
    """
    rng = np.random.default_rng(202601)
    d = 10
    n = 500
    C = 4.5
    max_ratio_mean = 0.0
    max_ratio_gram = 0.0

    for i in range(500):
        X = rng.standard_normal((n, d)) * 2.0
        X_alt = X.copy()
        if i % 2 == 0:
            # Antipodal replacement (maximizes mean sensitivity)
            X_alt[0] = -X[0] * 10.0
        else:
            # Orthogonal replacement on the sphere of radius C (maximizes Gram sensitivity)
            u = rng.standard_normal(d)
            u = u / np.linalg.norm(u) * (C * 1.5)
            v = rng.standard_normal(d)
            v = v - (u @ v) / (u @ u) * u
            v = v / np.linalg.norm(v) * (C * 1.5)
            X[0] = u
            X_alt[0] = v

        norms = np.linalg.norm(X, axis=1, keepdims=True)
        Xc = X * np.minimum(1.0, C / np.maximum(norms, 1e-12))
        norms_a = np.linalg.norm(X_alt, axis=1, keepdims=True)
        Xac = X_alt * np.minimum(1.0, C / np.maximum(norms_a, 1e-12))

        d_mean = float(np.linalg.norm(Xc.mean(axis=0) - Xac.mean(axis=0)))
        G1 = (Xc.T @ Xc) / n
        G2 = (Xac.T @ Xac) / n
        d_gram = float(np.linalg.norm(svec(G1) - svec(G2)))

        max_ratio_mean = max(max_ratio_mean, d_mean / (2.0 * C / n))
        max_ratio_gram = max(max_ratio_gram, d_gram / (math.sqrt(2.0) * C * C / n))

    assert max_ratio_mean <= 1.0 + 1e-12, f"Mean sensitivity violated: {max_ratio_mean}"
    assert max_ratio_gram <= 1.0 + 1e-12, f"Gram sensitivity violated: {max_ratio_gram}"
    return {
        "max_mean_sensitivity_ratio": float(max_ratio_mean),
        "max_gram_sensitivity_ratio": float(max_ratio_gram),
    }


# ---------------------------------------------------------------------------
# Experiment 1: Exact Z + U Dichotomy & DP-Noise Interpolation (50,000 trials)
# ---------------------------------------------------------------------------

def run_experiment1_zu(
    n_trials: int = 50000,
    B: int = 20,
    alpha: float = 0.05,
    seed: int = 12345,
) -> Dict[str, object]:
    """Verify Theorem 2 Parts (a), (b), DP-noise interpolation, and Part (c)."""
    rng = np.random.default_rng(seed)
    t_crit = float(stats.t.ppf(1.0 - alpha / 2.0, df=B - 1))
    results: Dict[str, object] = {
        "n_trials": n_trials,
        "B": B,
        "alpha": alpha,
        "t_crit": t_crit,
        "regimes": [],
        "bias_sweep": [],
    }

    def eval_zu_regime(
        n: int,
        measure_u: bool,
        r_dp: float,
        bias_ncp: float = 0.0,
    ) -> Dict[str, float]:
        sigma_dp = r_dp / math.sqrt(n)
        k_z = rng.binomial(n, 0.5, size=n_trials)
        z_bar = (2.0 * k_z - n) / n
        k_u = rng.binomial(n, 0.5, size=n_trials)
        u_bar = (2.0 * k_u - n) / n

        if measure_u:
            sd_each = sigma_dp / math.sqrt(2.0)
            zeta_z = rng.normal(0.0, sd_each, size=n_trials)
            zeta_u = rng.normal(0.0, sd_each, size=n_trials)
            z_hat = z_bar + zeta_z
            u_hat = u_bar + zeta_u
        else:
            zeta_z = rng.normal(0.0, sigma_dp, size=n_trials)
            z_hat = z_bar + zeta_z
            u_hat = np.zeros(n_trials)

        v_tot = 2.0 / n + sigma_dp ** 2
        b_n = bias_ncp * math.sqrt(v_tot)

        chunk = 10000
        t_vals = np.empty(n_trials, dtype=np.float64)
        for start in range(0, n_trials, chunk):
            end = min(start + chunk, n_trials)
            m = end - start
            if measure_u:
                sd_each = sigma_dp / math.sqrt(2.0)
                eta_z = rng.normal(0.0, sd_each, size=(m, B))
                eta_u = rng.normal(0.0, sd_each, size=(m, B))
                pz = np.clip(0.5 * (1.0 + z_hat[start:end, None] + eta_z), 0.0, 1.0)
                pu = np.clip(0.5 * (1.0 + u_hat[start:end, None] + eta_u), 0.0, 1.0)
                kz_syn = rng.binomial(n, pz)
                ku_syn = rng.binomial(n, pu)
                theta_b = (2.0 * kz_syn - n) / n + (2.0 * ku_syn - n) / n + b_n
            else:
                eta_z = rng.normal(0.0, sigma_dp, size=(m, B))
                pz = np.clip(0.5 * (1.0 + z_hat[start:end, None] + eta_z), 0.0, 1.0)
                kz_syn = rng.binomial(n, pz)
                ku_syn = rng.binomial(n, 0.5, size=(m, B))
                theta_b = (2.0 * kz_syn - n) / n + (2.0 * ku_syn - n) / n + b_n

            theta_bar = theta_b.mean(axis=1)
            s_bet = theta_b.std(axis=1, ddof=1)
            se_ens = np.sqrt(1.0 + 1.0 / B) * s_bet
            t_vals[start:end] = theta_bar / np.maximum(se_ens, 1e-15)

        cov = float(np.mean(np.abs(t_vals) <= t_crit))
        cov_se = math.sqrt(cov * (1.0 - cov) / n_trials)
        emp_sd = float(np.std(t_vals, ddof=1))

        lam_perp = 0.0 if measure_u else (1.0 / n) / v_tot
        rho_B = math.sqrt((1.0 - lam_perp + 1.0 / B) / (1.0 + 1.0 / B))
        if abs(bias_ncp) < 1e-12:
            theo_cov = float(2.0 * stats.t.cdf(t_crit / rho_B, df=B - 1) - 1.0)
            theo_sd = rho_B * math.sqrt((B - 1.0) / (B - 3.0))
        else:
            ncp_eff = bias_ncp / math.sqrt(1.0 - lam_perp + 1.0 / B)
            theo_cov = float(
                stats.nct.cdf(t_crit / rho_B, df=B - 1, nc=ncp_eff)
                - stats.nct.cdf(-t_crit / rho_B, df=B - 1, nc=ncp_eff)
            )
            theo_sd = float(rho_B * stats.nct.std(df=B - 1, nc=ncp_eff))

        return {
            "n": n,
            "measure_u": measure_u,
            "r_dp": r_dp,
            "bias_ncp": bias_ncp,
            "lambda_perp": lam_perp,
            "rho_B": rho_B,
            "emp_coverage": cov,
            "emp_coverage_se": cov_se,
            "theo_coverage": theo_cov,
            "emp_sd_T": emp_sd,
            "theo_sd_T": theo_sd,
        }

    for n in [400, 4000]:
        results["regimes"].append(eval_zu_regime(n=n, measure_u=True, r_dp=0.0))
        results["regimes"].append(eval_zu_regime(n=n, measure_u=True, r_dp=1.0))
        for r_dp in [0.0, 0.5, 1.0, 2.0, 4.0]:
            results["regimes"].append(eval_zu_regime(n=n, measure_u=False, r_dp=r_dp))

    for delta_nc in [0.0, 0.5, 1.0, 1.5, 2.0]:
        results["bias_sweep"].append(
            eval_zu_regime(n=4000, measure_u=True, r_dp=1.0, bias_ncp=delta_nc)
        )

    return results


# ---------------------------------------------------------------------------
# Experiment 1B: Mechanism 3 (Nonlinear Propagation of Unequal/Anisotropic Noise)
# ---------------------------------------------------------------------------

def run_experiment1b_anisotropic_nonlinear(
    n_list: List[int] = [10**4, 10**6, 10**8],
    n_trials: int = 20000,
    n_limit_trials: int = 200000,
    B: int = 20,
    alpha: float = 0.05,
    seed: int = 54321,
) -> Dict[str, object]:
    """
    Bounded, fully-measured counterexample for Theorem 2 Mechanism 3:
      Z, U ~ i.i.d. Unif({-1, +1}), both means measured (Sigma_{emp,perp} = 0, b_n = 0).
      Estimand: theta_1 = E[Z] = 0, theta_2 = E[U] + E[Z]^2 = 0,
      corresponding to score psi(x; theta) = (z - theta_1, u + theta_1^2 - theta_2).
      DP noise SDs: sigma_Z = n^{-0.15} on Z, sigma_U = 2 / n on U.
      Exact roots on replicate b: theta_hat_1^(b) = Z_bar_b, theta_hat_2^(b) = U_bar_b + Z_bar_b^2.
      As n -> inf, n^{0.30} * theta_hat_2^(b) => (G_0 + G_b)^2 >= 0 a.s.,
      destroying Student-t_{B-1} calibration even though ||V_tot||_op -> 0, Sigma_{emp,perp} = 0, b_n = 0.
    """
    rng = np.random.default_rng(seed)
    t_crit = float(stats.t.ppf(1.0 - alpha / 2.0, df=B - 1))
    t_crit_50 = float(stats.t.ppf(0.75, df=B - 1))
    t_crit_70_one = float(stats.t.ppf(0.70, df=B - 1))
    rows: List[Dict[str, object]] = []

    def summarize_pivots(t_vals: np.ndarray, label: str, n_val: object) -> Dict[str, object]:
        m = len(t_vals)
        cov = float(np.mean(np.abs(t_vals) <= t_crit))
        cov_se = math.sqrt(cov * (1.0 - cov) / m)
        cov_50 = float(np.mean(np.abs(t_vals) <= t_crit_50))
        cov_50_se = math.sqrt(cov_50 * (1.0 - cov_50) / m)
        cov_70_lo = float(np.mean(t_vals <= t_crit_70_one))
        cov_70_lo_se = math.sqrt(cov_70_lo * (1.0 - cov_70_lo) / m)
        pos_frac = float(np.mean(t_vals > 0.0))
        pos_se = math.sqrt(pos_frac * (1.0 - pos_frac) / m)
        return {
            "label": label,
            "n": n_val,
            "n_trials": m,
            "emp_coverage": cov,
            "emp_coverage_se": cov_se,
            "emp_coverage_50": cov_50,
            "emp_coverage_50_se": cov_50_se,
            "emp_coverage_70_lower": cov_70_lo,
            "emp_coverage_70_lower_se": cov_70_lo_se,
            "prob_T_positive": pos_frac,
            "prob_T_positive_se": pos_se,
            "mean_T": float(np.mean(t_vals)),
            "median_T": float(np.median(t_vals)),
            "sd_T": float(np.std(t_vals, ddof=1)),
        }

    chunk = 5000
    for n in n_list:
        sigma_z = n ** (-0.15)
        sigma_u = 2.0 / n
        t_vals = np.empty(n_trials, dtype=np.float64)

        for start in range(0, n_trials, chunk):
            end = min(start + chunk, n_trials)
            m = end - start
            # Real dataset means of n i.i.d. Unif({-1, +1}) signs
            kz = rng.binomial(n, 0.5, size=m)
            ku = rng.binomial(n, 0.5, size=m)
            z_bar = (2.0 * kz - n) / n
            u_bar = (2.0 * ku - n) / n

            # Private release with unequal/anisotropic DP noise
            z_hat = z_bar + rng.normal(0.0, sigma_z, size=m)
            u_hat = u_bar + rng.normal(0.0, sigma_u, size=m)

            # B matched-size synthetic replicates (product-sign synthesis)
            eta_z = rng.normal(0.0, sigma_z, size=(m, B))
            eta_u = rng.normal(0.0, sigma_u, size=(m, B))
            pz = np.clip(0.5 * (1.0 + z_hat[:, None] + eta_z), 0.0, 1.0)
            pu = np.clip(0.5 * (1.0 + u_hat[:, None] + eta_u), 0.0, 1.0)

            kz_syn = rng.binomial(n, pz)
            ku_syn = rng.binomial(n, pu)
            zb = (2.0 * kz_syn - n) / n
            ub = (2.0 * ku_syn - n) / n

            # Exact M-estimator root for coordinate 2: theta_2^(b) = U_bar_b + Z_bar_b^2
            th2 = ub + zb ** 2
            th2_bar = th2.mean(axis=1)
            s_bet = th2.std(axis=1, ddof=1)
            se_ens = math.sqrt(1.0 + 1.0 / B) * s_bet
            t_vals[start:end] = th2_bar / np.maximum(se_ens, 1e-18)

        row = summarize_pivots(t_vals, label=f"n={n}", n_val=n)
        row["sigma_z"] = sigma_z
        row["sigma_u"] = sigma_u
        row["v_tot_op"] = (1.0 / n) + sigma_z ** 2
        row["sqrt_v_tot_min"] = math.sqrt((1.0 / n) + sigma_u ** 2)
        row["cond_ratio"] = row["v_tot_op"] / row["sqrt_v_tot_min"]
        rows.append(row)

    # Exact asymptotic limiting distribution: Y_b = (G_0 + G_b)^2
    t_lim = np.empty(n_limit_trials, dtype=np.float64)
    for start in range(0, n_limit_trials, 20000):
        end = min(start + 20000, n_limit_trials)
        m = end - start
        g0 = rng.standard_normal((m, 1))
        gb = rng.standard_normal((m, B))
        y_lim = (g0 + gb) ** 2
        y_bar = y_lim.mean(axis=1)
        s_bet = y_lim.std(axis=1, ddof=1)
        se_ens = math.sqrt(1.0 + 1.0 / B) * s_bet
        t_lim[start:end] = y_bar / np.maximum(se_ens, 1e-18)

    lim_row = summarize_pivots(t_lim, label="Limit (G_0+G_b)^2", n_val="inf")
    rows.append(lim_row)

    return {
        "B": B,
        "alpha": alpha,
        "t_crit": t_crit,
        "t_crit_50": t_crit_50,
        "t_crit_70_one": t_crit_70_one,
        "rows": rows,
    }


# ---------------------------------------------------------------------------
# Experiment 1C: Mechanism 4 (Heteroskedastic Score-Covariance Mismatch)
# ---------------------------------------------------------------------------

def run_experiment1c_heteroskedastic_ols(
    n_list: List[int] = [400, 4000],
    r_dp_list: List[float] = [0.0, 0.5, 1.0, 2.0, 4.0],
    n_trials: int = 20000,
    B: int = 20,
    alpha: float = 0.05,
    seed: int = 67890,
) -> Dict[str, object]:
    """
    Verification of Theorem 2 Mechanism 4 (Heteroskedastic Score-Covariance Mismatch):
      X ~ N(0, 1), e ~ N(0, 1) independent, Y = X * e (so E[Y|X] = 0, Var(Y|X) = X^2).
      True first and second moments of Z = (X, Y) are exactly mu = 0, Sigma = I_2,
      and true OLS parameters are alpha_0 = 0, beta_0 = 0.
      All first and second moments Phi(x, y) = (x, y, x^2, xy, y^2) are measured with
      zero generator bias (b_n = 0), lambda_perp = 0 (rho_unrep_OLS = 0), and H_0 = -I_2.
      Yet a moment-matched Gaussian generator Q^(b) ~ N(mu_b, Sigma_b) has synthetic
      slope-score variance J_{syn,22} = 1 instead of J_{0,22} = E[X^4 e^2] = 3.
      With DP slope-moment variance r_DP^2 / n,
        gamma_cov(r_DP) = (3 + r_DP^2) / (1 + r_DP^2),
        tau_B(r_DP) = sqrt((gamma_cov + 1/B) / (1 + 1/B)),
      driving nominal 95% coverage down to 76.56% at r_DP = 0, B = 20.
    """
    rng = np.random.default_rng(seed)
    t_crit = float(stats.t.ppf(1.0 - alpha / 2.0, df=B - 1))

    # Direct verification of rho_unrep_OLS on heteroskedastic OLS data
    X_chk = rng.standard_normal((5000, 1))
    y_chk = X_chk[:, 0] * rng.standard_normal(5000)
    rho_unrep_het = compute_rho_unrep_ols(X_chk, y_chk, np.array([0.0]))

    rows: List[Dict[str, object]] = []
    for n in n_list:
        chunk = 500 if n >= 4000 else 2000
        for r_dp in r_dp_list:
            sig_m = r_dp / math.sqrt(n)
            # svec off-diagonal entry is sqrt(2)*S_12, so sig_svec = sqrt(2)*r_dp/sqrt(n)
            # gives DP variance r_dp^2 / n on S_12 (the OLS slope numerator).
            sig_s = math.sqrt(2.0) * r_dp / math.sqrt(n)

            t_vals = np.empty(n_trials, dtype=np.float64)
            for start in range(0, n_trials, chunk):
                end = min(start + chunk, n_trials)
                m = end - start

                # Real heteroskedastic samples: X ~ N(0,1), Y = X * e
                X = rng.standard_normal((m, n))
                Y = X * rng.standard_normal((m, n))

                mx = X.mean(axis=1)
                my = Y.mean(axis=1)
                sxx = np.mean(X * X, axis=1)
                sxy = np.mean(X * Y, axis=1)
                syy = np.mean(Y * Y, axis=1)

                # Private noisy first and second moments (zero bias)
                if r_dp > 0.0:
                    mx_hat = mx + rng.normal(0.0, sig_m, size=m)
                    my_hat = my + rng.normal(0.0, sig_m, size=m)
                    sxx_hat = sxx + rng.normal(0.0, sig_s, size=m)
                    sxy_hat = sxy + rng.normal(0.0, sig_s / math.sqrt(2.0), size=m)
                    syy_hat = syy + rng.normal(0.0, sig_s, size=m)
                else:
                    mx_hat, my_hat = mx, my
                    sxx_hat, sxy_hat, syy_hat = sxx, sxy, syy

                # B matched-size Gaussian synthetic replicates via exact 2x2 Wishart Bartlett
                if r_dp > 0.0:
                    mx_b = mx_hat[:, None] + rng.normal(0.0, sig_m, size=(m, B))
                    my_b = my_hat[:, None] + rng.normal(0.0, sig_m, size=(m, B))
                    sxx_b = sxx_hat[:, None] + rng.normal(0.0, sig_s, size=(m, B))
                    sxy_b = sxy_hat[:, None] + rng.normal(0.0, sig_s / math.sqrt(2.0), size=(m, B))
                    syy_b = syy_hat[:, None] + rng.normal(0.0, sig_s, size=(m, B))
                else:
                    mx_b = np.broadcast_to(mx_hat[:, None], (m, B))
                    my_b = np.broadcast_to(my_hat[:, None], (m, B))
                    sxx_b = np.broadcast_to(sxx_hat[:, None], (m, B))
                    sxy_b = np.broadcast_to(sxy_hat[:, None], (m, B))
                    syy_b = np.broadcast_to(syy_hat[:, None], (m, B))

                cxx = sxx_b - mx_b * mx_b
                cxy = sxy_b - mx_b * my_b
                cyy = syy_b - my_b * my_b

                # Exact 2x2 Cholesky with minimal PSD safety floor (0.05) only if needed
                tr_c = cxx + cyy
                diff_c = cxx - cyy
                disc = np.sqrt(np.maximum(diff_c * diff_c + 4.0 * cxy * cxy, 0.0))
                lam_min = 0.5 * (tr_c - disc)
                need_proj = lam_min < 0.05
                if np.any(need_proj):
                    lam_max = np.maximum(0.5 * (tr_c + disc), 0.05)
                    lam_min_c = np.maximum(lam_min, 0.05)
                    # Reconstruct 2x2 PSD matrix on projected entries
                    ang = 0.5 * np.arctan2(2.0 * cxy[need_proj], diff_c[need_proj])
                    ca, sa = np.cos(ang), np.sin(ang)
                    l1, l2 = lam_max[need_proj], lam_min_c[need_proj]
                    cxx = cxx.copy()
                    cxy = cxy.copy()
                    cyy = cyy.copy()
                    cxx[need_proj] = l1 * ca * ca + l2 * sa * sa
                    cyy[need_proj] = l1 * sa * sa + l2 * ca * ca
                    cxy[need_proj] = (l1 - l2) * ca * sa

                # Exact matched-size Gaussian OLS slope:
                # For Z_1,...,Z_n ~ N(mu_b, Sigma_b), sample scatter W ~ Wishart_2(n-1, Sigma_b).
                # By Bartlett decomposition: W = L A A^T L^T with
                #   A11 = sqrt(chi2_{n-1}), A21 ~ N(0,1), A22 = sqrt(chi2_{n-2}).
                # Then W_11 = L11^2 * A11^2, W_12 = L11 * (L21 * A11^2 + L22 * A11 * A21),
                # so exact OLS slope beta_hat = W_12 / W_11 = (L21/L11) + (L22/L11) * (A21/A11)
                # = (cxy / cxx) + sqrt((cyy - cxy^2/cxx) / cxx) * (Z_std / sqrt(chi2_{n-1})).
                a11 = np.sqrt(rng.chisquare(n - 1, size=(m, B)))
                a21 = rng.standard_normal((m, B))
                slope_pop_b = cxy / cxx
                cond_sd_ratio = np.sqrt(np.maximum(cyy - (cxy * cxy) / cxx, 1e-15) / cxx)
                beta_b = slope_pop_b + cond_sd_ratio * (a21 / a11)

                beta_bar = beta_b.mean(axis=1)
                s_bet = beta_b.std(axis=1, ddof=1)
                se_ens = math.sqrt(1.0 + 1.0 / B) * s_bet
                t_vals[start:end] = beta_bar / np.maximum(se_ens, 1e-18)

            cov = float(np.mean(np.abs(t_vals) <= t_crit))
            cov_se = math.sqrt(cov * (1.0 - cov) / n_trials)
            emp_sd = float(np.std(t_vals, ddof=1))

            gamma_cov = (3.0 + r_dp ** 2) / (1.0 + r_dp ** 2)
            tau_B = math.sqrt((gamma_cov + 1.0 / B) / (1.0 + 1.0 / B))
            theo_cov = float(2.0 * stats.t.cdf(t_crit / tau_B, df=B - 1) - 1.0)
            theo_sd = tau_B * math.sqrt((B - 1.0) / (B - 3.0))

            rows.append({
                "n": n,
                "r_dp": r_dp,
                "gamma_cov": gamma_cov,
                "tau_B": tau_B,
                "emp_coverage": cov,
                "emp_coverage_se": cov_se,
                "theo_coverage": theo_cov,
                "emp_sd_T": emp_sd,
                "theo_sd_T": theo_sd,
            })

    return {
        "n_trials": n_trials,
        "B": B,
        "alpha": alpha,
        "t_crit": t_crit,
        "rho_unrep_ols_het": rho_unrep_het,
        "rows": rows,
    }


# ---------------------------------------------------------------------------
# Helpers for Experiment 2: Public-Dataset Multi-Seed Benchmark
# ---------------------------------------------------------------------------

def project_psd(M: np.ndarray, floor: float = 0.05) -> Tuple[np.ndarray, bool]:
    """Symmetric PSD projection with fixed public eigenvalue floor."""
    M_sym = 0.5 * (M + M.T)
    evals, evecs = np.linalg.eigh(M_sym)
    was_proj = bool(np.min(evals) < floor)
    evals_c = np.maximum(evals, floor)
    M_psd = (evecs * evals_c) @ evecs.T
    return 0.5 * (M_psd + M_psd.T), was_proj


def fit_ols_with_se(X: np.ndarray, y: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    """Fit OLS with intercept; return slope beta (p,) and HC0 sandwich SE (p,)."""
    n, p = X.shape
    Xd = np.column_stack([np.ones(n), X])
    XtX = Xd.T @ Xd
    if np.linalg.cond(XtX) > 1e12:
        XtX = XtX + 1e-8 * np.eye(p + 1)
    XtX_inv = np.linalg.inv(XtX)
    coef = XtX_inv @ (Xd.T @ y)
    resid = y - Xd @ coef
    meat = (Xd * resid[:, None]).T @ (Xd * resid[:, None])
    cov = XtX_inv @ meat @ XtX_inv
    se = np.sqrt(np.maximum(np.diag(cov), 1e-18))
    return coef[1:], se[1:]


def avg_1d_wasserstein(Z_real: np.ndarray, Z_syn: np.ndarray) -> float:
    """Mean marginal 1D Wasserstein-1 distance across all coordinates."""
    d = Z_real.shape[1]
    return float(np.mean([stats.wasserstein_distance(Z_real[:, j], Z_syn[:, j]) for j in range(d)]))


def compute_rho_unrep_ols(X: np.ndarray, y: np.ndarray, beta: np.ndarray) -> float:
    """In-model unrepresented score ratio rho_unrep for OLS given linear+Gram stats."""
    n, p = X.shape
    alpha = float(np.mean(y - X @ beta))
    resid = y - alpha - X @ beta
    psi = X * resid[:, None]
    Z = np.column_stack([X, y])
    d = Z.shape[1]
    idx = np.triu_indices(d)
    gram_feats = np.empty((n, len(idx[0])), dtype=np.float64)
    for k, (i, j) in enumerate(zip(idx[0], idx[1])):
        gram_feats[:, k] = Z[:, i] * Z[:, j]
    Phi = np.column_stack([np.ones(n), Z, gram_feats])
    A, _, _, _ = np.linalg.lstsq(Phi, psi, rcond=None)
    rem = psi - Phi @ A
    return float(np.linalg.norm(rem, ord="fro") / max(np.linalg.norm(psi, ord="fro"), 1e-12))


def compute_rho_unrep_logreg(
    X: np.ndarray, y_bin: np.ndarray, beta: np.ndarray, intercept: float
) -> float:
    """In-model unrepresented score ratio rho_unrep for Logistic Regression given linear+Gram."""
    n, p = X.shape
    logits = np.clip(intercept + X @ beta, -30.0, 30.0)
    probs = 1.0 / (1.0 + np.exp(-logits))
    psi = X * (y_bin - probs)[:, None]
    Z = np.column_stack([X, y_bin])
    d = Z.shape[1]
    idx = np.triu_indices(d)
    gram_feats = np.empty((n, len(idx[0])), dtype=np.float64)
    for k, (i, j) in enumerate(zip(idx[0], idx[1])):
        gram_feats[:, k] = Z[:, i] * Z[:, j]
    Phi = np.column_stack([np.ones(n), Z, gram_feats])
    A, _, _, _ = np.linalg.lstsq(Phi, psi, rcond=None)
    rem = psi - Phi @ A
    return float(np.linalg.norm(rem, ord="fro") / max(np.linalg.norm(psi, ord="fro"), 1e-12))


def private_moment_release(
    Z: np.ndarray,
    mu_dp: float,
    clip_radius: float,
    rng: np.random.Generator,
    mean_share: float = 0.2,
) -> Tuple[np.ndarray, np.ndarray, float, float]:
    """
    Exact replace-one mu_dp-GDP release of clipped mean m and Gram matrix S
    for records Z in R^{n x d} clipped in L2 to radius clip_radius.
    Exact replace-one sensitivities:
      Delta_1 = 2 * C / n
      Delta_2 = sqrt(2) * C^2 / n   (tight for orthogonal unit vectors)
    """
    n, d = Z.shape
    norms = np.linalg.norm(Z, axis=1, keepdims=True)
    Zc = Z * np.minimum(1.0, clip_radius / np.maximum(norms, 1e-12))

    mu_1 = mu_dp * math.sqrt(mean_share)
    mu_2 = mu_dp * math.sqrt(1.0 - mean_share)
    sigma_1 = (2.0 * clip_radius) / (n * mu_1)
    sigma_2 = (math.sqrt(2.0) * (clip_radius ** 2)) / (n * mu_2)

    m_true = Zc.mean(axis=0)
    S_true = (Zc.T @ Zc) / n
    m_hat = m_true + rng.normal(0.0, sigma_1, size=d)
    svec_S = svec(S_true) + rng.normal(0.0, sigma_2, size=d * (d + 1) // 2)
    S_hat = inv_svec(svec_S, d)
    return m_hat, S_hat, sigma_1, sigma_2


def discretize_records_hist(Z: np.ndarray, n_bins: int = 8, box_limit: float = 3.5) -> np.ndarray:
    """Single-pass uniform histogram discretization on [-box_limit, box_limit] into n_bins bins."""
    edges = np.linspace(-box_limit, box_limit, n_bins + 1)
    mids = 0.5 * (edges[:-1] + edges[1:])
    Zc = np.clip(Z, -box_limit, box_limit)
    idx = np.clip(np.digitize(Zc, edges[1:-1]), 0, n_bins - 1)
    return mids[idx]


def evaluate_dataset_benchmark(
    name: str,
    X_pop: np.ndarray,
    y_pop: np.ndarray,
    is_binary: bool,
    n_sample: int,
    eps_list: List[float],
    delta: float = 1e-5,
    B: int = 20,
    n_seeds: int = 10,
    n_bins: int = 8,
    psd_floor: float = 0.05,
    base_seed: int = 202600,
) -> Dict[str, object]:
    """
    Evaluate 3 methods over 10 fresh random seeds drawn i.i.d. (with replacement)
    from the real public dataset empirical distribution (X_pop, y_pop).
    """
    N_pop, p = X_pop.shape
    Z_pop = np.column_stack([X_pop, y_pop])
    d = Z_pop.shape[1]
    continuous_cols = [j for j in range(d) if len(np.unique(Z_pop[:, j])) > 2]
    unbinned_cols = [j for j in range(d) if j not in continuous_cols]
    min_eval_pop = float(np.min(np.linalg.eigvalsh(np.cov(Z_pop.T))))

    beta_star, _ = fit_ols_with_se(X_pop, y_pop)
    alpha_star = float(np.mean(y_pop - X_pop @ beta_star))
    y_pred_star = alpha_star + X_pop @ beta_star
    r2_real_pop = float(1.0 - np.sum((y_pop - y_pred_star) ** 2) / np.sum((y_pop - y_pop.mean()) ** 2))
    rho_unrep_ols = compute_rho_unrep_ols(X_pop, y_pop, beta_star)

    beta_log_star = None
    auc_real_pop = None
    rho_unrep_log_oracle = None
    zero_dp_gauss_logreg = None
    if is_binary:
        clf_star = LogisticRegression(C=1e4, max_iter=2000, solver="lbfgs")
        clf_star.fit(X_pop, y_pop.astype(int))
        beta_log_star = clf_star.coef_.ravel().copy()
        int_log_star = float(clf_star.intercept_[0])
        auc_real_pop = float(roc_auc_score(y_pop, clf_star.predict_proba(X_pop)[:, 1]))
        rho_unrep_log_oracle = compute_rho_unrep_logreg(X_pop, y_pop, beta_log_star, int_log_star)

        # Zero-DP-noise Gaussian generator bias diagnostic (exact population moments, no privacy noise)
        rng_diag = np.random.default_rng(base_seed + 999999)
        mu_pop_z = Z_pop.mean(axis=0)
        cov_pop_z = np.cov(Z_pop.T, bias=True)
        Z_gauss_inf = rng_diag.multivariate_normal(mu_pop_z, cov_pop_z, size=200000)
        X_g, y_g_bin = Z_gauss_inf[:, :p], (Z_gauss_inf[:, p] >= 0.5).astype(int)
        clf_g100 = LogisticRegression(C=100.0, max_iter=2000, solver="lbfgs").fit(X_g, y_g_bin)
        clf_g1e4 = LogisticRegression(C=1e4, max_iter=2000, solver="lbfgs").fit(X_g, y_g_bin)
        rho_g_syn = compute_rho_unrep_logreg(
            X_g[:20000], y_g_bin[:20000].astype(float), clf_g100.coef_.ravel(), float(clf_g100.intercept_[0])
        )
        zero_dp_gauss_logreg = {
            "real_coef_0_radius": float(beta_log_star[0]),
            "gauss_syn_coef_0_radius_C100": float(clf_g100.coef_.ravel()[0]),
            "gauss_syn_coef_0_radius_C1e4": float(clf_g1e4.coef_.ravel()[0]),
            "real_coefs": [float(v) for v in beta_log_star],
            "gauss_syn_coefs_C100": [float(v) for v in clf_g100.coef_.ravel()],
            "gauss_syn_rho_unrep_logreg": float(rho_g_syn),
        }

    # Fixed data-independent public clipping radius C = 1.7 * sqrt(d)
    clip_radius = 1.7 * math.sqrt(d)
    clip_frac_pop = float(np.mean(np.linalg.norm(Z_pop, axis=1) > clip_radius))

    t_crit = float(stats.t.ppf(0.975, df=B - 1))
    z_crit = float(stats.norm.ppf(0.975))

    real_covs = []
    real_widths = []
    for s in range(n_seeds):
        rng_s = np.random.default_rng(base_seed + 1000 * s)
        idx_s = rng_s.integers(0, N_pop, size=n_sample)
        Xs, ys = X_pop[idx_s], y_pop[idx_s]
        b_hat, se_hat = fit_ols_with_se(Xs, ys)
        real_covs.append(float(np.mean(np.abs(b_hat - beta_star) <= z_crit * se_hat)))
        real_widths.append(float(np.mean(z_crit * se_hat)))

    summary: Dict[str, object] = {
        "dataset": name,
        "N_pop": N_pop,
        "p_features": p,
        "n_sample": n_sample,
        "continuous_cols": continuous_cols,
        "unbinned_cols": unbinned_cols,
        "min_eval_pop": min_eval_pop,
        "psd_floor": psd_floor,
        "clip_radius": clip_radius,
        "clip_frac_pop": clip_frac_pop,
        "real_pop_ols_r2": r2_real_pop,
        "real_pop_auc": auc_real_pop,
        "rho_unrep_ols": rho_unrep_ols,
        "rho_unrep_logreg_oracle_real": rho_unrep_log_oracle,
        "zero_dp_gauss_logreg": zero_dp_gauss_logreg,
        "real_ols_ci_cov_mean": float(np.mean(real_covs)),
        "real_ols_ci_cov_se": float(np.std(real_covs, ddof=1) / math.sqrt(n_seeds)),
        "real_ols_ci_hw_mean": float(np.mean(real_widths)),
        "by_eps": {},
    }

    for eps in eps_list:
        mu_dp = calibrate_gdp_mu(eps, delta)
        methods = ["naive_single", "binned_hist_ens", "unbinned_gdp_ens"]
        metrics_store: Dict[str, Dict[str, List[float]]] = {
            m: {
                "w1": [],
                "ols_r2": [],
                "auc": [],
                "ols_cov": [],
                "ols_hw": [],
                "psd_proj_rate": [],
                "logreg_cov": [],
                "logreg_hw": [],
                "rho_unrep_logreg_syn": [],
            }
            for m in methods
        }

        for s in range(n_seeds):
            rng_data = np.random.default_rng(base_seed + 1000 * s)
            idx_s = rng_data.integers(0, N_pop, size=n_sample)
            Xs = X_pop[idx_s]
            ys = y_pop[idx_s]
            Zs = np.column_stack([Xs, ys])

            rng_alg = np.random.default_rng(base_seed + 100000 + int(round(eps * 100)) * 100 + s)

            # ---- Unbinned private moments ----
            m_hat, S_hat, sig1, sig2 = private_moment_release(
                Zs, mu_dp=mu_dp, clip_radius=clip_radius, rng=rng_alg
            )

            # Method (i): Naive Single-Table DP Synthetic Data
            cov_single, proj_single = project_psd(S_hat - np.outer(m_hat, m_hat), floor=psd_floor)
            Z_syn_single = rng_alg.multivariate_normal(m_hat, cov_single, size=n_sample)
            X_syn_s, y_syn_s = Z_syn_single[:, :p], Z_syn_single[:, p]
            b_s, se_s = fit_ols_with_se(X_syn_s, y_syn_s)
            a_s = float(np.mean(y_syn_s - X_syn_s @ b_s))
            pred_pop = a_s + X_pop @ b_s
            r2_s = float(1.0 - np.sum((y_pop - pred_pop) ** 2) / np.sum((y_pop - y_pop.mean()) ** 2))
            metrics_store["naive_single"]["w1"].append(avg_1d_wasserstein(Zs, Z_syn_single))
            metrics_store["naive_single"]["ols_r2"].append(r2_s)
            metrics_store["naive_single"]["ols_cov"].append(
                float(np.mean(np.abs(b_s - beta_star) <= z_crit * se_s))
            )
            metrics_store["naive_single"]["ols_hw"].append(float(np.mean(z_crit * se_s)))
            metrics_store["naive_single"]["psd_proj_rate"].append(1.0 if proj_single else 0.0)
            if is_binary:
                y_syn_s_bin = (y_syn_s >= 0.5).astype(int)
                if len(np.unique(y_syn_s_bin)) == 2:
                    clf = LogisticRegression(C=100.0, max_iter=1000, solver="lbfgs")
                    clf.fit(X_syn_s, y_syn_s_bin)
                    auc_s = float(roc_auc_score(y_pop, clf.predict_proba(X_pop)[:, 1]))
                else:
                    auc_s = 0.5
                metrics_store["naive_single"]["auc"].append(auc_s)

            # Method (iii): Unbinned Standardized-Moment Gaussian-DP Matched-Size Ensemble (B = 20)
            betas_u = np.empty((B, p), dtype=np.float64)
            betas_log_u = np.empty((B, p), dtype=np.float64) if is_binary else None
            ints_log_u = np.empty(B, dtype=np.float64) if is_binary else None
            w1_list_u = []
            auc_list_u = []
            proj_count_u = 0
            valid_log_u = 0
            Xb_diag = None
            yb_diag = None

            for b in range(B):
                eta1 = rng_alg.normal(0.0, sig1, size=d)
                eta2 = inv_svec(rng_alg.normal(0.0, sig2, size=d * (d + 1) // 2), d)
                mb = m_hat + eta1
                Sb = S_hat + eta2
                cov_b, was_p = project_psd(Sb - np.outer(mb, mb), floor=psd_floor)
                if was_p:
                    proj_count_u += 1
                Zb = rng_alg.multivariate_normal(mb, cov_b, size=n_sample)
                Xb, yb = Zb[:, :p], Zb[:, p]
                bb, _ = fit_ols_with_se(Xb, yb)
                betas_u[b] = bb
                if b == 0:
                    w1_list_u.append(avg_1d_wasserstein(Zs, Zb))
                if is_binary:
                    yb_bin = (yb >= 0.5).astype(int)
                    if b == 0:
                        Xb_diag = Xb
                        yb_diag = yb_bin.astype(np.float64)
                    if len(np.unique(yb_bin)) == 2:
                        clf_b = LogisticRegression(C=100.0, max_iter=1000, solver="lbfgs")
                        clf_b.fit(Xb, yb_bin)
                        betas_log_u[valid_log_u] = clf_b.coef_.ravel()
                        ints_log_u[valid_log_u] = float(clf_b.intercept_[0])
                        valid_log_u += 1
                        auc_list_u.append(float(roc_auc_score(y_pop, clf_b.predict_proba(X_pop)[:, 1])))
                    else:
                        auc_list_u.append(0.5)

            bar_b_u = betas_u.mean(axis=0)
            s_bet_u = betas_u.std(axis=0, ddof=1)
            hw_u = t_crit * math.sqrt(1.0 + 1.0 / B) * s_bet_u
            cov_u = float(np.mean(np.abs(bar_b_u - beta_star) <= hw_u))
            a_ens_u = float(m_hat[p] - m_hat[:p] @ bar_b_u)
            pred_ens_u = a_ens_u + X_pop @ bar_b_u
            r2_ens_u = float(1.0 - np.sum((y_pop - pred_ens_u) ** 2) / np.sum((y_pop - y_pop.mean()) ** 2))

            metrics_store["unbinned_gdp_ens"]["w1"].append(float(np.mean(w1_list_u)))
            metrics_store["unbinned_gdp_ens"]["ols_r2"].append(r2_ens_u)
            metrics_store["unbinned_gdp_ens"]["ols_cov"].append(cov_u)
            metrics_store["unbinned_gdp_ens"]["ols_hw"].append(float(np.mean(hw_u)))
            metrics_store["unbinned_gdp_ens"]["psd_proj_rate"].append(proj_count_u / B)
            if is_binary:
                metrics_store["unbinned_gdp_ens"]["auc"].append(float(np.mean(auc_list_u)))
                if valid_log_u >= 3:
                    bl = betas_log_u[:valid_log_u]
                    il = ints_log_u[:valid_log_u]
                    t_c_l = float(stats.t.ppf(0.975, df=valid_log_u - 1))
                    hw_l = t_c_l * math.sqrt(1.0 + 1.0 / valid_log_u) * bl.std(axis=0, ddof=1)
                    bar_bl = bl.mean(axis=0)
                    bar_il = float(il.mean())
                    metrics_store["unbinned_gdp_ens"]["logreg_cov"].append(
                        float(np.mean(np.abs(bar_bl - beta_log_star) <= hw_l))
                    )
                    metrics_store["unbinned_gdp_ens"]["logreg_hw"].append(float(np.mean(hw_l)))
                    # Actual zero-eps synthetic-draw diagnostic rho_unrep_LogReg on Q_out
                    metrics_store["unbinned_gdp_ens"]["rho_unrep_logreg_syn"].append(
                        compute_rho_unrep_logreg(Xb_diag, yb_diag, bar_bl, bar_il)
                    )

            # ---- Method (ii): Single-Pass Binned-Histogram DP Synthetic Ensemble (B = 20) ----
            # Clean single-pass binning: discretize continuous input coordinates once prior to
            # private moment measurement (leaving binary columns such as sex on Diabetes and
            # binary targets y unbinned); do NOT re-snap synthetic draws after sampling.
            Zs_disc = Zs.copy()
            Zs_disc[:, continuous_cols] = discretize_records_hist(
                Zs[:, continuous_cols], n_bins=n_bins, box_limit=3.5
            )

            m_hat_d, S_hat_d, sig1_d, sig2_d = private_moment_release(
                Zs_disc, mu_dp=mu_dp, clip_radius=clip_radius, rng=rng_alg
            )
            betas_d = np.empty((B, p), dtype=np.float64)
            w1_list_d = []
            auc_list_d = []
            proj_count_d = 0
            for b in range(B):
                eta1 = rng_alg.normal(0.0, sig1_d, size=d)
                eta2 = inv_svec(rng_alg.normal(0.0, sig2_d, size=d * (d + 1) // 2), d)
                mb = m_hat_d + eta1
                Sb = S_hat_d + eta2
                cov_b, was_p = project_psd(Sb - np.outer(mb, mb), floor=psd_floor)
                if was_p:
                    proj_count_d += 1
                Zb = rng_alg.multivariate_normal(mb, cov_b, size=n_sample)
                Xb, yb = Zb[:, :p], Zb[:, p]
                bb, _ = fit_ols_with_se(Xb, yb)
                betas_d[b] = bb
                if b == 0:
                    w1_list_d.append(avg_1d_wasserstein(Zs, Zb))
                if is_binary:
                    yb_bin = (yb >= 0.5).astype(int)
                    if len(np.unique(yb_bin)) == 2:
                        clf_b = LogisticRegression(C=100.0, max_iter=1000, solver="lbfgs")
                        clf_b.fit(Xb, yb_bin)
                        auc_list_d.append(float(roc_auc_score(y_pop, clf_b.predict_proba(X_pop)[:, 1])))
                    else:
                        auc_list_d.append(0.5)

            bar_b_d = betas_d.mean(axis=0)
            s_bet_d = betas_d.std(axis=0, ddof=1)
            hw_d = t_crit * math.sqrt(1.0 + 1.0 / B) * s_bet_d
            cov_d = float(np.mean(np.abs(bar_b_d - beta_star) <= hw_d))
            a_ens_d = float(m_hat_d[p] - m_hat_d[:p] @ bar_b_d)
            pred_ens_d = a_ens_d + X_pop @ bar_b_d
            r2_ens_d = float(1.0 - np.sum((y_pop - pred_ens_d) ** 2) / np.sum((y_pop - y_pop.mean()) ** 2))

            metrics_store["binned_hist_ens"]["w1"].append(float(np.mean(w1_list_d)))
            metrics_store["binned_hist_ens"]["ols_r2"].append(r2_ens_d)
            metrics_store["binned_hist_ens"]["ols_cov"].append(cov_d)
            metrics_store["binned_hist_ens"]["ols_hw"].append(float(np.mean(hw_d)))
            metrics_store["binned_hist_ens"]["psd_proj_rate"].append(proj_count_d / B)
            if is_binary:
                metrics_store["binned_hist_ens"]["auc"].append(float(np.mean(auc_list_d)))

        eps_summary: Dict[str, object] = {"mu_dp": mu_dp}
        for m in methods:
            m_out: Dict[str, Tuple[float, float]] = {}
            for k, vals in metrics_store[m].items():
                if len(vals) > 0:
                    arr = np.asarray(vals, dtype=np.float64)
                    mean = float(np.mean(arr))
                    se = float(np.std(arr, ddof=1) / math.sqrt(len(arr))) if len(arr) > 1 else 0.0
                    m_out[k] = (mean, se)
            eps_summary[m] = m_out
        summary["by_eps"][str(eps)] = eps_summary

    return summary


# ---------------------------------------------------------------------------
# Experiment 3: Static Reweighting (LR & Optimal Weights) vs. Private Transport
# ---------------------------------------------------------------------------

def solve_optimal_static_weights(
    Z: np.ndarray,
    target_mu: np.ndarray,
    tol: float = 1e-10,
    max_iter: int = 500,
) -> Tuple[np.ndarray, float, float]:
    """
    Solve min_{w in Delta_{M-1}} ||Z.T @ w - target_mu||_2 exactly via Wolfe's
    minimum-norm-point algorithm. Returns (mu_opt, primal_dist, dual_lb).
    """
    P = Z - target_mu[None, :]
    norms2 = np.einsum("ij,ij->i", P, P)
    j0 = int(np.argmin(norms2))
    S = [j0]
    w = np.array([1.0], dtype=np.float64)
    x = P[j0].copy()

    for _ in range(max_iter):
        dots = P @ x
        j_star = int(np.argmin(dots))
        x_norm2 = float(x @ x)
        gap = x_norm2 - float(dots[j_star])
        if x_norm2 <= tol ** 2 or gap <= tol * max(1.0, x_norm2):
            break
        if j_star in S:
            break
        S.append(j_star)
        w = np.append(w, 0.0)

        while True:
            PS = P[S]
            k = len(S)
            G = PS @ PS.T
            K = np.zeros((k + 1, k + 1), dtype=np.float64)
            K[:k, :k] = G + 1e-12 * np.eye(k)
            K[:k, k] = 1.0
            K[k, :k] = 1.0
            rhs = np.zeros(k + 1, dtype=np.float64)
            rhs[k] = 1.0
            sol, _, _, _ = np.linalg.lstsq(K, rhs, rcond=None)
            v = sol[:k]
            if np.all(v > 1e-12):
                w = v / np.sum(v)
                x = w @ PS
                break
            else:
                neg = (w - v) > 1e-14
                alphas = w[neg] / (w[neg] - v[neg])
                alpha = float(np.min(alphas))
                w = w + alpha * (v - w)
                keep = w > 1e-12
                S = [S[i] for i in range(k) if keep[i]]
                w = w[keep]
                w /= np.sum(w)
                x = w @ P[S]
                if len(S) == 1:
                    break

    mu_opt = w @ Z[S]
    dist = float(np.linalg.norm(mu_opt - target_mu))
    if dist > 1e-12:
        u = (target_mu - mu_opt) / dist
        dual_lb = float(u @ target_mu - np.max(Z @ u))
    else:
        dual_lb = 0.0
    assert dist - dual_lb <= 1e-5, f"Optimal static QP duality gap too large: {dist - dual_lb}"
    return mu_opt, dist, dual_lb


def run_experiment3_transport(
    dims: List[int] = [10, 25, 50, 100],
    M_particles: int = 10000,
    n_samples: int = 4000,
    eps: float = 1.0,
    delta: float = 1e-5,
    n_seeds: int = 10,
    seed: int = 77777,
) -> Dict[str, object]:
    """
    Compare (1) oracle likelihood-ratio static reweighting, (2) oracle optimal-weight
    static reweighting min_{w in Delta} ||Z0.T w - mu||_2, (3) private optimal-weight
    static reweighting matching mu_hat, and (4) private pushforward transport on the
    exact same M draws from N(0, I_d) in the low-complexity mean-error IPM
    ||E_Q[X] - mu||_2 (which also lower-bounds W_1(Q^*, Q)), alongside the continuous
    pushforward W_1 = ||mu_hat - mu||_2.
    """
    mu_dp = calibrate_gdp_mu(eps, delta)
    rows = []
    for d in dims:
        shift = np.full(d, 0.5, dtype=np.float64)
        shift_norm = float(np.linalg.norm(shift))
        kl_val = 0.5 * (shift_norm ** 2)
        exp_kl_val = math.exp(kl_val)
        chi2_val = math.expm1(shift_norm ** 2)
        m_lb = math.exp((shift_norm ** 2) / 8.0)

        mean_ipm_static_lr_list = []
        mean_ipm_static_opt_oracle_list = []
        mean_ipm_static_opt_priv_list = []
        ess_static_list = []
        mean_ipm_trans_particles_list = []
        w1_trans_pop_list = []
        chi2_post_list = []

        for s in range(n_seeds):
            rng = np.random.default_rng(seed + d * 100 + s)
            Z0 = rng.standard_normal((M_particles, d))
            log_w = Z0 @ shift - 0.5 * (shift_norm ** 2)
            log_w_stable = log_w - np.max(log_w)
            w = np.exp(log_w_stable)
            w /= np.sum(w)
            ess_static_list.append(float(1.0 / np.sum(w ** 2)))

            # (1) Oracle LR static reweighted M-particle cloud mean-error IPM
            mu_static = w @ Z0
            mean_ipm_static_lr_list.append(float(np.linalg.norm(shift - mu_static)))

            # (2) Oracle optimal-weight static reweighting: exact dist(mu, conv(Z0))
            _, opt_oracle_dist, _ = solve_optimal_static_weights(Z0, shift)
            mean_ipm_static_opt_oracle_list.append(opt_oracle_dist)

            # Private pushforward mean estimate
            X_real = rng.standard_normal((n_samples, d)) + shift
            clip_r = math.sqrt(d) * 3.0
            norms = np.linalg.norm(X_real, axis=1, keepdims=True)
            Xc = X_real * np.minimum(1.0, clip_r / np.maximum(norms, 1e-12))
            sigma = (2.0 * clip_r) / (n_samples * mu_dp)
            mu_hat = Xc.mean(axis=0) + rng.normal(0.0, sigma, size=d)

            # (3) Private optimal-weight static reweighting targeting mu_hat
            mu_opt_priv, _, _ = solve_optimal_static_weights(Z0, mu_hat)
            mean_ipm_static_opt_priv_list.append(float(np.linalg.norm(shift - mu_opt_priv)))

            # (4) Particles-to-particles: transport the exact same M particles Z0 -> Z0 + mu_hat
            Z_trans = Z0 + mu_hat
            mu_trans_particles = Z_trans.mean(axis=0)
            mean_ipm_trans_particles_list.append(float(np.linalg.norm(shift - mu_trans_particles)))

            # Continuous pushforward law Q_hat = N(mu_hat, I_d): W_1(Q_hat, Q^*) = ||mu_hat - mu||_2
            err_norm = float(np.linalg.norm(shift - mu_hat))
            w1_trans_pop_list.append(err_norm)
            chi2_post_list.append(math.expm1(err_norm ** 2))

        rows.append({
            "d": d,
            "shift_norm": shift_norm,
            "kl": kl_val,
            "exp_kl": exp_kl_val,
            "chi2_prior": chi2_val,
            "M_lower_bound": m_lb,
            "static_ess_mean": float(np.mean(ess_static_list)),
            "static_ess_se": float(np.std(ess_static_list, ddof=1) / math.sqrt(n_seeds)),
            "static_mean_ipm_mean": float(np.mean(mean_ipm_static_lr_list)),
            "static_mean_ipm_se": float(np.std(mean_ipm_static_lr_list, ddof=1) / math.sqrt(n_seeds)),
            "static_opt_oracle_ipm_mean": float(np.mean(mean_ipm_static_opt_oracle_list)),
            "static_opt_oracle_ipm_se": float(np.std(mean_ipm_static_opt_oracle_list, ddof=1) / math.sqrt(n_seeds)),
            "static_opt_priv_ipm_mean": float(np.mean(mean_ipm_static_opt_priv_list)),
            "static_opt_priv_ipm_se": float(np.std(mean_ipm_static_opt_priv_list, ddof=1) / math.sqrt(n_seeds)),
            "trans_particle_mean_ipm_mean": float(np.mean(mean_ipm_trans_particles_list)),
            "trans_particle_mean_ipm_se": float(np.std(mean_ipm_trans_particles_list, ddof=1) / math.sqrt(n_seeds)),
            "trans_pop_w1_mean": float(np.mean(w1_trans_pop_list)),
            "trans_pop_w1_se": float(np.std(w1_trans_pop_list, ddof=1) / math.sqrt(n_seeds)),
            "trans_chi2_post_mean": float(np.mean(chi2_post_list)),
            "trans_chi2_post_se": float(np.std(chi2_post_list, ddof=1) / math.sqrt(n_seeds)),
        })

    return {"M_particles": M_particles, "n_samples": n_samples, "eps": eps, "delta": delta, "rows": rows}


def print_dataset_summary(res: Dict[str, object]) -> None:
    print(
        f"\n--- {res['dataset']} (N_pop={res['N_pop']}, n={res['n_sample']}, p={res['p_features']}, "
        f"min_eval={res['min_eval_pop']:.4f}, floor={res['psd_floor']}) ---"
    )
    extra = ""
    if res["real_pop_auc"] is not None:
        extra = f" | Real AUC={res['real_pop_auc']:.3f} | rho_unrep_LogReg(oracle)={res['rho_unrep_logreg_oracle_real']:.3f}"
    print(
        f"  Real OLS R2={res['real_pop_ols_r2']:.3f} | Real 95% CI Cov={100*res['real_ols_ci_cov_mean']:.1f}% "
        f"+/- {100*res['real_ols_ci_cov_se']:.1f}% | Real HW={res['real_ols_ci_hw_mean']:.3f} "
        f"| clip_frac={100*res['clip_frac_pop']:.2f}% | rho_unrep_OLS={res['rho_unrep_ols']:.2e}{extra}"
    )
    if res.get("zero_dp_gauss_logreg") is not None:
        zg = res["zero_dp_gauss_logreg"]
        print(
            f"  Zero-DP Gaussian LogReg limit: real radius={zg['real_coef_0_radius']:.3f}, "
            f"Gauss-syn radius (C=100/C=1e4)={zg['gauss_syn_coef_0_radius_C100']:.3f}/"
            f"{zg['gauss_syn_coef_0_radius_C1e4']:.3f}, "
            f"Gauss-syn rho_unrep={zg['gauss_syn_rho_unrep_logreg']:.3f}"
        )
    for eps_str, ed in res["by_eps"].items():
        print(f"  eps={eps_str} (mu_DP={ed['mu_dp']:.4f}):")
        for m in ["naive_single", "binned_hist_ens", "unbinned_gdp_ens"]:
            md = ed[m]
            line = (
                f"    {m:17s} | W1={md['w1'][0]:.3f}+/-{md['w1'][1]:.3f} | "
                f"R2={md['ols_r2'][0]:6.3f}+/-{md['ols_r2'][1]:.3f} | "
                f"OLS_Cov={100*md['ols_cov'][0]:5.1f}%+/-{100*md['ols_cov'][1]:4.1f}% | "
                f"HW={md['ols_hw'][0]:.3f}+/-{md['ols_hw'][1]:.3f} | "
                f"PSDproj={100*md['psd_proj_rate'][0]:4.1f}%"
            )
            if "auc" in md:
                line += f" | AUC={md['auc'][0]:.3f}+/-{md['auc'][1]:.3f}"
            if "logreg_cov" in md:
                line += (
                    f" | LogCov={100*md['logreg_cov'][0]:5.1f}%+/-{100*md['logreg_cov'][1]:4.1f}%"
                    f" (HW={md['logreg_hw'][0]:.3f})"
                )
            if "rho_unrep_logreg_syn" in md:
                line += f" | rho_syn={md['rho_unrep_logreg_syn'][0]:.3f}"
            print(line)


def main() -> None:
    t0 = time.time()
    env_info = {
        "python": platform.python_version(),
        "numpy": np.__version__,
        "scipy": scipy.__version__,
        "scikit_learn": sklearn.__version__,
    }
    print(f"Environment: {json.dumps(env_info)}")
    print("=== 0. Replace-one sensitivity verification (500 adversarial checks) ===")
    sens = verify_replace_one_sensitivity()
    print(json.dumps(sens, indent=2))

    print("\n=== 1. Experiment 1: Exact Z+U Dichotomy (50,000 trials, B=20) ===")
    exp1 = run_experiment1_zu(n_trials=50000, B=20, alpha=0.05, seed=12345)
    for r in exp1["regimes"]:
        tag = "Full(Z,U)" if r["measure_u"] else "Only Z   "
        print(
            f"n={r['n']:4d} | {tag} | r_DP={r['r_dp']:.1f} | lam_perp={r['lambda_perp']:.4f} | "
            f"rho_B={r['rho_B']:.4f} | EmpCov={100*r['emp_coverage']:.2f}% +/- {100*r['emp_coverage_se']:.2f}% "
            f"(Theo={100*r['theo_coverage']:.2f}%) | EmpSD={r['emp_sd_T']:.4f} (Theo={r['theo_sd_T']:.4f})"
        )
    print("\n--- Bias-dominated under-coverage sweep (n=4000, Full(Z,U), r_DP=1.0) ---")
    for r in exp1["bias_sweep"]:
        print(
            f"delta_nc={r['bias_ncp']:.1f} | EmpCov={100*r['emp_coverage']:.2f}% +/- {100*r['emp_coverage_se']:.2f}% "
            f"(Theo={100*r['theo_coverage']:.2f}%)"
        )

    print("\n=== 1B. Experiment 1B: Mechanism 3 Nonlinear Anisotropic-Noise Counterexample (B=20) ===")
    exp1b = run_experiment1b_anisotropic_nonlinear(
        n_list=[10**4, 10**6, 10**8],
        n_trials=20000,
        n_limit_trials=200000,
        B=20,
        alpha=0.05,
        seed=54321,
    )
    for r in exp1b["rows"]:
        extra = ""
        if "cond_ratio" in r:
            extra = f" | ||V||/sqrt(lmin)={r['cond_ratio']:.2f}"
        print(
            f"{r['label']:18s} | trials={r['n_trials']:6d} | "
            f"Cov95={100*r['emp_coverage']:.2f}%+/-{100*r['emp_coverage_se']:.2f}% | "
            f"Cov50={100*r['emp_coverage_50']:.2f}%+/-{100*r['emp_coverage_50_se']:.2f}% | "
            f"Cov70Lo={100*r['emp_coverage_70_lower']:.2f}% | "
            f"P(T>0)={100*r['prob_T_positive']:.2f}% | "
            f"Mean={r['mean_T']:.3f} | Med={r['median_T']:.3f} | SD={r['sd_T']:.3f}{extra}"
        )

    print("\n=== 1C. Experiment 1C: Mechanism 4 Heteroskedastic OLS Score-Covariance Mismatch (20,000 trials, B=20) ===")
    exp1c = run_experiment1c_heteroskedastic_ols(
        n_list=[400, 4000],
        r_dp_list=[0.0, 0.5, 1.0, 2.0, 4.0],
        n_trials=20000,
        B=20,
        alpha=0.05,
        seed=67890,
    )
    print(f"  Heteroskedastic OLS diagnostic rho_unrep_OLS = {exp1c['rho_unrep_ols_het']:.2e}")
    for r in exp1c["rows"]:
        print(
            f"n={r['n']:4d} | r_DP={r['r_dp']:.1f} | gamma_cov={r['gamma_cov']:.4f} | "
            f"tau_20={r['tau_B']:.4f} | EmpCov={100*r['emp_coverage']:.2f}% +/- {100*r['emp_coverage_se']:.2f}% "
            f"(Theo={100*r['theo_coverage']:.2f}%) | EmpSD={r['emp_sd_T']:.4f} (Theo={r['theo_sd_T']:.4f})"
        )

    print("\n=== 2. Experiment 2: Public-Dataset 10-Seed Benchmarks (eps in {0.5, 1, 2, 5}, delta=1e-5) ===")
    diab = load_diabetes()
    X_diab_all = (diab.data - diab.data.mean(axis=0)) / diab.data.std(axis=0)
    y_diab = (diab.target - diab.target.mean()) / diab.target.std()
    # 8 non-collinear clinical features: age, sex, bmi, bp, s1, s3, s5, s6 (dropping redundant LDL s2 & ratio s4)
    diab_cols = [0, 1, 2, 3, 4, 6, 8, 9]
    X_diab8 = X_diab_all[:, diab_cols]

    exp2_diab = evaluate_dataset_benchmark(
        name="Diabetes-8 (OLS, n=4000)",
        X_pop=X_diab8,
        y_pop=y_diab,
        is_binary=False,
        n_sample=4000,
        eps_list=[0.5, 1.0, 2.0, 5.0],
        delta=1e-5,
        B=20,
        n_seeds=10,
        n_bins=8,
        psd_floor=0.05,
        base_seed=202610,
    )

    bc = load_breast_cancer()
    bc_cols = [0, 1, 4, 5, 6, 8, 9]  # 7 non-collinear cell-nucleus mean features
    X_bc7 = bc.data[:, bc_cols]
    X_bc7 = (X_bc7 - X_bc7.mean(axis=0)) / X_bc7.std(axis=0)
    y_bc = bc.target.astype(np.float64)

    exp2_bc = evaluate_dataset_benchmark(
        name="BreastCancer-7 (OLS + LogReg, n=4000)",
        X_pop=X_bc7,
        y_pop=y_bc,
        is_binary=True,
        n_sample=4000,
        eps_list=[0.5, 1.0, 2.0, 5.0],
        delta=1e-5,
        B=20,
        n_seeds=10,
        n_bins=8,
        psd_floor=0.05,
        base_seed=202620,
    )

    # Stress test 1: Collinear Diabetes-10 (min_eval = 0.0086 < psd_floor) at n = 4000
    exp2_diab10 = evaluate_dataset_benchmark(
        name="Diabetes-10 Collinear Stress Test (n=4000)",
        X_pop=X_diab_all,
        y_pop=y_diab,
        is_binary=False,
        n_sample=4000,
        eps_list=[1.0, 2.0, 5.0],
        delta=1e-5,
        B=20,
        n_seeds=10,
        n_bins=8,
        psd_floor=0.05,
        base_seed=202630,
    )

    # Stress test 2: Native small-n Diabetes-8 (n = 442)
    exp2_diab_native = evaluate_dataset_benchmark(
        name="Diabetes-8 Native-n Stress Test (n=442)",
        X_pop=X_diab8,
        y_pop=y_diab,
        is_binary=False,
        n_sample=442,
        eps_list=[1.0, 2.0, 5.0],
        delta=1e-5,
        B=20,
        n_seeds=10,
        n_bins=8,
        psd_floor=0.05,
        base_seed=202640,
    )

    for res in [exp2_diab, exp2_bc, exp2_diab10, exp2_diab_native]:
        print_dataset_summary(res)

    print("\n=== 3. Experiment 3: Static Reweighting (LR & Optimal) vs. Private Transport ===")
    exp3 = run_experiment3_transport()
    for r in exp3["rows"]:
        print(
            f"d={r['d']:3d} | ||mu||={r['shift_norm']:.2f} | KL={r['kl']:.2f} | exp(KL)={r['exp_kl']:.2e} | "
            f"M_lb={r['M_lower_bound']:.2e} | StaticESS={r['static_ess_mean']:.1f}+/-{r['static_ess_se']:.1f} | "
            f"LR_Static={r['static_mean_ipm_mean']:.3f}+/-{r['static_mean_ipm_se']:.3f} | "
            f"OptStatic(Oracle)={r['static_opt_oracle_ipm_mean']:.3f}+/-{r['static_opt_oracle_ipm_se']:.3f} | "
            f"OptStatic(Priv)={r['static_opt_priv_ipm_mean']:.3f}+/-{r['static_opt_priv_ipm_se']:.3f} | "
            f"TransPartIPM={r['trans_particle_mean_ipm_mean']:.3f}+/-{r['trans_particle_mean_ipm_se']:.3f} | "
            f"TransPopW1={r['trans_pop_w1_mean']:.3f}+/-{r['trans_pop_w1_se']:.3f} | "
            f"PostChi2={r['trans_chi2_post_mean']:.4f}+/-{r['trans_chi2_post_se']:.4f}"
        )

    out_path = Path(__file__).with_name("verify_paper3_results.json")
    all_out = {
        "environment": env_info,
        "sensitivity_check": sens,
        "experiment1_zu": exp1,
        "experiment1b_anisotropic_nonlinear": exp1b,
        "experiment1c_heteroskedastic_ols": exp1c,
        "experiment2_diabetes8": exp2_diab,
        "experiment2_breast_cancer7": exp2_bc,
        "experiment2_diabetes10_collinear": exp2_diab10,
        "experiment2_diabetes8_native": exp2_diab_native,
        "experiment3_transport": exp3,
        "elapsed_seconds": time.time() - t0,
    }
    out_path.write_text(json.dumps(all_out, indent=2))
    print(f"\nSaved full JSON results to {out_path} in {time.time() - t0:.1f}s.")


if __name__ == "__main__":
    main()
