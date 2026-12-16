# Referee report: Open Problem #7 (WE-SD-LinUCB)

**Date:** 2026-12-15. **Reviewed:** `SOLUTION.md`, `verify.py`.

## Verdict: `MAJOR REVISION`

- **Core mathematics: correct.** For oblivious contexts, Theorems 1–4 hold after one small repair (Lemma 1's union bound) and routine restrictions on (ε, δ). Neither of the two critical concerns, privacy leakage across epochs and bias from spectral damping, is a real problem.
- **Corollary 4.1 (adaptive adversary): the stated rate does not follow.** With the stated parameters the proof gives d³/ε, not d^{5/2}/ε.
- **Novelty: the headline claim cannot stand.** Two arXiv papers posted before this solution already state theorems giving additive privacy cost for adversarial contexts. One (Saha et al., 29 Nov 2026) has a strictly better rate, d√T + d²/ε, and covers adaptive adversaries. The other (Zhou, 2 Dec 2026) has the same d^{5/2}/ε rate with fewer logs and a simpler algorithm. "We resolve…" and "Prior Best Upper Bound: Shariff–Sheffet" must be withdrawn.

As a submission claiming to resolve the open problem, I would not accept it, for lack of novelty rather than falsity. It is defensible as an independent alternative proof with full attribution.

## 1. Soundness table

| Item | Status | Comment |
| :-- | :-- | :-- |
| **Theorem 1** ((ε,δ)-JDP) | **HOLDS** | Airtight for fixed (non-adaptive) data streams, the standard JDP definition. |
| **Lemma 1** (noise event) | **GAP, minor, fixable** | Ignores that the epoch surviving to round t biases the tree noise. Fix costs a log factor. |
| **Theorem 2** (operator convexity, epoch count) | **HOLDS** on E_noise | Every step checked. |
| **Theorem 3** (ellipsoid validity, oblivious) | **HOLDS** given repaired Lemma 1 | Damping introduces no bias; see §3. |
| **Theorem 4** (d√T + d^{5/2}/ε, oblivious) | **HOLDS up to logs** for ε ≤ 1, δ ≤ 1/2 | Displayed log power is wrong for small d; "all ε > 0, δ ∈ (0,1)" is too broad. |
| **Corollary 4.1** (d^{3/2}√T + d^{5/2}/ε, adaptive) | **NOT PROVED; stated rate is an arithmetic error** | Stated parameters give d³/ε. |
| **§2** "Ω(√(T/ε)) is real for DP-LinUCB" | **Heuristic only** | No theorem or proof is given. |
| **"Resolves" / "prior best"** | **FALSE** as of 2026-12-15 | See §6. |

## 2. Critical privacy check

**Can user t\* leak into later epochs by shifting the epoch boundary? Yes, they affect the later trajectory, but only through already-private outputs.** The argument is sound:

1. The prefix Y_{1:t\*-1} has the same law under U and U′. It fixes the active epoch r\*, its start, and the frozen (P, θ̂, θ̄).
2. Given the prefix, all inputs to the unstopped tree of epoch r\* agree except user t\*'s leaf. Every node containing that leaf is released at or after t\*, with fresh noise.
3. The stopping time is a function of the tree's own *noisy* outputs. Truncating there is post-processing. This is where a raw-data trigger would have needed extra budget; this trigger uses only M̂.
4. After the epoch ends, the algorithm uses only (P_{r+1}, g_{r+1}), built from released noisy sums. **User t\*'s raw data is never touched again.** A shifted boundary changes which tree later users enter, but those users' data are identical under U and U′, so the suffix is the same randomized map of the transcript.
5. The (ε,δ) inequality holds for every prefix, with δ not multiplied by the number of epochs. Averaging over the common prefix law preserves it.

**Sensitivity of the whitened vector is bounded on every input.**
- A_r ⪰ I/4 always, because each X ⪰ 0 by construction, even off the good event. Hence w_t ≤ 2.
- w_t is computed exactly by user t and the bucket is defined from it, so ‖2^{j}A_r^{-1/2}x_t‖ ∈ (1/2, 1] for *any* x_t, including a worst-case neighbour. Skipped rounds contribute 0.
- Residuals are clipped to ±(B+1) unconditionally.
- Δ_M² ≤ 2L, Δ_b² ≤ 4(B+1)²L, the GOE covariance and the zCDP-to-DP conversion are all correct.

**Independent test.** I reimplemented the algorithm and replayed a fixed public transcript under neighbouring datasets (12 trials, about 16 epochs per run, one third targeting the user who fires a trigger). Node means outside the affected epoch differed by exactly 0, and inside it stayed within the claimed sensitivity. In free-running mode the epoch boundaries moved in 8 of 12 trials, so the test does exercise the scenario of concern. (β was set to 8 to force many epochs; sensitivity does not depend on β.)

**Scope caveat.** The proof assumes Δ_s(U) = Δ_s(U′) for s ≠ t\* from a fixed stream. If contexts may depend on past outputs, an adaptive continual-release argument is needed. It should go through for Gaussian trees, but it is not written.

## 3. Critical regret check

**Does spectral damping bias the estimator? No.** The same filter is applied to both sides of the normal equations. With M̂ = M + H + 2ρI,

  P_op b̃ = c·X φ + P_op S + P_op ξ,  X = P_op M̂,  ξ = h − c(H+2ρI)φ,

and the Gram increment uses the *same* X. A damped mode therefore adds less precision and proportionally less signal: it is down-weighted, not shrunk toward 0. The only systematic error is (H+2ρI)φ, which is inside ξ and bounded by 6c_jρ because ‖φ‖ ≤ 2. The λ₀θ\* prior bias is bounded separately by β/2.

- **Privacy term.** Each block costs p_i/μ_i ≤ α²_priv/ρ̄_j² times ‖ξ‖², so at most α²_priv. Summing at most K_max·J blocks by Schur complement gives ≤ d. Correct.
- **Stochastic term.** Given the matrix noise and the past, oblivious contexts make actions, buckets, stopping time and filter deterministic, since the trigger ignores b̃. P_op M P_op ⪯ X then gives the right variance proxy. Correct, and this is exactly where obliviousness is needed.
- **No circularity.** The bound on ξ in epoch r uses θ\* ∈ E_r only for earlier epochs.

**Operator convexity (Theorem 2).** p(μ)μ ≤ 2μ²/(μ+K), the convexity of g(μ) = μ − K + K²/(μ+K), g(2M) ⪯ 2M, g(2E) ⪯ (36ρ²/K)I, and the conjugation are all correct.

**Epoch count.** Each trigger at least doubles det P. The upper bound P_k ⪯ e(λ₀+2T)I uses Jα²_priv/β² ≤ 1/K_max and λ₀ ≥ 1, both true. K_ep ≤ d log₂(e(2T+1)) + 1 < K_max. Correct.

**Theorem 4.** Optimism, the tr(W) < 1 pre-trigger bound, S₁ ≤ 2 tr(M), and both Cauchy–Schwarz steps check out.

**Independent test** (true constants, d = 2, 3, 4): the decomposition in Theorem 3 holds to relative error 4e-8, the Theorem 2 slack was never negative, and all three error terms stayed within their limits.

## 4. Errors and missing hypotheses

### E1. Corollary 4.1 has the wrong privacy exponent (serious)
"All other parameters are identical" while β grows from Θ̃(√d) to Θ̃(d), because β_stoch^adapt = √(K_max J)·Õ(√d). The Group 2 bound is linear in β:

  K_ep·√J·√d·β·ρ̄_max/α_priv = Õ(d · √d · **d** · √d / ε) = **Õ(d³/ε)**.

Evaluating the document's own formulas from d = 10⁶ to 10⁸ gives log-log slopes of 1.497 (stochastic) and **2.995** (privacy). The oblivious case gives 1.000 and 2.498, as claimed.

*Repair.* Retune α_priv ≍ √(d log T), which the larger β allows, and replace √(6ρ) in ρ̄_j by α_priv√(6ρ) so that Group 1 still has μ ≥ 6ρ. This gives Õ(d^{3/2}√T + d^{5/2}/ε + d^{11/4}/√ε). The last term is dominated only when ε ≲ d^{-1/2}. The corollary needs a real proof, not a remark.

### E2. Lemma 1 ignores survival bias (minor)
"At any fixed (t,j), H_{t,j} is a sum of m ≤ L independent GOE matrices" is false for the stopped algorithm. Epoch r still being active at t depends on that same noise. In a one-dimensional toy version with a threshold stop, P(H < −3) rises from 0.017 to 0.052 given survival.

*Repair.* Apply the bound to each epoch's *unstopped* tree, whose noise is fresh given its start, and union over at most K_max epochs. Replace ln(16TJ/γ) by ln(16·K_max·T·J/γ) in ρ and ρ_b. Rates are unchanged up to constants for d ≤ poly(T).

### E3. Parameter range and log power in Theorem 4 (minor)
- The proof gives d²·log³(T/γ)·ρ̄_max, i.e. d² log⁴(T/γ)(√d + √log(T/γ))√log(1/δ)/ε. The displayed d^{5/2}log⁴ needs d ≳ log(T/γ). Otherwise it is d² log^{4.5}.
- **Large ε:** ρ_zCDP ~ ε rather than ε², and √(6ρ) dominates ρ̄. The displayed 1/ε decay then fails to follow.
- **δ → 1:** √log(1/δ) → 0 but the noise does not.
- State the theorem for ε ≤ 1, δ ≤ 1/2, or use 1/min(ε,1). Privacy itself holds for all ε, δ.
- For unbounded rewards, B adds another √log factor. The theorem covers B = 1 only.

### E4. Misattributed lower bound (minor)
The JDP lower bound is due to He, Zhang and Zhang (ICML 2022) and reads Ω(√(dT log K) + d/(ε+δ)), as quoted by Azize–Basu. The d√T lower bound for rich action sets is non-private (Dani et al. 2008). The table credits Shariff–Sheffet and Azize–Basu and merges the two.

### E5. "Root-cause" lower bound (minor)
The Ω(√(T/ε)) claim for DP-LinUCB compares a signal of 1/ε with noise of order 1/ε and gives no constants or proof. Label it a heuristic or prove it.

## 5. `verify.py`

It exits 0 with all assertions passing once numpy is available (the system Python lacks it). What it supports is narrower than §6 of the solution says.

| Part | Assessment |
| :-- | :-- |
| 1 (matrix inequalities) | Sound random tests of true inequalities. |
| 2 (sensitivity) | Tests a fixed, non-adaptive tree only. It never tests adaptive stopping, the actual privacy question. |
| **3A (vs. Shariff–Sheffet)** | **The new algorithm loses in all four configurations**, and §6 does not mention it. |
| 3B ("full constants") | Uses ε = 5000, which is not a meaningful privacy level; only 2–3 epochs fire. |
| 4 (scaling) | Compares two typed-in formulas, not algorithms. It cannot verify a theorem. |

**Part 3A detail** (arm gap × T is the maximum possible regret):

| T | ε | Shariff–Sheffet | WE-SD-LinUCB | Ratio | WE-SD as share of maximum |
| --: | --: | --: | --: | --: | --: |
| 3000 | 0.5 | 90.52 | 115.15 | 1.27× worse | 37% |
| 3000 | 0.1 | 123.25 | 311.77 | 2.53× worse | **100%** |
| 9000 | 0.5 | 176.15 | 653.99 | 3.71× worse | 70% |
| 9000 | 0.1 | 311.77 | 633.51 | 2.03× worse | 68% |

- The code comment says this run "directly demonstrate[s] WE-SD-LinUCB's whitening speedup". It shows the opposite, and no assertion checks regret.
- It uses `const_scale=0.0025`, i.e. noise 400× below the calibrated level, so neither algorithm is private at the stated ε. The comment says 0.01.
- None of this contradicts the theorem, which is asymptotic. With the solution's constants (δ = 10⁻⁶, γ = 10⁻³) the proven bound first beats the trivial 2T at about T = 10¹³ for d = 5, ε = 1. This should be disclosed.
- In Part 4, the "privacy term's share of total: 3132.7%" is the ratio to the *stochastic* term, not a share of the total. At ε = 1 the table shows Shariff–Sheffet ahead (0.7×).

## 6. Novelty

| Work | Contexts | Regret, up to logs |
| :-- | :-- | :-- |
| Shariff–Sheffet 2018 | Adversarial | d√T + d^{3/4}√(T/ε) |
| Chen, Li, Rakhlin, Simchi-Levi, arXiv 2502.13115 (Feb 2025) | Stochastic | d²√T + d^{5/2}/ε (worst case) |
| Sarmasarkar, arXiv 2602.00417 (2026) | Adversarial | still √(T/ε) |
| **Saha, Abernethy, Li, Ziani, arXiv 2611.40126 (29 Nov 2026)** | **Adversarial, adaptive** | **d√T + d²/ε** |
| **Zhou, arXiv 2612.04644 (2 Dec 2026)** | **Adversarial, adaptive** | **d√T + d^{5/2}/ε** |
| This work, Theorem 4 | Oblivious | d√T + d^{5/2}/ε |
| This work, Cor. 4.1 (as actually derived) | Adaptive | d^{3/2}√T + d³/ε |

- **√(T/ε) is no longer the state of the art.** Saha et al. explicitly claim to answer the Azize–Basu question, and Zhou cites them as concurrent.
- **Saha et al. dominate this result** in d (d² vs. d^{5/2}) and in adversary strength.
- **The techniques overlap heavily with Saha et al.:** normalising statistics by the current confidence ellipsoid, dyadic grouping by confidence width, and a binary tree.
- **Zhou also matches or beats it:** the same d-exponent, privacy term d^{5/2}log^{5/2} + d²log³, adaptive contexts, no tree. Zhou's affected-block privacy argument is essentially Theorem 1 here.
- **Determinant-doubling epochs** for private bandits are already in Azize–Basu's AdaC-OFUL. Their open problem asks specifically whether it extends to private adversarial contexts. It must be cited.
- **Other papers checked are not competitors.** Hanna et al. (2207.03445) treat non-contextual stochastic linear bandits. Garcelon et al. (2112.06008) and Chowdhury–Zhou (2202.05567) study the shuffle model, with T^{2/3}- or T^{3/5}-type rates.
- **What may still be new:** the spectral damping filter with its operator-convexity bound, and an exactly unbiased filtered normal equation. These are technique-level contributions that do not improve any rate.

*Limits of this check:* I read the theorem statements, algorithms and proof sketches of the Saha et al. and Zhou papers, not every appendix proof. Both are recent preprints, and I have not certified them. The literature search was targeted, not exhaustive.

## 7. Required changes

1. Withdraw "we resolve", "breakthrough" and "prior best: Shariff–Sheffet". Cite and compare with arXiv 2611.40126, 2612.04644, 2502.13115 and 2602.00417.
2. Correct Corollary 4.1 to d³/ε, or retune and prove it in full.
3. Repair Lemma 1 with the K_max union bound.
4. Restrict Theorem 4 to ε ≤ 1, δ ≤ 1/2 and fix the log factor.
5. Report Part 3A honestly, with the noise scaling and the ~10¹³ burn-in. Relabel Part 4.
6. Fix the lower-bound attribution, and mark the §2 lower bound as heuristic.

**Remaining open question:** the published gap is now d²/ε vs. d/(ε+δ). An improvement on d² would be new; d^{5/2} is not.
