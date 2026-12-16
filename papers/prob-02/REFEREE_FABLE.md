# Referee report: Open Problem #2 (γ₂, herdisc and linear query release)

**Verdict: MAJOR REVISION.**

- **Theorem 1 is correct** in the unbounded histogram model, with all stated constants.
- **Its headline novelty claim is false.** Edmonds–Nikolov–Ullman (STOC 2020) already proved log-free γ_F and γ₂ lower bounds for arbitrary, possibly biased (ε,δ)-DP mechanisms on large datasets.
- **Theorem 2 is the reduction of Nikolov–Talwar–Zhang §6.1** with the BDKT pure-DP oracle plugged in. It also has a false homogeneity claim and an unproved discrete-model claim. The continuous part is repairable.
- **Subproblem 1a was already settled** by Matoušek–Nikolov–Talwar, with essentially the same two examples.
- **Corollary 1 contains a false uniform statement** with a degenerate proof. It is easy to repair.

As a STOC/FOCS/SODA submission with its current claims, this would be rejected on novelty. What survives is a short note: sharp constants, the full δ range, first-moment error, and a clean self-contained proof.

## 1. Soundness table

| Item | Status | Comment |
|---|---|---|
| Prop. 1(1), T_m | **Holds** | Known (MNT) |
| Prop. 1(2), H_d | **Holds** | Known up to affine change (MNT Thm 3.5) |
| Prop. 1(3), E_{2^d} | **Holds** | Padding to a square unimodular matrix is a small addition |
| Lemma 1 | **Holds** | One wrong limit in the degenerate case E\|Y\|=0 (B5) |
| Theorem 1(1), ℓ∞, (ε,δ) and pure | **Holds** (unbounded model) | Constants 1/sinh ε, Φ(ε,δ) and Ω(1/(ε+δ)) all check |
| Theorem 1(2), ℓ₂ and γ_F | **Holds** (unbounded model) | Order known from ENU Thm 30 |
| Theorem 1(3), ρ-zCDP | **Holds** (unbounded model) | Same factor as Nikolov–Tang Thm 43, extended to biased mechanisms |
| Corollary 1, two-sided bound | **Holds** | For ε ≤ 1, δ ∈ (0,1/4] |
| Corollary 1, H_d witness | **False as stated** | B1; repairable |
| Homogeneity opt_{ε/k} = k·opt_ε | **False as defined** | B2; true under metric DP |
| Lemma 2 | **Gap** | Relies on B2; the moment computation is right |
| Theorem 2, steps 1–3 | **Hold** given BDKT's definition of DP | Privacy accounting is correct |
| Theorem 2(2), continuous model | **Gap**, repairable | B2 |
| Theorem 2, discrete-model claim | **Unproved**; the construction fails for large ε | B3 |
| Section 5 "exact barriers" | **Overclaimed** | Examples where certain bounds are loose, not barriers to algorithms |

## 2. Theorem 1, step by step

### Lemma 1
- The telescoping identity for I is right.
- Lower bound: {Y ≤ −T} and {Y > T−c} are disjoint and both lie in {|Y| > T−c}. Markov then applies, including for atomic laws.
- Upper bound: the two half-line estimates and their δT and e^{−ε}δT terms are right.
- Averaging with −Y is legitimate because the hypothesis covers both +c and −c. It gives exactly (e^ε − e^{−ε})/2 = sinh ε.
- The optimisation in s, the rationalised root and the simplified bound all check.
- Equality for the discrete geometric law: E|Y| = 2p/(1−p²) with p = e^{−ε}, which equals 1/sinh ε. So 1/sinh ε is sharp at A=[1].

### Finite-box averaging
- It does not make M itself unbiased or equivariant, and the proof does not need that. It only builds the averaged error law Z_R = M(s) − As.
- **Error:** E‖Z_R‖ is an average of per-input errors, so it is at most α. There is no blow-up.
- **Privacy:** s ↦ s∓e_j is injective on the box away from one face of mass 1/R. This gives Z_R ≈_{ε, δ+1/R} Z_R ± a_j in every direction needed. ε is not doubled, unlike BDKT Thm 4.3, which loses (2ε, e^ε δ).
- All inputs stay in Z^N_{≥0}. Φ is continuous in δ, so R → ∞ is legitimate.

### Lifting to γ₂ and γ_F
- Trace identity (2) holds: Σ v_j c_j = tr(WᵀÃ) = ‖Ã‖_*.
- Passing from c_j to |c_j| only increases C.
- The pointwise step Σ v_j|h_j(z)| ≤ ‖Wᵀ diag(u)^{1/2} z‖₂ ≤ ‖z‖_∞ uses Σv_j = 1, ‖W‖_op = 1 and Σu_i = 1. With u = **1** the last norm is ‖z‖₂, which gives γ_F.
- The range claim Ω(1/(ε+δ)) holds for ε ≤ 1, δ ≤ 1/4. There d_δ ≤ 1/2, so Φ ≥ 1/(32(ε+δ)).

### zCDP
- D₂ ≤ 2ρ gives χ² ≤ e^{2ρ}−1. Joint convexity applies to the coupled mixtures, and s+e_j may leave the box but stays in the domain.
- The mean gap telescopes to c_j with error at most 2α/(R√v_j). After weighting by v_j the total error is at most 2α√N/R → 0.
- The bound |E_Q h − E_P h| ≤ √χ²(Q‖P) · sd_P(h) is Hammersley–Chapman–Robbins. Jensen plus ‖W‖_op ≤ 1 finishes. No van Trees step is used or needed.
- Only the order-2 Rényi condition is used, so the result holds for (2,2ρ)-RDP.
- The upper bound is the standard Gaussian mechanism. The ratio is √((e^{2ρ}−1)/(2ρ)) = 1 + ρ/2 + O(ρ²).

### Bounded-n versus unbounded
- The theorem is explicitly stated for x ∈ Z^N_{≥0} with unbounded ‖x‖₁. **It is false for small fixed n:** M ≡ 0 has ℓ∞ error at most n when |A_ij| ≤ 1, so the bound fails whenever n < Φ·γ₂(A).
- The proof does give a finite-n version, which the paper should state. If privacy and error α hold for all x with ‖x‖₁ ≤ N(R−1), then α ≥ Φ(ε, δ+1/R)·γ₂(A). For pure DP with ε ≤ 1, taking R = ⌈4/ε⌉ shows that n ≥ 4N/ε suffices for Ω(γ₂(A)/ε).
- The comparison table places Theorem 1 beside high-accuracy and large-n results without saying so. It must.

## 3. Bugs, counterexamples and fixes

**B1. Corollary 1, hypercube witness (false as stated).** The text claims opt_{ε,δ}(H_d) = Ω(√d/ε) "even at constant δ < 1/4", using x_j ∈ {0, ⌊1/(4ε)⌋}.
- For ε > 1/4 the floor is 0, so the hard instance is a single point.
- For ε ≪ δ the claim is false. Add independent Unif[−1/(2δ), 1/(2δ)] noise to each x_j. This is (0,δ)-DP, with error E‖H_d z‖_∞ = √d/(4δ), far below √d/ε. At δ = 0.2, ε = 0.01 it is 0.0125·√d/ε.
- The same issue affects "opt(**1 1**ᵀ) = Θ(1/ε)" at constant δ.
- *Fix:* apply Lemma 1 to each coordinate of x. Then E‖Z‖₁ ≥ dΦ(ε,δ), so opt(H_d) = Ω(√d/(ε+δ)). Tightness of the √log m gap at fixed (ε,δ) survives.

**B2. Homogeneity (false as defined).** Section 4 defines neighbours by ‖x−x'‖₁ ≤ 1 over R^N and asserts opt_{ε/k} = k·opt_ε exactly.
- Under that definition the optimal error for A=[1] is the staircase value 1/(2 sinh(ε/2)). The ratio opt_{ε/5}/(5·opt_ε) is 1.04 at ε=1, 2.32 at ε=5, and 607 at ε=20.
- *Fix:* use BDKT's actual Definition 1.1, Pr[M(x)∈S] ≤ e^{ε‖x−x'‖₁} Pr[M(x')∈S]. Then M'(x) = kM(x/k) gives exact homogeneity, and Lemma 2 and Theorem 2 go through in the continuous model.

**B3. Discrete-model claim in Theorem 2(2) (unproved).** BDKT's guarantee compares against mechanisms private on all of R^N. Nothing transfers its lower bound to x ∈ Z^N_{≥0}.
- For large ε the construction itself fails. With A = **1**_m (N=1), integer geometric noise has RMSE about √2·e^{−ε/2}, while metric-private noise on R has error Ω(1/ε). The ratio is unbounded.
- For ε ≤ 1 a transfer is plausible, but it needs a proof. Delete the claim or prove it.
- The same objection applies to the Executive Summary, which defines the model as discrete and then calls the result "unconditional".

**B4. Misstated prior work (serious).** See Section 4. The "Before" column is wrong for ℓ₂ and ℓ∞ approximate DP, for herdisc, and for the pure-DP ℓ∞ reduction.

**B5. Minor points.**
- Lemma 1 with E|Y|=0 and δ>0: the contradiction comes from s → 0⁺, not s → ∞.
- The stated gap O(√(log m · log(1/δ))) omits a factor (ε+δ)/ε, so it needs δ = O(ε). The table's "all δ ∈ [0,1/4]" cannot cover the upper bound at δ=0.
- Theorem 2 is described as using Sion duality, but the proof only uses MWU.
- Theorem 2 should say what happens when variance estimation fails. This is harmless, since true variances are always at most 2mV* and privacy does not depend on the estimates.

## 4. Theorem 2 audit

- **Truncated simplex:** correct. u_i ≥ 1/(2m) gives width 2mV*, and p ≤ 2u costs a factor 2.
- **Guess-and-double MWU:** correct. The initial guess is at most V*, so the final V ≤ 2.1V*. The regret bound gives 4.725V, then at most 5V after estimation error, so RMSE ≤ 4βW*. A small simulation of mine with a toy oracle stayed well inside these constants.
- **Privacy budget:** correct. MWU never touches the data, so it costs nothing. A data-independent mixture of ε-DP mechanisms is ε-DP. The k = 2⌈log₂ m⌉+1 copies at ε/k compose to ε. Scaling the noise by k is valid because BDKT noise is metric-private.
- **Median tail:** correct. (k+1)/2 bad copies give exponent k+1, and the integral contributes at most m2^{−k}σ.
- **Lemma 2 constant:** 3·10^{2/3} ≈ 13.93 < 14, correct.

## 5. Novelty

| Claim | Prior work | Assessment |
|---|---|---|
| Log-free γ_F bound, all (ε,δ)-DP mechanisms, ℓ₂ | **ENU 2020, Thms 7 and 30.** The paper says its theorem "removes this log factor" and is tight to O(1) for ℓ₂² | **Already known** |
| Log-free γ₂ bound, all mechanisms, ℓ∞ | **ENU 2020, closing remark of §5.2:** Thms 28 and 30 and Cor. 31 extend to ℓ∞² error with γ₂. Later papers (arXiv 2605.08358, 2611.05602) cite ENU for exactly Ω(γ₂(Q)/(εn)) at large n | **Already known** for small constant ε, δ |
| Same for ℓ_p^p, biased allowed | **Liu–Upadhyay–Zou 2024 (arXiv 2406.02140), Thm 4:** error ≥ (1−δ̃)γ_(p)(A)/(C′ε), p ∈ [2,∞), arbitrary mechanisms | **Already known** for ε < 1/2, δ ≲ ε |
| Averaging to remove data-dependence | **BDKT 2012, Thm 4.3**; used by ENU and Liu–Upadhyay–Zou | Known idea. The finite-box version avoids the 2ε loss |
| zCDP factor 1/√(e^{2ρ}−1) | **Nikolov–Tang 2024, Thm 43:** same factor, up to an absolute constant, unbiased only. They note that the reduction to oblivious mechanisms covers all mechanisms in the worst case, approximately | Incremental. I found no earlier statement of the sharp 1+O(ρ) form for biased mechanisms |
| Both γ₂/herdisc bounds tight | **MNT abstract:** "Both inequalities are shown to be asymptotically tight", using T_n and the power-set matrix | **Already known** |
| Pure-DP ℓ∞ approximation | **NTZ 2013, Thms 23–24:** minimax over O(d log d) mechanisms, then coordinatewise median of O(log d) copies | Same reduction with the BDKT oracle. A corollary |
| log² m bound for T_m, pure DP | Bairaktari–Dahl–Larsen and Harrison–Leeman, 2026 | Correctly cited to the former; add the latter (arXiv 2609.17650) |

**What appears to be new**, as far as my search shows:
1. The sharp pure-DP constant 1/sinh ε for all ε, with equality at A=[1].
2. The explicit Φ(ε,δ) for all δ < 1/2, with the correct 1/(ε+δ) behaviour when δ ≫ ε.
3. A direct bound on the first moment E‖·‖_∞ rather than the RMS.
4. The (1+O(ρ))-sharp zCDP bound for biased mechanisms.
5. A short proof by trace duality that avoids covariance and ellipsoid arguments and the 2ε loss.

These are worthwhile refinements. They do not "completely eliminate the log rank(A) loss", because that was done in 2020. My search cannot exclude an unindexed or very recent duplicate of items 1–5.

## 6. `verify.py`

I ran an unmodified copy with numpy, scipy and cvxpy. It exits 0 and reproduces the reported tables. On the machine's default Python it fails at `import numpy`, so dependencies should be listed. Its coverage is narrower than claimed:
- The docstring of `verify_pure_dp_mwu_toy` says it simulates MWU and median boosting. **It does neither.** Theorem 2 has no numerical check.
- Theorem 1 is only compared with standard unbiased additive-noise mechanisms. No biased or data-dependent mechanism is tested.
- Part C's "gamma_2(T_m)" column is the square-root factorization upper bound, not γ₂.
- γ_G/(ln m)^{3/2} does not "stabilize around 0.57". My runs give 0.569, 0.533 and 0.516 at m = 256, 1024 and 4096.

**Independent check.** I solved the linear program for the optimal, possibly biased and data-dependent mechanism on finite boxes. The output grid was truncated, so these are upper bounds on the true optimum.
- For A=[1] every value respected Φ(ε, δ+1/R). At δ=0 and R=60 the optimum was 1.9065, 0.8509 and 0.2757 for ε = 0.5, 1 and 2, against 1/sinh ε = 1.9190, 0.8509 and 0.2757.
- For the 2×2 Hadamard matrix with R = 3 and 4 the finite-box bound also held.

## 7. Required changes

1. Rewrite the summary, the "Before" table and Section 3 to credit ENU, Liu–Upadhyay–Zou, BDKT Thm 4.3 and NTZ §6.1. Drop the claim of removing a log rank(A) loss.
2. Restate Subproblem 1a as known (MNT), with E_{2^d} as a remark.
3. Fix Corollary 1 (B1), the privacy definition (B2) and the discrete claim (B3).
4. State the finite-n version of Theorem 1 and the small-n counterexample.
5. Retitle Section 5 as limitations of specific bounds.
6. Correct the `verify.py` docstring, or implement the MWU and median test.

## Sources

- ENU: [arXiv 1911.08339](https://arxiv.org/pdf/1911.08339)
- Liu–Upadhyay–Zou: [arXiv 2406.02140](https://arxiv.org/pdf/2406.02140)
- Nikolov–Tang: [arXiv 2301.13850](https://arxiv.org/pdf/2301.13850)
- MNT: [arXiv 1408.1376](https://arxiv.org/pdf/1408.1376)
- NTZ: [arXiv 1212.0297](https://arxiv.org/pdf/1212.0297)
- BDKT: [author copy](https://users.cs.utah.edu/~bhaskara/files/privacy.pdf)
- Bairaktari–Dahl–Larsen: [arXiv 2607.00876](https://arxiv.org/pdf/2607.00876)
- Harrison–Leeman: [arXiv 2609.17650](https://arxiv.org/pdf/2609.17650)
- Papers citing ENU for the γ₂ bound: [arXiv 2605.08358](https://arxiv.org/pdf/2605.08358), [arXiv 2611.05602](https://arxiv.org/pdf/2611.05602)
