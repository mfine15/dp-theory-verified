# Referee report: Problem #31, "Exact Constant-Factor Optimality in Continual Counting"

**Reviewed:** `SOLUTION.md` (sha256 `2ee64e5f…68e6`) and `verify.py` (sha256 `4a17d0bf…ba46`), 2026-12-16. Neither file was modified.

## 1. Verdict: **MAJOR REVISION**

**The core theorem survives.** Lemmas 1–3, Theorem 1, the parametric bound in Theorem 2 and Theorem 3 are correct. I re-derived each one and could not break them numerically. They do give the leading constant 1/π against arbitrary non-linear, biased mechanisms with no factor-of-2 loss. I found no 2024–2026 paper that already proves this.

**The paper cannot be accepted as written**, for four reasons:

1. **Corollary 1, the headline, is false on {0,1}^T as stated.** It claims the 1/π constant "for any μ = o(1)". The paper's own Proposition 2 mechanism beats that constant by a factor 1−a when μ = T^(−a). (P0-1)
2. **The explicit display in Theorem 2 is false for large C**, and its small-C side condition is wrong. (P0-2)
3. **Several "SOLVED / exact / universally sharp / unique" claims are not proved.** (P1-1 to P1-5)
4. **Closely related prior work is missing.** It covers the scalar Lemma 1, Lemma 2.1, the Proposition 1 constants and the Proposition 4 crossover. (P1-6 to P1-9)

All of this is repairable. Section 4 supplies proofs for the main repairs, including a stronger replacement for Corollary 1 that holds uniformly in μ.

## 2. Line-by-line status

| Item | Status | Comment |
|---|---|---|
| Prop 1.1–1.2 (SVD, trace bound) | Correct | Already in the literature (P1-7) |
| Prop 1.3 (constants 0.7019 / 0.9071 / 1.0663) | Constants correct; one error rate wrong | Nuclear-norm remainder is Θ(ln T/T), not O(1/T) (P2-1) |
| Lemma 1 | **Correct** | 20,000 random pairs, including singular covariances: max ratio to the bound 1.0000000. Scalar case is known (P1-6) |
| Lemma 2.1 (zCDP) | **Correct** | Jensen, Taylor, e^ρ asymptotics and attainment all check. Monotonicity of D_α/α is asserted, not proved (P2-2) |
| Lemma 2.2 (GDP) | **Correct** | Blackwell + DPI, the 1/24 coefficient, the large-μ asymptotics and attainment by g\* all check |
| Lemma 3 | **Correct** | Φ is a supremum of affine functions, so Jensen applies; the LR construction is valid |
| Theorem 1 | **Correct** | |
| Theorem 2, parametric bound σ̄_K²/(C+4K/T) | **Correct** | Parseval, von Neumann, Cauchy–Schwarz and the quadratic minimisation all check |
| Theorem 2, explicit display | **False as stated** | P0-2 |
| Theorem 3 | **Correct** | Needs one line showing γ_F is a norm (P2-3) |
| Corollary 1, on Z^T | **Correct** | |
| Corollary 1, on {0,1}^T | **False as stated** | P0-1 |
| Prop 2 (block mechanism) | Upper bound correct | "Exact second-order separation" is not proved (P1-1) |
| Theorem 4 | Computations correct | Sharp for Theorem 1 and Theorem 3 only on {0,1}^T, not on Z^T (P1-2) |
| Prop 3 | Conclusion true, **proof has a gap** | P1-3 |
| Lattice remark after Prop 3 | **Unproved** | P2-4 |
| Prop 4 | Arithmetic correct (14.818) | Weak and not new (P1-8) |
| Prop 5.1 | Leading constant correct | Second-order constants wrong by a factor of 2 (P2-5) |
| Prop 5.2 | Conclusion true for the profile functional, **proof contains a false inequality** | P1-4; uniqueness claim is P1-5 |
| Prop 6 | **Correct** | Both the trade-off and Hölder arguments check, including the optimal α |

### Attacks that failed

- **Factor of 2 in the mixture covariance.** The ¼δδᵀ term is handled correctly. This is exactly what turns 4h into 4h/(1−h).
- **zCDP to symmetric KL.** D_α is non-decreasing in α, so each KL is at most inf_α αρ = ρ. The Jeffreys bound 2ρ is right.
- **Averaging in Lemma 3.** For every j, the pair averages give the same Σ̄ under the uniform law. This also holds under the Binomial embedding.
- **Infinite second moments.** If any M(x) has infinite MSE, the averaged bound is trivial. This should be stated (P2-3).
- **Brute force.** I built random finite-output mechanisms with Bayes-optimal or distorted decoders, computed the exact symmetric KL, and solved the γ_F and γ_2 SDPs. The largest values of (lower bound)/(actual) were:

| Setting | Variance, γ_F | Variance, γ_2 | Full MSE (bias + variance) |
|---|---|---|---|
| {0,1}², 150 trials | 0.873 | 0.733 | 0.9987 |
| {0,1}³, 120 trials | 0.768 | 0.725 | 0.9992 |
| {0,1}⁴, 40 trials | 0.687 | 0.440 | 0.9969 |
| {0,1,2}², 120 trials | 0.563 | 0.525 | 0.9980 |
| {0,…,3}², 80 trials | 0.396 | 0.481 | 0.9988 |

Nothing exceeded 1. The full-MSE column is nearly tight, so the bias–variance bound has no visible slack to exploit.

## 3. Findings

### P0: must fix

**P0-1. Corollary 1 is false on {0,1}^T.**

It asserts inf RMSE = inf MaxRMSE = (1+o(1))·ln T/(πμ) on {0,1}^T "with ln T/μ² → ∞, or for any μ = o(1)". Summary table rows 1–2 and verdict item 1 ("COMPLETELY SOLVED") repeat this.

*Counterexample.* Take μ = T^(−a) with 0 < a < 1 and the paper's own M_block with b = √(ln T)/μ. Proposition 2's proof gives

MaxMSE ≤ μ⁻²[((1/π)ln(T/b) + 1.0663 + o(1))² + ¼ ln T], with ln(T/b) = (1−a)ln T − ½ ln ln T.

So MaxRMSE ≤ (1−a+o(1))·ln T/(πμ), which beats the claimed infimum by a constant factor. Both stated side conditions hold.

| T | a | μ·RMSE upper bound | (1/π)ln T | ratio | limit |
|---|---|---|---|---|---|
| 10¹² | 0.25 | 7.603 | 8.795 | 0.864 | 0.75 |
| 10¹² | 0.50 | 5.592 | 8.795 | 0.636 | 0.50 |
| 10¹² | 0.75 | 3.795 | 8.795 | 0.431 | 0.25 |
| 10⁹⁶ | 0.50 | 36.160 | 70.362 | 0.514 | 0.50 |

For μ ≤ 1/T the data-independent output t/2 already has error O(T) and wins outright.

*Where the proof breaks.* Theorem 2 contains the term (1/π)ln(C/4) ≈ −(2/π)ln(1/μ). It is negligible only if ln(1/μ) = o(ln T), and Corollary 1 drops it silently. Harrison–Leeman's Table 1, which the paper cites, already has log(nε) rather than log n for this reason.

*Minimal fix.* On {0,1}^T, add the hypothesis ln(1/μ) = o(ln T) (respectively ln(1/ρ) = o(ln T)) to the corollary, the table and the verdict. *Better fix:* use Section 4.2, which gives the correct constant for all μ → 0 with μT → ∞.

**P0-2. The explicit display in Theorem 2 is false for large C, and its side condition is wrong for small C.**

- *Large C.* If C > 4 ln T, then K is clipped to T, but the display still contains ln(C/4) as if K = CT/(4 ln T). Coordinatewise randomized response without debiasing is ρ-zCDP and violates the display. The O(·) term is below 10⁻¹⁷ in these cases, so it cannot rescue the statement.

| T | ρ | RR worst-case RMSE | Displayed lower bound |
|---|---|---|---|
| 3 | 40 | 2.92e−9 | 1.97e−8 |
| 10 | 40 | 4.83e−9 | 2.30e−8 |
| 100 | 40 | 1.47e−8 | 2.60e−8 |
| 1000 | 120 | 1.96e−25 | 3.27e−25 |

- *Small C.* The step C + 4K/T ≤ C(1 + 1/ln T) needs CT/(4 ln T) ≥ 1. The stated condition T ≥ 4/C does not imply this. At T = 100, C = 0.05, K = 1 gives 4K/T = 0.040, while C/ln T = 0.011.

*Fix.* Require 4 ln T/T ≤ C ≤ 4 ln T. For C > 4 ln T, state the K = T bound separately: σ̄_T/√(C+4).

### P1: serious

**P1-1. "SOLVED (exact second-order separation)" is not proved.**
The table's upper bound on possible savings is (1/π)ln ln T and its achieved savings are (1/2π)ln ln T. These differ by a factor of 2, so nothing exact has been shown. In addition:
- The claim "no mechanism can save more than (1/π)ln ln T + O(1)" omits a further (2/π)ln(1/μ). That term is unbounded in the only regime (μ → 0) where the comparison with unbiased mechanisms is valid.
- For fixed μ, √C\*/μ − 1 ≈ μ⁴/48 eventually exceeds ln ln T/(3 ln T). So no separation from unbiased mechanisms is proved at fixed μ. The proposition says this; the table does not.

Section 4.1 closes the gap for MaxRMSE: the block mechanism is optimal and the constant is 1/(2π).

**P1-2. "Universally sharp" is overclaimed for Theorem 3.**
Theorem 4 parts 1–2 attain equality only on {0,1}^T. On Z^T the only construction is the discrete Gaussian, and it misses the Theorem 3 bound by a factor tending to 2:

| ρ | 1 | 2 | 4 | 8 | 12 |
|---|---|---|---|---|---|
| Var(N_Z(0, 1/2ρ)) · C\*_zCDP(ρ) | 1.444 | 1.958 | 2.129 | 2.008 | 2.000 |

There is no Z^T construction at all for GDP. Delete "Theorems 1 and 3 are universally sharp", and correct the table row "matches Theorems 1 & 3 identically". Also say "sharp for some A", not "over all matrices A".

**P1-3. Proposition 3's proof has a quantifier gap.**
For a fixed density p with I(p) > 0, the hypothesis fails for large T, because the KL sum diverges like ½I(p)·(1/π)ln T. So p must depend on T. Then k₀(η) and O_η(1) depend on p_T and the limit is not justified. The argument as written covers only rescalings of one fixed shape.

The conclusion is nevertheless true, with no smoothness assumption, by the paper's own Lemmas 1–2 (Section 4.3). Separately, verdict item 2 says this "rules out all i.i.d. smooth noise factorizations". Proposition 3 covers only the factorization P^(1/2)·P^(1/2).

**P1-4. Proposition 5.2 contains a false inequality.**
The display √((b−a)∫ṽ) ≥ √((b−a)²/∫ṽ⁻¹) is missing a factor (b−a). With ṽ ≡ 1 and b−a = 0.1 it claims 0.1 ≥ 0.316. The correct right side is √((b−a)³/∫ṽ⁻¹). "Applying Hölder on each piece yields ≥ 1" also fails, because the normalisation ∫ṽ⁻¹ = 1 holds only globally.

*Fix in two lines.* On each affine piece, Jensen gives ∫1/V̂′ ≤ ∫1/ṽ, so ∫₀¹ 1/V̂′ ≤ 1. Then by convexity of y ↦ y^(−1/2), ∫₀¹ √V̂′ ≥ (∫₀¹ 1/V̂′)^(−1/2) ≥ 1.

**P1-5. "Unique optimum among multi-scale Gaussian factorizations" is unsupported.**
- The class ("frequency-weighted factorizations") is never defined. The passage from φ to a GREM variance profile is a heuristic, not a theorem.
- P^(1/2) is not a unique optimiser at leading order. By the Gaussian maximal inequality, any factorization with ‖L‖_{2→∞}‖R‖_{1→2} = (1/π)ln T + O(1) has E‖·‖_∞ ≤ (√2/(πμ))(ln T)^(3/2)(1+o(1)). The normalized square root (2509.14334) and group-algebra (2412.02840) factorizations both qualify.
- What is shown is uniqueness of the profile ṽ ≡ 1 in a variational problem. Say that, and label the link to mechanisms as heuristic.

**P1-6. The scalar Lemma 1 and Lemma 2.1 are known and uncited.**
- **Nishiyama, arXiv:2210.09571.** Eq. (30) is Δ(P,Q) ≥ a²/(2(σ_P²+σ_Q²)+a²), which rearranges exactly to Lemma 1 in one dimension. He attributes it to Falasco–Esposito–Delvenne. Theorem 1 there gives the sharp symmetric f-divergence bound at fixed triangular discrimination, attained by the symmetric binary pair; for KL this is Lemma 2.1 with its extremiser.
- **Timpanaro, Guarnieri, Goold, Landi (PRL 2019), arXiv:1904.07574.** Var(Q)/⟨Q⟩² ≥ csch²(g(⟨Σ⟩/2)), with g the inverse of x·tanh x. Setting √h = tanh x turns Lemma 2.1 into C\*_zCDP = 4 sinh²(x) with x·tanh x = ρ/2, which is the same function. They also prove a saturable **matrix-valued** version.

The vector form of Lemma 1 follows from the scalar one by projecting on v. Stop presenting these as new ("We now establish…"). The GDP constant C\*_GDP and the reduction to γ_F, γ_2 for arbitrary mechanisms are the parts I did not find elsewhere.

**P1-7. Proposition 1's constants are published and its upper bounds are superseded.**
Henzinger–Kalinin–Upadhyay, "Normalized Square Root", arXiv:2509.14334 (FORC 2026), is not cited. It already gives:
- the 0.701 lower bound, with the same closed form (γ + ln(16/π))/π;
- the 0.907 and 1.066 values for P^(1/2);
- better upper bounds: **γ_F ≤ 0.748 + ln T/π** and **γ_2 ≤ 0.846 + ln T/π**.

Every "0.9071" and "1.0663" in the table should be replaced by 0.748 and 0.846. The unbiased sandwich gap then shrinks from 0.205 to 0.047.

**P1-8. Proposition 4 is neither new nor competitive.**
- **Andersson–Pagh–Steiner–Torkamani, "Count on Your Elders: Laplace vs Gaussian Noise", arXiv:2408.07021 (FORC 2025)** makes this exact comparison and is not cited. Theorem 2 there has Laplace beating the Henzinger et al. bound once δ = O(T^(−0.92)).
- Under this paper's sharper calibration, their k = 19 tree (MSE constant 0.371 (ln T)³ against 3.003 for the binary tree) crosses over at ln(1/δ) ≈ **1.83 ln T**. That is eight times better than the advertised 14.82 ln T.
- Harrison–Leeman v3, Table 1, settles the asymptotic picture over all δ ≤ 1/4: Laplace is rate-optimal for δ ≤ 1/n, Gaussian for 1/n < δ ≤ ε/2. That subsumes the asymptotic bullets.

The 14.82 figure itself is right. With exact Balle–Wang calibration at T = 2⁴ to 2⁴⁰ the binary Laplace tree does beat even the 0.7019 Gaussian lower bound there.

**P1-9. Two 2026 papers are described incompletely, and one relevant comparison is missing.**
- **Harrison–Leeman, arXiv:2609.17650v3.** The paper credits them with squared-error bounds only for pure DP. Version 3 proves mean and maximum squared-error bounds for **all** 0 ≤ δ ≤ 1/4, including Θ(log²(nε)·log(ε/δ)/ε²), for arbitrary mechanisms. It also analyses *blocked* tree mechanisms and cites earlier blocking work. Proposition 2's block idea must be attributed. The summary also describes v1's "bounded exponential score"; v3's argument differs.
- **Bairaktari–Dahl–Larsen, arXiv:2607.00876.** The July v1 was by Bairaktari and Larsen only and proved just Ω(log^(3/2) n). The pure-DP Ω(log² n) bound and the third author came in a later version, concurrent with Harrison–Leeman. The entry "(July 2026)" for both results is wrong.
- **Cai–Li, arXiv:2609.16895.** It proves an asymptotically exact information contraction, constant 2ρ(1+o(1)), for **arbitrary** zCDP mechanisms, combined with a van Trees inequality. This is the nearest competitor in technique for the ρ → 0 claim. One sentence saying it treats "regular parametric models" is not an adequate comparison.

**P1-10. The "1.25% at practical μ = 1 (ρ = 0.5)" claim is misleading.**
The figure holds for GDP only. At ρ = 0.5 under **zCDP**, √(C\*/2ρ) = 1.0916, so the bound allows an improvement of up to 8.4%. The word "non-asymptotic" is also wrong: the comparison concerns leading constants as T → ∞. The table's "≤ 1.6% at ρ = 0.1" should be 1.70%.

### P2: minor

1. **P2-1.** Proposition 1.3: the nuclear-norm remainder is (ln T)/(2πT) + O(1/T), not O(1/T). The factor (2T+1)/(πT) multiplies ½ ln T. Numerically, T·(error) is 1.36, 1.73, 2.09, 2.46 at T = 10³, 10⁴, 10⁵, 10⁶, growing by 0.366 = ln(10)/(2π) per decade.
2. **P2-2.** Prove the zCDP claim for RR. With x = artanh Δ, D_α = [ln cosh((2α−1)x) − ln cosh x]/(α−1), and u ↦ ln cosh(x√u) is concave. Its secant slope from u = 1 is therefore non-increasing, which gives the claim.
3. **P2-3.** State explicitly that infinite-variance mechanisms are trivial. Also prove γ_F is a norm, since Theorem 3 uses its continuity: γ_F(B) = inf_Σ ½(tr Σ/m + max_j Φ(Be_j, Σ)) is a partial minimisation of a jointly convex function.
4. **P2-4.** The lattice remark is not a proof. In T dimensions, "σ exceeds the lattice spacing" does not give Cov = σ²(1−o(1))I. The dual mass scales like T^(−π/ρ) per short vector with at least T short vectors, so a standard smoothing argument needs roughly ρ < π, not "any fixed ρ". Prove it or delete it.
5. **P2-5.** Proposition 5.1: for unit-variance fields the second-order terms are −½·ln ln T/√(2 ln T) (i.i.d.) and −(3/2)·ln ln T/√(2 ln T) (log-correlated). The paper has −¼ and −¾.
6. **P2-6.** Define "adaptive". Lower bounds for static streams cover adaptive adversaries trivially.
7. **P2-7.** Section 8.3 states the μ-GDP ℓ_∞ bound without its range. The cited theorem needs n^(−1+Ω(1)) < ε < 1 and small δ, so μ must lie in a corresponding range.
8. **P2-8.** Other works to cite: Dong–Su–Zhang, arXiv:2103.08721 (constant-sharp ℓ₂/GDP bound for noise-addition mechanisms); Liu–Upadhyay–Zou, arXiv:2406.02140 (general-mechanism bounds in ℓ_p^p for prefix sums); Bhowmik–Hasan, arXiv:2607.28703 and Lin–Mirrokni–Woodruff, arXiv:2608.08238 (pure-DP factorization costs); Dvijotham et al., arXiv:2404.16706.
9. **P2-9.** Tone: remove "Book-clean", "It is real!", "zero hidden factor-of-2 losses" and "COMPLETELY SOLVED".

## 4. Repairs the authors may use

### 4.1 A matching second-order lower bound for MaxRMSE (fixes P1-1)

Replace the Binomial prior of Theorem 3 by a smooth one.

1. On {0,…,N}, choose edge weights w(s) ∝ sin²(π(s+½)/N) for 0 ≤ s < N, summing to 1. Let π(s) = ½(w(s−1)+w(s)) and ψ(s) = (w(s−1)−w(s))/π(s).
2. Then E_π ψ = 0, and E_π[fψ] = Σ_s w(s)(f(s+1)−f(s)). Also I := E_π ψ² = (4π²/N²)(1+o(1)). Numerically, N²I/4π² is 0.76, 0.97, 0.997 at N = 10, 10², 10³.
3. Under the product prior, the ψ_j are orthogonal. Bessel's inequality gives E‖bias‖² ≥ ‖B−A‖_F²/I. Pairs (s, s+1) weighted by w(s) have average covariance exactly Σ̄, so Lemmas 1–3 apply unchanged:

   **MSE ≥ ‖B−A‖_F²/(mI) + γ_F(B)²/C.**

4. On {0,1}^T, split time into m = ⌊T/b⌋ blocks and set the first S_r ∈ {0,…,b} bits of block r to 1. Changing S_r by 1 flips one bit. At block ends the prefix sums are P_m S. Taking K = m in the Theorem 2 argument gives

   **MaxRMSE ≥ σ̄_m/√(C + I_b), with I_b ≈ 4π²/b².**

5. With b ≍ √(ln T/C) this is C^(−1/2)·((1/π)ln T − (1/2π)ln ln T + (1/2π)ln C − O(1)).

This matches Proposition 2 up to O(1/μ) whenever μ⁴ ln T = O(1). **The worst-case MaxRMSE savings are therefore exactly (1/2π)ln ln T + (1/π)ln(1/μ) + O(1), in units of 1/μ.** Theorem 2 is loose here because its uniform prior only sees √b-size block fluctuations.

*Checks.* Brute force on step 3 (T = 2, N = 4, 8, 14; 180 mechanisms) gave a maximum lower bound/actual ratio of 0.974. At μ = 0.1, the offsets from (1/π)ln T in units of 1/μ are:

| T | Block upper bound | New lower bound | Theorem 2 lower bound |
|---|---|---|---|
| 10⁶ | 0.214 | −1.141 | −2.001 |
| 10¹⁰⁰ | −0.229 | −1.637 | −3.096 |
| 10¹⁰⁰⁰⁰ | −0.962 | −2.389 | −4.591 |

The gap to the new bound stays near 1.4. The gap to Theorem 2 grows from 2.2 to 3.6.

### 4.2 Correct replacement for Corollary 1 (fixes P0-1)

**On {0,1}^T, as μ → 0 with μT → ∞: inf RMSE = inf MaxRMSE = (1+o(1))·ln(μT)/(πμ).** The zCDP version has μ = √(2ρ).

- *Upper bound:* M_block with b = √(ln(μT))/μ.
- *Lower bound for MaxRMSE:* Section 4.1 with the same order of b.
- *Lower bound for average RMSE:* place the random bits in the first εb positions of each block and zeros elsewhere. Then a (1−ε) fraction of times see exact block prefixes. Let ε → 0 slowly.

This gives the (1−a) constant at μ = T^(−a), and reduces to 1/π exactly when ln(1/μ) = o(ln T). On Z^T the original ln T/(πμ) stands.

I derived this while reviewing. The authors should write out and check the full proof before relying on it.

### 4.3 Proof of Proposition 3 without smoothness (fixes P1-3)

Let y_k be the symmetrised KL (half the Jeffreys divergence) between Z₁ + r_k and Z₁. Independence and ρ-zCDP give Σ_k y_k ≤ ρ. Lemmas 1–2 in one dimension give r_k²/Var(Z₁) ≤ C\*(y_k). Fix η > 0.

- At most ρ/η indices have y_k > η, and each contributes r_k² ≤ 1.
- For the rest, C\*(y)/y is increasing, so C\*(y_k) ≤ (C\*(η)/η)·y_k.

Hence Σ_k r_k² ≤ ρ/η + Var(Z₁)·ρ·C\*(η)/η. Let T → ∞, then η → 0, using C\*(η)/η → 2: Var(Z₁) ≥ (1−o(1))·(1/π)ln T/(2ρ). This holds for every i.i.d. noise law, uniformly in T, including discrete noise.

## 5. Audit of `verify.py`

It runs cleanly in about 0.6 s and every assertion passes. **The coverage claim in its docstring ("Checks every theorem, lemma…") is false.**

- **Untested:** Lemma 1, Lemma 3, Theorem 1, Theorem 3, the Parseval step, Proposition 3 and Corollary 1. The main general-mechanism results have no test at all.
- **Tautological:** Test 4a sets `mse_nl = T / c_gdp_star(mu)` and then asserts it equals `gamma_F_sq / c_gdp_star(mu)` with `gamma_F_sq = T`. No mechanism is simulated and γ_F is never computed.
- **Wrong direction:** Test 5 claims Laplace beats the *optimal* Gaussian but compares against the 0.907 **upper** bound. It should use the 0.7019 lower bound. The conclusion does hold with the correct constant.
- **Not at the claimed threshold:** Test 5 uses δ = T^(−20), not T^(−14.82).
- **Misses the false statements:** Test 3a uses only μ = 0.2 at T = 10³ and 10⁴, and Test 3b only μ = 0.1. Neither the display failure (P0-2) nor the μ = T^(−a) failure (P0-1) is probed.
- **Conclusion only:** Test 6b checks the GREM conclusion numerically, not the false intermediate inequality. Test 6c checks only the Gaussian, for which Proposition 6 holds trivially.

Recommended additions: the brute-force SDP test from Section 2, a μ = T^(−a) sweep, and a large-ρ RR test.

## 6. Literature audit

**All 17 cited arXiv identifiers exist, and their titles and authors match** (checked through the arXiv API; for the key papers I also read the relevant sections of the PDFs, not every proof). The content errors are those in P1-9.

**Is the exact 1/π general-mechanism constant already known?** I found no paper proving it. The closest results are:

| Work | What it proves | Why it does not pre-empt |
|---|---|---|
| Henzinger–Upadhyay–Upadhyay 2211.05006, Thm 4 | All (ε,δ) mechanisms, (ln T)² MSE | Prefactor 1/(e^(4ε)−1)² and small δ; loses constants |
| Henzinger–Kalinin–Upadhyay 2509.14334 | 1/π with sharp additive terms | Matrix factorizations only |
| Nikolov–Tang 2301.13850 | All unbiased mechanisms, via Hammersley–Chapman–Robbins/χ² | Unspecified absolute constants |
| Harrison–Leeman 2609.17650v3 | All mechanisms, all δ ≤ 1/4 | Rates only |
| Bairaktari–Dahl–Larsen 2607.00876v4 | All mechanisms, ℓ_∞ | Rates only |
| Cai–Li 2609.16895 | Exact constant 2ρ(1+o(1)) for all zCDP mechanisms | Fixed-dimensional parametric models, not prefix sums |
| Dong–Su–Zhang 2103.08721 | Constant-sharp GDP/ℓ₂ bound | Noise-addition mechanisms only |

*Method and limits.* I ran arXiv API searches sorted by date through December 2026 on continual counting, continual observation, continual release, prefix sums, the matrix and factorization mechanisms, factorization norms and leading/sharp constants, plus web searches. A result described in different vocabulary, or not on arXiv, could have been missed. The novelty claim should read "to our knowledge".

## 7. Prioritised fix list

| Priority | Action |
|---|---|
| **P0-1** | Add ln(1/μ) = o(ln T) to Corollary 1 on {0,1}^T, the table and the verdict, or adopt Section 4.2 |
| **P0-2** | Restrict Theorem 2's display to 4 ln T/T ≤ C ≤ 4 ln T; state the K = T bound otherwise |
| **P1-1** | Withdraw "exact second-order separation", or prove it through Section 4.1 (MaxRMSE only) |
| **P1-2** | Limit the sharpness claim to {0,1}^T |
| **P1-3** | Replace Proposition 3's proof with Section 4.3; narrow the "all factorizations" claim |
| **P1-4** | Correct the Proposition 5.2 inequality and the Hölder step |
| **P1-5** | Drop the uniqueness claim for P^(1/2); define the class or label it heuristic |
| **P1-6** | Cite Nishiyama and Timpanaro et al.; reframe Lemmas 1 and 2.1 as known or extensions |
| **P1-7** | Cite 2509.14334; update 0.907 to 0.748 and 1.066 to 0.846 |
| **P1-8** | Cite 2408.07021; replace 14.82 by about 1.83, or demote Proposition 4 to a remark |
| **P1-9** | Correct the Harrison–Leeman and Bairaktari et al. entries; compare properly with Cai–Li |
| **P1-10** | Remove "(ρ = 0.5)" and "non-asymptotic"; correct 1.6% to 1.70% |
| **P2** | Items P2-1 to P2-9, and real tests in `verify.py` |

**Recommendation to the editor.** With P0 and P1 fixed, I would support acceptance. Theorems 1–3 are short and correct, and appear to be new in the form that matters.
