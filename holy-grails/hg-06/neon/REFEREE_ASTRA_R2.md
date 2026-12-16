# Round 2 referee audit of HG #06 Neon GS-ISSP

**Verdict — MAJOR REVISION. I decline sign-off.**

The revised exact-arithmetic argument is substantially stronger. I find the ideal privacy result and the finite-iteration **rational-input real-RAM** privacy result defensible with the local corrections below. The small-confidence counterexample is closed. But the advertised Python mechanism violates DP even in dimension one, without relying on roundoff, and separately breaks Gate 2 sensitivity and totality. Theorem 3 also needs to separate real-valued statistical inputs from bounded-bit rational inputs. The revision notes' blanket resolution claim is false.

## 1. Decisive replacement pair for the actual mechanism

Use the public defaults with dimension 1, N = 50,000,000, ε = 1, δ = 0.1, β = 0.05, and a = 10¹⁰⁰. Use the same seven slots and integer multiplicities in both calls to `run_gs_issp_logistic`. These compress ordinary records exactly as in Test 9. The last slot represents one record.

| feature on D | feature on D′ | label | multiplicity |
|---:|---:|---:|---:|
| 1 | 1 | 0 | 200,000 |
| 1 | 1 | 1 | 199,999 |
| a | a | 0 | 200,000 |
| a | a | 1 | 200,000 |
| 0 | 0 | 0 | 24,600,000 |
| 0 | 0 | 1 | 24,600,000 |
| 1 | a | 1 | 1 |

The parameters are τ = 290.498069840813, prerequisite 375,949.92, Δγ = 0.000104579305143, Δκ = 0.000801774673 and ν₀ = 0.04216077565. In exact arithmetic **both raw second moments already solve the scatter equation**. Every squared normalized feature is at most 125 < τ/2. Both true margins are 1. There is no population conditioning issue in this example.

The positive median in verify.py lines 267–310 takes the lower value at a tie. It jumps from 1 to a. With q = 0.008, the clipped initialization (lines 446–470) on D is S = q(1+τ), in raw units. At the encountered scales the scalar update is

    F(S) = q + q τ S (1 − τ S/(4a²)).
    MM replaces S by F(S).
    RGD replaces S by S exp((F(S)/S − 1)/τ).

The dynamic re-whitening just expresses this recurrence in changing coordinates. For S ≥ 1 and S ≤ 10¹¹³ the ratio F(S)/S lies between 2.32 and 2.333. The upper envelope 2.34 × 2.333³⁰⁰ × exp(200 × 1.333/τ) < 10¹¹³ verifies the range inductively. After 300 MM and 200 RGD steps the independent recurrence gives S ≈ 4.31213 × 10¹¹⁰. The residual is 1.32398456 versus tolerance 7.26 × 10⁻¹⁰. The code returns uncertified. Even a lucky pass produces bottom by Fallback 1.

On D′ the median is a, so the clipped initialization equals the raw second moment after undoing scaling. Stage 1 certifies on evaluation 1 with margin 1. The computed certified logistic margin is 0.24999999999844. This also follows from near balance of labels within each feature group. The clamped jump 0.75 is **7,171.59 times Δγ**.

Take E to be any vector output. On D its probability is zero. On D′ the Gate 1 and Gate 2 distances above threshold are 0.5 and > 0.165 respectively. In the actual default sampler positive uniform draws are at least 2⁻⁵³, so the absolute Laplace draws are at most 0.011526 and 0.088364. Both gates always pass. The scalar Hessian is positive, the inverse scatter factor is about 1.12 × 10⁻⁹⁹, and the bounded Box–Muller radius (< 8.58) cannot trigger the final nonfinite check. Hence **1 > exp(1) × 0 + 0.1**. Even granting continuous ideal samplers, rejection on D′ is bounded by ½ exp(−0.5/(3Δγ)) + ½ exp(−0.165/(3Δκ)) < 10⁻²⁹. This is a final-output privacy violation, independent of releasing gate values.

The same failure occurs at a = 10¹⁵⁰, and with the two positive scales 10⁻³⁰ and 10³⁰. Ordinary isolated outliers on unit features at 10²⁰, 10³⁰, 10¹⁰⁰ and 10¹⁵⁰ pass the new regression check. That addresses the original witness only. The principal defect is **incomplete certification due to the initialization and timeout**, even in exact arithmetic. Neither a secure random source nor returning bottom on failure restores the missing completeness implication.

## 2. Independent additional failures

* **Gate 1 underflow even with well-conditioned raw scatter.** Use 25 million copies of (10⁻³⁰,0) and 12.5 million each of (a,a) and (a,−a), balanced labels, a = 10¹⁵⁰. Replace one label-1 small row by (a,a) with the same label. The original raw second moment is essentially a²I/2. The two initial column scales are (10⁻³⁰,a). Clipped large rows have second direction component of magnitude 10⁻¹⁸⁰, so the second diagonal contribution underflows to zero. Cholesky fails before iteration 1. On the neighbor both scales are a, both stages certify and the margins are 1 and 0.25 to rounding. The jump is 6,887 times the bound. A warning about rotated ill-conditioned covariance does not cover this case.
* **Near-collinearity.** Balanced (1,1±10⁻⁹) rows in equal counts versus replacing one positive-label plus row by (10²⁰,−10²⁰) gives clamped 0.25 versus ≈ 0.999994. The script repeats this through 10⁻¹⁵ and several outlier scales.
* **Gate 2 with both Stage 1 certificates.** Set u = 2⁻⁵². Use common features (1,1+ju) with j = −2, −1, 1, 2 and respective (label-0,label-1) counts (9500000,3000000), (7500000,5000000), (5000000,7500000), (3000000,9499999). Replace the remaining label-1 row (10¹⁰⁰,−10¹⁰⁰) by (10¹⁰⁰,−3 × 10⁹⁹). Both reported residuals are below 5 × 10⁻¹⁶, both scatter margins ≈ 0.99999395. The certified logistic margins are 0.2080692711 and 0.1955428464, a gap **15.0036 times Δκ**. This highly ill-conditioned case is outside the suggested numerical comfort range. A tiny residual on recursively transformed rows need not certify the original data. This finding refutes the implemented sensitivity claim independently. It alone would not prove a final-output violation.
* **Totality.** With the same public settings in dimension 2, call the public API on four copies of (1,1) with multiplicities [12500000,12500000,12500000,12499999] and one (10²⁰,−10²⁰), labels [0,1,0,1,1]. This is spanning, with a rank-one common part. I reproduced `ZeroDivisionError` at verify.py:123 from line 571 before the fallback. Reconstruction inverts the accumulated factor even when certification has failed. A forced favorable Laplace draw on ordinary zero-design and separated controls did correctly reach Fallbacks 1 and 2.
* **Algorithm mismatch.** The paper uses raw S₀ and T₁. The code has no b parameter. Lines 407–588 use clipped initialization and 300+200 iterations. Lines 612–739 use 80 Newton and 2,000 PGD steps, warm-start the latter, check a stagnation threshold and can skip PGD on a small gradient alone. The paper's fallback restarts from zero for T₂ if either certificate test fails. Test 10 checks examples, not these budgets. The parameter range, RNG default, final-output interface on successful runs and Test 4's hypothesis were repaired. Test 4 uses the local lemma threshold, not the full mechanism's ν₀.

Remove the literal-DP and totality claims from the simulation or supply a faithful implementation with its own proof. Retain the scalar pair as a regression. Increasing one fixed cap cannot establish a uniform bit-dependent bound. A proof for finite-precision arithmetic and sampling is separate from the exact real-RAM theorem.

## 3. Mathematical re-audit

### Scatter and finite iteration

Lemma 1(6) checks out. For s > 1/2 the curved segment is c/s − c²/(4s²) up to 2s, with derivative zero at the flat splice. The tangent at 1 has slope w−h′. Inversion reverses Loewner order and w decreases, so F preserves order. Raw S₀ dominates S* and F(S₀) ≤ S₀. Tangent domination gives the contraction c−1 ↦ (1−γ)(c−1), hence residual ≤ √d c₀ exp(−γt). This also justifies an early residual stop on a good instance by the radial derivative bound.

Rows with s > 4 contribute at most I/15 to curvature. The rest contribute at least 11I/60 and span. Clearing each column by the product of its denominators gives |det A| ≥ 2^(−d²b). Hadamard cofactors and tr(AᵀM*A) ≤ 4dτ give c₀ ≤ 4τ d^(d+3) 2^[2(d²+d)b]. Its natural log fits the claimed 3d²b + 2d log(4dτ). Thus the displayed T₁ suffices with the stated order. No lower bound on γ is required to time out on bad data.

Soundness uses radial curvature > exp(−3/8)/4 > 1/8 and residual ≤ ρ₁/8. A stationary point forces spanning, which gives strict convexity along every nonconstant geodesic. The original neighbor argument still gives distance < 16τ/n and one-sided changes 13 and 17. Two certified errors add at most 8ρ₁ to the margin and 2ρ₁ to distance. One failed certificate costs at most (13+0.012)τ/n above the clamp. These prove 18.

**Local correction.** Section 4.1 and Lemma 2(3) incorrectly bound arbitrary candidate γ̂ by 1. With every scalar feature 1 and M = 1+10⁻¹⁰ at the public settings above, even a passing candidate has γ̂ = M > 1. Use γ ≤ 1 at the true optimizer and exp(−3ρ₁)γ ≤ γ̂ ≤ exp(3ρ₁)γ to obtain 4ρ₁ unchanged. Also a zero feature contributes the constant φ_y(0), e.g. log 2, to risk, with zero derivatives. Center losses or correct §§3 and 5. Fixed public slot padding preserves privacy, without an automatic utility claim for heavily padded data.

### Lemma 3 and PGD

* The repaired score estimate keeps w(s(u)) inside the integral. The bound on the **unweighted** mean square of α is 1.09 exp(2r)(1+ζ₁)r²/(4τ), from the trace against V² exp(uV). The second Cauchy–Schwarz factor alone carries w(0). For the leverage-weighted variant use t(0)/t(u) ≤ exp(r). The unrounded coefficient gives 16.01√(1.09 exp(1/4)/4) = 9.470249 < 9.471. Rounding first to 0.35 would give 9.471644. Use non-strict inequalities when V = 0. The score coefficients 11.55 and 10.81 fit 12. QSC curvature on the stated ball exceeds half the reference Hessian, so doubling gives **24**, including the zero-gradient case.
* For f = φ″ ≥ 0, the inequalities −Mf ≤ f′ ≤ Mf compare values in both directions by exponential factors. Any zero forces f identically zero. Affine rows remain in the score and must be omitted from curvature ratios as done here. With primed labels, the projection bound follows by factoring U diag(δ) Uᵀ and using the contraction on one side. The predictor-square sum is exactly ΔθᵀH₁Δθ. The coefficient 1.16√(1.52 × 720) < 38.4 checks. B = Ĥ^(−1/2) H₁^(1/2) genuinely satisfies BBᵀ = I+E₁. The exact difference E₁+BWBᵀ gives coefficients 23,48,59 and hence **60**. Step 5 gives 90.1 with approximate scatter, 90 for exact.
* Compactness follows by the Rayleigh quotient and second moment ≤ (1+ζ₁)I. Soundness requires only a certified scatter and the public ν₀ floor. Restate part (d) accordingly, since importing (c)'s assumption κ > ν₀ would assume the conclusion. Inside log 2/(M√τ) the candidate Hessian loses at most a factor two. Radius 2ζ₂/κ̂ fits inside, yielding the 0.01 displacement and 0.011 relative Hessian coefficients by projection. No Newton escape test is needed.
* Phase I gives gap < ν₀ r_loc²/4, forcing entry into the local ball by convexity. Its cost is at most 33L/ν₀ + 17LM²K²τ/ν₀³ + 2. Phase II stays inside by nonexpansiveness, contracts the gap by 1−ν₀/(2L̄), and 1.001 × 40000/(8 × 240) < 21 gives the logarithm. Thus T₂ = O(n³/τ² + (n/τ)log n). For the last completeness inference, the printed 2ζ₂/ν₀ distance alone loses κ*/ν₀. Use the stronger segment bound H ≥ H*/2, hence distance ≤ 2ζ₂/κ*. Exponential comparison then gives κ* [exp(2M√τ ζ₂/κ*)−1] ≤ 0.011M(G+K)τ/n, as needed.
* One failed Stage 2 certificate costs at most 90.16 in the stated units. Two passing ones cost at most 90.14, both below **92**. For the reversed final Hessian error, invert relative eigenvalues to bound it by a/(1−a) with a ≤ 0.011/240, so 0.012 suffices. For the reverse displacement use H_c′ ≥ (1−1/4)(1−0.011/240)/(1+0.011/240) times H_c, making 1.16 sufficient. The two triangle bounds give < **25** and < **61**. The optimization certificates suffice without any TV charge.

### Theorems 1 and 2

With one Stage 1 failure, both pass probabilities are ≤ δ/4. Fallback 1 is covered even for events containing bottom. With both scatters certified, Gate 2 has the stated Laplace density comparison. Any failed GLM certificate makes the shared good passing set empty since 5ν₀/4 < 2ν₀. A certified Hessian is SPD in exact arithmetic. Fallback 2 therefore costs at most exp(ε₂)δ/16 ≤ δ/8. This argument would not cover a numerical factorization failure on a certified transcript.

Lemma 4's determinant sign, signed quadratic MGF and mean term are correct (handle zero relative change directly). On the shared set 61 × 6 < 368 and 6 log(8/δ) ≥ 5 log(16/δ) through δ = 1/4. The scalar multiplier agrees on both sides. Integrate δ/4 under the first gate-statistic law before changing measure, include the Gate 2 rejection mass for bottom, and compare both Gate 1 decisions. Total additive loss ≤ 3δ/8 in this case. Repeat in reverse. **No TV penalty** is needed in either mathematical model, including arbitrarily small positive δ. The ideal certificate thresholds should explicitly use the zero-tolerance convention from Theorem 1.

The stated costs and orthogonal transformation of whitened PGD hold for the specified MM/PGD path, assuming exact public parameter computation, oracles and continuous draws at the stated costs. Any optional fast solver needs invariant stopping, equivariant steps and a polynomial cap to inherit Theorem 2. For bounded-bit inputs equivariance applies when both representations are admissible. There is no word-RAM or translation theorem.

## 4. Theorem 3

**The old small-β counterexample is eliminated.** For β = exp(−m), ε = exp(−√m), the old n ≈ m^(3/2)/ε gives τ = Θ(m). Gate 1 alone now requires order m²/ε. The ratio tends to zero. Gate 2 includes both logs, and the Gaussian term includes √log(1/β). The six allocations sum to β exactly. The events need not be disjoint. They can be charged as disjoint first failures by pre-drawing the noises.

| Charge | Check |
|---|---|
| Covariance, β/6 | β/12 each for empirical covariance and all row norms. For a standard Gaussian, d+2√(dt)+2t ≤ 2d+3t. Doubling by inverse covariance gives the cap 12. Specify the Gaussian normalization separately since the usual exponential-moment ψ₂ norm need not equal 1. |
| Gate 1, β/6 | ½ exp(−nε/(108τ)) ≤ β/6 under the displayed cost with a sufficiently large constant. Stage 0 is deterministic. |
| Curvature, β/6 | The positive truncation makes the discarded expectation ≤ ν*/4. Hoeffding from 12/16 to 11/16 costs order L²T⁴/(ν*)² times d log(2+LT/ν*) + log(6/β). The 2LT√(3/2) Lipschitz bound loses at most ν*/16. Halving and subtracting 3ν*/64 leaves 17ν*/64. |
| Score, β/6 | Apply concentration to the uncapped score, then intersect with clean covariance. The third burn-in term puts the optimizer inside r. The statistical term pays α/3 and the noise term pays α/6 for optimization. |
| Gate 2, β/6 | ν₀ ≤ ν*/24 and the lower noise tail at −ν*/24 suffice for noisy margin ≥ ν*/12 and safe margin ≥ ν*/16. |
| Gaussian, β/6 | √d + √(2 log(6/β)) is covered. Local certified Hessian ≥ ν*I/5 follows from the relative certificate and exact Hessian ≥ ν*I/4. The smooth-risk conclusion follows. |

One intermediate conversion in step 4 needs correction. From S ≥ I/2 the factor for converting whitened distance is √2, not √(3/2). Replacing it by √2 changes no order. The clean-event proof works on the original supported rational distribution by using population-whitened coordinates for analysis only. The transformed samples need not satisfy the bit bound. The raw covariance is already a fixed point on the event.

**Scope objection.** Theorem 3 says both algorithms under the real-valued model of §3, including Gaussian designs. Model 2 only supplies simultaneous worst-case DP and the iteration guarantee on bounded-bit rationals. A real sample can run the exact same fixed-budget arithmetic and be accurate on the clean event, but completeness on arbitrary real neighbors was not proved. The quantization extension of Theorem 1 preserves adjacency for a fixed rowwise map. It does not preserve Theorem 3.

For a concrete obstruction take X uniform on ±s, θ* = 1/s and logistic labels. Then Σ = s², whitened design is Rademacher, and ν* = σ′(1) for every s. At α = 1/4, successful outputs must lie in [0.75/s,1.25/s]. For any fixed bounded-bit deterministic quantizer and any fixed sufficiently large n, infinitely many scales s = 4^(−j) share the same ordered pair of codes for (+s,−s). Their quantized labeled sample laws coincide. The target intervals are disjoint, so two such scales cannot both attain success > 1/2. Nearest-grid rounding can simply turn every feature into zero. This rebuts a uniform utility extension via fixed finite quantization. It does not challenge the ideal theorem. Restrict certified utility to distributions supported on admissible inputs, or prove an extension with separate approximation hypotheses or a different solver.

## 5. Literature and novelty

I rechecked all 13 arXiv identifiers in §2 and the following scope distinctions. The revisions largely track Round 1.

* [Narayanan, Theorem 4.1](https://arxiv.org/pdf/2310.06289#page=8) indeed uses small α, ε ≤ 1 and δ ≤ ε²/d², relative spectral approximation and success at least 2/3. At constant δ, selecting floor(δn) uniform indices and coupling them works. [Brown–Hopkins–Smith](https://arxiv.org/abs/2301.12250) is direct precedent for private covariance-aware mean and stable geometry. [Dümbgen–Tyler](https://arxiv.org/abs/1607.05455) is relevant prior scatter theory.
* [Brown et al.](https://arxiv.org/abs/2404.15409) addresses OLS. [Anderson et al., Theorem 5.1](https://arxiv.org/pdf/2503.24321#page=26) has parameter and scale bounds in the pure regime. [Milionis et al.](https://arxiv.org/abs/2202.11199) gives binary regression up to scaling. [Asi–Duchi–Talwar](https://arxiv.org/abs/2503.17252) concerns individual estimands. [Arora et al.](https://arxiv.org/abs/2205.03014) gives risk results for specified loss classes. Avoid implying every such risk bound contains an explicit condition number.
* [Hopkins et al.](https://arxiv.org/abs/2212.05015), [Alabi et al.](https://arxiv.org/abs/2212.08018), and [Chen et al.](https://arxiv.org/abs/2603.18254) address distinct reductions, Gaussian estimation and Bayesian objectives. Separate the three-author STOC 2022 citation from the four-author 2023 record. [d’Orsi–Novikov](https://arxiv.org/abs/2510.26717) and [d’Orsi–Novikov–McKelvie](https://arxiv.org/abs/2612.11336) list ALT 2026 and NeurIPS 2026 respectively. The p ≥ 2 large-sample versus all-p across-regime distinction and bounded empirical versus population qualification are appropriate.
* Remark 3.1 now acknowledges the simpler scatter-noise route. For certified constants cite Lemma 3(d)(3). Its displacement converts by dividing by √κ_safe once more. Relative scatter precision changes by at most exp(r)r. To invoke Lemma 4 directly, it suffices to add n ≥ 5 exp(1/8) × 16.01 τ log(16/δ)/ε₃. This preserves the order. The crude exp(r)r estimate with the existing Stage 0 threshold alone does not immediately imply the lemma at δ = 1/4. The stronger result adapts to **empirical local curvature**. Identifying that matrix with population Fisher information or an exact Cramér–Rao covariance for general QSC risks goes beyond the proof. The logistic anisotropy example should specify Gaussian covariates. Section 6.4's rank-one tail motivates worst-direction calibration, without proving a general sample lower bound for all gates or mechanisms.

I found no direct match for the entire claimed class in this check. Neither the priority assertion nor the blanket “only” and “open” statements follow from the checked references. Phrase them as the authors' knowledge of the literature.

## 6. Reproduction and integrity

From the Neon directory I ran `python3 -B verify.py` synchronously to completion. **Exit 0**, all 11 suites passed, reported 47.87 s. I separately ran [the independent attack script](/tmp/hg06_neon_r2_attack.py) with [captured output](/tmp/hg06_neon_r2_attack.log).

    OPENBLAS_NUM_THREADS=1 /tmp/neon-astrav/bin/python -B /tmp/hg06_neon_r2_attack.py

Exit 0 means the audit checks completed, including reproduction of the failures. The implementation probes use the submitted API. The scalar recurrence and NumPy/SciPy mathematical checks are independent of its solvers. Multiplicities avoid allocating 50 million rows. The Gate 2 search examined 53 spacings × 7 outlier slopes. The separate seed-6062 experiment used 200 integer-design pairs at d = 3, n = 60,000, τ = 6, ν₀ = 0.036, b = 20 with mixed logistic and affine labels, zero rows and large replacements. These are local lemma tests. Raw MM and PGD were checked against budgets 2,923 and 33,493 + 452. Maximum observed indices to tolerance were 46 and 15. Noncommuting roots occurred, with max ‖B−Bᵀ‖_F ≈ 2.17 × 10⁻⁵. Maximum observed ratios were

| unweighted mean square | Gate 1 / 18 bound | shift / 24 | Hessian / 60 | margin / 90 | certified shift / 25 | certified Hessian / 61 | certified margin / 92 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.17919 | 0.02635 | 0.03043 | 0.00454 | 0.00231 | 0.02921 | 0.00446 | 0.00226 |

Numerical success on those pairs is a cross-check only. The decisive scalar counterexample uses a different map.

All four protected inputs were hashed before testing and again after the audit. No protected file changed.

| File | SHA-256 before | SHA-256 after |
|---|---|---|
| SOLUTION.md | `c35434e17863da4c89710f13d481c1bc49d842a610582c91803e07ac569c9fb1` | `c35434e17863da4c89710f13d481c1bc49d842a610582c91803e07ac569c9fb1` |
| verify.py | `bb1699ad952113ed9bb258deb606ed0e2fd3603630b2e472575396160f705459` | `bb1699ad952113ed9bb258deb606ed0e2fd3603630b2e472575396160f705459` |
| REVISION_NOTES.md | `f510885f2d9334c518adf7715a96f4835d158ed493d412fa27ecf54f66f5e2c8` | `f510885f2d9334c518adf7715a96f4835d158ed493d412fa27ecf54f66f5e2c8` |
| REFEREE_ASTRA.md | `b57bc027612b25429bd23a6786c955aeea727183b6b0e8fe986f74091b9925ee` | `b57bc027612b25429bd23a6786c955aeea727183b6b0e8fe986f74091b9925ee` |
