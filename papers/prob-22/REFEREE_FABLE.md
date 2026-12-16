# Referee Report: Open Problem #22, "Sublinear Group Privacy Beyond Linear Degradation"

**Verdict: MAJOR REVISION**

The main lines of argument are right, and I found no unfixable error. However:

- Three stated results are false as written (Cor. 1.1 at its edge, Thm 2(1)–(2) for unbounded ε, and the "√k in every regime" headline).
- The log-Pareto bound in Thm 3(3) certifies no better than ε ≈ 1.39 for a *single* individual, however small ε is.
- The claimed T-query "matching" compares mechanisms with different utility.
- Theorem 4, presented as new, is essentially published: part 1 is Bun–Steinke 2016, Lemma 6.2, and part 2 is Dwork et al. 2015, Theorem 20, with the same proof.

Every correctness issue has a short repair, given below. After repair the paper is sound, but its novelty is too thin for STOC/FOCS/COLT. The label `PROVED (Full)` is not justified as it stands.

Scope: the folder has no original source statement of the open problem, so I judged against the paraphrase in `SOLUTION.md`.

---

## 1. Soundness table

| Result | Status | Comment |
|---|---|---|
| Thm 1(1) TV / PPT advantage | **Holds** | Telescoping over one fixed test. |
| Thm 1(2) ROC iteration, μ_k ≥ 2Φ⁻¹(1−β)/m | **Holds** | "Constant 1" only as K/k → ∞, and only with β as the one-sided tail. |
| Thm 1(3) Hellinger, Rényi, (ε,δ), pure DP | **Holds** | All constants re-derived. |
| Cor 1.1, displayed bounds | **False as stated** | Counterexample when n ≤ 2C/ε (E1). True for n > 2C/ε. |
| Cor 1.1, abstract family 𝒫(η) | **Holds** | Rules out laws uniform as ε → 0, not at a fixed ε. |
| Thm 2(1), 2(2) | **Missing hypothesis** | False if ε is unbounded (E2). Holds for ε ≤ O(C). |
| Thm 2(3) exponential tails | **Holds** | Constants clean for r ≥ 1. |
| Thm 2(4) packing | **Small gap** | Proof does not give the stated 4C constant with O(1) slack (E6). |
| Thm 3(1), 3(2) | **Holds** | Standard facts applied to each k. |
| Thm 3(3) log-Pareto | **Bound true, but defective** | No privacy certified at small kε (E3). One proof inequality is backwards (E4). |
| Thm 3(4) Student-t upper bounds | **Holds** | Including α = ∞ and adaptive composition. |
| Thm 3(4) "matches Thm 2(4)" | **Unjustified** | The mechanism fails Thm 2(4)'s hypothesis (E5). |
| Thm 4(1) MI / TV | **Holds, known** | TV bound is vacuous once kρ ≥ 2. |
| Thm 4(2) hockey-stick, both bounds | **Holds, first bound known** | Constants correct. |
| "O(√k ε) in *every* regime" | **False** | Linear in k for k ≫ 1/ε² (E7). |

**Airtight as stated:** Theorem 1(1)–(3), Theorem 2(3), Theorem 3(1)–(2), the Student-t upper bounds in Theorem 3(4), and Theorem 4(1)–(2).

---

## 2. Answers to the specific audit questions

**Does μ-GDP obey the needed triangle inequality?** Yes. For a test φ along P₀ → P₁ → P₂, E_{P₂}φ ≤ g₁₂(g₀₁(E_{P₀}φ)). This needs only that g is non-decreasing. That matters because g_k is a supremum of concave functions and need not be concave. With g(u) = Φ(Φ⁻¹(u)+μ), m steps give Φ(Φ⁻¹(β)+mμ) ≥ 1−β, so μ ≥ 2Φ⁻¹(1−β)/m exactly. The short last step is covered because g_k is defined over d_H ≤ k.

*Tightness caveat:* the ratio of lower bound to true Gaussian μ_k is 0.976, 0.889, 0.800, 0.667 at k = 1, 5, 10, 20 with K = 41. It falls to 0.5 at k = 40. "Exact constant 1" must be qualified as the limit K/k → ∞.

**Rényi bound √(Δ/min(γ,1)).** Correct. D_γ ≥ 2γTV² for γ ∈ (0,1] (van Erven–Harremoës, in nats, with their V = 2TV), and D_γ ≥ D_KL ≥ 2TV² for γ ≥ 1. It is loose by a factor of about γ for large γ.

**Is D_∞ finite for Student-t?** Yes, so this is genuine pure DP. Polynomial tails keep the likelihood ratio bounded. The maximizer w* = (a−√(a²+4))/2 gives D_∞ = (ν+1)·arsinh(s/(2√ν)), which I confirmed by brute force (4.65175 at ν=3, s=5 and 16.22466 at ν=3, s=100).

**Is adaptive T-fold composition valid?** Yes. For a fixed pair (D, D′), every conditional D_α is bounded uniformly over transcripts, the bound is monotone in the shift, and the budgets are fixed in advance.

**Does the constant (p+1) hold for all α ∈ [1,∞]?** Yes for p > 0, once ε = O(C).
- The C₀ cancellation is correct, and the KL remainder (ln kε)^{1/(p+1)} checks out.
- The O(1) term blows up as α → 1⁺, so the result is not uniform in α near 1.
- For p = 0 and α = 1 the lower bound has constant (1−β), not 1. The claim that log-Pareto "matches" Thm 2(1) therefore fails for KL at fixed β.
- Student-t_ν has E|Z|^ν = ∞, so it matches only as p ↑ ν. The summary's claim that Student-t attains the *exact* constant is wrong as written. *Easy improvement:* the proof of 2(2) uses only Pr[|err| > tC/(εn)] ≤ t^{−p}. Stated for weak-L_p error, it makes Student-t_ν exactly optimal with constant ν+1.

**Is the McDiarmid constant ε or 2ε?** ε is right. Changing x_i moves h_y by at most ε in absolute value, so V_i lies in an interval of width ε. Hoeffding's lemma gives θ²ε²/8 per step.

**Is the centering term kε²/2 right?** Yes. With B = kε²/8, the Chernoff exponent is −(t−2B)²/(4B)+B. Solving gives t = 2B+√(4B·ln(1/δ)+4B²) ≤ 4B+2√(B·ln(1/δ)), which is the stated bound. The pairwise constants (1/4 + 1/(2√2)) also check. One technicality: for uncountable 𝒳, "for every y" should be "for ν-a.e. y", by a jointly measurable density and Fubini.

---

## 3. Errors, counterexamples and repairs

### E1. Corollary 1.1 is false when n ≤ 2C/ε
Take C = 1, n = 100, ε = 0.01, so α = C/(εn) = 1. The constant mechanism M ≡ 1/2 always has error ≤ 1/2 ≤ α, yet Δ_k^TV = 0 for all k. The corollary claims Δ_k^TV ≥ (1−2β)kε/5 > 0.

Theorem 1 needs K ≤ n, and the corollary drops this. Writing k ≤ min(n, ⌊2C/ε⌋) does not help, because the bound fails exactly when n is the smaller term.

**Repair:** assume n > 2C/ε. Also add the missing line for k > K (monotonicity in k). The executive summary repeats the error.

### E2. Theorem 2(1)–(2) need ε = O(C)
The proof uses K ≤ 3C₀α₀n, which requires C₀C/ε ≥ 1. No such condition is stated; the theorem asks only that kε be large.

**Counterexample (C = 1, p = 2, ε = k).** Output the true count plus integer noise N with Pr[N=j] = η|j|^{−3}/ln²(e+|j|) for j ≠ 0, where η ≍ ε^{−2} is set so that E|N|² ≤ ε^{−2}. Then D_∞ = (p+1)ln(kε) − ln ε + O(ln ln k). The shortfall from the claimed bound is unbounded:

| k = ε | D_∞ / ln(kε) | claimed constant | shortfall |
|---|---|---|---|
| 10² | 2.955 | 3 | 0.41 |
| 10⁴ | 2.802 | 3 | 3.64 |
| 10⁶ | 2.731 | 3 | 7.44 |

The limiting constant is p + 1/2, so even the (p+1−o(1)) form fails. Part (1) fails the same way: it proves about ln k, not ln(kε).

**Repair:** assume ε ≤ C (or ε ≤ 1).

### E3. The log-Pareto guarantee is vacuous for individuals
The stated profile is ψ(k) = (p+1)ln(1+kε) + 2ln(1+ln(e+kε)). As kε → 0 the second term tends to **2 ln 2 ≈ 1.386**, not 0. So the theorem certifies only about 1.39-DP at k = 1 for every ε, which defeats the purpose of noise of scale 1/(εn).

| ε (p = 2, k = 1) | claimed ψ(1) | true D_∞ |
|---|---|---|
| 0.1 | 1.708 | 0.357 |
| 0.01 | 1.420 | 0.0372 |
| 0.001 | 1.390 | 0.00373 |

**Repair:** use ln(e+|u|+s) ≤ ln(e+|u|) + ln(1+s/e). This gives
ψ(k) = (p+1)ln(1+kε) + 2ln(1+ln(1+kε/e)) ≤ (p+1+2/e)kε,
which equals the true D_∞ to all computed digits and keeps the large-k asymptotics. The mechanism is fine; the stated bound is not.

### E4. Backwards inequality in the proof of Theorem 3(3)
The proof claims ∫₀^∞ du/((1+u)ln²(e+u)) ≤ ∫₀^∞ du/((e+u)ln²(e+u)) = 1. Since 1+u < e+u, the inequality goes the other way; the left side is ≈ 1.482. Integrability survives because 1+u ≥ (e+u)/e, so the integral is at most e.

### E5. The T-query "matching lower bound" compares different utilities
Theorem 2(4) assumes *joint ℓ_∞* error C√T/(εn) with probability 3/4. The Student-t mechanism has that error only *per query*. Its ℓ_∞ error is larger by Θ(T^{1/ν}): the median of max|t₃| over T draws is 2.8, 14.6 and 68.3 for T = 10, 10³ and 10⁵. So Theorem 2(4) does not apply to it, and the claim that Thm 3(4) matches "up to the factor (ν+1)" is unproved.

**Repair (sketch).** Assume only that each coordinate is accurate with probability ≥ 1−β.
1. By Markov, with probability ≥ 1/2 at most 2βT coordinates are bad.
2. Pack with a code in {0,…,R}^T of Hamming distance > 4βT. Its size is at least (R+1)^{(1−4β)T}·2^{−T}.
3. The decoding events are disjoint, so Δ_k^{D_∞} ≥ (1−4β)T·ln(R+1) − O(T).

This restores Θ(T ln(kε/√T)) for k ≥ C′√T/ε, up to constants depending on ν and β.

### E6. Constant in Theorem 2(4)
The proof gives T ln⌊k/K⌋ + ln 3. Let x = 2C√T/ε be an integer, K = x+1 and k = 2K−1. Then ⌊k/K⌋ = 1 and the proof gives only ln 3, while the claimed main term is T ln((2x+1)/(2x)) ≈ √T·ε/(4C), which is not O(1). This is a gap in the proof; I have not shown the statement false. **Repair:** replace 4C by 8C and assume 2C√T ≥ ε.

### E7. "√k in every regime" is false
The bound ε_k = √(k/2)·ε√ln(1/δ) + kε²/2 is *linear* in k once k ≫ ln(1/δ)/ε², and this is unavoidable. Randomized response on k fair bits is pure ε-DP and its privacy loss concentrates at about kε²/8. Exact values at δ = 0.05, ε = 0.5:

| k | 100 | 400 | 1600 | 6400 |
|---|---|---|---|---|
| exact ε_k / (√k ε) | 1.25 | 1.92 | 3.17 | 5.62 |

The section title "(All Regimes)", the summary and the table must be restricted to k ≲ 1/ε². The TV bound is also trivial once kρ ≥ 2.

### E8. Theorem 4 does not define a composable privacy notion
The problem asks for an *adaptively composable* definition. Conditioning on M₁(X) destroys the product prior, and Rogers–Roth–Smith–Thakkar (2016) prove a lower bound showing this failure is real for (ε,δ)-DP under max-information. The text mentions this "trap", but the summary still advertises √k privacy "while preserving adaptive composition". What is true is narrower: compose in zCDP first, then convert once. For part (2), T-fold composition is handled only with sensitivity Tε₀.

### E9. Smaller points
- **GRDP is bookkeeping, not a new guarantee.** Every mechanism satisfies GRDP with its own profile. Sublinearity comes from the noise, and a k = 1 guarantee implies nothing sublinear for larger k. This should be said plainly.
- "All operational privacy metrics" is an overclaim. The large-k results omit (ε,δ)-DP and γ < 1. The (ε,δ) case follows easily from q − δ ≤ e^{ε_k}p and should be added.
- "Exact tail-privacy duality" is a lower bound plus matching examples, not a duality theorem.
- The claim that under GDP ε_k "scales linearly as kε" at fixed δ is false for kμ ≫ 1, where ε_k ≈ k²μ²/2 + kμ√(2ln(1/δ)).
- The "typical-dataset" remark needs a proof. Average-case accuracy does not give accuracy at each chain point without a coupling step (TV cost O(K/√n) for random flips).
- The "Pinelis vector Hoeffding" extension is asserted without proof.
- Drafting text remains in the proof of Cor. 1.1 ("(Wait: … !)").

---

## 4. `verify.py`

It needs numpy and scipy. In a clean environment it exits 0 and reproduces the reported numbers. As evidence it is weak, and it caught none of E1–E7.

- **Log-Pareto is never tested**, although it is the paper's "exact constant-optimal" mechanism. One evaluation at k = 1 would have exposed E3. Theorem 2(4) is also untested.
- **Test 3 contains no assertions.** It prints "PASSED" unconditionally.
- **The "exact PLD/FFT" values are wrong at small k.** With an even grid, the bin centers are offset by half a bin from the FFT origin, and the error accumulates over T-fold convolution. Values at k = 1, T = 10:

| | reported TV | finer FFT | Monte Carlo (2×10⁷ samples) |
|---|---|---|---|
| Laplace | 0.1023 | 0.1094 | 0.10941 ± 0.00003 |
| Student-t₃ | 0.1035 | 0.1131 | 0.11317 ± 0.00003 |

  The reported values are 6.5% and 8.6% too low. The qualitative ordering is unchanged.
- **Test 4 cannot detect constant errors.** It still passes with the MI and quantile bounds divided by 2, 4 or 8. The "worst-case D_∞" column is just k·ε printed, not computed. For this mechanism the true value is at most 5.63 at k = 256, not 12.8.
- **Test 1** checks a proved inequality on four examples. It is correct but adds little.
- **Test 2** is the most useful test: it confirms the slopes 2 and 4. It checks specific mechanisms, not the lower bound itself.

---

## 5. Novelty

I read the cited theorems in the papers marked †. The other attributions are from general knowledge and should be checked before citing.

| Claim | Prior work | Assessment |
|---|---|---|
| **Thm 4(2)**, joint vs. marginal | †Dwork, Feldman, Hardt, Pitassi, Reingold, Roth 2015 ([arXiv 1506.02629](https://arxiv.org/abs/1506.02629)), **Thm 20**: for pure ε-DP and i.i.d. data, I_∞^β(S;A(S)) ≤ log e·(ε²n/2 + ε√(n ln(2/β)/2)) | **Known.** Approximate max-information ≤ t at level β is the same statement as H_{e^t}(joint‖product) ≤ β. Same formula with n → k, and the same Jensen + McDiarmid proof. New: ln(1/δ) in place of ln(2/β), and non-identical marginals. |
| **Thm 4(1)**, I ≤ kρ | †Bun–Steinke 2016 ([arXiv 1605.02065](https://arxiv.org/abs/1605.02065)), **Thm 1.10 and Lemma 6.2**: I(X;M(X)) ≤ ρn for independent entries | **Known**, with the same chain-rule and convexity proof. The TV form is Pinsker. |
| (ε,δ) version of Thm 4 | †Rogers–Roth–Smith–Thakkar 2016 ([arXiv 1604.03924](https://arxiv.org/abs/1604.03924)), Thm 3.1 | Known, and not cited. |
| **Thm 3(4)**, Student-t | †Bun–Steinke 2019 ([arXiv 1906.02830](https://arxiv.org/abs/1906.02830)), **Thm 31**: D_α ≤ min{ε₀, αε₀²/2} with ε₀ = s(d+1)/(2√d). The paper credits Nissim–Raskhodnikova–Smith 2007 for pure DP with density ∝ 1/(1+\|z\|^γ) | **Small-k part known**, with the same constant. The exact arsinh form and its log growth in k are an easy but apparently unstated refinement. |
| Thm 3(1)–(2), GRDP | Mironov 2017; metric / d_𝒳-privacy with a concave function of Hamming distance | Repackaging. |
| Thm 1 | Group-privacy and packing lower bounds (Hardt–Talwar 2010; De 2012; Vadhan's survey); f-DP group composition (Dong–Roth–Su) | **Folklore technique.** The definition-free framing is useful, and I found no identical statement. |
| **Thm 2(1)–(3)**, (p+1)ln(kε) tail bound | I found no prior statement | **Apparently new**, and the best part of the paper. The proof is a short moment-weighted packing. |
| Log-Pareto optimality | I found no prior statement | Apparently new as a matching example, once E3 is fixed. |
| Count-dependent group protection | †Fitzsimons 2026 ([arXiv 2607.14406](https://arxiv.org/abs/2607.14406)), on a Pujol–Desfontaines question | A different problem (budget depends on the count). Cite and distinguish. |

The "Before" column says that for independent groups there was "no general high-probability non-linear bound". That is **incorrect**: Dwork et al. 2015, Thm 20 is exactly such a bound.

This was a targeted search, not an exhaustive one. "I found no prior statement" is not proof of novelty.

---

## 6. Required revisions

1. Add n > 2C/ε to Cor. 1.1 and ε = O(C) to Thm 2(1)–(2).
2. Replace the log-Pareto profile with the corrected ψ, and fix the reversed integral inequality.
3. Replace Thm 2(4) by the coded packing bound, or withdraw the T-query matching claim.
4. Restrict the √k claims to k ≲ 1/ε², and drop "every regime" and "universal".
5. Attribute Thm 4(1), Thm 4(2) and the small-k Student-t bound to the papers above, and correct the "Before" column.
6. State Thm 2(2) for weak-L_p error, so that Student-t_ν is exactly optimal. Add the (ε,δ) version.
7. Fix the half-bin PLD error, add assertions to Test 3, test log-Pareto at k = 1, and compute the true D_∞ in Test 4.
8. Change the status from `PROVED (Full)` to something like: "Impossible for k ≲ 1/ε; logarithmic D_α growth possible for k ≫ 1/ε; the independent-group relaxation follows from known max-information bounds."

**What would remain after revision:** a clean note whose contribution is the observation in Theorem 1 and the tail bound in Theorem 2 with its matching mechanisms. That suits a workshop or a short journal note, not STOC/FOCS/COLT.
