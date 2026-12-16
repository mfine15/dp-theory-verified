# Round-2 referee report: Open Problem #14 (multi-epoch and non-convex PABI)

## Verdict: MINOR REVISION

No theorem is false, and I could not break the repaired Theorem 2.2. Its Ω(√E) separation is real and does not decay in n. All Round-1 errors are fixed in substance.

What remains is local: one wrong formula, three proof steps that do not deliver what they claim, one wrong attribution, and an understated limitation. Every fix is given below and takes at most a few lines. The "PARTIAL" status line is accurate and should stay.

**Required**

| # | Where | Problem |
|---|---|---|
| R1 | Thm 2.2, proof step 1 | The stated block bounds give 3.44β, not 3β. Also, \|ΔV''\| ≤ 2β is false: the true sup is 3β. |
| R2 | Thm 2.2, item 1 | δ₀ depends on E, so the loss family changes with E. The claim needs one loss for all E ≤ K. |
| R3 | Thm 2.2, scope remark | The base-to-z₁ gradient gap always exceeds 2L and grows like √n. The text says only "when L ≪ σ". |
| R4 | Cor 1.4 | The KL claim has no proof of its final step. |
| R5 | Thm 1.2, two places | The Rényi order α used in the conversion is missing a square root. |
| R6 | Lemma 1.2 | arXiv:2501.04134 is credited to the wrong authors. |
| R7 | Thm 2.3B(3) | f(·; z₁) is ambiguous, and the Ω(d²/n²) step is only a sketch. |

**Recommended:** adopt the smaller well radius in §2.4. It is a one-line change, and it settles part of the problem the paper lists as open.

## 1. Were the Round-1 flaws resolved?

| Round-1 issue | Status |
|---|---|
| Thm 2.2: advantage vanishes in n; not smooth; not dissipative; not C¹; missing L ≲ βr_w | **Resolved** by a new construction (R1–R3 remain) |
| False Gibbs bound Ω(θ√log(1/δ)) | **Resolved.** Removed everywhere; the gap is now stated as log(1/δ) |
| Thm 2.3 "sharp dichotomy" | **Resolved.** Now "d = 1 vs growing d"; fixed d ≥ 2 is listed as open |
| Benchmark used μ_y instead of μ_PL | **Resolved.** Crossover at d ≈ 10,800 |
| AT22 and BSA24 lower bounds not discussed | **Resolved** |
| Lemma 1.2 attribution | **Partly.** AT23 is right; the second citation is wrong (R6) |
| Worst-case-k regime and sampling model | **Resolved**, next to the headline |
| PL constant off by 2 | **Resolved.** The cross-term proof gives exactly μ_x |
| Rate c and test function | **Resolved.** Non-asymptotic proof with rate 0.161 |
| L₁ value | **Resolved** |
| Thm 1.1 1/r example; table row 1 | **Resolved** |
| Thm 1.2 rounding term | **Resolved** |
| Thm 1.3 burn-in, duplicate K_last, unified bound | **Resolved** |
| Thm 2.1 barrier hypothesis and heuristic proof | **Resolved** with a full proof |
| Shuffling schedule and (ε,δ) claim | **Resolved** for Rényi; KL incomplete (R4) |
| Caveats on the Thm 2.3A privacy corollary | **Resolved** |
| `verify.py` coverage | **Mostly resolved** (§5) |

## 2. Theorem 2.2

### 2.1 What I checked and confirmed

I re-derived each step and wrote a separate implementation of the potentials.

- **C² regularity holds.** Values, slopes and curvatures match at every junction: |y| = r_w, 2r_w, 4r_w and 5r_w, c = c_j ± 0.30D_c and ± 0.45D_c, and c_min, c_max. The spline is (t−1)²(9t+3) ≥ 0, and ΔV plateaus at exactly 8.75βr_w².
- **Dissipativity holds on all of ℝ^{K+1}, not just along the tested rays.** The gate's y-force has compact support in y. Its c-force is bounded by 2.94βr_w and is supported in |c| ≤ KD_c. So every gate term changes ⟨∇f, w⟩ by a bounded amount, and b = O(βK²D_c²).
- **Pair sensitivity is exactly 2L.** The function (1−s)² + (0.4s′)² has its maximum, 1, at u = 0 (grid of 2·10⁶ points).
- **No clock back-reaction.** Gates have disjoint supports, and χ′_j = 0 wherever z₁ is visited on E_clk. So the clock path is identical under both datasets.
- **The reset is exact.** With η = 1/(2β), the map y ↦ y − η(2βy ± L) has zero slope and erases the history of y_j. The sandwich y/2 ± r_w/2 for the double-well map is correct, with equality for |y| ≥ r_w.
- **Later visits do nothing to y_j.** They occur at distance at least 0.75D_c from c_j, outside the gate.
- **The DP lower bound is correct.** This covers the binary-channel degradation, Hölder, Paley–Zygmund (1/24), the likelihood ratio e^{2Δk₀}, and the 1/40 and 1/80 constants.

### 2.2 The advantage does not vanish as n grows

This simulation uses the **theorem's own constants** (D_c = 200σ̃√(Kn·log(200Kn/δ₀)), δ₀ = 10⁻³), with K = 3 and L/σ = 0.35:

| n | gate 1 | gate 2 | gate 3 | proved lower bound |
|---|---|---|---|---|
| 1 | 0.217 | 0.232 | 0.276 | 0.180 |
| 40 | 0.207 | 0.196 | 0.199 | 0.180 |
| 400 | 0.203 | 0.201 | 0.201 | 0.180 |
| 4000 | 0.193 | 0.195 | 0.196 | 0.180 |

Monte Carlo standard error is about 0.005 for n ≤ 400 and 0.009 for n = 4000. The failed Round-1 construction was down to 0.008 at n = 4000.

### 2.3 Required fixes

**R1. The proof of 3β-smoothness does not close as written.**
- The text bounds the 2×2 block by |H_yy| ≤ 2.94β, |H_cy| ≤ 1.05β and |H_cc| ≤ 1.21β. Those entries allow an operator norm of **3.44β**. The stated conclusion therefore rests only on the numerical optimum, 2.05β, which I reproduce (2.048β).
- Separately, |ΔV''| ≤ 2β is false. Near y = 0, ΔV'' = 2β + β·cos(πy/r_w), which reaches 3β. Nothing depends on it.
- *Fix.* Show |H_yy| ≤ 2β:
  - For |y| ≤ 2r_w, H_yy is a convex combination of V″_dw and 2β, and τ″ = 0.
  - For 2r_w ≤ |y| ≤ 4r_w, put u = (|y|−2r_w)/(2r_w). Then |H_yy/β − 1| ≤ χ·max|1 − (20/3)u + 4u² ± 15u²(1−u)²|. The bracket lies in [−2.43, 1], so H_yy ∈ [−1.43β, 2β].
  - For |y| ≥ 4r_w, τ″ = 0 and H_yy ∈ [−0.78β, 2β].
  - The block norm is then at most 1.605β + √(0.395² + 1.05²)β = **2.73β < 3β**.

**R2. Quantifier order for δ₀.**
- δ₀ is defined through E, and D_c, r_w and the loss are defined through δ₀. As written, each E gets a different loss. The theorem and the summary claim a single time-independent loss for all E ≤ K.
- δ₀ is also defined through Δ, which itself contains δ₀.
- *Fix.* Let Δ* = erf(0.65L/(√2σ)) and x_E = Δ*√E/(4√3). Set δ₀ = (1/80)·min(1, x₁)/(1 + e^{x_K}), which depends only on K and L/σ. Then Δ = Δ* − δ₀/200 ≥ 0.99Δ*. If k₀ keeps its definition, δ₀ is small enough for every E ≤ K up to this 1% change, which the slack in 1/24·(1−1/e) ≈ 0.0263 > 1/40 covers. The order log(1/δ₀) = O(√K + log(1/Δ)) is unchanged.

**R3. The sensitivity limitation is understated.**
- The remark says the z₁-to-z_base gap exceeds 2L "when L ≪ σ". In fact it exceeds 2L **for every allowed L**. At |y| = 2r_w it is at least 3βr_w + L ≥ 4L. Its supremum is 3.17βr_w for small L and 4.14βr_w at L = βr_w.
- With the stated r_w, βr_w = 2σ√(Kn·log(200Kn/δ₀)), so the gap **grows like √n**.
- Consequence: if adjacency may replace z₁ by z_base, the true sensitivity is L_u ≳ 3σ√(Kn·log). The convex bound at that L_u is no longer small, so **the separation disappears under worst-case adjacency**.
- The theorem is correct for the pair (z₁⁺, z₁⁻), as stated. The executive summary and the table should say that the gap grows with n. Section 2.4 removes most of this problem.

### 2.4 Recommended: a smaller well radius gives a stronger theorem

The well does not need to scale with the clock. Replace r_w = 0.02D_c by

> r_w := max(4σ̃√log(200Kn/δ₀), L/β), keeping D_c and the requirement r_w ≤ 0.02D_c.

Every step of the proof survives:
- **Smoothness:** r_w/D_c ≤ 0.02, so H_cy and H_cc only shrink.
- **Barrier:** βr_w²/(2πησ²) = r_w²/(4πσ̃²) ≥ (4/π)·log(200Kn/δ₀), so the error term stays at most δ₀/200.
- **Reset range:** 2exp(−3r_w²/(8σ̃²)) ≤ 2(δ₀/(200Kn))⁶.
- **Range of L:** unchanged.

What it buys:
- The base-to-z₁ gap falls from Õ(σ√(Kn)) to at most 4.14·max(2σ√log(200Kn/δ₀), L).
- For 2σ√log(200Kn/δ₀) ≤ L ≤ 2σ√(Kn·log(200Kn/δ₀)), **all** pairs in {z_base, z₁⁺, z₁⁻} have gradient gap at most 4.2L. The √E accumulation then holds under **uniform** pairwise sensitivity, up to a constant.
- For fixed K and L/σ ≍ √log n, the matching convex bound still vanishes, like √(log n/n).

So the open problem in §4 reduces to L/σ ≲ √log(Kn/δ₀).

I tested this variant with K = 3. At L/σ = 0.35 the gates give 0.193–0.207 for n from 40 to 4000. At L = βr_w every gate gives 1.00, while the convex GDP parameter at the uniform sensitivity falls as 9.5, 3.2, 1.07 for n = 40, 400, 4000.

### 2.5 Smaller points on Theorem 2.2

- **The convex comparison is weaker than it could be.** Since E ≤ K, Theorem 1.1 already gives μ² ≤ (4L²/σ²)·E/n when r = n. That needs no diameter and has no K^{7/4} factor. Lead with it.
- **Projection.** The convex bound is for projected SGD and the lower bound is for unprojected SGD. Say that projecting onto the stated ball changes the non-convex law by at most δ₀ in TV.
- **The diameter claim needs one line.** The proof controls y_j only just before its reset. A union bound over Kn steps and K coordinates covers all times.
- **b also grows with n:** b = O(βK²D_c²), so b is linear in n up to logs. State this next to "(β/2, b)-dissipative".
- **"Full-trajectory composition privacy loss" is loose.** The result matches composition for L ≲ σ at constant δ. It does not capture the √log(1/δ) factor or the (L/σ)²E term.

## 3. The other new proofs

### Theorem 2.1: correct

I checked each step: monotone odd map, coupling order, sign of the odd part of the density, the identity s₀² + σ̃² = γ²s₀², both cases of the drift inequality, and telescoping.

Over 60 random parameter sets, with exact chains covering ηβ from 0.03 to 1 and L/σ from 0.03 to 5, the smallest ratio of exact TV to the bound was **1.0005**. The bound is valid and nearly tight.

One inconsistency: the executive summary allows E ≤ (1/n)·exp(βa²/(2πησ²)). The theorem has an extra factor ½·erf(L√(ηβ)/(2σ)). Use the theorem's version.

### Corollary 1.4: Rényi part correct, KL part incomplete (R4)

- **Schedule.** Σa_t² = s²((B+1)/n + 1/r_B) holds and shifts stay non-negative. I tested 2000 random permutation sequences with no violation.
- **Rényi part.** The condition 2(2α−1)(2α−2)L²/σ² ≤ 1 is the right one for order 2α−1, and the averaging step is correct. The proof should add the short-horizon case (too few epochs for the smoothing block), which follows from the same averaging.
- **KL part.** Only Step 1 is argued for KL. The weak triangle inequality has coefficient (α−½)/(α−1), which blows up as α → 1, so it cannot finish the proof. Going through D₂ of the mixture brings back the L/σ restriction the corollary says it avoids.
- *Fix.* Condition on the permutations π of the last block first:
  1. By joint convexity, KL(P_T‖Q_T) ≤ E_π KL(P_s K_D^π ‖ Q_s K_D'^π).
  2. For each fixed π, bound KL by D₂ and apply the weak triangle inequality at orders 4 and 3. This gives O(p² + (L²/σ²)((B+1)/n + 1/r_π)) with no restriction on L/σ.
  3. Average 1/r_π to get (1+log n)/n.

The statement is therefore true. On exact shuffled chains the worst KL-to-target ratio was 0.72, and the worst D₂ ratio was 1.43.

### Theorem 1.3 with zero burn-in: correct

- The prefix case e₀ ≥ 1 is handled properly: each of its visits has a full n-step window, so d₀ ≤ b.
- c₀ = 1/(24√2e) does imply 4eqp ≤ 1 and p ≤ ½.
- On exact cyclic chains for every E from 1 to 60, the worst D₂/(θ² + L²/(σ²r)) was 2.92.

### Theorem 1.2: correct, with a wrong intermediate formula (R5)

The text twice sets α = 1 + 2log(2/δ)/μ². The minimizer is α = 1 + **√(2log(2/δ))/μ**. With μ = 0.3 and δ = 10⁻⁵ the printed α gives ε = 12.3, not the claimed 1.53. The final bound is right, because it equals the infimum.

### Theorem 1.1: one loose sentence

ε = Θ((L/σ)√((E/n)·log(1/δ))) cannot hold as E → ∞, because the term 2L²E/(nσ²) then dominates. Add that term or restrict E.

### Gibbs section: correct

The closed form, both limits, and the pure 2θ-DP statement all check out.

### Theorem 2.3B

- **PL constant, dissipativity and the exponential bound are correct.** I confirmed 3.702, 0.654, 0.810, 0.4923 and the d ≥ 13 threshold by hand. Exact radial integration for d from 13 to 1000 stays on the right side of both inequalities.
- **L₁ is correct**, but "small whenever 1+tanh is near 2" is not a proof. With m = 1 − tanh(x/s), A = 3√3/16 and B = 1/8, the claim is (2−m)²(A² + m²B²) ≤ 4A². This follows from 2A² + (32/27)B² ≤ 4A².
- **R7a. f(·; z₁) is ambiguous.** Item 3 reads as if z₁'s loss is f₁ alone. Then F_D = (1−1/n)F₀ + f₁/n, and the PL constant on y = 0 is (1−1/n)μ_x, not μ_x. The proof and `verify.py` use F_D = F₀ + f₁/n. State f(·; z₁) = F₀ + f₁.
- **R7b. D₂ = Ω(d²/n²) is only sketched.** A short proof:
  1. Let g± = (γ/(2nT))(1 ± tanh(|x|/s))ψ. By the reflection x → −x, the masses of {x > 0} under D and D′ are A/(A+B) and B/(A+B), where A and B are E_π₀[1{x>0}·e^{−g₊}] and E_π₀[1{x>0}·e^{−g₋}].
  2. Then B − A ≥ E_π₀[1{x>0}·e^{−g₊}·(γ/(nT))·tanh(x/s)·ψ].
  3. Given x, ‖y‖² stochastically dominates its law under N(0, (T/4)I) and is dominated by its law under N(0, T·I). So ψ/T ≍ d with constant probability, and g₊ = O(1) for d ≲ n.
  4. The neck bound gives |x| > 0.3s with probability at least ½ for d ≥ 13. Hence TV ≥ c·d/n, and D₂ ≥ 2TV².

### Theorem 2.3A

I re-checked the symmetric Poincaré argument and found no error. I did not re-derive the asymmetric constants beyond the Round-1 check.

## 4. Attribution (R6)

arXiv:2501.04134 is by **Bravo, Flores-Mella and Guzmán**: "Mixing Times and Privacy Analysis for the Projected Langevin Algorithm under a Modulus of Continuity". It is not by Altschuler and Chewi.

Because the title mentions privacy, I checked it for overlap with Part 1. Its Theorem 5.2 treats Poisson-subsampled noisy SGD and caps at about 32αL²T̄/(n²σ²) with T̄ = ⌈Dn/(4ηL)⌉. That is still **linear** in θ, so the θ² result is not anticipated there. It should be cited as related privacy work, not only for Lemma 1.2. My novelty view otherwise relies on the Round-1 search, which was targeted and not exhaustive.

## 5. `verify.py`

It runs to completion in about 15 s of CPU time, exit code 0, all assertions passing. The numbers quoted in SOLUTION.md match the output I spot-checked. Remaining gaps:

1. **Experiment 4 does not use the theorem's constants.** It sets D_c = 40σ̃√(Kn) with no log factor, against 200σ̃√(Kn·log(200Kn/δ₀)). SOLUTION.md should say so. My run in §2.2 covers the real constants.
2. **Dissipativity is tested only along selected rays.** The analytic argument is what proves it.
3. **Experiment 2d never tests short horizons.** It runs past the full lookback, so it does not exercise the zero-burn-in claim. Corollary 1.4 is not tested either.
4. **The base-to-z₁ gradient gap is never printed.** Adding it would make R3 visible.

## 6. Conclusion

Part 1 is sound and is the strongest contribution. Theorem 2.1 is now a clean, nearly tight result. Theorem 2.2 is now a genuine theorem for the pair (z₁⁺, z₁⁻), and §2.4 extends it to uniform sensitivity once L/σ ≳ √log(Kn/δ₀). After R1–R7 I would accept; I do not need to see new mathematics beyond what is written here.
