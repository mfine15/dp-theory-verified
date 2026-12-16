# Referee report: Open Problem #13, non-convex DP-SCO (stationary points)

Files reviewed: `SOLUTION.md` (sha256 `eca0ca35…`) and `verify.py` (sha256 `e816de5e…`).

## Verdict: MAJOR REVISION

**The main upper bounds are sound for constant L, β, Δ.** Lemma 1A, the one I was asked to attack hardest, is correct. So are Lemma 1B, the multi-pass privacy proof, Theorem 2, and the privacy and utility of Theorem 3's mechanism. I found no privacy leak.

The paper is not acceptable as written, for four reasons:

1. **Theorem 1 is false as stated when βΔ/L² ≪ (√d/n)^{1/2}.** There is an explicit counterexample (F1). One extra term repairs it, and the L = β = Δ = 1 headline is unaffected.
2. **Two other statements are wrong.** Proposition 7 is false as stated (F2), and Theorem 3(2) claims a log-free √(d/n) term that its proof does not give (F3). Both can be repaired.
3. **The closest prior work is not cited.** Lowy–Ullman–Wright (ICML 2024) already improves on the (√d/(εn))^{2/3} ERM rate for every d < εn when ‖w*‖ is bounded, and already has a 1/√n population rate at d, ε = Θ(1). Several "prior best" entries need correcting (N1).
4. **Proposition 6 is not proved.** Parts 1 and 3 are experiments and heuristics labelled as a proposition (G1).

"PROVED (Major Partial / Tighter Bound)" should read "partial: improved upper bounds". The minimax rate stays open in high dimension, as §5 concedes.

## Soundness table

| Item | Status | Comment |
|---|---|---|
| Lemma 1A | **Holds** | Valid for arbitrary, data-dependent, unbounded W. Constant √2 is right. |
| Lemma 1B | **Holds** | All constants checked. |
| Thm 1, privacy | **Holds** | Random step-dependent noise scale is handled correctly. |
| Thm 1, empirical bound | **Holds** | All three sub-cases check in terms of ρ′. |
| Thm 1, final rate | **False in a corner** | F1. Correct when βΔ/L² ≥ (√d/n)^{1/2}. |
| Thm 1, "T = Kq ≤ O(n)" | **False** | F4. Still polynomial. |
| Thm 2 | **Holds, proof gap** | The moment bound is asserted; I supply the proof (G2). |
| Corollary (minimum of three rates) | **Holds** | For fixed L, β, Δ. Crossovers checked. |
| Thm 3, privacy | **Holds** | Ball is data-independent. Pure DP is genuine. |
| Thm 3(1), ERM | **Holds** | |
| Thm 3(2), SCO | **Gap (log)** | F3. |
| Thm 3(3), lower bound | **Holds, proof incomplete** | General case not proved; a short fix also gives the missing log (G3). |
| "d = O(1) resolved up to log" | **Holds** | But see N1 on priority. |
| Prop 4 | **Holds, minor** | Needs locally Lipschitz ∇F₀. The regularized alternative gives radius 2Δ/α, not Δ/α. |
| Prop 5 | **Holds** | The block-sparse remark is only a sketch. |
| Prop 6(1), 6(3) | **Not proved** | G1. |
| Prop 6(2) | **Holds for this instance** | Elementary, given that the chain is already solved. |
| Prop 7 | **False as stated** | F2. A repaired version is true. |

## The critical checks

### Lemma 1A: does the proof handle a test vector that depends on both W and S?
Yes, because it never fixes a test vector.
- It works with the scalar h_w(S) = ‖∇F(w) − ∇F_S(w)‖. For **fixed** w this is a function of S alone, and the supremum over directions is already inside it.
- Bounded differences of 2L/n give variance proxy (n/4)(2L/n)² = L²/n, with no dimension dependence.
- Under P_W ⊗ P_S, w is independent of S, so the moment bound applies pointwise in w. No radius or net is needed, so unbounded W is fine.
- Donsker–Varadhan then pays I(W;S) ≤ nρ′ to pass to the joint law. The superadditivity step uses independence of the zᵢ correctly.
- Optimizing gives λ = n√(2ρ′)/L and the bound 2L/√n + √2·L√ρ′.

Two small points. The entropy notation H(zᵢ) should be replaced by the mutual-information chain rule when Z is continuous. The first term can be sharpened to L/√n, since the variance of ∇f is at most L².

I also ran a stress test in which an exponential mechanism picks the worst of 3000 independent gradient gaps (n = 400). The gap rose from 0.048 to 0.097 as ε went from 0.05 to 1, always below the bound.

### Multi-pass DP-SPIDER privacy
The noise standard deviation c₂‖w_{s+1} − w_s‖ is a function of the released transcript. Conditioned on that transcript:
- both neighbouring datasets give Gaussians with the **same** covariance;
- the sensitivity is (2β/n)‖w_{s+1} − w_s‖, so the signal-to-noise ratio is the constant 2β/(nc₂);
- a zero step has zero sensitivity.

The per-step zCDP cost is therefore deterministic, and ordinary adaptive composition applies without a privacy filter. The costs sum to ρ′/2 + ρ′/2. No clipping is used or needed.

The 2/3 exponent needs no Hessian-Lipschitzness. The coefficient of Σ‖w_{t+1} − w_t‖² is at most 1/8 + 1/8 + 1/8 − 1/2 < 0 in units of 1/η, as claimed.

### Theorem 2: radius and log R
The bound does depend on log R, with R polynomial in the problem parameters. That is legitimate, given G2. Extending uniform convergence to the normalized process Y is immediate, because |Y(w,S)| ≤ sup over the segment [0,w] of ‖∇F_S − ∇F‖.

### Theorem 3: is the ball private?
Yes. The sampling domain B(0, R+r) depends only on public (n, d, ε, L, β, Δ).
- For SCO, w* comes from the regularized **population** risk, so it is independent of S.
- For ERM, w* depends on S but appears only in the utility analysis.
- The near-stationary volume argument uses only g_S(w) ≤ g_S(w*) + βr, which needs smoothness and not convexity.
- The score sensitivity 2L/n is global.

## Errors that must be fixed

### F1. Theorem 1 fails for small βΔ/L²
Write m = βΔ/L², x = √d/n, u = x/√ρ′. The tiny-Δ case gives error Θ(Lu). When the throttle is active, u = x^{3/5}m^{−1/5}. The final substitution silently drops this term. It is dominated by the claimed m^{1/5}x^{2/5} only if **m ≥ x^{1/2}**.

*Counterexample.* Take f(w;z) = (L²/β)(√(‖βw/L‖² + 1) − 1), which ignores the data, so w₀ = 0 is already stationary. Set d = n, ε = 1 and Δ = L²/(βn).
- The throttle forces noise of norm about 2Lu. Gradient descent then settles where ∇F cancels that noise, so the output gradient is Ω(Lu) = Ω(L·n^{−1/10}).
- The theorem claims Õ(L·n^{−2/5}).

Simulation of Algorithm 1 with its stated parameters (L = β = 1, δ = 10⁻⁵):

| n = d | E‖∇F(ŵ)‖ | Claimed bound, constant 1 | Ratio |
|---|---|---|---|
| 10⁵ | 0.161 | 0.0465 | 3.5 |
| 10⁶ | 0.156 | 0.0153 | 10 |
| 10⁷ | 0.158 | 0.0051 | 31 |

*Repair.* Set √ρ′ = min{√ρ, max(m^{1/5}x^{2/5}, x^{1/2})} and add **L(√d/n)^{1/2}** to the bound. I checked every case with this choice. For fixed L, β, Δ the new term is below (√d/n)^{2/5}, so the table and corollary survive. Alternatively, assume βΔ/L² ≥ (√d/n)^{1/2}.

### F2. Proposition 7 is false as stated
- **Wrong probability.** On the well (ε₀/2)w², the minimizer of F_S + bw lies in [−r/2, r/2] only if |b| ≤ ε₀r/2 ≤ L/(2n), not |b| ≤ L/2. With n = 100 and σ = 0.2L, the paper claims 0.988; the true value is 0.010.
- **"Arbitrarily large σ" is impossible.** If |b| > L, the objective is unbounded below under both datasets and no minimizer exists. So the distinguishing advantage is at most Pr[|b| ≤ L], which tends to 0 as σ/L → ∞.
- **Lipschitz constant.** The replacement sample is 2L-Lipschitz, not L-Lipschitz.

What the construction does show is a violation for δ below about ε₀r/(σ√(2π)), which still rules out pure DP.

*Repair.* Keep the weak quadratic with ε₀ ≪ β/n on a wide interval, and let the changed sample contribute (βs²/n)·cos(w/s), with s ≤ L/β. Its convex envelope touches only near isolated points, so the two argmin laws separate. I measured total variation 0.60, 0.90 and 0.98 at ε₀n/β = 0.5, 0.1 and 0.02. This gives δ = 1 − o(1) for ε₀L/β ≪ σ ≪ L.

### F3. Theorem 3(2) does have a log on √(d/n)
The text claims "no log R overhead in the √(d/n) term". When ε > √(d/n), the mechanism runs at ε′ = √(d/n), and its error is (Ld/(ε′n))·log(·) = L√(d/n)·log(e + mn/d). The second displayed term has ε in the denominator and does not absorb this. At d = ε = m = 1 the proof's bound exceeds the stated one by a factor that grows like log n.

*Repair.* Choosing ε′ = √(d·ℓ/n), with ℓ the log factor, gives L√(dℓ/n). The Θ̃ claims are unaffected.

### F4. The iteration count is not O(n)
With full budget (Theorem 2), T ≍ m^{1/3}(√ρ·n/√d)^{4/3}. At d = m = ε = 1, T/n is 4.7 at n = 10⁶ and 102 at n = 10¹⁰. Large m also breaks the claim in Theorem 1. State a polynomial bound, about n², and output w₀ when the bound is vacuous.

## Gaps

**G1. Proposition 6.** Part 1 rests on a trace heuristic plus single-seed runs. There is no theorem about the noisy trajectory. I reran it with more seeds, K up to 400, and d from K to 4K. The last iterate reached 0.16–0.34α, so the claim is plausible. However:
- `verify.py` reports the **best** iterate, which is a non-private choice. The average iterate is only 0.9–1.2α.
- The code uses λ = 1/K and α = 1/√K, while the text uses 1/(12K) and 1/√(12K). "β = 1" is really about 130 in the code's units.
- Part 3 shows that one *analysis* of one algorithm stalls at 1/2. "Forcing error ≥ Ω" is not established.

Relabel parts 1 and 3 as observations, and compare with the oracle-barrier discussion in Arora et al., Appendix B.2.

**G2. Theorem 2 moment bound.** "Finite sum of bounded gradients plus noise of polynomial variance" does not suffice, because the noise is multiplicative in ‖w_{s+1} − w_s‖. The claim is true:
- The step-size rule gives η²c₂²d ≤ 1/(4q).
- Hence E‖v_s‖² ≤ 2L² + 2σ₁²d + ½·max_{j<s} E‖v_j‖².
- So E‖v_s‖² ≤ 4(L² + σ₁²d) for all s, and E‖w_t‖² ≤ η²T²·4(L² + σ₁²d).

Include this.

**G3. Pure-DP lower bound.** "Standard quadratic packing gives the general bound" is not a proof. Use the same funnel with L′ = min(L, √(βΔ)) and p ≤ 1/32; then the packing ratio is at least 1/p and the argument goes through. Also, the proof discards log M ≥ d·log(Δβ/(4αL)). Keeping it gives Ω((Ld/(εn))·log(βΔεn/(L²d))) when βΔ ≳ L². That matches Theorem 3(1) **up to constants**, which is stronger than what is claimed. For βΔ ≪ L² the bounds still differ by a factor √(βΔ)/L, so "matching" needs that restriction.

## Novelty

### N1. Missing citation: Lowy–Ullman–Wright, ICML 2024 (arXiv 2402.11173)
They warm-start DP-SPIDER with an exponential mechanism on the loss value. With a known bound D on the location of an approximate minimizer:
- **ERM (Cor. 4.3):** (ε,δ)-DP rate √d/(εn)·d^{1/6} = d^{2/3}/(εn), better than the 2/3 rate whenever d < εn. This also beats Theorem 3's d/(εn) for every d > 1.
- **Population (Cor. 7.1, Hessian-Lipschitz):** they state optimality, Õ(1/√n), for constant d and ε. At ε = 1 their rate is about d^{1/6}/√n, better than Theorem 3's √(d/n).

Consequences for `SOLUTION.md`:
- The "prior best" entries for ERM and for d = O(1) are incomplete.
- The "refutation" of a universal 2/3 or 1/2 lower bound was already implied in the bounded-D setting.
- "Such a lower bound requires d ≳ √(εn)" is true only in the Δ-only setting. With bounded D the threshold is d ≳ εn.

In fairness, the submission assumes only F(w₀) − F* ≤ Δ, with no D and no Hessian-Lipschitzness, and Theorem 3 is pure DP. I checked heuristically whether adding quadratic regularization to their method covers this setting. It gives √d/(εn)^{3/4} for ERM and d^{1/8}n^{−3/8} for SCO at ε = 1. Neither beats the minimum of the existing rates, so the submission's Δ-only results are not subsumed.

### N2. Result by result

| Result | Assessment |
|---|---|
| Thm 1, 2/3 privacy exponent for **population** stationarity | **Appears new.** Arora et al. (ICML 2023) have n^{−1/3} + (√d/(εn))^{1/2}. Papers from 2025 (2410.07502) and February 2026 (2602.01339) still treat this as best known. The gain is in the privacy-dominated regime. |
| 2/3 exponent for **ERM** without Hessian-Lipschitzness | **Known:** Arora et al.; Tran–Cutkosky (2022); Murata–Suzuki (DIFF2, 2023). |
| Lemma 1A | **Modest.** DP-to-gradient generalization was used by Zhou et al. (2006.13501), with a dimension-dependent √(dε)-type term. The dimension-free version combines standard tools but looks useful, and I did not find it stated. |
| Lemma 1B | **Appears new**, a neat technical device. |
| Thm 2 | **Incremental.** It is Arora et al.'s ERM rate plus uniform convergence of gradients (Mei et al.; Foster–Sekhari–Sridharan; Wang–Xu 2019). Arora et al. use the same recipe for GLMs. Removing the bounded domain is the new part. |
| Thm 3 | **Appears new** in the Δ-only, pure-DP setting. Scoring by gradient norm, so that sensitivity is independent of R, is the right idea. |
| Props 4, 5 | Simple observations, useful as remarks. |

The literature search covered arXiv listings and web search up to December 2026. It cannot rule out an unindexed result.

## `verify.py`
It fails on the system Python because `numpy` is missing, and exits 0 once `numpy` is installed. All printed numbers match §6. It does not support "all theoretical claims were verified":
- **Part 3** only evaluates exponent formulas at L = β = Δ = 1, so it cannot see F1.
- **Part 4** uses K = q = 4, not Algorithm 1's parameters. It tests Lemma 1A against the loose 2√2 constant. The observed gap (0.03) does not move with ρ′, and the bound is 13 to 42 times larger.
- Nothing tests Theorem 2, Theorem 3's mechanism, or Proposition 7.

## Required changes
1. Correct Theorem 1 (F1), Proposition 7 (F2), Theorem 3(2) (F3) and the iteration count (F4).
2. Cite Lowy–Ullman–Wright and Zhou et al., rewrite the "prior best" columns, and state the Δ-only versus bounded-D distinction up front.
3. Demote Proposition 6(1) and 6(3) to observations, or prove them.
4. Add the proofs in G2 and G3.
5. Remove draft text such as "(Even using the conservative bound … !)", and use one constant for Lemma 1A throughout.

With these changes I would expect to support acceptance as a solid partial result.

## Sources
- [Arora et al., 2206.00846](https://arxiv.org/abs/2206.00846)
- [Lowy, Ullman, Wright, 2402.11173](https://arxiv.org/abs/2402.11173)
- [Zhou et al., 2006.13501](https://arxiv.org/abs/2006.13501)
- [Liu et al., 2302.09699](https://arxiv.org/abs/2302.09699)
- [Liu, Talwar, 2410.07502](https://arxiv.org/abs/2410.07502)
- [Tao et al., 2505.15647](https://arxiv.org/abs/2505.15647)
- [Xu et al., 2602.01339](https://arxiv.org/abs/2602.01339)
- [Bassily, Guzmán, Menart, 2107.05585](https://arxiv.org/abs/2107.05585)
