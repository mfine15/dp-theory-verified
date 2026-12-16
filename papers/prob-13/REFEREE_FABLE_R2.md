# Round-2 referee report: Open Problem #13, non-convex DP-SCO (stationary points)

Files reviewed: `SOLUTION.md` (sha256 `f653616c…`) and `verify.py` (sha256 `b370ffe1…`). Neither was modified.

## Verdict: MINOR REVISION

**Every theorem, lemma and numbered proposition proof I checked is now correct.** All four Round-1 errors (F1–F4) are fixed, and the gaps G1–G3 are closed apart from one omitted calculation, supplied in M5. I found no privacy leak and no false theorem.

What remains needs text edits only, with no new mathematics:

1. **The "refutation of universal lower bounds" is stated for SCO, where it is false in part of the claimed range** (M1). It is correct for ERM.
2. **The remaining open gap is understated** (M2).
3. **Four bibliography entries have wrong titles, and one of those also has wrong authors.** Two more have smaller errors (M3).
4. Three small repairs: a missing hypothesis in Proposition 6, an omitted ERM calculation, and a miscounted grid (M4–M6).

M1 and M3 must be fixed before this is circulated. I do not need to see another full round.

## Round-1 defects

| Item | Status | Comment |
|---|---|---|
| F1, Theorem 1 at small βΔ/L² | **Resolved** | Floor x^{1/2} and the extra term are correct in all three branches. |
| F2, Proposition 7 | **Resolved** | New construction and proof are correct. |
| F3, log in Theorem 3(2) | **Resolved** | ε′ = √(dℓ₀/n) works; the constant 21 checks. |
| F4, iteration count | **Resolved** | T < 4ρ′n²/d is proved and holds numerically. |
| G1, old Prop. 6(1,3) | **Resolved** | Now an observation and a remark; last iterate reported. |
| G2, Theorem 2 moments | **Resolved** | Second- and fourth-moment proofs are complete. |
| G3, pure-DP lower bound | **Resolved, one step omitted** | ERM choice of k is asserted, not shown (M5). |
| N1, missing citations | **Mostly resolved** | Lowy–Ullman–Wright rates are quoted correctly. See M1, M3. |
| Lemma 1A constant, Prop. 4 radius, draft prose | **Resolved** | |
| `verify.py` | **Resolved** | Standard library only, exit code 0, printed numbers match §6. See M6. |

## Audit of the new proofs

### Theorem 1
- **Early exit.** If u ≥ 1 then L ≤ Lu. If mu² ≥ 1 then L ≤ L(mu²)^{1/3} = Lm^{1/3}u^{2/3}. The output is data-independent, and the test uses only public parameters.
- **Iteration count.** K < 2/u² and q ≤ 1/(u√K) + 1 give T < (√2 + 2)/u² < 4/u².
- **Descent.** With η = 1/(4βqu√K), the three positive coefficients are each at most 1/(8η), against −1/(2η). The sum is at most −1/(8η).
- **Branches.** At √ρ′ = m^{1/5}x^{2/5}, the condition m ≥ x^{1/2} gives u ≤ x^{1/2}. At √ρ′ = x^{1/2}, the condition m < x^{1/2} gives m^{1/3}u^{2/3} < x^{1/2}.
- **Privacy.** The inner steps cost K(q−1) · ρ′/(2K(q−1)) and the epoch starts cost ρ′/2, for a total of ρ′.

On 400,000 random (m, x, ρ) over 30 orders of magnitude in m, there were no violations of the T or η bounds. The explicit constant, leaving out the 1/√n terms, never exceeded 8.4.

**F1 simulation.** The "new ratio" column climbs (0.51, 0.86, 1.19, 1.45), so the printed table alone does not show that it is bounded. I extended it:

| n = d | 10⁷ | 10⁸ | 10⁹ | 10¹⁰ | 10¹¹ | 10¹² |
|---|---|---|---|---|---|---|
| Ratio to bound | 1.45 | 1.64 | 1.77 | 1.85 | 1.91 | 1.94 |
| E‖∇F‖ / √x | 1.87 | 1.93 | 1.96 | 1.98 | 1.99 | 1.99 |

It levels off at 2, which is the predicted 2Lu = 2L√x. The theorem is right. The text should say "tends to 2" rather than "bounded ratio ≤ 1.45".

### Theorem 2
- **Identity.** η²c₂²d = (q−1)/(4q²) is exact.
- **Induction.** The noise increments are martingale differences, so E‖v_s‖² ≤ 2A + 2s·(1/4q)·4A ≤ 4A with A = L² + σ₁²d. This closes for every s ≤ q − 1.
- **Radius.** σ₁²d = 4KL²u² < 8L² and ηT = √K/(4βu) give βR₀√n/L < 3n^{5/2}, as stated.
- **Fourth moment.** The tail integral gives 4σ⁴(ℓ² + 2ℓ + 2) with ℓ = ln|N_γ|, which is below the claimed 12σ⁴(ℓ + 1)².
- **Peeling.** Shell probabilities are at most 4^{−(j−1)}, and both dyadic sums converge with the growing log. |Y(w,S)| ≤ Z_{‖w‖} holds by integrating along the segment.

### Theorem 3
- **Part (2).** 1 + aℓ₀/8 ≤ ℓ₀(e + a) gives the 2ℓ₀ bound, and 1 + 4·5 = 21.
- **Part (3), SCO.** The coupling and conditional group privacy are correct. Both branches of the choice of p check by hand. If p < 1/8 then z > ln 2, and √(4+z)·ln(4+z) ≤ 8z holds there. If p = 1/8, the bound ỹ ≤ 4 ln(4A) follows because 4 + 4A ln(4A) < 16A².
- **Part (3), ERM.** True, but see M5.
- **Le Cam step.** The two near-stationary sets are disjoint. The true separation is about twice what is claimed.
- **Tightness.** The log comparison is valid for βΔ ≥ L² and εn ≥ d, so "up to universal constants" is justified for pure-DP ERM.

In 400,000 random parameter settings the SCO and ERM packing inequalities never failed. The smallest slack factors were 1.77 and 1.04.

### Proposition 7
- **Losses.** f₀ is C¹, the slope is at most 3L/4, and the curvature is at most η₀ + β/2 ≤ β.
- **Step 1.** The convex weights average the two troughs exactly to w, so b cancels for **every** b. The identity α₊δ₊² + α₋δ₋² = π² − θ² is right, and the result is φ ≤ π³κ. Both troughs stay inside the quadratic region because of the 2πs margin in E.
- **Step 2.** The bad fraction π²κ and the unimodal period sum are right, and η₀ ≤ β/(4π) gives the needed containment.
- **Conclusion.** Pr_{S′}[E] = 0 and Pr_S[E] > 0 rules out pure DP for every finite σ. The δ = 1 − o(1) claim for σ ≪ L also follows, and the remark on σ ≫ L is correct.

Independent checks: I computed the lower convex envelope of F_{S′}, which covers all b at once. Its largest contact distance was 0.03–0.12, against bounds of 0.12–0.62. The exact Gaussian integral for Pr_S[E] was never below the stated lower bound for σ/L from 10⁻³ to 5.

### Propositions 4–6 and §4.3
Propositions 4 and 5 are correct. The calculation in Proposition 6 is correct, but a hypothesis is missing (M4). Observation 1 and Remark 1 are now labelled honestly.

## Required changes

### M1. The lower-bound refutation is wrong for SCO as stated
My Round-1 report missed this. "Consequence of Theorem 3" compares d/(εn) with (√d/(εn))^{2/3}. That comparison is for **ERM**. The SCO rate also has a √(d/n) term, which the argument ignores.

*Example.* At d = ε = 1:
- the SCO rate is Θ̃(1/√n);
- (√d/(εn))^{1/2} = 1/√n and (√d/(εn))^{2/3} = n^{−2/3};
- so both "refuted" lower bounds are **true** there, although d ≪ √(εn).

In exponent space, about half of the region d ≪ √(εn) does not refute the 2/3 bound for SCO, and about a fifth does not refute the 1/2 bound.

The narrower claim, that neither bound holds uniformly over all (n, d, ε), is correct for SCO too. For example, take d = 1 and ε = n^{−1/2}. What fails is "any such lower bound must require d ≳ √(εn)" and "for d ≪ √(εn)".

*Fix.* State the d ≪ √(εn) claim for DP-ERM. For SCO, add the following conditions, up to logs:
- 2/3 exponent: ε ≪ (nd)^{−1/4};
- 1/2 exponent: ε ≪ d^{−1/2}.

Three places need it:
- the "Consequence of Theorem 3" paragraph;
- the low-dimensional DP-SCO row of the table;
- the Lowy–Ullman–Wright DP-SCO bullet in §1, which credits the d ≪ εn refutation to Cor. 7.1. It comes from their ERM result, Cor. 4.3.

### M2. The open gap is wider than stated
The table and §5 place the open problem at d ≳ √(εn). Theorem 3 does not close the gap below that:
- **(ε,δ)-DP ERM, 1 ≪ d ≪ √(εn):** upper bound d/(εn), lower bound √d/(εn). A factor √d is open.
- **SCO, pure or approximate, d ≫ 1:** upper bound √(d/n) against 1/√n. This is also open.

What is resolved is pure-DP ERM when βΔ ≥ L², and SCO at d = O(1). Please say that, and replace "Exact open bottleneck".

### M3. Incorrect references
I checked the arXiv records. Four entries carry titles that do not belong to the cited papers:

| arXiv ID | `SOLUTION.md` says | Actual paper |
|---|---|---|
| 2410.07502 | "Private Stochastic Convex and Non-Convex Optimization" | Liu, Talwar: *Adaptive Batch Size for Privately Finding Second-Order Stationary Points* |
| 2302.09699 | Liu, Kong, Oh: "Differential Privacy and Robust Statistics in High Dimensions" | **Ganesh, Liu, Oh, Thakurta**: *Private (Stochastic) Non-Convex Optimization Revisited: Second-Order Stationary Points and Excess Risks* |
| 2505.15647 | "Non-Convex Differentially Private Stochastic Optimization" | Tao et al.: *Second-Order Convergence in Private Stochastic Non-Convex Optimization* |
| 2602.01339 | "Xu, Z.", "Differentially Private Non-Convex Stochastic Optimization" | **Difei** Xu et al.: *Finding Differentially Private Second Order Stationary Points in Stochastic Minimax Optimization* |

Also:
- **Zhou et al. (2020):** the fifth author is Arindam Banerjee, not "Wang, Y."
- **Foster, Sekhari, Sridharan:** NeurIPS **2018**, not 2019 (§1, §3.3 and §7).
- **Zhou et al.'s dimension factor.** Their Lemma 1 is coordinatewise with error of order ε, which gives √d·ε in norm, not "√(dε)". My Round-1 report made the same slip.
- 2505.15647, 2302.09699 and 2107.05585 are listed but never cited in the text.

My Round-1 source list gave only surnames and IDs for these papers, so the titles appear to have been filled in without checking. Please check every entry against its source.

### M4. Proposition 6 needs its privacy hypothesis
The proof of ρ-zCDP needs ∇F to have sensitivity 2L/n, but the statement never says that F is an empirical average or bounds the per-sample gradients. The quadratic term is not globally Lipschitz, so this does not follow from the standing assumptions. Add: "F = F_S, and ‖∇f(w;z) − ∇f(w;z′)‖ ≤ 2L for all w, z, z′."

### M5. Write out the ERM choice of k
The text says the inequality was "verified analytically" but gives no argument. With p = k/n, A ≥ 1, z = Aεn/d and p* = min(1/8, (d/(4εn))·ln(4+z)), it is enough to show εk ≤ (d/2)·ln(A/(2p)):
- **k = 1 because the floor is 0:** ε ≤ 1 < ½·ln 8 ≤ (d/2)·ln(An/2), using n ≥ 16.
- **p* < 1/8:** then z > 2 ln(4+z), so z > 4. Also εk ≤ (d/4)·ln(4+z) and A/(2p) ≥ 2z/ln(4+z). The claim reduces to √(4+z)·ln(4+z) ≤ 2z, which holds for z ≥ 4.
- **p* = 1/8:** with ỹ = εn/d, we have ỹ ≤ 2 ln(4+Aỹ), so ỹ ≤ 4 ln(4A) as in the SCO case. Hence εk ≤ εn/8 ≤ (d/2)·ln(4A).

### M6. Grid count
The Theorem 1 grid has 13 × 8 × 6 = **624** points, not "12×8×6 = 576". The number is hard-coded in the print statement and repeated in §6 and the revision notes. The T bound is asserted only at points that do not exit early, so "for all 576 points" is also inaccurate.

## Optional
- **Non-subsumption claim (§1).** The rates √d/(εn)^{3/4} and d^{1/8}n^{−3/8} are given without derivation. I rechecked them: they are the weighted geometric means (weights ¼ and ¾) of d/(εn) with (√d/(εn))^{2/3}, and of √(d/n) with n^{−1/3}. So neither can beat the existing minimum. One sentence would do. Say that this covers the quadratic-regularization reduction only.
- **Lowy–Ullman–Wright at ε = 1.** d^{1/6}/√n is the leading term of Cor. 7.1 only for d ≲ n^{6/11}. After that d^{3/7}/n^{9/14} dominates.
- **ERM row of the table.** Write Θ(min{1, ·}), since the stated rate exceeds L when d > εn.
- **Proposition 7 check in `verify.py`.** The Lipschitz test covers only |w| ≤ 10, while R_q ≥ 500, so it never reaches the region where the slope is 3L/4.
- **Notation.** u is used for the noise ratio, net points and the packing centres.

## Assessment
This is a solid partial result. The population 2/3 privacy exponent without Hessian-Lipschitzness, Lemma 1B, and the Δ-only pure-DP ERM characterization are worthwhile contributions, and their proofs now stand. The verdict label "PARTIAL RESOLUTION (Improved Upper Bounds)" is accurate. Once M1–M6 are made, I recommend acceptance.

## Limits of this review
- Proofs were checked by hand, with numerical tests as a cross-check.
- Reference checks used arXiv records for the eight arXiv-listed papers and the text of 2402.11173, 2006.13501 and 2602.01339. For Foster et al. I checked the arXiv record only. The remaining references were not looked up.
- I did not repeat the Round-1 novelty search.
