# Referee report: Open Problem #21 (sparse PCA, computational–statistical privacy tradeoffs)

Reviewed: `SOLUTION.md` and `verify.py`, both as of 2026-12-15.

## Verdict: MINOR REVISION (with mandatory corrections)

The two headline algorithmic results are correct. I re-derived Theorems 1 and 2 line by line and found no error in either privacy proof and only cosmetic errors in the utility proofs.

The paper cannot be released as written, for four reasons:

1. One step in the proof of Theorem 3(a) is false. The theorem survives with a one-line repair (M1).
2. Corollary 2.2 does not follow from the paper it cites when θ → 0. I give a replacement proof (M2).
3. The "remaining open window" in Table 1 and Frontier A is computed incorrectly (M3).
4. The closest prior work, COLT 2026 (arXiv 2606.21951), contains a poly-time DP algorithm for this same estimation problem. The paper cites it only for its lower bounds (M4).

None of these affects the correctness of Theorems 1 or 2.

## Soundness table

| Result | Status | Comment |
|---|---|---|
| Thm 1, privacy | **Holds** | Sensitivity ≤ B/n on all datasets; 1.2B/(nε) is the right Laplace scale |
| Thm 1, accuracy | **Holds after a trivial fix** | `log(1/θ)` must be `log(e/θ)`; false as stated at θ = 1 (m1) |
| Thm 1, "exact threshold" | **Holds up to logs for pure DP** | Not tight "for any β" in the (ε,δ) column (m2) |
| Thm 2, privacy | **Holds** | No cross-round leakage; the zCDP constants check |
| Thm 2, utility | **Holds** | Covers arbitrary non-flat v; failure-probability bookkeeping needs a fix (m3) |
| Cor 2.1 (pure DP, s^{3/2}) | **Holds** | Sketch only; one constant is off by 2 (m4) |
| Cor 2.2 (s > √d) | **Gap, repairable** | Cited theorem does not give d/θ² + d/(θε) for small θ (M2) |
| Thm 3(a), (ε,δ) bound | **Gap, repairable** | Wrong truncation level T; proof covers only α < 1/(16π) (M1) |
| Thm 3(a), pure-DP bound | **Holds** | Standard packing and DP Fano; TV constant off by √2 |
| Thm 3(b), detection | **Holds** | Same argument as Thm 1 |
| Thm 3(b), estimation | **Plausible, not proved** | No proof is given; the tournament must be normalized (m5) |
| Thm 3(c) | **Holds by citation** | Conditional (planted clique) or restricted to low-degree tests |
| Table 1 row for √d < s, and Frontier A | **False as stated** | The correct open window is wider (M3) |

## Theorem 1: audit

**SDP form.** The objective is concave. The epigraph form with t_i ≤ B and t_i ≤ ⟨X̃_iX̃_iᵀ, M⟩, plus a linear encoding of ‖M‖₁ ≤ s, is a valid SDP of size O(d² + n). The stated interior ball of radius 1/(2d) exists within the trace-one slice for s ≥ 2. At s = 1 the set K₁ contains only diagonal matrices and has no such interior, so treat s = 1 separately as an LP.

**Sensitivity.** For each fixed M ⪰ 0, changing one row changes the objective by at most B/n, because each term lies in [0, B]. A maximum of functions that are uniformly B/n-close is itself B/n-close. Adding twice the solver tolerance gives exactly 1.2B/n. With an interior-point solver and adversarial rows, the largest ratio to B/n I observed was 1.0000, so the bound is also attained.

**H₀: is there a hidden s² log(1/β) term? No.** This was the main risk and the proof handles it correctly. Only the expectation of the untruncated SDP value is bounded through s‖Σ̂ − I‖_∞ or ‖Σ̂ − I‖_op. The deviation is then controlled by McDiarmid applied to the truncated statistic, whose differences are B/n independent of s and d. This gives B√(log(3/β)/(2n)), which is the claimed log²(·)·log(1/β)/θ² term.

**H₁ truncation bias.** I re-derived E[(Z² − B)₊] ≤ 2σ²e^{−B/(2σ²)} = θ/8 for the stated B. The loss is θ/8, better than the θ/4 needed. The remaining budget is 3θ/8 for Hoeffding, Laplace and solver error, which suffices. The total failure probability is 5β/8.

**Privacy lower bound.** With known v, TV = Θ(θ), and group privacy with a coupling gives Ω(log(1/β)/(θε)) for pure DP. This matches.

## Theorem 2: audit

**Anchor step.** The per-coordinate sensitivity is B₀/m and the Gumbel scale 2B₀/(mε) is correct for pure ε-DP. Error θ/(4s) on each side gives v²_{j*} ≥ 1/(2s), using n ≳ s²log(d/β)/θ² + s·log(nd/β)·log(d/β)/(θε).

**Privacy of the rounds.**
- The clipped products give sensitivity 2B_t/m_t in each coordinate.
- Peeling costs ε²/(32 log(1/δ)) zCDP and the Gaussian step costs the same, for a total of ε²/(16 log(1/δ)).
- Conversion gives at most ε²/(16 ln 2) + ε/2 < 0.6ε.
- The partition is by index and fixed in advance. A changed record touches one batch, and later batches see it only through that batch's private output. Adaptive parallel composition is therefore valid, with no hidden leakage.
- k_t and B_t depend only on public quantities.

**Induction for arbitrary v.**
- The swapping inequality is correct.
- ‖v_{S*_t}‖₂ ≥ √(k_t/s) holds for every s-sparse unit vector, because the top k_t squares average at least 1/s. Coordinates just below threshold cost only 2√k_t·τ_t/(θγ_t) in ℓ₂, which is already counted.
- √k_t/γ_t ≤ 4√s holds in both cases.
- The doubling constant is (5/7)(3/4) = 15/28 > 1/2, and ½√(8·4^t/s) equals 2^{t+1}/√(2s) exactly.
- The batch sizes satisfy both the decaying and the flat statistical requirement. For the flat part, 4^{−t} ≥ 2/s for t ≤ T−1, so no extra log s appears in the statistical term.

**Final round.** The bounds on missed mass, on ‖ẽ‖, and the sine inequality are all correct.

**Independent simulation.** I wrote a separate sufficient-statistic simulation of Algorithm 2 with its exact schedule and constants. It used d = 20,000, θ = ε = 0.5, δ = 10⁻⁶, s ∈ {1, 3, 8, 64, 512, 1024}, and six shapes of v: flat, j^{−1/2}, j^{−1}, geometric, spike-plus-flat and two-level.
- Once n passed a constant multiple of the stated bound, there were 0 invariant violations in 20 runs for every shape and every s.
- Below that multiple the method fails outright. Flat and two-level vectors were the worst cases and decaying ones were easier.
- The hidden constant is large. At s = 64 I needed between 3·10⁸ and 1.5·10⁹ samples.

## Mandatory corrections

### M1. Theorem 3(a): the truncation step in the (ε,δ) score attack is false as written

The proof sets T = C₂·θα/√(1+θ)·log(1/δ) and treats A′_i as sub-exponential at scale θα/√(1+θ). That scale is not available. Only E‖û − u‖² ≤ 4α² is assumed, while ‖û − u‖ can be of order 1.

**Counterexample to the step.** Let ‖û − u‖ ≈ 1 with probability α² and be O(α) otherwise. When α log(1/δ) ≪ 1, Pr[|A′_i| > T] ≈ α². The claimed tail term is then √(θ²s·α²) = θα√s, which is not O(εθα).

I evaluated this at s = 50, ε = θ = 1 with δ set to the paper's condition (c₀ = 10⁻³). The tail term divided by εα was 6.6, 10.5 and 11.4 for α = 10⁻², 10⁻³ and 10⁻⁴. It needs to be a small constant.

**Repair.** Take T = C·θ/√(1+θ)·log(1/δ), without α. Since ‖w‖ ≤ √2 always, the conditional tail is at most 4δ^c with c as large as desired. Then:
- 2δT ≤ c·εθα/√(1+θ) needs δ log(1/δ) ≲ εα.
- The Cauchy–Schwarz tail needs sδ ≲ ε²α².

Both follow from the paper's hypothesis δ ≤ c₀ε²α²/(s log²(s/(εα))). In the same numerical test the tail ratio falls below 0.004. The stated bound survives unchanged.

**Other points in the same proof:**
- **Range of α.** The theorem claims α ∈ (0, 1/4), but the prior needs 8πα ≤ 1/2, that is α ≤ 1/(16π) ≈ 0.0199. A lower bound for smaller α does not imply one for larger α. Restate for α ≤ α₀, a universal constant.
- **Missing tail.** The inequality for E[A_i] also needs the term E[|A′_i|·1{|A′_i| > T}]. It is bounded the same way.
- **θ > 1.** E[A_i²] ≤ C₁θ²s/(1+θ) does not follow from bounding by ‖X_{S∪{1}}‖. Project X orthogonally to v first, which is allowed since w ⊥ v.
- **Risk notion.** Theorem 2 is a high-probability guarantee and Theorem 3 bounds expected risk. State the conversion (β ≤ α²).

### M2. Corollary 2.2 does not follow from the cited theorem

The cited paper is DP-PCA by Liu, Kong, **Jain** and Oh (NeurIPS 2022), not "Liu–Kong–Kakade–Oh". Its Theorem 5.1 requires n ≳ **e^{κ²}** + … with κ = λ₁/(λ₁−λ₂) = (1+θ)/θ, an additive e^{Θ(1/θ²)}. Its own remark removes the exponential at the cost of an error term of order κ⁴d²log(1/δ)/(εn)², which means n ≳ d/(θ²ε) at constant accuracy. Neither gives d/θ² + d/(θε) uniformly over θ ∈ (0, 1]. The cited theorem also assumes ε < 0.9 and δ ≤ 1/n.

**Replacement proof, using the paper's own identity-subtraction idea.**
1. Start from a uniformly random unit vector w₀, so γ₀ ≳ 1/√d with constant probability.
2. Run R = O(log d) rounds on disjoint batches of size m, each computing u = (1/m)Σ clip(X_i)·clip(⟨X_i, w⟩) − w + g. The row norm is clipped at O(√(d + log(n/β))), the scalar at O(√log), and g is Gaussian with per-coordinate scale σ = Õ(√d/(mε)).
3. The signal is θγ_t·v. Since w_t is independent of the fresh batch, the error along v is Õ(1/√m + σ) and its total norm is Õ(√(d/m) + σ√d).
4. If m ≥ C̃(d/θ² + d/(θε)), the error along v is at most θ/(8√d) ≤ θγ_t/8 and the norm is at most θ/8. So γ_t grows by a constant factor per round until it is a constant.

This is (ε,δ)-DP by parallel composition. It proves the corollary for constant β and all θ ∈ (0, 1]. Smaller β needs a separate boosting step.

In simulation, n*·θε/d stayed between 4,600 and 7,400 for d from 250 to 16,000 and θ ∈ {0.1, 1}. That is consistent with d/(θε) up to logs.

### M3. The open window for √d < s ≤ d is wrong (Table 1 and Frontier A)

The paper says the gap is open only for d/s² ≪ ε/θ ≪ s/d. At constant α, compare the upper bound min(s²/θ², d/θ² + d/(θε)) with the target d/θ² + s/(θε):
- s²/θ² exceeds the target exactly when ε/θ ≫ 1/s (given s ≫ √d).
- d/(θε) exceeds the target exactly when ε/θ ≪ 1 (given s ≪ d).

The open window is therefore **1/s ≪ ε/θ ≪ 1** for every √d ≪ s ≪ d.

**Counterexample to the paper's window.** Take s = d^{0.6}, θ = 1, ε = d^{−0.4}. The upper bound is d^{1.2} and the target is d, so the gap is d^{0.2}. The paper's window (d^{−0.2}, d^{−0.4}) is empty here, which wrongly implies no gap. It is empty for every s ≤ d^{2/3}. The paper's own example, s = d^{2/3} and ε = d^{−1/3}, sits at the degenerate endpoint. Its d^{1/3} gap is correct.

### M4. Missing and misdescribed prior work

**Kumar, Pandey, Sarkar, Tian, "On the Curse of Dimensionality in Private Sparse Covariance Estimation and PCA" (COLT 2026, arXiv 2606.21951).** The paper cites this as [KPST26] only for "statistical poly(d)". In fact:
- **Theorem 3** is a poly-time (ε,δ)-DP algorithm for k-sparse leading eigenvectors, with n = Õ((σ⁴/λ₁²)·k⁴/(γ²Δε³)). I + θvvᵀ is an instance of its Model 2 with γ = θ/(1+θ) and Δ = α². This gives Õ(s⁴/(θ²α²ε³)) for exactly the problem in Theorem 2. It belongs in the "Before" column of Table 1.
- **Theorem 7** is an exponential-time algorithm with privacy term k²/(εγΔ). Theorem 3(b) should be compared with it.
- **Theorem 6** gives Ω(d/ε) for dense PCA under approximate DP at constant accuracy and gap. Applied on a known support of size s, it already gives Ω(s/ε) there. What Theorem 3(a) adds is the dependence on θ and α.
- The poly(d) lower bound for PCA is for **pure** DP. The approximate-DP version holds only in a √d-sub-Gaussian parametrization. The last row of Table 1 lists it under (ε,δ)-DP.

GSPPM improves substantially on Theorem 3 there (s² + s/ε against s⁴/ε³ at constant θ, α), though that theorem covers a broader model. The omission hurts presentation more than novelty.

**Also cite:**
- Cai, Wang, Zhang, "Score Attack" (arXiv 2303.07152), the source of the technique in Theorem 3(a).
- Cai, Xia, Zha (arXiv 2401.03820), optimal DP PCA in the spiked model.
- Ge, Wang, Wang, Liu (AISTATS 2018), earlier private sparse PCA.
- Yuan and Zhang, truncated power method, which already uses the largest-diagonal initialization. Also Kumar et al. (arXiv 2603.02607), who analyze truncated power iteration from coordinate initializations.

The "naive DP diagonal thresholding" baseline at s^{3/2}/(θε) has no citation. Label it as the authors' own baseline.

## Minor corrections

- **m1 (Thm 1 statement).** At θ = 1, log(1/θ) = 0, so the stated bound has no dependence on β or ε and is false. Replace log(1/θ) with log(e/θ) throughout, including the robustness remark.
- **m2 (Table 1, detection row).** The statistical column omits log(1/β)/θ², which is necessary even with v known. The log(1/β)/(θε) term is also not tight for (ε,δ)-DP at all β: bounded Laplace noise on the same statistic gives log(min(1/β, 1/δ))/(θε). Restrict the "any β" claim to pure DP.
- **m3 (Thm 2 bookkeeping).** The induction claims failure at most (t+1)β/(3(T+2)), but Step 0 alone uses 3β/20 and each round uses 4β/(10(T+2)). The total is below 0.55β, so the theorem is fine and only the stated invariant needs changing.
- **m4 (constants).** In Cor 2.1 the pure peeling error is 8B_t k_t log(·)/(m_tε), not 4B_t k_t log(·)/(m_tε). In Thm 3 the TV bound is θ sin∠/(2√(1+θ)). Both are harmless.
- **m5 (Thm 3(b) estimation).** Sensitivity O(α√(1+θ)) holds only for pairs at distance O(α). The argument works if each pairwise statistic is divided by ‖u − w‖ and the score is a minimum over w. Write this out, and limit the claim to θ ≤ 1 unless large θ is checked.
- **m6 (Thm 1, H₀).** There are four error terms (expectation, McDiarmid, Laplace, solver), not three. Use θ/10 each to keep the strict inequality.
- **m7 (wording).** "Exact" should read "up to polylogarithmic factors". "Gap closed" is conditional on planted clique or limited to low-degree tests. The Cor 2.1 comparison with s²/(θε) should state the α dependence of the baseline.

## `verify.py`

It runs and exits 0 under `uv run --with numpy --with scipy` (32 s), and the reported numbers reproduce. It is weaker evidence than Section 7 suggests:

- **2d is mostly outside the theorem's regime.** At d = 10,000 the tightness claim covers s ≤ 100. GSPPM beats the naive baseline only at s = 256 and 1024. At s = 4, 16 and 64 it needs 1.4 to 2.6 times **more** samples under (ε,δ)-DP. Over s = 4 to 64 the slopes are 1.17 and 1.39, not 0.991 and 1.330. The asymptotic claim is proved, but this table does not demonstrate it where it is claimed.
- **2d does not simulate Algorithm 2.** It uses equal batches rather than the stated schedule, and only flat v. The agreement of 0.991 with 1.000 is partly luck, since the theory has an extra log s.
- **1c does not run Algorithm 1.** It uses the midpoint of the empirical means as its threshold instead of 1 + θ/2, uses scale B rather than 1.2B, and skips radial clipping. I ran the stated threshold and noise scale with an interior-point solver (d = 15, s = 3, n = 2500, θ = 0.8) and saw 0 errors in 20 trials under each hypothesis. My run also omitted radial clipping.
- **1b** allows an additive tolerance of 0.01, about 8% of B/n, with an unconverged first-order solver.
- **3c** is described as a "sharp" transition at 3,600, but the degree-12 norm is still 0.17 at n = 6,000 and passes 1 only near 10⁴.
- **Not tested:** the tail step in Thm 3(a), Thm 3(b) estimation, Cor 2.2 and the open window. Most of the substantive errors are there.

## Novelty

Based on web searches and on reading the key theorems of 2606.21951 and 2205.13709. A negative search is not proof of novelty.

- **Theorem 1: appears new.** I found no prior private detector for sparse PCA at this rate and no use of the capped SDP objective for privacy. The technique is short: a capped concave objective plus McDiarmid. Its value is the clean conclusion that pure DP adds no computational gap for detection.
- **Theorem 2: appears new, and is the strongest contribution.** Every ingredient is known (largest-diagonal start, truncated power iteration, peeling, sample splitting). The growing-support schedule that cancels the √s loss appears to be new in the private setting. It improves on the COLT 2026 bound.
- **Theorem 3(a): incremental.** It applies the score attack to a spherical parametrization. The θ, α and ε dependence seems new for approximate DP at this range of δ.
- **Corollaries 2.1 and 2.2: modest** extensions of Theorem 2.
- **Other requested comparisons.** Georgiev–Hopkins treats sparse mean estimation, not PCA. Cai–Wang–Zhang covers sparse mean and regression. For d'Orsi–Novikov–McKelvie (2026) I found only a paper on pure-DP covariance release in Schatten norms (arXiv 2612.11336), which does not overlap. I found no sparse-PCA result in Hopkins–Kamath–Majid–Narayanan, but I did not read that paper in full.

**Not audited:** the Table 1 rows on sparse mean, heavy-tailed mean and linear regression, beyond a plausibility check, and any claim attributed to a "prior thread".

## Conditions for acceptance

1. Fix T and the α range in Theorem 3(a) (M1).
2. Replace the proof of Corollary 2.2 and correct the citation (M2).
3. Correct the open window in Table 1 and Frontier A (M3).
4. Add the COLT 2026 upper bound to Table 1 and cite the works in M4.
5. Replace log(1/θ) with log(e/θ) in Theorem 1 (m1), and narrow the "any β" claim (m2).
