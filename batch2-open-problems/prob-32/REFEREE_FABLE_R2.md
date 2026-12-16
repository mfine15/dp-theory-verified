# Round-2 referee report: Batch-2 DP Open Problem #32

**Reviewed:** `SOLUTION.md` (sha256 `294fc50c…`) and `verify.py` (sha256 `4cd02b99…`), with `REVISION_NOTES.md` (`231c3cd7…`) and `REFEREE_FABLE.md` (`95a857e2…`). All four hashes were identical before and after this review.
**Date:** 2026-12-16. Line references (L…) are to the revised `SOLUTION.md`.

## Verdict: MINOR REVISION

All five Round-1 P0 findings are resolved, and I found no new fatal error. The new mathematics holds up: the two-stage d = 1 mechanism, Lemma 1, the three-regime risk, the (ε,δ) lower bound, the Stein argument and the LINE_ℚ proof.

Three P1 items block acceptance. None touches a pure-DP headline rate, and each has a short fix.

| # | Remaining P1 item | Where | Fix |
|---|---|---|---|
| P1-A | Brown–Hopkins–Smith is misquoted: d² instead of **d^{3/2}**. This makes the "known" approximate-DP GLM rate, the pure/approx separation threshold and the first open problem wrong | L28, 50, 287, 429, 434 | Replace the rate and re-derive the statements that depend on it |
| P1-B | Theorem 4 claims an (ε,δ)-DP upper bound on **expected** risk with no log Γ in the sample threshold. The cited tool does not give this | L33, 295, 321 | Add log(Γ+1)/ε, or use the pure-DP threshold |
| P1-C | The author list given for `2411.00775` is wrong | L31, 54, 297 | Dagan, Jordan, Yang, Zakynthinou, Zhivotovskiy |

| Result | Round-2 status |
|---|---|
| Theorem 1(1), upper bound, constant 4.063 < 5 | **Correct** |
| Theorem 1(2), lower bound, d ≥ 2 | **Correct** |
| Theorem 1(3), new two-stage d = 1 mechanism | **Correct** |
| Lemma 1, gating | **Correct** |
| Theorem 2(1), Euclidean ball | **Correct**; lower bound needs a citation (P2-4) |
| Theorem 2(2), log(ε/δ)/ε lower bound | **Correct**; the parenthetical beside it is not proved (P2-3) |
| Theorem 2(3), three regimes | **Correct**; one corner case of the proof is vacuous (P2-5) |
| Lemma 2 | **Correct** |
| Theorem 3, pure-DP GLM | **Correct after a constant fix** (P2-1); the general-parameter formula is unsupported (P2-2) |
| Theorem 4, pure DP, upper and lower | **Correct**, up to P2-6 |
| Theorem 4, (ε,δ) lower bound | **Correct**, up to P2-7 |
| Theorem 4, (ε,δ) upper bound | **Not proved at the stated threshold** (P1-B) |
| Lemma A.1, Props. A.1–A.3 | **Correct**; one utility proof is missing (P2-8) |

---

## Remaining P1 items

### P1-A. The state of the art for approximate-DP GLMs is misstated

L287 says Brown–Hopkins–Smith (`2301.12250`) gives ½Σ ⪯ Σ̂ ⪯ 2Σ "in Õ(d² polylog(1/δ)/ε) samples". That is their **Frobenius-norm** rate. The preconditioner needs only a constant-factor **spectral** approximation, and for that the paper proves much more:

- Abstract: "With n ≳ d^{3/2} samples, our estimate is accurate in spectral norm. This is the first such algorithm using n = o(d²) samples."
- Theorem 4 (informal) and Theorem 43 (Gaussian data): spectral error √(d/n) + d^{3/2}√log(1/δ)/(εn), once n ≳ d·log(1/δ)/ε.

So preconditioning costs about d + (d^{3/2}√log(1/δ) + d·log(1/δ))/ε. What has to change:

- **L287, "Known (κ-free, quadratic in d)"** is not the best consequence of the cited paper.
- **L287, separation threshold.** Approximate DP already wins once log κ ≫ √(d·log(1/δ)) + log(1/δ), not only when κ ≫ exp(d·polylog(1/δ)).
- **L28, the summary-table row (L429) and open frontier 1 (L434)** all use d² as the barrier. The open question is the gap between d^{3/2} and d.
- **L50**, the literature entry, makes the same error.

The same sentence says the pipeline works "for any regular canonical GLM". Cai–Wang–Zhang (`2011.03900`) assume ‖ψ′‖_∞ < c₁ (G1) and ‖x‖₂ < σ_x√d almost surely (D1). The paper's own regularity conditions imply neither: G1 fails for the Gaussian GLM. Restrict the claim to bounded ψ′, such as logistic regression, and mention truncation for D1. The combined rate is also not a theorem in either source, so present it as a composition with a short proof.

### P1-B. Theorem 4's (ε,δ)-DP upper bound drops log Γ without proof

L295 states the expected-risk upper bound for (ε,δ)-DP whenever n ≥ C̃(d + (d + log(1/δ))/ε). L321 justifies this by saying HPTR in Stage 1 "removes log(Γ+1) from the sample threshold".

HPTR Cor. 4.16 is a **high-probability** statement. It needs (d + log(1/(δζ)))/(αε) samples for failure probability ζ. On failure the Euclidean error can be about Γ²a_max²σ². The paper's own argument therefore needs ζ ≲ 1/((Γ+1)²(nε)²), which puts **log(Γ+1)/ε** back into the threshold. Exact (ε,δ) group privacy gives no contradiction once nε ≳ log(1/δ), so I do not claim the statement is false. It is unproved.

*Fix (either one):*
1. State the threshold as n ≥ C̃(d + (d + log(1/δ) + log(Γ+1))/ε), projecting the HPTR output onto the known SNR ball and mapping ⊥ to 0. This still improves on the pure-DP d·log(Γ+1)/ε.
2. Use the pure-DP threshold for both notions, since pure DP implies approximate DP.

### P1-C. Wrong authors on a key comparison paper

`arXiv:2411.00775`, "Dimension-free Private Mean Estimation for Anisotropic Distributions", is by **Yuval Dagan, Michael I. Jordan, Xuelin Yang, Lydia Zakynthinou and Nikita Zhivotovskiy**. `SOLUTION.md` credits "Dagan–Daskalakis–Kandiros–Nagarajan" at L31, L54 and L297, as does `REVISION_NOTES.md`. Three of the four names are wrong, on the paper Theorem 4 is presented as the analogue of. The rate quoted from it is correct.

---

## Remaining P2 items

1. **Theorem 3 completeness fails with the displayed constants (L273).** The text sets τ := cμ₀α̃ and G := {‖θ−θ*‖_Σ ≤ cμ₀α̃/L_ψ} with the same c. On the boundary of G, Condition 1 can equal L_ψ‖Δ‖_Σ̂ = cμ₀α̃·‖Δ‖_Σ̂/‖Δ‖_Σ, which exceeds τ whenever ‖Δ‖_Σ̂ > ‖Δ‖_Σ, even before noise. For ψ = t²/2 with no noise, it failed in 137 of 300 trials; with radius cμ₀α̃/(4L_ψ) it failed in 0. Use that radius and ask for noise at most τ/4. Also delete "(with τ′ := (σ/2)α̃_err …)": neither symbol is used or defined.
2. **The general-(σ, L_ψ, μ₀, Γ) formula in Theorem 3 (L267) has no derivation.** Its third-term logarithm can be negative: for ψ = Vt²/2, φ = 1, κ = 16, Γ = 1 and V = 10⁴ it is −2.53. The volume ratio in the proof gives L_ψ^{3/2}/(μ₀α), not √L_ψ/μ₀. Prove the formula or delete it. The theorem does not need it.
3. **Theorem 2(2), "in addition to Ω(d/α² + d/(αε))" (L218)** is asserted for all δ ≤ ε/4. Fingerprinting needs smaller δ: Theorem 4 here uses δ ≲ ε/(d·log(d/ε)), and HPTR quotes δ < n^{−1−ω}. Add the range. The log(ε/δ)/ε bound itself is fine. Also drop "Matching" from its heading: HPTR's upper bound has log(1/δ)/(αε).
4. **Anderson et al. Theorem C.1 is not cited.** It proves a pure-DP lower bound (d + log(1/β))/α² + (d + log(1/β))/(αε) + (d·log(R√L/α) + log(1/β))/ε. At L = 1 this is the lower bound in Theorem 2(1), which the paper states without proof. It also covers the Γ part of Theorem 1(2). The log κ term at constant Γ still appears new.
5. **Theorem 2(3), trivial regime.** At d = 2, κ = 16 the proof gives M ≥ 2, and 1 ≥ (M/2)e^{−εn} is then vacuous. Assume risk ≤ r²/8 instead, so the success probability is at least 7/8.
6. **Theorem 4, Stage 1 (L321).** (a) α₁ = 1/2 lies outside Theorem 1's range (0, 1/8); use 1/16. (b) On E₁ᶜ only the error of θ̂₁ is bounded, not that of θ̂₁ + δ̂. The block outputs are bounded by construction, so this costs only a constant, but say so.
7. **Theorem 4, δ range (L33, 295, 314).** δ ≤ cε/(d·log(d/ε)) is vacuous at d = ε = 1, where the logarithm is 0. Use log(ed/ε).
8. **Prop. A.3 learner.** "Utility requires … identically to before" (L415) refers to text that no longer exists. I checked that the claim is true; write the short proof. In Step 1, "the first two" released points must mean a data-independent order, otherwise it is not post-processing.
9. **Gaucher et al. (`2611.06615`)** is about Gaussian **mean estimation**. L33, L57, L297 and the table cite it as showing that the regression analogue fails. Say "suggests, by analogy" unless a reduction is given.
10. **Prop. A.2, item 2 (L388).** The displayed bound (ln(1/(2β)) − ε)/(16αε) is negative for β near 1/4 and ε > ln 2. Note that the 1/α² term covers that corner.
11. **Notation.** K is both the sub-Gaussian constant and the convex ball in Theorem 2(1).
12. **`verify.py` coverage.** See below.

---

## Round-1 findings, point by point

| R1 item | Status | Note |
|---|---|---|
| P0-1 Li–Wang–Ye priority | **Resolved** | Thms 3.4 and 3.6 quoted correctly; domination stated |
| P0-2 Feldman–Xiao priority | **Resolved** | Thms 1.3 and 5.3 checked against the PDF |
| P0-3 broken PTR mechanism | **Resolved** | Mechanism and claim withdrawn. The replacement "known" statement has a new error (P1-A) |
| P0-4 approximate-DP rates | **Resolved** | HPTR 4.16, Brown Thm 5 and Anderson E.5 all match. The new lower bound is correct |
| P0-5 false Γ-dependence | **Resolved** | Corrected statement is right in all three regimes |
| P1-1 missing m₂ branch | **Resolved** | Lemma A.1 and both branches check |
| P1-2 non-instance | **Resolved** | Excess error and TV are both 4α |
| P1-3 histogram privacy | **Resolved** | Lap(4/ε), fixed threshold, (ε/2, δ/4)-DP |
| P1-4 LINE_ℚ | **Resolved** | Complete proof, checked below |
| P1-5 d = 1 grid | **Resolved** | New mechanism is correct |
| P1-6 block thresholds, sample reuse | **Resolved** | Split and fallback both correct |
| P1-7 novelty claims | **Mostly resolved** | Anderson Thm C.1 still missing (P2-4) |
| P2-1 to P2-5 | **Resolved** | |
| P2-6 approximate-DP lower bound | **Resolved** | Full proof given; see P2-7 for the δ range |
| P2-7 GLM scope | **Partly resolved** | Scope fixed; see P2-1 and P2-2 |
| P2-8 `verify.py` wording | **Resolved** | Wording now honest |
| Literature additions | **Mostly resolved** | All added; one wrong author list (P1-C), one overreach (P2-9) |

---

## What I attacked, and what survived

**Theorem 1(1).** I rederived both evaluations of Q. The constants are 4.0629 and at most 5.3873·C₀, as used. The inversion u₀ < η₀, the shell ratio (160C₀2^j)^d and the outer region are correct.

**Theorem 1(3), Stage 1.**
- *Completeness:* s* ∈ [Σ, 2Σ) is always on the grid and has score 0.
- *Soundness:* resilience on both datasets gives Σ̂(S′)/Σ̂(S) ∈ [3/4, 4/3], hence s ∈ [(3/32)Σ, 8Σ]. Adversarial edits that keep Condition 2 reached [0.898, 1.333].
- *Cost:* the union bound is over O(log κ) grid points at penalty η₀n₁, which gives log log κ/ε with no 1/α factor.

**Theorem 1(3), Stage 2.** Over 200,000 random (Σ, Σ̂₁, Γ, α), G reached at most 35% of the way to the interval's edge. The outer ratio never exceeded 128(Γ+1)/α, and that value is attained. Privacy holds by parallel composition, since the interval depends only on S₁.

**Lemma 1.**
- The gate has sensitivity 1. The reject margin is √(3/2) > 1 and the accept margin is √(3/2)/2 < 1.
- The case split at ‖Δ_AB‖_Σ = 2σ covers A∩Bᶜ, including the intermediate range.
- ln(1/β_A)/ε is absorbed because ln x/x is small at x = nε/d.
- The term 25(Γ+1)²κ·e^{−c′εn} is absorbed by the sample assumption. No log κ, log Γ or log(1/ε) leaks into the rate.

**Theorem 2.** The convexity inclusion is correct. Rank-deficient Σ causes no trouble, because uncorrupted rows keep their span in range(Σ̂(S′)). In the (ε,δ) bound, letting M → ∞ for a fixed mechanism is legitimate. In the decay regime β depends only on Γ′√κ, which is what makes noise inflation work, and Γ′ ∈ [1, Γ] holds across the regime.

**Lemma 2.** Coercivity, Paley–Zygmund (3/(256K⁴)), and the ray integral with constant μ₀/(512K⁴) are right. The disjointness step in Theorem 3(2) follows at radius 1/4.

**Theorem 4.**
- *Fallback:* n₂ < C₀(d_m + d_m/ε_m) with n₂ ≥ 2C₀d does imply 2^{−m} < 8C₀S_act/(nε), and the 256C₀² constant is right.
- *Independence:* it holds after the split, because Gaussian coordinates are independent across blocks.
- *Stein argument:* Monte Carlo at k = 3 gave E[A] = 1.97 ± 0.02 against 2.02 ± 0.04 from the integration-by-parts identity. The tail bound 3e^{−u/(2√k)} held at all 40 tested points (k from 1 to 200). The factor 20 covers both error terms.

**Proposition A.3.**
- *LINE_ℚ:* the error identity, Parseval step, Dirichlet cases and 3-residue block count are correct. The proof's bound held for k = 2–5 at N = 60 and 150, and the Schur estimate held in every random trial (worst ratio 0.41). The constants 180/k and ln(k/240) follow for large N.
- *Step 2:* a brute-force search over F₃ and F₅ found sensitivity exactly 2 and never more than one active line.

---

## `verify.py` audit

`python3 verify.py` exits 0 in about 1 s with all 7 tests passing. It is much better than in Round 1. I ran nine mutations on copies:

| Mutation | Result |
|---|---|
| Stage-1 window 1/16 → 1/64 | Caught |
| Theorem 4 without fallback | Caught |
| Step-1 noise Lap(4/ε) → Lap(2/ε) | Caught |
| Subsampling rate ε/10 → ε/2 | Caught |
| Drop the (r+1)·log(1/α) term in m₂ | Caught |
| Ray-integral constant ½ → 1 | Caught |
| **Stage-2 interval constant 4 → 1** | **Missed:** G ⊂ [−2R₁, 2R₁] is never checked |
| **Theorem 1 penalty constant c₁ doubled** | **Missed:** n is recalibrated to whatever c₁ is |
| **LINE_ℚ offset Q = lcm(1..k) → 1** | **Missed:** the test bound is too loose to see why Q matters |

Lemma 1 is not tested at all, and neither are the Theorem 4 tail and truncation bounds. Add a containment assertion, a gate test and a Theorem 3 completeness test; the last would have caught P2-1.

---

## Literature audit

All 27 arXiv identifiers resolve to the stated titles. I checked the key quotes against the PDFs.

| Source | Finding |
|---|---|
| HPTR `2111.06578`, Cor. 4.16 | Correct up to log(1/α). Failure probability enters as log(1/(δζ))/(αε); see P1-B |
| Brown et al. `2404.15409`, Thm 5 | Correct |
| Anderson et al. `2503.24321`, Thms 5.1, E.5 | Correct. Thm C.1 not cited (P2-4) |
| Brown–Hopkins–Smith `2301.12250` | Venue fixed (COLT 2023). **Rate wrong** (P1-A) |
| Asi–Ullman–Zakynthinou `2302.01855`, Cor. 6.4 | Correct |
| Dagan et al. `2411.00775` | Rate correct. **Authors wrong** (P1-C) |
| Li–Wang–Ye `2407.20640`, `2510.01291` | Correct |
| Feldman–Xiao `1402.6278` | Correct |
| Dharangutte–Sanyal `2610.41980`, Moran–Yan `2610.23160`, d'Orsi et al. `2612.11336` | Correct |
| Gaucher et al. `2611.06615` | Real; mean estimation only (P2-9) |

Two further searches found no earlier pure-DP GLM bound with a d·log κ/ε term. That is weak evidence of novelty, not proof.

**Not checked:** the original wording of Open Problem #32. I found no statement of it in the project folder, so I cannot say whether these results answer the question as posed.

---

## To reach ACCEPT

1. P1-A: replace d² by d^{3/2} and redo L28, L50, L287, the GLM table row and open frontier 1. Restrict the CWZ step to its actual assumptions.
2. P1-B: put log(Γ+1)/ε into the (ε,δ) threshold of Theorem 4.
3. P1-C: correct the authors of `2411.00775`.
4. P2-1 and P2-2: fix the Theorem 3 constants; prove or delete the general formula.
5. The other P2 items are one-line edits, except the short utility proof in P2-8 and the added tests.

These changes do not alter any pure-DP theorem's rate. An editor can check them without another full review.
