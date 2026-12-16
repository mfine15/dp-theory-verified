# Referee report: Open Problem #15 (Multi-Message Shuffle DP vs. Central DP)

**Verdict: `MAJOR REVISION`**

- **Mathematics.** I found no fatal error. Lemmas 1–4 and Theorems 1 and 3 are correct as stated. Theorem 2 needs a one-word fix. One of the two counterexamples in Theorem 4(2) is wrong and does not show what it claims.
- **Novelty and status.** This is the reason for the verdict.
  - Theorem 2's headline separation and Theorem 3 were published in 2020 by Chen–Ghazi–Kumar–Manurangsi (CGKM, arXiv 2009.09604, ITCS 2021). The comparison table misreports their Selection bound.
  - The document misses a STOC 2026 universality theorem that bears directly on the problem.
  - The label `PROVED (Full)` is not supported.
- **What is new.** Theorem 1, the mean-estimation bound without unbiasedness, appears to be new and is worth keeping.

---

## 1. Soundness table

| Item | Status | Comment |
|---|---|---|
| Lemma 1 (domination, Γ = e^ε·C(nk,k)) | **Holds** | Covers asymmetric, non-robust protocols. Known: CGKM Lemma 1.8. |
| Lemma 2 (⋆-clipping) | **Holds** | Correct but unnecessary; see §4. |
| Lemma 3 (level-1, unbiased and biased) | **Holds** | Constants 2 and 512/9 < 57 rechecked. |
| Lemma 4 (χ² contraction) | **Holds** | Both parts rechecked, including the atom ⋆. |
| Theorem 1 (mean estimation, population and empirical) | **Holds** | All constants check. Private-coin protocols only. |
| Theorem 2 (selection) | **Holds after a small fix** | Distributional case fails at the tie "error = α". Essentially CGKM Theorem 1.9. |
| Theorem 3 (parity) | **Holds** | Same bound as CGKM Theorem 1.10. |
| Theorem 4(1) (domination barrier) | **Holds, elementary** | CGKM already say the method weakens as k → ∞. |
| Theorem 4(2), asymmetric example | **Holds** | Needs δ ≥ 2^{-Ω(n)}. |
| Theorem 4(2), symmetric example | **False as stated, and does not support the claim** | See B2. |
| "PROVED (Full)" / "Problem #15 as formulated" | **Not supported** | See B3 and B4. |

---

## 2. The critical checks

### 2.1 Does Lemma 1 survive IKOS with k = 2 and p ≫ n²?

Yes. The proof is three valid steps:

1. User i's own k-multiset is a sub-multiset of the shuffled output, so {Y_i ∈ T} implies E_T.
2. DP is applied to the single event E_T. Only user i's input changes, so symmetry and robustness are never used.
3. A union bound over C(nk,k) index sets, with Q_k the law of a random k-subset under one fixed reference dataset.

Q_k therefore does not depend on i or x, and the lemma concerns a single user's k-multiset, not the shuffled multiset.

**IKOS is not a counterexample.** For k = 2 the pair does determine x_i, and domination over all of Z_p needs a factor of order p. But when p ≫ n², two-message IKOS is **not private**: among the C(2n,2) pairs, usually only the true one has the right sum. IKOS needs k to grow like (log p + log 1/δ)/log n, which is the regime where n^k ≳ p. The lemma is the contrapositive of this attack.

Two further points:

- If the input domain is only {0,1}, domination holds trivially with factor 2 (average the two output laws), for any p.
- Large p matters only when there are many possible inputs.

**Exact test (mine).** Take n = 2, where user 1 sends noiseless k-shares of x and user 2 sends k uniform elements. The sum is then perfectly hidden, so all leakage comes from the split. "Excess" is the exact Σ_y max(0, R(x)(y) − Γ·Q(y)), which must be at most δ.

| k | p | ε | Γ | exact shuffle δ | domination excess |
|---|---|---|---|---|---|
| 2 | 5 | 0 | 6 | 0.4640 | 0 |
| 2 | 11 | 0 | 6 | 0.6612 | 0.5455 |
| 2 | 31 | 0 | 6 | 0.8546 | 0.8387 |
| 2 | 43 | 0 | 6 | 0.8921 | 0.8837 |
| 2 | 43 | 1 | 16.3 | 0.8891 | 0.6839 |
| 3 | 11 | 0 | 20 | 0.3766 | 0 |

The excess never exceeds δ and nearly reaches it as p grows, so the lemma is close to tight here. I also enumerated 1,500 random **asymmetric** 2-message protocols (n = 2, ε ∈ {0, 0.1, 0.5}) and found 0 violations.

### 2.2 Theorem 1

- **Biased level-1 step.** The coefficient difference is 8γ/(1−4γ²). With Pinsker this gives 32γ²/(1−4γ²)², at most 57γ² for γ ≤ 1/4. Correct.
- **χ² step.** The factor (Γq)² cancels, and the entropy remainder is at most 1/e. Correct.
- **KL direction.** The divergence used is D(M_{θ⊕j} ‖ M_θ) ≤ χ² in the same order, and product KL is additive over non-identical users. Correct.
- **δ cost.** 2δ per user on each side gives 4nδ ≤ 1/4 when δ ≤ 1/(16n). Since √(57/960) ≈ 0.244 < 1/4, the bracket is at least 1/2. Correct.
- **Bias.** Assouad uses only sgn(μ̂_j), so no property of the estimator is needed. The removal of unbiasedness is legitimate.
- **Population to empirical.** E‖x̄−μ‖² = (1−4γ²)/n. The conditions n ≥ 64 and d ≥ 1920(ε + k ln(en) + 1) give γ² ≥ 4/n, so ½γ² − 1/n ≥ ¼γ². Correct.
- **Corollaries.** The message lower bound and the d = n and d = (log n)^{c+2} separations follow for large n.

### 2.3 Theorem 3

The Parseval step, the ⋆ atom bound δ/(4(1+δ)), and the final constant all check: (2/3 − 1/16 − 1/4)²·4 ≈ 0.50 ≥ 1/4.

---

## 3. Errors to fix

**B1. Theorem 2, boundary case.** Under P_j the best coordinate has mean ½+α and every other has mean ½, so a wrong answer has error *exactly* α. "Any valid output must equal j\*" is therefore false if accuracy means error ≤ α, which is the natural reading of "up to additive error α".
*Fix:* require error < α, or for α < ½ plant bias α+η and let η → 0, which gives the same bound. The empirical version is unaffected.

**B2. Theorem 4(2), symmetric example.** Each user sends x_i plus a uniform dummy bit with probability p = 2 ln(1/δ)/n.

- *It is not (O(1), δ)-DP.* The dummy ones and dummy zeros are each about Pois(ln 1/δ). The event "no dummy ones" alone costs δ, and nearby events add more. For every fixed ε the true loss is δ^c with c < 1 as δ → 0. Exact values at ε = 1, n = 10⁶:

  | target δ | actual δ |
  |---|---|
  | 1e-4 | 8.0e-3 |
  | 1e-6 | 1.9e-3 |
  | 1e-12 | 4.2e-5 |

  Meeting the target at ε = 1 needs a constant of about 6.5 (δ = 1e-6) to 7.5 (δ = 1e-12) instead of 2. The prefix fraction γ must then be rescaled.

- *It does not defeat the pan-privacy reduction.* Balcer et al. need privacy only when a **constant** fraction (1/3) of users remain. Here a constant fraction still leaves Θ(log 1/δ) dummies, so privacy degrades only to δ^{Ω(1)}. The document gets a failure only by taking γ = 1/(10 ln 1/δ) → 0. With suitable constants this protocol is robust in their sense. Delete it or replace it; the asymmetric example is enough.

**B3. Problem #15 is misquoted.** The source statement asks for polylog(n) messages **and communication** per user. The document calls "arbitrary message length b" the problem "as formulated".

- With communication capped, the d = n and D = n² examples fail for a reason unrelated to privacy: the inputs do not fit. The document concedes this only in §6, item 4.
- The relevant privacy-driven result is the d = (log n)^{c+2} corollary. It works for each *fixed* c, and the task changes with c. It does not give one task that defeats every polylog(n), because about d·polylog messages suffice for that task (Asi et al.).
- The single-task, short-input version is the document's own "Regime B", which it says is open. That is incompatible with `PROVED (Full)`.

**B4. Missing literature that changes the picture.** Bitansky–Erabelli–Garg–Ishai, *Shuffling is Universal* (ePrint 2025/1442, STOC 2026), prove that every function can be computed in the shuffle model with **statistical** security. Their abstract says any central-model DP mechanism can be realized in the shuffle model with essentially the same utility.

- CGKM's "fundamental open question", a central-vs-shuffle separation with no message limit and no robustness, is therefore answered: **no such separation**.
- The message cap is the entire content of Theorems 1–3, and the document must say so.
- Regime B can no longer be called open without checking the per-user message cost of that construction and of its successors, such as the balanced encodings of ePrint 2026/1239 (computational security). I could read only the abstracts, so **I cannot confirm or refute that Regime B is open**.

**B5. Prior work misreported.**

- The table says CGKM's approach gives only n ≥ Ω(D^{1/(k+1)}) for selection, "vacuous once k ≥ log D". In fact **CGKM Theorem 1.9 is n ≥ Ω(D/k)**, for general non-robust k-message protocols, proved with the same two tools: domination plus the Level-1 inequality. The D^{1/(k+1)}-type exponent is their *parity* bound.
- Asi et al. appeared at ICML **2024** (PMLR v235), not 2023.

**B6. Numerical table off by 2.** The row "AttrSel emp" prints α = 0.5 as an empirical error bound. Theorem 2 gives empirical error α/2, so the value should be 0.25 and the ratios halve. §7 repeats the 0.500.

**B7. "Most general formulation" is too strong.** The model excludes public randomness, which CGKM allow. The fix is in §4.

---

## 4. Suggested simplification

Lemma 2 and Part B of Lemma 4 can be dropped. Put the clipped mass back on Q instead of on a new atom:

  μ_x := min(R(x), ΓQ) + ρ_x·Q.

This is a probability distribution, satisfies μ_x ≤ (Γ+1)Q exactly, and has TV distance at most ρ_x ≤ δ from R(x). Part A with δ = 0 then finishes the proof with ln(Γ+1), at TV cost 2nδ instead of 4nδ.

It also handles public coins W. Applying DP to (W, H) gives E_W[ρ_{W,x}] ≤ δ for each x, and that average is all the argument uses.

---

## 5. `verify.py`

It runs cleanly (exit 0) and its figures match §7 of the document. Limits:

- **Section 4 is vacuous as a test of Lemma 1.** With q = 3 there are only 6 possible pairs while Γ ≈ 67, so the excess is 0 automatically. Use the test in §2.1 with p > Γ.
- Section 3 reaches at most about 21% of the bounds, so it would not detect moderate constant errors. The constants rest on the proof, which I checked by hand.
- The symmetric example of Theorem 4(2) is not tested. An exact computation shows it fails.
- The mean-estimation row at n = 10⁶ shows ratio 0.2, meaning no separation at that size. The text quotes only n = 10⁹ and 10¹².

---

## 6. Novelty

| Claim | Prior work | Assessment |
|---|---|---|
| Lemma 1 | CGKM Lemma 1.8: (ε + k(1+ln n), δ)-dominated. BHNS (2009.13510) Theorem 4.2 uses the same random-k-subset idea without symmetric randomizers. | Known; asymmetry is a routine extension |
| Level-1 via KL | CGKM Lemma 3.7; standard | Known; clean constants |
| **Theorem 1** | Asi et al. 2024, Theorem 2.5: unbiased or summation protocols, at optimal error only | **Appears new**: drops unbiasedness and gives a bound for every k |
| Theorem 2 | CGKM Theorem 1.9: n ≥ Ω(D/k) | **Headline known.** New at most: explicit α and constants, δ ≤ 1/(32n) instead of o(1/D), asymmetric users |
| Theorem 3 | CGKM Theorem 1.10 | Known, as the document acknowledges |
| Theorem 4(1) | Limitation stated in CGKM §1.4 | Simple observation |
| Exponential separation, central vs. polylog-message non-robust shuffle | Immediate from CGKM Theorem 1.9 | **Known since 2020** |

- **Depth of Theorem 1.** It is a short combination of known parts: domination bounds each user's information by about k ln n, which is then fed into an Assouad/information-contraction argument of the type in Acharya–Canonne–Sun–Tyagi (2010.06562). It is a useful note, not a breakthrough.
- **Cheu–Ullman (2009.08000)** and **Balcer et al. (2004.09481)** concern robust protocols and do not subsume Theorem 1.
- **Search limits.** My searches found no 2024–2026 paper with a biased multi-message mean-estimation bound. That is not proof that none exists. I did not check Cheu–Zhilyaev in detail.

---

## 7. Required for acceptance

1. Replace `PROVED (Full)` with an accurate status, for example: "The answer is no when messages are capped at polylog(n), known since CGKM via selection. New: a mean-estimation lower bound without unbiasedness. Short-input case unresolved here."
2. Lead with Theorem 1. Present Theorems 2 and 3 as refinements or re-proofs of CGKM, and correct the table.
3. Cite and discuss Bitansky–Erabelli–Garg–Ishai, and re-examine Regime B against it.
4. Quote Problem #15 with its communication cap and state the order of quantifiers.
5. Fix B1, B2, B6 and B7, and strengthen Section 4 of `verify.py`.

**Sources read.** Relevant sections of arXiv 2009.09604, 2404.10201, 2009.13510, 2004.09481, 2009.08000 and 2010.06562. Abstracts only: ePrint 2025/1442 and 2026/1239.
