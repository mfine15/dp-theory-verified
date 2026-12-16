# Round-2 referee report: Open Problem #15 (Multi-Message Shuffle DP vs. Central DP)

**Verdict: `MINOR REVISION`**

- **Mathematics.** Lemmas 1–4 and Theorems 1–4 are correct as stated. The new public-coin $\mathcal{Q}$-redistribution clipping is sound, and the constants that depend on it check.
- **Round-1 items.** B1, B2, B4, B6, B7 and the §4 simplification are resolved. B3 and B5 are resolved in substance, each with one leftover.
- **What still needs fixing.** Four text corrections, none of which touches a theorem:
  - one false sentence in the §5 remark (R1);
  - one corollary whose range is too wide (R2);
  - a paraphrase labelled "Exact Formulation" (R3);
  - one misattribution (R4).

Files reviewed (SHA-1 prefix): `SOLUTION.md` `ff31ada2`, `verify.py` `17075bde`. I changed neither.

---

## 1. Status of every Round-1 item

| Item | Status | Evidence |
|---|---|---|
| B1: Theorem 2 tie | **Resolved** | Distributional case now needs error strictly below α. The remark α+η, η→0⁺ is valid for α < ½. The empirical gap is strict with probability at least 1 − 1/(36D). |
| B2: false symmetric example | **Resolved** | Deleted. The asymmetric example is proved correctly (§2.4). The replacement remark overreaches; see R1. |
| B3: problem statement, quantifiers | **Mostly resolved** | Message cap, communication cap and the ∀c ∃T_c order are all stated. The statement is not verbatim; see R3. |
| B4: STOC 2026 universality | **Resolved** | Title, authors and claims match the ePrint 2025/1442 and 2026/1239 abstracts. Regime B is marked unresolved throughout. |
| B5: prior work misreported | **Mostly resolved** | CGKM Theorems 1.9 and 1.10, Lemmas 1.8 and 3.7, and ICML 2024 all check against the papers. One new misattribution; see R4. |
| B6: factor 2 in the table | **Resolved** | Now 0.250. All nine rows match the program output, including the unfavourable 0.1× rows. |
| B7: public randomness | **Resolved** | Model, Lemma 1 and all theorems are public-coin. |
| §4: simplified clipping | **Resolved** | Adopted; see §2. |
| §5: vacuous Lemma 1 test | **Resolved** | Section 4A reproduces my Round-1 table. Section 4B covers 300 asymmetric public-coin protocols. |
| §7.1–7.2: status and framing | **Resolved** | `PROVED (Full)` is withdrawn, Theorem 1 leads, and Theorems 2–3 are labelled as refinements or re-proofs of CGKM. |

---

## 2. Audit of the new material

### 2.1 Lemma 1 with public coins: holds

- DP is applied once, to the joint event E_T over (W, H). The union bound is then taken conditionally on W = w and averaged.
- Q_{k|w} depends only on w and the fixed reference dataset, not on i or x.
- Taking the slice-wise optimal set T*_w gives E_W[ρ_{W,x}] ≤ δ. No pointwise bound on ρ_{w,x} is claimed or needed.
- *Nit:* for arbitrary alphabets, choosing T*_w jointly measurably in w needs a regularity assumption. Saying "standard Borel" is enough.

### 2.2 Lemma 2 (μ = min(p, Γq) + ρq): holds

- **Normalisation:** (1 − ρ) + ρ = 1.
- **Domination:** μ ≤ (Γ + ρ)q ≤ (Γ + 1)q for every w, because ρ ≤ 1 always. This is exactly why large ρ on a bad coin does no harm.
- **TV per user:** p − μ ≤ p − min(p, Γq), so TV ≤ ρ. The bound is attained: my random tests reach ratio 1.0000.
- **TV for n users:** the W-marginals agree, so the joint TV equals E_W of the conditional TV. Inputs are independent of W, so the expectations swap and each user costs at most δ. The total is nδ per law and **2nδ per pair**, as claimed.

### 2.3 Lemma 4 and Theorems 1–3: hold

- **Lemma 4.** With f_y = μ_z(y)/((Γ+1)q(y)) ∈ [0,1], the factor ((Γ+1)q)² cancels exactly. The integral is ln(Γ+1) − KL(M‖Q) ≤ ln(Γ+1). There is no atom and no 1/e remainder. Also ln(Γ+1) ≤ ln 2Γ < ε + k ln(en) + 1.
- **Theorem 1.** 2nδ ≤ ¼ and √(57/960) = 0.2437, so the bracket is at least 0.506 ≥ ½. The population-to-empirical step is unchanged and correct.
- **Theorem 2.** ½ − 1/16 − ⅛ = 5/16 > ¼, which gives D/64.
- **Theorem 3.** ⅔ − 5/16 = 17/48 and 4(17/48)² = 0.5017 > ½, which gives n(Γ+1) ≥ 2^{d−1}. The final exponent follows.

**Independent numerical check (mine, separate code).** I ran 4,000 random two-user, asymmetric, three-coin channels. I checked domination, per-user TV, joint two-user TV against 2δ, and both χ² bounds. There were **0 violations**, and 3,667 of the trials had some ρ_{w,x} > δ. `verify.py` does not test the joint n-user TV step, so this fills that gap.

### 2.4 Theorem 4(2), asymmetric example: holds

The ratio (s+1)/(m−s), the threshold t, the condition n ≥ 8/(e^ε − 1), and the Hoeffding exponent c_ε²n/4 all check.

---

## 3. Required corrections

### R1. The remark after Theorem 4 ends with a false statement

> "Thus non-robustness reductions fail specifically due to asymmetry (or non-i.i.d. correlation across users), not symmetric Poisson-type dummy noise."

The first part of the remark, about Θ(log 1/δ) dummy bits, is fine. The conclusion does not follow from it, and it is false. A **symmetric, i.i.d., private-coin** protocol with polylog(n) messages and bits also fails:

- User i forms y_i = x_i + d_i with x_i ∈ {0,1} and d_i ~ Bern(½), then sends k additive shares of y_i in Z_p (IKOS).
- Choose p between C(nk/3, k) and roughly n^k. This window is non-empty because e/3 < 1. It is wide once k = C log n for a large enough constant C.

**On n/3 users it is not private.** Consider the event "some k messages sum to 0 mod p".
- If one user has x = 0 and the rest have x = 1, the event has probability at least ½.
- If all users have x = 1, every wrong k-subset has a uniform sum. The probability is therefore at most C(nk/3, k)/p.

**On n users it is private.** The output is close in TV to one that depends only on Σx_i + Bin(n, ½). By a second-moment bound,

TV ≤ ½·√((F_n − p(nk)!)/(p(nk)!)), where F_0 = 1 and F_m = Σ_{s=1}^m C(m−1, s−1)·C(m, s)·p·(sk)!·F_{m−s}.

I checked this TV bound against brute force on six tiny cases. Evaluating it at ε = 1 gives:

| n | k | log₂ p | δ with n users | δ with n/3 users |
|---|---|---|---|---|
| 99 | 100 | 659 | ≤ 8.8e-8 | ≥ 0.4999 |
| 300 | 100 | 814 | ≤ 3.6e-18 | ≥ 0.498 |
| 300 | 200 | 1638 | ≤ 3.6e-18 | ≥ 0.4999 |

*Fix:* delete the sentence. Better, use this example in Theorem 4(2). Balcer et al. define robustness for a single randomizer R used by everyone (Definition 2.9). The asymmetric example therefore sits outside their definition, while this one sits inside it at exactly their 1/3 fraction.

### R2. Theorem 1, Corollary 1: the range of d is too wide

The corollary allows every d ≤ n²ε²/ln(1/δ). At the top of that range the Gaussian mechanism's MSE is Θ(1), and the constant estimator μ̂ = 0 already has MSE at most 1. It matches the central rate up to constants while using no information, so no message lower bound can hold there.

*Fix:* require d ≤ c₀·n²ε²/ln(1/δ) for a small absolute constant c₀.

*Suggested improvement:* Asi et al. Theorem 2.5 targets error O(d/ε²) for the sum, i.e. MSE O(d/(n²ε²)), with no ln(1/δ). Against that same target, Theorem 1 gives k = Ω(min(nε², d)/log n). That recovers their bound with no logarithmic loss, for δ ≤ 1/(8n) and d ≤ c₀n²ε². As written, the corollary looks weaker than theirs by a factor ln(1/δ).

### R3. §1.1 is headed "Exact Formulation" but paraphrases the problem

The original statement reads:

> "Does every estimation, learning, or query-release task solvable in the central (ε,δ)-DP model with error α on n users admit a **single-round** multi-message shuffle protocol with polylog(n) messages and communication per user achieving error O(α)?"

The document narrows "every … task" to "standard statistical and learning tasks". It also drops query release and the O(α) criterion, and adds an "or whether separations remain" clause.

This matters because the original is a universal question. **Read literally, its answer is "no"**, and CGKM Theorem 1.9 with D = n² has implied that since 2020. The document already explains the caveat: at D = n² the communication cap alone defeats even non-private protocols.

*Fix:* quote the statement verbatim, give the literal answer, and then say what is still unresolved: a single short-input task, i.e. Regime B. `PARTIAL RESOLUTION` remains a fair label. The problem's own "no … super-logarithmic separation is known" should be flagged as out of date.

### R4. §5.1 credits Cheu–Ullman with a distinct-elements bound

The Ω(√n) bound for F₀ is due to Balcer–Cheu–Joseph–Mao alone. Cheu–Ullman generalise the robust-to-pan-private reduction, and their bounds cover selection, parities, sparse means and related problems. Distinct elements appears there only as background. Row 4 of the table in §2 already has this right.

---

## 4. Optional improvements

1. **"Theory limit 0.7213" is wrong** (§7 item 3 and `verify.py` line 281). The value 1/(2 ln 2) is the *subcube* value, not a limit. The document's own item 1 reports 0.7228, and upper-tail threshold functions reach 0.945 at D = 1000. Call it the "subcube value".
2. **"Confirming the necessity" of $\mathcal{Q}$-clipping** (§7 item 4B and `verify.py` line 563). Finding ρ_{w,x} > δ shows that a *pointwise* δ bound fails. It does not show that this particular clipping is necessary.
3. **Hard-coded value.** `delta_prefix = 1.0` (`verify.py` line 631) is printed as "exact" but never computed. The claim is obviously true; label it as analytic.
4. **Stray comment.** Remove "Wait: exact reveal has…" at `verify.py` line 390.
5. **Corollaries 2 and 3** should state the δ range they use: δ ≤ 1/(8n) with ln(1/δ) = polylog(n).
6. **ePrint 2026/1239 deserves a fuller sentence.** Its abstract reports an implementation for *distinct elements*, with central-model utility and client bandwidth sublinear in n, under computational shuffle DP. That is the document's own Regime B example.
7. **ePrint 2025/1442:** its abstract claims efficiency only for NC¹ and NL functions in the statistical setting. One clause would prevent over-reading.
8. **Asi et al.:** Theorem 2.5 covers unbiased protocols; summation protocols are their Theorem 2.1. Cite both.
9. **BHNS Theorem 4.2** is a mutual-information bound, not a domination statement. "Cf." is accurate; "following" is slightly strong.

---

## 5. `verify.py`

It exits 0 under both `python3` and `uv run --with numpy --with scipy`. Its output matches §7 of the document.

---

## 6. Novelty and limits of this review

- My Round-1 assessment stands. Theorem 1 appears new and is a useful note built from known parts. Theorems 2 and 3 are refinements or re-proofs, and the document now says so.
- **Read for this round:** the relevant passages of arXiv 2009.09604, 2404.10201, 2009.13510, 2004.09481 and 2009.08000, plus the abstract pages of ePrint 2025/1442 and 2026/1239.
- **Not checked:** the full text of the two ePrint papers, so I cannot say whether their per-user cost settles Regime B. I did not repeat the Round-1 novelty search.

## 7. Conditions for acceptance

Fix R1–R4. All four are local text edits, and no new proof is needed unless the authors adopt the symmetric example from R1. I do not need to see another full round.
