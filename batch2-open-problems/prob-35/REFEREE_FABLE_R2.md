# Round-2 Referee Report: DP Open Problem #35 (Heterogeneous User-Level DP)

**Date:** 2026-12-16
**Audited files (SHA-256, unmodified by this audit):**
- `SOLUTION.md` `0ff394f2…ee6e1`
- `verify.py` `794e96bf…8d07c5`
- `REFEREE_FABLE.md` `0fb675c5…808ea`
- `REVISION_NOTES.md` `e0de6414…7f3bd`

## Verdict: MINOR REVISION

**Open items: 0 P0, 3 P1, 11 P2.**

The revision is sound where it matters. I found no privacy break and no false lower bound. All six Round-1 P0 findings are resolved. The redesigned Algorithm 3 is correct: I re-derived its privacy and utility proofs line by line and could not break either.

Three things must still change. None needs new mathematics.

1. **Theorem 4.3 claims an expected-risk rate that its mechanism does not achieve.** It holds only with probability `1 − β`.
2. **Three author lists in the literature table are wrong**, one venue is wrong, and one paper's setting is misdescribed.
3. **`verify.py` still does not run Algorithm 3**, although Section 5.3 says it does. In that test, neither the SVT check nor the clipping can trigger on any dataset.

---

## 1. Round-1 findings, point by point

### P0: 6 of 6 resolved

| # | Status | What I checked |
| :-- | :-- | :-- |
| P0-1 (ℓ2 bound) | **Resolved** | (2.7) now has the `1/√k` cap. I recomputed every constant. The proof's second-moment bound is twice what is needed, which is safe. Remark 3.3's simplex argument is correct. |
| P0-2 ("every **m**") | **Resolved** | The claim is now conditional on tail regularity. `M_eff(m̃^(k0)) ≤ 4 M_eff(m_{>k1})` follows from (1.7) and monotonicity. See R2-P2-8 for one incomplete sentence. |
| P0-3 (pure DP) | **Resolved** | Separation withdrawn. The packing bound in Remark 4.2 is correct. |
| P0-4 (`h_poly`) | **Resolved** | Replaced by average degree. See Section 2.1. |
| P0-5 (SCO threshold) | **Resolved** | (3.8) is well defined: the right side is non-increasing in `k`. The `log M_eff` growth is stated and the Task 3 separation is withdrawn. |
| P0-6 (Cummings et al.) | **Resolved** | Credited in the summary, the literature table and Section 1, with the correct equation and lemma numbers. |

### P1: 5 of 7 fully resolved, 2 partly

| # | Status | What I checked |
| :-- | :-- | :-- |
| P1-1 (Algorithm 1) | **Resolved** | Contraction, weight bound and zCDP total all verified. See Section 2.2. |
| P1-2 (TV constant) | **Resolved** | `π√0.012 = 0.3441 < 0.35`. All later constants (183, 560, 2·10⁻⁴) check. |
| P1-3 (SCO utility) | **Resolved** | New mechanism. See Section 2.3. |
| P1-4 (risk metrics) | **Resolved in Sections 2 and 3** | The same mismatch reappears in Section 4: R2-P1-1 and R2-P2-5. |
| P1-5 (interior-point constant) | **Resolved** | Tail is at most 0.0036 (Gaussian) and 0.0253 (Bernoulli), for all `n` and `F`. |
| P1-6 (unknown-**m** theorem) | **Partly** | Step 1, the sensitivity proof and the `log*` attribution are fixed. The risk metric is not: R2-P1-1. |
| P1-7 (`verify.py`) | **Partly** | Algorithm 1 is now genuinely executed. Algorithm 3 is not: R2-P1-3. |

### P2: 13 of 13 resolved in substance

| # | Status |
| :-- | :-- |
| P2-1 tail step | Resolved through (1.6) |
| P2-2 discrete score | Resolved; variance in `[8m/k, 32m/(3k)]` is right |
| P2-3 `α ≤ α̃` slip | Resolved |
| P2-4 constant `3α`, skipped case | Resolved; the constant is 2.787 |
| P2-5 (2.12) | Resolved; `K > 8 k_cap` and the drop leaves `k_cap` |
| P2-6 small `d` | Resolved; the packing has at least `16^d` points for all `d ≥ 1` |
| P2-7 rounding gap | Resolved |
| P2-8 Prop 1.3 | Resolved; one harmless false identity in item 4 (R2-P2-9) |
| P2-9 `m_i = 1`, interval | Resolved |
| P2-10 Le Cam, `d = 1` | Resolved; full proof checked |
| P2-11 Sion | Resolved |
| P2-12 asymptotic note | Resolved |
| P2-13 tone | Resolved in `SOLUTION.md`; scratch comments remain in `verify.py` (R2-P2-10) |

---

## 2. Attack on the new and repaired proofs

### 2.1 Lemma 3.1 (average-degree anchor): correct

- **Sensitivity.** One user changes `2(k−1)` off-diagonal entries by at most 1 each, so the change is at most `2 − 2/k`. The star graph attains it.
- **Truncated Laplace.** The mass outside the overlap is exactly `δ_test`, and `τ < k/128`. The two cases are exact complements, so the rounding gap is gone.
- **Anchor bound on all neighbours.** The bound assumes only that one of `D, D'` has `h > 63k/64`. I re-derived `|B| < k/14`, the overlap count above `k/4`, the `4r` radius, and `|A − A'| ≤ 9/7`. The total is `(64/7 + 36/7)/(7/8) = 16.33`, below 17. The replaced user may be moved anywhere.
- **Attack.** Over 834 admissible structured configurations (`k` from 32 to 400, with borderline blocks), the largest ratio to the bound was 0.246. No violations.

### 2.2 Algorithm 1: correct

- **Contraction.** The factor is `√2/(4 L_tail) ≤ 1/4`, as claimed.
- **Weight bound.** `W_B ≥ M_eff(B)/M_eff ≥ 1/4` follows from (1.6) and (1.7). Both are now proved.
- **zCDP.** The rounds sum to exactly `ε²/(64 ln(2/δ))`, which converts to at most `(ε/2, δ/2)`. The noise formulas for both round types match their budgets.
- **Independent run.** I re-implemented it with the paper's own `k0 = 2841` and `ρ_0` (`C_base = 1`), where `verify.py` uses smaller values. On a 62,841-user profile that triggers Stage 2, no point was clipped, the induction `‖μ̂_t − μ‖ ≤ ρ_t` held each round, and the error was 1.8 times `√(d/M_eff)`.

### 2.3 Algorithm 3 (new SCO mechanism): correct

**Privacy.**
- The SVT noise scales are the standard ones for budget `ε/4` and sensitivity `2/k0`.
- The bad-event bound needs `k0 ≥ (8192/ε) ln(2(TJ+1)/δ)`, which is exactly (3.8). It gives `δ/4`.
- On the safe event, at least one of `D, D'` passes at every prefix, so Lemma 3.1(2) applies to every anchor.
- Ball clipping is 1-Lipschitz in its centre. The bucket sums use only `|B_ℓ| ≤ |U_ℓ|` and `ρ_ℓ ≤ √2 r_i`, both true. The tail bucket is right because `2^{−J} ≤ 1/n²`.
- The Gaussian part converts to at most `0.4ε`, within its `3ε/4` share.

**Utility.**
- **No hidden multi-user leakage.** The transfer step compares `(S_i, x_t(S))` with `(S_i, x_t(S^{(i)}))`, which changes one user only. A union bound over `nT` pairs costs at most `3β/8`.
- The rest of the event is deterministic. Every `g_j` in `U_ℓ` is within `ρ_ℓ` of `∇F(x_t)`, so the anchor is too, and `(1 + √2) r_i < 3 r_i`.
- **The coupling is valid.** `F − F*` is non-negative, so the good-event indicator can be dropped from the unclipped term. The failure cost is at most `(β/2 + δ/4) LD`.
- The optimization and stability bounds then give (3.9).

**Attack.** Over 26,181 admissible two-sided instances with 2 to 5 buckets, the gradient change reached at most 0.112 of `Δ_g`. No violations.

### 2.4 Lower bounds: correct

I recomputed every constant in Theorem 2.4 (all four parts) and Theorem 2.5. All hold. The `d = 1` SCO proof, the Fano step and the group-privacy step are right.

### 2.5 Theorem 4.3 (unknown **m**): privacy correct, utility statement needs repair

- **`h_var` sensitivity at most 3.** Verified for entering, leaving and replaced users.
- **Anchor bound.** The constants give 17.4, below 18. My worst structured ratio was 0.139.
- **Public calibration.** `K_pub`, the weights, the radii and the scale split depend only on released quantities. Budgets sum to `ε` and `7δ/8`.
- **Step 1.** Both count conditions follow from rank error at most `k0/2`. Cohen et al., Theorem 3.7, supports the stated `log* · log(1/δ)/ε` scaling.
- **Defects:** R2-P1-1, R2-P2-2, R2-P2-3 and R2-P2-4.

---

## 3. Required changes (P1)

### R2-P1-1. Theorem 4.3 does not give the expected-risk rate it states

The theorem claims `R_priv(m) = Õ(R_known(m̃^(2k0priv)))` with the rates "of Theorems 3.2 and 3.3". For Tasks 1b and 2, those rates are **expected** risks, obtained by setting `β = 1/√M_eff`.

That choice is not available here:
- `M_eff` is private, and `β` enters the public threshold through `log(1/β)/ε`.
- A fixed `β` leaves an expected-risk floor. Steps 1 and 2 can fail (quantile error, Gaussian count noise beyond `Δ_N`), and the size test can then output `⊥`. The proof gives no bound on this probability that shrinks with **m**. Cohen et al.'s own guarantee has failure probability `O(δ log*|X|)`.
- The known-**m** rate on `m_i ≡ M` is about `1/√(nM)`, which tends to 0 as `M` grows.
- Taking the worst case `β ≤ 1/√(n M_max)` costs `Ω(log(n M_max)/ε)` users. At `log₂ M = 10⁴` and `n = 10⁶` that is about 3,470 users before constants. The `log*(log M_max)` dependence, which is the point of the theorem, is lost.

**Fix.** State Theorem 4.3 with probability at least `1 − β` for a fixed public `β`. Say explicitly that expected risk needs the extra `log(n M_max)/ε` users, or is open. Adjust the "matching" claim in summary item 4: the two bounds match only in the `log*` factor, not in `log(1/δ)`.

### R2-P1-2. Wrong author lists and venue in the literature table

I checked these against the arXiv pages:

| arXiv ID | Paper says | Actual |
| :-- | :-- | :-- |
| 2405.13453 | Zhao–Li–Xiong–Wang | Zhao, Lai, Shen, Li, Wu, Liu |
| 2212.09980 | George–Levy–Suresh | George, Ramesh, Singh, Tyagi |
| 2405.20405 | Agarwal–Jetha–Kamath–Singhal | Agarwal, Kamath, Majid, Mouzakis, Silver, Ullman |
| 2110.10132 (FriendlyCore) | STOC 2022 | ICML 2022, per its arXiv comment |

- The first row is described as the "closest high-dimensional competitor", so the error matters.
- arXiv:2405.20405 is also described as "heterogeneous-contribution". Its abstract says each of `n` people has `m` samples, which is the uniform setting.
- FriendlyCore's venue is wrong in three places: the table, the Lemma 3.1 text, and the revision notes.
- The other entries I re-checked have correct authors: Acharya–Sun–Zhang, Acharya–Liu–Sun, Cohen et al., Rameshwar–Tandon, Kent–Berrett–Yu, Lowy–Liu–Asi and Ghazi et al. 2025.

**Fix.** Correct the four rows. Re-check every remaining name against its source.

### R2-P1-3. `verify.py` does not execute Algorithm 3, and Section 5.3 says it does

Suite 6C is labelled "REAL Alg 3" and "literal". The code departs from the algorithm as follows:

| Quantity | Algorithm 3 | Suite 6C |
| :-- | :-- | :-- |
| `σ_g` | `4 Δ_g √(T ln(2/δ))/ε` | `0.04 Δ_g √T/ε` (381 times smaller at `δ = 10⁻⁶`) |
| SVT threshold noise at `k0 = 32` | 0.5 | 0.0001 |
| `k0` | at least 159,396 by (3.8), at `T = 10`, `δ = 10⁻⁶` | 32 |
| `T` | at least `M_eff` | 10 |

Calibrated to the paper's own `Δ_g`, that Gaussian noise certifies only `ε ≈ 444` at `δ = 10⁻⁶`.

**The check is also vacuous.** Two user gradients on this loss can differ by at most `2·sigmoid(1) = 1.462`. The smallest pairwise test radius is 1.479 and the smallest clip radius is 1.569. The SVT deficit is therefore 0 and nothing is clipped, for **every possible dataset**. The run is plain noisy gradient descent.

**Other gaps in Suite 6:**
- **6A uses `k0 = 1215`.** The paper's formula gives 2841. It also starts `ρ` several times below the stated `ρ_0`. Stage 1, Stage 2 and the clipping code are otherwise genuine, and there is no true-mean peeking.
- **6B never reaches Stage 2.** The header advertises "Stage 2 clipping" for Algorithm 2, but the run ends in Stage 1. The uniform-weight comparison is computed and then ignored.
- Section 5.3 describes a "Huber/linear loss". The code uses logistic loss.

**Fix.** Either call 6C a reduced-noise illustration in both files, or run the literal algorithm. The literal version is feasible for `d = 1` with a linear loss, as below. Add a test in which the SVT and clipping can actually trigger.

**My literal run** (`d = 1`, linear loss, `ε = 1`, all constants as printed):

| `n` | `k0` | `T` | excess risk / LD | `1/√M_eff` |
| :-- | :-- | :-- | :-- | :-- |
| 3.5·10⁶ | 480,073 | 3.5·10⁶ | 0.148 | 5.3·10⁻⁴ |
| 3.2·10⁷ | 544,119 | 3.2·10⁷ | 0.126 | 1.8·10⁻⁴ |
| 3.0·10⁸ | 609,956 | 3.0·10⁸ | 0.018 | 5.8·10⁻⁵ |

These are single runs. They agree with the theorem, but its polylog factor is large: here the noise term alone exceeds `LD` at `n = 3.5·10⁶`, and the bound becomes informative only at tens to hundreds of millions of users. The paper should say this.

---

## 4. Smaller items (P2)

1. **`k0` misses Lemma 3.1's hypothesis.** With `δ_test = δ/4` the lemma asks for `(1024/ε) ln(16/δ) + 1`, but Algorithm 1 sets `(1024/ε) ln(4/δ) + 1`. No harm results, because `τ < k0/128` still holds directly (`e^{1/4} − 1 < 0.29`). State that line, or enlarge `k0`.
2. **Theorem 4.3 contraction, `3/8`.** The split tests `w(2^ℓ)`, but users at scale `ℓ` can have `w(m)` up to twice that. With the proof's own constants the factor is up to 0.529 at `δ = 1/4`, and 0.462 at `δ = 10⁻³`. Halve `θ_A` in Section 4.
3. **Theorem 4.3, `W_B ≥ Σ_{B_pub} w(m̂_i)` is false.** Undercounting at a scale in `A` creates proxy users at a scale in `B` that has none. The loss is at most `2Δ_N w ≤ M̂_eff/384`, so one extra line repairs it.
4. **Theorem 4.3, `M̂_eff = Θ(M_eff(m̃^(2k0priv)))`.** Only the lower bound holds. Step 1 may stop near rank `k0/2`, making `M̂_eff` far larger. Only the lower bound is used.
5. **Theorem 4.1 needs a metric.** It allows a factor `F(n, d, ε, δ)`, but the known-**m** expected-risk bounds for Tasks 1b and 2 carry `√log M_eff` through `β`. State the separation for error with constant probability, which the reduction already supports.
6. **`α_log` omits `1/ε`.** The displayed expression contains `√Λ_d ∝ 1/ε`, so the simplification should read `Õ(log(d log(n/β)/ε))`.
7. **Algorithms are not fully explicit.**
   - `C_0`, `C_base` and `C_2` are never given values, though noise and clip radii depend on them.
   - The runtimes omit the cost of reading samples, `O(d Σ m̃_i)`, per pass for Algorithm 3.
   - Exact Gaussian-smoothed gradients have no stated polynomial-time method, and need the loss extended beyond `W`.
8. **Section 5.2, item 2.** For Tasks 1b, 2 and 3 no analogue of Theorem 2.5 is proved, so the gap is unbounded on the whole window `(k1, k0)`. The scope note says this; the list of open windows should too.
9. **Two harmless false statements.**
   - Prop 1.3(4): `|{i : m_i ≥ τ}| = ⌊n/√τ⌋` fails because of the ceiling. At `τ = 2` the count is `n − 1`. The order is right.
   - Theorem 4.1, Task 3: the excess-risk bound `≥ |θ̂ − θ|²/16` fails near angle `π` (`½` against `0.617` at `ŵ = 0`). It holds for small error, which is all that is used.
10. **Stale text.**
    - Summary item 4 and the Kaplan/Cohen table row cite "Theorem 4.2" for what is now Theorem 4.3.
    - `verify.py` still contains "Wait:" scratch comments (lines 422, 640, 644).
11. **Finite-sample remark.** Add the practical note on Theorem 3.4's constants from R2-P1-3.

---

## 5. Framing

The verdict line now reads "Conditional / Partial Characterization", which is accurate. I found no remaining "Solved" claim, no pure-DP characterization and no unconditional "every **m**" matching claim. The open regimes are listed honestly. The one remaining overclaim is "matching private-**m** upper bound" (R2-P1-1).

## 6. Reproducibility

- `python3 verify.py` exits 0 in 6.6 s, with all suites reporting PASS. I ran a copy, so nothing was written to this folder.
- The passes for Suites 1–5 and 7 support what they claim. Suite 6 is qualified in R2-P1-3.
- **My scripts**, in a temporary folder that a reboot may clear:
  - `/tmp/claude-1000/-home-mfine--t3-scratch-2026-12-16-act-as-the-review-sub-afc866d9/eb518f30-ec4a-4abb-a6a2-6db9d6753914/scratchpad/scripts/r2a.py`: Lemma 3.1 and Theorem 4.3 sensitivity attacks, `k0` hypothesis.
  - `/tmp/claude-1000/-home-mfine--t3-scratch-2026-12-16-act-as-the-review-sub-afc866d9/eb518f30-ec4a-4abb-a6a2-6db9d6753914/scratchpad/scripts/r2b.py`: noise audit of Suite 6C, literal Algorithm 1.
  - `/tmp/claude-1000/-home-mfine--t3-scratch-2026-12-16-act-as-the-review-sub-afc866d9/eb518f30-ec4a-4abb-a6a2-6db9d6753914/scratchpad/scripts/r2c.py`: vacuity of Suite 6C, Algorithm 3 sensitivity attack, Theorem 4.3 contraction.
  - `/tmp/claude-1000/-home-mfine--t3-scratch-2026-12-16-act-as-the-review-sub-afc866d9/eb518f30-ec4a-4abb-a6a2-6db9d6753914/scratchpad/scripts/alg3.c`: literal Algorithm 3. Clipping is also inactive in this run, so it tests noise scale and utility; the sensitivity attack in `r2c.py` covers the rest.
- **Limits of this audit.** I checked the cited papers' authors and arXiv comments, plus the interior-point theorem in Cohen et al. I did not re-derive the other cited theorems.

## 7. Path to acceptance

Fix the three P1 items. I would then recommend **ACCEPT** for the claim as now framed, with the P2 items handled as routine corrections. No further full review is needed.
