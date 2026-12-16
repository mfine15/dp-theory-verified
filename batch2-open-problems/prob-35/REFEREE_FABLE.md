# Referee Report: DP Open Problem #35 (Heterogeneous User-Level DP)

**Date:** 2026-12-16
**Audited files (unmodified):** `SOLUTION.md` (sha256 `d7ede2dd…475d`), `verify.py` (sha256 `2b5101c4…c810`)

## Verdict: MAJOR REVISION. The "Solved" label must be withdrawn.

There is a real result here. The water-filling identities, the partition duality, the head-drop and score-attack lower bounds, and a repaired Algorithm 1 together give matching rates up to logs for mean estimation, on profiles with `m_(1/ε) ≍ m_(k0)`.

The submission claims much more than that, and several of the extra claims are false:

1. The ℓ2 lower bound (2.7) is false for large `k`.
2. The "Θ̃ for every **m**" table is false in low dimension.
3. The pure-DP "known-**m** needs only `O(1/ε)` users" claim is false, which makes the pure-DP separation vacuous.
4. The polynomial-time variant of the PTR test is not private.
5. The DP-SCO user threshold grows with `log m`, contrary to the claim that it is independent of `M_max`.
6. The functional presented as "the central discovery" appears, for `d = 1`, in a paper the submission cites (Cummings et al. 2022, Eq. (9)).

| Component | Status |
| :-- | :-- |
| Thm 1.1 (three forms, partition duality) | **Correct** |
| Prop 1.2 (monotone, quasi-subadditive, `log² n` sandwich) | Statement survives; one proof step false |
| Prop 1.3 (naive baselines) | Mostly right, unproved; item 5 wrong |
| Lemmas 2.1, 2.2, 2.3 | **Correct** |
| Thm 2.4 Gaussian / bounded mean, RMSE | Correct after small repairs |
| Thm 2.4 discrete ℓ2, (2.7) | **False** when `M_eff ≪ k` |
| Thm 2.4 discrete TV, (2.8) | Statement fine; **proof fails as written** (arithmetic) |
| Thm 2.4 DP-SCO, (2.9) | Correct for `d ≥ 2`; `d = 1` asserted only |
| Thm 2.5 | Correct for Gaussian mean after constant repairs; does not cover Tasks 1b, 2, 3 |
| Lemma 3.1(2), `19 r/|T|` | **Correct** |
| Poly-time remark after Lemma 3.1 | **False; breaks DP** |
| Algorithm 1 / Thm 3.2 | Private with the exact count; **utility fails as written**, repairable |
| Algorithm 3 / Thm 3.4 | Private with the exact count; utility proof has a gap; threshold misstated |
| Remark 3.5 (pure DP) | Unproved sketch |
| Thm 4.1 approx-DP, Tasks 1–2 | Correct after a constant repair |
| Thm 4.1 pure DP | **Vacuous; its comparison is false** |
| Thm 4.1 Task 3 separation | **Not established** |
| Thm 4.2 | Sketch only; Step 1 false as stated; citation wrong |

---

## P0: false or unsupported headline claims

### P0-1. The ℓ2 lower bound (2.7) and table row 2a are false

Take `m_i = 1`, `ε = 1`, `k = n²`, `δ = 1/(10⁵k)`. All hypotheses hold once `n` is large. Then `M_eff(m; k/ε²) = n²/(n+k) ≈ 1`, so (2.7) claims an RMSE of at least a universal constant `c₂`.

**Counterexample.** Release the Gaussian histogram `y = p_emp + Z` and project onto the simplex. First-order optimality of the projection gives

`‖p̂−p‖² ≤ ⟨y−p, p̂−p⟩`, hence `E‖p̂−p‖² ≤ 1/n + 4 E‖Z‖_∞ = O(1/n + √(log k · log(1/δ))/(εn)) → 0`.

| n | k | claimed shape `1/√M_eff` | proven RMSE upper bound |
| :-- | :-- | :-- | :-- |
| 10⁶ | 10¹² | 1.000 | 0.0195 |
| 10⁸ | 10¹⁶ | 1.000 | 0.0022 |
| 10¹² | 10²⁴ | 1.000 | 0.00003 |

No universal `c₂` survives. Simulation at `n = 3000, k = 10⁶` gives error 0.043 on the paper's own hard family, against a claimed rate of 0.334.

This was already known. Acharya–Sun–Zhang (ALT 2021, arXiv:2004.06830, Thm 9) give item-level ℓ2 sample complexity `O(1/α² + log k/(α²ε))` for `α > 1/√k`. That paper is not cited.

**Where the proof breaks.** With `B = min(1/4, 20√k α₂)`, the case `B = 1/4` yields only `α₂ ≥ 1/(80√k)`, not a constant. The argument proves `c·min(1/√k, 1/√M_eff)`.

**Consequences.** Theorem 3.3's ℓ2 upper bound is also suboptimal in this regime, so Algorithm 2 is not profile-optimal there. The TV claim is unaffected.

**Fix.** Restrict ℓ2 to `M_eff ≳ k`, or prove the sparse-regime rate, which needs a new heterogeneous analysis.

### P0-2. The "Θ̃ for every profile **m**" claim is false, and the open window is misdescribed

The table asserts `Θ̃(·)` in `M_eff(m̃^(k0))` with `k0 = Θ(log(1/δ)/ε)` for every **m**.

**Counterexample (Task 1b, d = 1, B = 1).** Let `K = c·ln(1/δ)/ε < k0` users have `m_i = M → ∞`, and let the rest have `m_i = 1`. The table's rate is about `1/√n + √ln(1/δ)/(εn)`, since the cap is 1. Instead, run the exponential mechanism on the heavy users alone, over a grid of spacing `α = e^{−εK/4}`, scoring each grid point by the number of heavy means within `α`. The expected error is at most `3e^{−εK/4} = 3δ^{c/4}`.

- For any constant `c > 0` this beats the table's rate by a super-polynomial factor once `ln(1/δ) ≫ log n`. The hypotheses permit that, since `δ` is only bounded above.
- With the paper's own `k0 = 128 ln(16/δ)/ε`, `ln(1/δ) = 50` and `K = 3200`: log-risk ≤ −799, against the paper's −4.8.
- The same argument gives `δ^{c/(4d)}` in fixed dimension `d`.

**Section 5's accounting is therefore wrong in four ways:**

- It says the only open window is `d ≫ log(1/δ)`. Low dimension has a window too, and there the upper bound is provably not optimal. The correct cap scale is `min(d·log, log(1/δ))/ε`, not `log(1/δ)/ε`.
- The window is not "razor-thin" in risk. The ratio of upper to lower bound is unbounded as `M → ∞`.
- A constant-factor window also remains. Theorem 2.5 drops `c′·log(1/δ)/ε` users with `c′` small, while Algorithm 1 caps at `128·ln(16/δ)/ε`. A profile with its heavy tier between the two has an unbounded gap.
- The executive summary says both "every **m** ∈ ℕⁿ" and "one isolated micro-window". These contradict each other.

**What is actually proved:** matching up to polylogs and `√log(1/δ)` when `m_(k1) ≍ m_(k0)`.

### P0-3. Pure ε-DP: the claimed characterization and separation are both false

**Known-m needs `Ω(log M/ε)` users, not `O(1/ε)`.** Take `d = 1`, `|X| ≤ 1`, public uniform `m_i = M`. Pack `N ≍ √(nM)/F` means at spacing `2α`. Changing all `n` users costs `e^{nε}`, so `N ≤ 1.5e^{nε}` and

`n ≥ ln(√(nM)/(1.5F))/ε`.

The paper's "unknown-**m**" lower bound is only `log log M_max/ε`. At `log₂M = 10⁴`, known-**m** already needs about 3500 users, against a claimed separation bound of about 9.

**Consequences:**

- **Theorem 4.1(2) is vacuous.** Its hypothesis (achieving the `1/√M_eff` rate) already forces `n ≳ log M_max/ε`, even when **m** is public. The reduction shows no price for hiding **m**.
- **The paper contradicts itself.** Remark 3.5 and Theorem 4.2 use `k_pure = Θ(d log(R/α)/ε)`, which contains this `log M` term. Theorem 4.1 and the summary say `O(1/ε)`.
- **"Matches for every profile" under pure DP is unsupported.** The lower bound drops `cd/(2ε)` users, while the upper bound caps at `C·d·log(R/α)/ε`. A heavy tier between them gives an unbounded gap.
- **Scope.** The pure-DP lower bound is proved only for Gaussian means, and the upper bound is a remark without proof. Nothing is shown for Tasks 2 and 3.

### P0-4. The polynomial-time PTR test is not differentially private

The remark after Lemma 3.1 claims `h_poly(D) = max_j |{j′ : ‖y_j − y_j′‖ ≤ 2r}|` has sensitivity at most 2. **Its sensitivity is `|T| − 1`.**

Put one user at the origin and the other `|T|−1` at `2r·e_1, 2r·e_2, …`. The pairwise distances are `2√2·r > 2r`, so `h_poly = |T|`. Move the centre user away and `h_poly = 1`. I confirmed this in code for `|T| = 16, 64, 200`.

At `|T| = 973` with noise scale `4/ε₁`, the pass probability goes from `1 − 1.2·10⁻⁷` to `5.9·10⁻¹⁰⁰`. That is a complete privacy failure. Orthogonality is only for convenience: dimension `O(log|T|)` is enough to place that many points at pairwise angles above 60°.

**Consequences.** The exact count `h_T` is a densest-ball problem with no polynomial-time algorithm given for growing `d`. So "explicit, polynomial-time algorithms", the `O(n²d + …)` runtime in Theorem 3.2, and "runs in polynomial time" in Theorem 3.4 are all unsupported.

**Fix.** Use the average degree `(1/|T|) Σ_j f_j`, which does have sensitivity at most 2, as in FriendlyCore. Then redo Lemma 3.1 with new constants.

### P0-5. The DP-SCO user threshold depends on log m, so there is no Task 3 separation

Algorithm 3 sets `T ≥ ⌈M_eff⌉` and `k0^SCO = (512/ε) ln(16(T+1)/δ)`. Hence `k0^SCO ≥ (512/ε) ln M_eff`, which is unbounded in **m**.

- The stated simplification `Õ(log(nd/δ)/ε)` is wrong. It drops `log m`.
- The definition is circular: `T` depends on `M_eff(m̃^(k0))`, and `k0` depends on `T`. A fixed point exists by monotonicity, but this must be stated.
- The utility theorem also needs `δ ≤ β/(4nT)`, so `δ` must shrink with the sample counts.
- The summary claims known-**m** needs only `O(log(1/δ)/ε)` users for all tasks, "even `M_max = ∞`". For Task 3 the proved requirement is `Ω(log M_max/ε)`, which is far above the `log*(log M_max)/ε` lower bound for unknown **m**. **No separation is established for Task 3.**

### P0-6. The "central discovery" is prior art in one dimension, and this is not disclosed

Cummings–Feldman–McMillan–Talwar (NeurIPS 2022, arXiv:2307.15835) treat the i.i.d. case `σ_p = 0` with unequal `k_i` explicitly in Section 4.3. Their Eq. (9) is

`min_k  [ p(1−p) Σ min{k_i, k} + 6p ln(2/β) k/ε² ] / ( Σ min{k_i, √(k·k_i)} )²`.

Up to constants and logs this is exactly `1/M_eff(m; Λ)` with `Λ ≍ log/ε²`, in the form of the submission's own (1.3). Further overlaps:

- The weights `min{k_i, √(k·k_i)}` are identical to (1.2).
- Lemma 5.2 proves those weights optimal among noisy linear estimators.
- Theorem 5.1 and Corollary 5.6 give a matching lower bound, among unbiased estimators.
- Section 4.4 treats private `k_i`.

The literature table says only that the paper "does not characterize high-dim". That omits the direct precedent for the functional, the weights, and the private-**m** question.

**What is new relative to Cummings et al.:** lower bounds without the unbiasedness restriction, dimension `d`, the closed dual and partition forms, TV and SCO, and the interior-point reduction. The paper should claim exactly these.

---

## P1: proofs or algorithms that fail as written

**P1-1. Algorithm 1 as specified diverges.** With the stated threshold `1/(4√Λ)` and budgets `ε_t = (ε/8)2^{−(T−t)/4}`, the per-round factor multiplying `ρ_{t−1}` is 42 down to 12 at `n = 10⁴, δ = 10⁻⁹`, not ½. The authors noticed: the proof contains the literal text "Wait: check the contraction factor", then switches to a different threshold and budget schedule. That modified algorithm does work by my check, including its zCDP total. It must be the one stated, with privacy and the "`α_log = 1` when `M_eff ≥ 16 m_(k0)`" claim re-derived for the new threshold.

**P1-2. The TV lower-bound proof has an arithmetic error that voids it.** The proof claims `√(0.06k)·π·√(k/2) < 0.55r`. With `r = k/2` the left side is `0.544k = 1.088r`. The Stein sum is then bounded below by a negative number, so nothing follows. Fix: take `B = min(1/4, 1000α₁)`, which gives `0.344r`, and carry the constants through. Also use the `[0, B]`-scaled loss in Lemma 2.1. The `[0,1]` option leaves an additive `δ/ε` term that is not proportional to `α₁`.

**P1-3. The SCO utility proof misuses DP generalization.** The bound `‖c_t − ∇F(x_t)‖ ≤ r_avg` is justified by "vector concentration + DP generalization". The transfer inequality is for one user's data. The event here depends on all `|T*|` users, so transferring it costs `e^{ε|T*|}`. One-user DP allows a per-user bias of order `ε·r_anc`, which exceeds `r_avg = r_anc/√|T*|` once `|T*| > 1/ε²`. The B-dominant case needs `r_avg`, so (3.7) is unproved there. The boxed algorithm also differs from the one analysed (A/B split, radius `2(r_i + r_avg)` in place of `5r_i`).

**P1-4. The expected-risk claims do not follow.**
- The table states `E‖·‖`, but (2.5)–(2.7) bound RMSE, which is larger. The lower bounds therefore do not give the table's claim. The truncation trick used for TV repairs this.
- Algorithm 1 outputs `⊥` with positive probability even on perfect data, because of Laplace tails. For Task 1a with unbounded `R`, no output is specified and the worst-case expected error is not finite.
- For bounded means, the failure probabilities `β = n⁻²` and roughly `δ` do not shrink with **m**, so they dominate `B/√M_eff` once `M_eff ≫ n⁴`. Truncated Laplace noise plus `β ≤ 1/√M_eff` fixes most of this, at the cost of a `log M_eff` factor.

**P1-5. The interior-point constant is wrong.** Step 5 claims `2√(2n)/B^{1/4} ≤ 0.05` with `B = 10⁶nF⁴`. The expression equals `0.089·n^{1/4}/F`, which is 0.89 at `n = 10⁴, F = 1`. Even the tight density bound gives 0.25. Use `B ∝ n²F⁴`. The conclusion (4.1) for Tasks 1–2 then holds.

**P1-6. Theorem 4.2 is a sketch containing a false step, and "matching" is wrong.**
- Step 1 asks for a scale whose suffix count lies in `[½k0, 2k0]`. For a uniform profile every suffix count is 0 or `n`, so no such scale exists. State it as `N_ℓ ≥ ½k0` and `N_{ℓ+1} ≤ 2k0`.
- "Identical sensitivity bound" under private membership in `T` is asserted, not proved. `|T|` itself is private, and it sets the thresholds and the noise scale.
- Task 3 (denominator bias at every gradient step) is not addressed.
- **Wrong citation.** `2^{O(log*)}` is the earlier bound. Kaplan et al. (COLT 2020) prove `Õ((log*|X|)^{1.5})`, and Cohen–Lyu–Nelson–Sarlós–Stemmer (arXiv:2211.06387) prove `Õ(log*|X|)`. As written, the upper bound is exponentially far from the `log*` lower bound in this parameter.
- The recovered risk is at cap `k0^priv`, not `k0`. These can differ without bound, so "recovers the exact known-**m** functional" is misleading.

**P1-7. `verify.py` does not test what it reports.** See the section below.

---

## P2: smaller errors

1. **Prop 1.2(3):** the step `m_max/n ≤ M_th` is false for large `Λ` (it failed on 2765 of 9018 test cases). Use `M_eff(B₀) ≤ min(Σm, (Σ√m)²/Λ)`. The final bound held everywhere I tested, using at most 2.5% of the stated constant.
2. **Discrete score:** the formula for `s_{i,j}` is too large by a factor of 2 (finite differences give 4.17, the paper's formula 8.33). The true second moment lies in `[8m/k, 10.7m/k]`. The identity (2.4) fails with the printed score, though the conclusion survives.
3. **Thm 2.4 Part 1:** `1600dα²m ≤ 1600dα̃²m` assumes `α ≤ α̃`, which need not hold. Bound by `max(α, α̃) ≤ √3α`. The same slip occurs in Part 3.
4. **Thm 2.4 Part 1:** the displayed chain gives `3.59α²`, not `3α²`, at `d = ε = 1`. Using `(e−1)/ε` in place of `2e/ε` gives 2.99. The case `20α > R` is also skipped.
5. **(2.12):** the proof gives `Σ min(1, ·) ≥ k_cap/2`, not `2k_cap`. After dropping `k_cap` users that leaves nothing. Shrink `c′`.
6. **Fano and packing:** the steps need `M` above a constant, so small `d` needs a separate line.
7. **Lemma 3.1:** `h_T` values strictly between `7|T|/8` and `7|T|/8 + 1` are covered by neither case when `8 ∤ |T|`.
8. **Prop 1.3(5):** uncapped weights do not "violate privacy". Noise scaled to sensitivity keeps DP; what fails is localization and utility. Item 2's "2500×" is about 1180×. Item 4 analyses discarding users below the threshold, not the clipping of Amin et al. My calculation for true clipping changes it only by a constant, but the paper should prove it.
9. **Thm 4.1:** "even when evaluated on `m_1 = … = m_n = 1`" is not shown, because the reduction uses varying profiles. Also `y` lies in the interval `[x_(1), x_(n)]`, not in the set `{x_(1), …, x_(n)}`.
10. **Thm 2.4 Part 4, d = 1:** "standard Le Cam" needs to be written out. I believe it is true via a KL-plus-coupling argument.
11. **Thm 1.1:** Sion is applied to a function not shown to be concave in `u`. Apply it to the primal form, which is convex in `w` and linear in `v`.
12. **Practical note:** `log*(log M)` is at most 5 for any physical `M`. The approx-DP separation is asymptotic only, and the paper should say so.
13. **Tone:** remove "completely airtight", the exclamation marks, and the stream-of-consciousness text.

---

## What I checked and could not break

- **Theorem 1.1**, all parts, by hand. The constant `2√2` is valid.
- **Quasi-subadditivity** with constant 2 (observed maximum 1.986, so it is nearly tight).
- **Zipfian `Θ(log² n)`**, including the edge `Λ = n` that `verify.py` skips: ratio/ln²n stays in 0.70–0.73 for `n` up to 2·10⁵.
- **Lemma 2.2**, including truncation, `δ = 0`, and the sign conventions.
- **Lemma 3.1(2).** The true constant is at most 18.3. My hill-climbing attack reached only 24% of the bound.
- **Algorithm 3 worst-case privacy with the exact count `h_T`.** The SVT noise scales (8/ε, 16/ε) are standard. The union bound over `T` rounds is right, clipping is 1-Lipschitz in its centre, and the sensitivity `10 max(w_i r_i) + 19 r_anc/|T*|` and the zCDP total are correct. Subject to P0-4 and P2-7, I found no privacy break.
- **The weight claim `Σ_B w* ≥ ½`** held in 20,888 random splits (minimum 0.503), but it is not proved. An easy argument gives only ¼, which suffices up to constants.

---

## `verify.py` audit

It runs in 2.6 s and reports all seven suites passing. I reproduced that. The passes do not support the claims made for them:

| Suite | Problem |
| :-- | :-- |
| 1–4 (algebra) | Sound and useful. Zipf is tested only at `Λ = n²`. |
| 5 ("adversarial" sensitivity) | Random perturbations reaching 9% of the bound. Never tests `h_T`, `h_poly`, or the PTR test, so it misses P0-4. |
| 6A (mean) | **Stage 1 is never run.** The clipping centre is the true mean plus small noise. Uses `k0 = 16`; the algorithm prescribes 1534 at these parameters, more than the `n = 200` users. |
| 6B (discrete) | No clipping at all, though noise assumes it, so the simulated mechanism is not DP. Only `k = 16`, so it misses P0-1. |
| 6C (SCO) | No anchor, SVT, or clipping. The loss is a strongly convex quadratic, not the general convex case. |
| 7B (Stein) | Gaussian only, so it misses the factor-2 error in the discrete score. |
| 7C (interior point) | Uses a synthetic near-optimal estimator with base 100, not the paper's `B`. It tests rounding only. |

"End-to-end simulations of Algorithms 1–3" in Section 5 is inaccurate and should be removed or made true.

---

## Literature audit (through December 2026)

**arXiv IDs:** every arXiv ID cited resolves to the stated authors and title. The venue details I checked for Amin et al. 2019, Bassily–Sun 2023 and Ghazi et al. 2023 (oral) are correct. Lowy (arXiv:2611.28460, 21 Nov 2026) exists and uses a uniform `m`.

**Corrections:**
- **Cummings et al. 2022:** materially under-described (P0-6).
- **Kaplan et al. 2020:** wrong bound attributed (P1-6).
- **Rameshwar–Tandon:** I could not confirm "IEEE ISIT 2025". DBLP lists only the preprint, and one project page says ISIT 2026. Cite the arXiv version until confirmed.
- **Kent–Berrett–Yu:** now published in JASA (2026).
- **Levy et al. 2021 and Liu et al. 2020:** both state extensions to unequal `m_i` by replacing `m` with the median. Levy et al. explicitly leave optimal rates for arbitrary `m_u` to future work. That supports the problem's motivation and should be quoted.

**Missing and needed:**
- Acharya–Sun–Zhang, ALT 2021 (arXiv:2004.06830). Contradicts (2.7).
- Zhao et al., NeurIPS 2024 (arXiv:2405.13453). High-dimensional user-level mean estimation with an explicit unbalanced-user theorem (Thm 5). This is the closest high-dimensional competitor.
- Cohen et al. (arXiv:2211.06387), for the `log*` upper bound.
- Epasto et al., NeurIPS 2020. Smooth down-weighting of heavy users.
- Cai–Wang–Zhang, "Score Attack" (arXiv:2303.07152). Section 2 uses this method by name without citing it.
- Agarwal et al. (arXiv:2405.20405), person-level mean estimation; George et al. (arXiv:2212.09980), unequal contributions in the continual setting.
- FriendlyCore, propose-test-release and SVT are all used without citation.

**Esfandiari et al. 2022** also prove that `Ω(log(1/δ)/ε)` users are necessary even with infinitely many samples each (their Lemma 9). The paper should use this when discussing the head cap.

I found no 2024–2026 paper that already gives the full high-dimensional heterogeneous characterization. This rests on targeted searches, not an exhaustive review.

---

## Prioritized fix list

**P0 (required before any "solved" claim)**
1. Restrict (2.7), (3.6) and row 2a to `M_eff ≳ k`, or solve the sparse ℓ2 regime.
2. Replace "every **m**" with the proved condition `m_(k1) ≍ m_(k0)`. Rewrite Section 5 with the low-dimensional and constant-factor windows, and cap at `min(d log, log(1/δ))/ε`.
3. Withdraw the pure-DP characterization and Theorem 4.1(2).
4. Replace `h_poly` with an average-degree statistic and re-prove Lemma 3.1; otherwise drop all polynomial-time claims.
5. State `k0^SCO` with its `log M_eff` dependence, resolve the circular definition, and withdraw the Task 3 separation.
6. Credit Cummings et al. for the one-dimensional functional and weights, and restate the contribution.

**P1**
1. State the corrected Algorithm 1 and prove that version.
2. Fix the TV constant.
3. Repair the anchor concentration step in Theorem 3.4.
4. Align the risk metrics and handle `⊥` and the failure probabilities.
5. Fix `B` in Theorem 4.1.
6. Turn Theorem 4.2 into a proof, with the correct threshold bounds.
7. Make `verify.py` run the actual algorithms, and add tests for `h_poly`, large `k`, and the discrete score.

**P2:** the 13 items above, plus the missing citations.

**Suggested honest title claim:** *"Near-optimal user-level private mean estimation, and TV distribution estimation, under known heterogeneous sample counts, for profiles without an intermediate ultra-heavy tier."* DP-SCO can be added once P1-3 is repaired.

---

## Reproducibility

My checks are pure Python. They are in a temporary folder that a reboot may clear:
- `/tmp/claude-1000/-home-mfine--t3-scratch-2026-12-16-act-as-the-review-sub-ff312664/65db5620-f373-4ff2-995e-3947a9021246/scratchpad/scripts/ref1.py` (takes the `prob-35` directory as its argument): sandwich, Zipf edge, TV constant, discrete score, interior-point constant, Algorithm 1 contraction, weight split.
- `/tmp/claude-1000/-home-mfine--t3-scratch-2026-12-16-act-as-the-review-sub-ff312664/65db5620-f373-4ff2-995e-3947a9021246/scratchpad/scripts/ref2.py`: `h_poly` break, ℓ2 counterexample, low-dimensional window, pure-DP packing, SCO threshold, anchor hill-climb.

The counterexamples in P0-1 to P0-4 are short enough to check by hand from the text above.
