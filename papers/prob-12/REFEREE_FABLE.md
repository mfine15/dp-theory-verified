# Referee report: Open Problem #12, linear-time non-smooth DP-SCO

Reviewed: `SOLUTION.md` and `verify.py` as of 2026-12-15. Sources were read in full text from arXiv where a section or equation is cited below.

## Verdict: MAJOR REVISION

The central upper-bound arithmetic is right, and the feared Gaussian-regime error in Lemma 1 is **not** there. Three things block acceptance:

1. **Corollary 4B is not proved, and its headline is wrong as stated.** The "NO for any per-step subsampled Gaussian mechanism" conclusion fails once batch sizes may vary.
2. **Theorem 2 is a sketch with real gaps.** The "black-box" claim skips the part of Carmon et al. that is not a uniform-batch oracle. Its "exact minimax risk" bullets do not follow from the cited framework.
3. **Novelty is overstated.** Lemma 1(1) is the Bassily–Smith–Thakurta 2014 argument, the lower-bound "match" is already in Menart–Nikolov, and `d = 1` was already near-linear by Bassily–Guzmán–Menart 2021.

The submission says plainly that the full conjecture stays open. That is correct.

## Soundness by result

| Result | Status | Summary |
|---|---|---|
| Lemma 1(1), BBG18 + DRV10 | **Holds**; stated constant not derived | `ε₀ ≤ 1` is enforced, so the classical Gaussian bound is used legitimately. `C₁ = 8√2` does not follow from the proof. |
| Lemma 1(2), pure RDP | **Plausible; citation insufficient** | MTZ19 Thm 11 needs `q ≤ 1/5`, `σ ≥ 4` and two constraints on the order. None are checked. |
| Theorem 1 | **Holds** (polylogs, constants) | One false intermediate remark, harmless. One comparison claim is false. |
| Theorem 2, query exponents | **Gap, repairable** | Exponents check out. The proof omits the multilevel proximal oracle. |
| Theorem 2, "exact minimax risk" | **Unsupported** | Carmon et al. lose `log^{1.5}(n/δ)·log n` in risk. Lemma 1(2) does not apply to their oracle. |
| Theorem 3, part 1 (`d = 1`) | **Airtight** | Kinks and arbitrary subgradient selections are covered. |
| Theorem 3, part 2 (`d = 2`) | **Last iterate airtight; average has a small gap** | The average bound is proved only as `T → ∞`, but stated for every `T ≥ 1`. |
| Proposition 4A | **True; proof has two errors** | Wrong tail exponent, and the null probability is never bounded. Both repaired below. |
| Corollary 4B / "Theorem 4" barrier | **False as stated** | Holds only for a uniform-batch template with an assumed variance condition. |

---

## Critical check 1: Lemma 1

### The `ε₀ ≫ 1` concern does not materialise
- The proof sets `ε₀ = min{1, ε/(16q√(2T ln(2/δ)))}`, so the formula `σ ≥ √(2 ln(1.25/δ₀))/ε₀` is only used where it is valid.
- The resulting noise is `σ_rel ≳ √ln(Tq/δ)`, which is **above** 1. The regime `σ_rel ≪ 1` is never used for an upper bound. It appears only in Proposition 4A, as a lower bound.
- Between the floor used, `√ln`, and the floor proved necessary, `1/√ln`, there is a full `ln(n/δ)` factor. This is fine at polylog resolution, but "tight" should not be used.

### The `δ` budget closes
- Amplification in both directions is correct. I get the sharper `δ₁ ≤ qδ₀` in the removal direction too.
- One replacement step costs at most `(1 + e^{ε₁})·q·e·δ₀ ≤ 7.8qδ₀ ≤ 8qδ₀`. With `δ₀ = δ/(16Tq)` the total is `δ/2`, plus `δ/2` from composition.
- The step `e^x − 1 ≤ 2x` needs `x = 4qε₀ ≲ 1.25`. This holds because the second branch of `ε₀` forces `x < 1`.

### Defects
- **Constant.** Substituting `ε₀, δ₀` gives `16·q√(T ln(2/δ) ln(20Tq/δ))/ε`, whereas `8√2 ≈ 11.3`. Over a parameter grid with `Tq ≥ 1` the proof needs up to 1.69 times the stated noise. Use `C₁ = 24` or rebalance the budget.
- **Degenerate range.** The formula is wrong or undefined when `Tq ≤ δ`. Assume `Tq ≥ 1`, or use `ln(20Tq/δ)`.
- **Part 2.** In the corner `ε ≲ n^{-1/3}, d ≈ ε²n²`, the needed order `ln(1/δ)/ε` can exceed `1/q`, outside the range where the cited theorem gives the stated form directly. Computing the RDP sum numerically for `δ = 10⁻⁶` supported the claimed shape (worst ratio about 1.5 with `C₂ = 1`), so I expect it is true. It needs a proof.

## Critical check 2: Theorem 2

### What is right
Write `κ = 1/α` and `K = (κ√d)^{2/3}`. Carmon et al. (arXiv v2, Thm 3) set their privacy parameter to `β = ε/polylog`, which is where `1/ε` comes from.

- Their own RDP range, `α_RDP ≤ 1/(C β² log²)`, already permits `β ≈ √ε/polylog`. So the `ε^{-1/2}` variant is close to a re-tuning of their parameters.
- Taking `β = 1/polylog` with `(ε₀, δ₀)` amplification gives `Q = κ² + κ^{4/3}d^{2/3}`.
- When composition binds, choose `β = ε√K·n/κ²`. The extra cost is `κ³√d/(εn) ≤ κ²`. A grid over `(d, ε)` exponents found no violation of privacy, of the claimed `Q`, or of `batch ≤ n`.

So no `1/ε` reappears, and I believe the exponent claim.

### What is missing
1. **The oracle is not uniform-batch.** Each iteration also needs a stochastic proximal oracle with small *bias*. A batch of size `B_i` cannot supply it. Carmon et al. use a multilevel estimator with batch `2^J T` and privacy parameter `2^{-J/2}β`, `J` geometric. The submission never mentions it, and its single calibration of `(q_i, ε₀)` does not cover it.
   *Repair:* use `ε₀,ⱼ = 2^{-j/2}ε₀` and `qⱼ = 2^j q`. Level `j` occurs about `2^{-j}K` times, so each level adds `K q² ε₀²` to heterogeneous advanced composition, for one extra log. Counts need a Chernoff event charged to `δ`.
2. **Sampling mismatch.** Their inner solver draws indices with replacement inside a sequential pass. A Poisson batch consumed in one pass breaks the conditional unbiasedness their utility proof uses.
   *Repair:* keep sampling with replacement and cite the matching amplification lemma (Menart–Nikolov Lemma 6, after Bun–Nissim–Stemmer–Vadhan 2015), together with Carmon et al. Lemma 5 at multiplicity one.
3. **A possible gap inherited from the source.** As I read Prop. 9 of arXiv v2, the bias should be `(L/λ)(√d/(β√(Tn)) + 1/√n)`, not `√d/(βn)`, because the top level runs with `2^{-J/2}β`. The stated requirement then needs `KT ≲ n`, which fails exactly in the superlinear regime. The authors should check this against the FOCS version.
   *Likely repair:* add levels up to `2^J ≈ K` with the batch capped at order `n` and `βⱼ = 2^{j/2}βT/n`. These stay at most about `ε` because `κ√d ≤ εn`, and they cost no more per level. I have sketched this, not proved it in full.

### The risk claims
- Carmon et al.'s risk is `1/√n + √(d ln(1/δ))·log^{1.5}(n/δ)·log n/(εn)`. Nothing in the submission removes those logs.
- Therefore the threshold `d ≤ ε²n/(C ln(n/δ) ln(1/δ))`, the risk `√d ln(n/δ)/(εn)`, and the "pure RDP, exact minimax risk globally" bullet are all unsupported.
- Lemma 1(2) concerns the subsampled **Gaussian** mechanism. The ReSQue ball oracle is not one. Its privacy comes from a high-probability drift bound plus output noise.
- Restate Theorem 2 with risk optimal up to polylogs, and the linear regime as `d ≤ min(√n, ε²n/polylog)`.

"Shaving a full `1/ε` everywhere" should read "on the second term". Where the additive `n` dominates, nothing improves.

## Critical check 3: Theorem 3

### `d = 1` is correct
- For `x > x'`, every choice of subgradients is monotone, so `0 ≤ g(x) − g(x') ≤ 2L`. This covers kinks and any selection rule.
- For `x = x'` with different selections, the gap is at most `2ηL` directly.
- Projection is 1-Lipschitz, and the induction and averaging steps are fine. Phased SGD then uses at most `n` queries.

### `d = 2`
The construction is valid: the midpoint stays at 0, both points are off the kink, the iterates stay inside `B(0, R)`, and the choice of `τ` gives the last-iterate claim for every `T`.

- **Angle bound.** The text claims `|θ_t| ≤ 1/√t + O(τ)`. At `t = 2` the angle is `π/4 ≈ 0.785 > 0.707`. The correct bound is `arctan(1/√(t−1))`.
- **Consequence.** The proof then gives `Σ⟨v_t, e₁⟩ ≥ 2ηL(1 + Σ_{t≥2} √(t−1))`, a `(1 − O(1/T))` factor, not `(1 − ε)` for every `T` and `ε`. In the `τ → 0` limit the stated inequality held numerically for every `T ≤ 2·10⁵` (minimum ratio 1.00000001). State it for `T ≥ T₀(ε)` or sharpen the sum.
- **Statement.** `f₁` is linear, not `L|⟨u, w⟩|`. As written, `f'₁ = −f₁` would be concave. Also, `R` is a diameter in the setup and a radius here.

**Interpretation.** This is a transition in worst-case *argument stability of SGD*, not in the complexity of DP-SCO. The submission's own Theorems 1–2 are near-linear at `d = 2`. The abstract should say so.

## Critical check 4: Theorem 4

### Proposition 4A: true, but the proof needs two fixes
- **Exponent.** From `x* ≥ 1/2` and `σ² ≤ 1/(8 ln(2/q))` one gets `(x*)²/(2σ²) ≥ ln(2/q)`, not `2 ln(2/q)`. The claimed `e^ε P[A] ≤ e q²/4` is false: at `q = 10⁻³, ε = 10⁻³` the true value is `3.3·10⁻⁵` against a claimed `6.8·10⁻⁷`. The conclusion `H ≥ q/2` survives, since `H = q(Q[A] − C·P[A])` with `C·P[A] ≤ ¼√(2q)` for `q ≤ 0.28`.
- **Missing null bound.** The proof shows only that the event is likely under `μ`. With `T ≫ 1/q` it is also likely under the null: at `T = 100/q` the null probability is 0.96. *Repair:* by post-processing, keep only the first `⌈1/q⌉` steps. The gap `Pr_μ − e^ε Pr_null` was then at least 0.59 over the grid tested, well above 0.1.
- Add the hypothesis `q ≤ 0.28`, used in `(e^ε − 1 + q)/q ≤ 2/q`.

### Corollary 4B: the barrier does not follow
The argument combines (1) `B ≳ √d/(α√T)` with (2) `T ≳ √d` into `Q = BT ≳ (√d/α)√T`. This needs every round to use the same batch size.

- With varying batches, accurate averaging on a linear instance requires only `Σ_t B_t² ≳ d/α²`. That bounds `Σ_t B_t ≥ √(Σ_t B_t²) ≳ √d/α`, with **no** `√T`.
- **Counterexample to the implication**, at `d = n, α = 1/√n`: one round with `B = n`, then `√n` rounds with `B = √n`. Both constraints hold, the depth is `√n`, and `Q ≈ 2n`, not `n^{5/4}`.
- The variance condition `σ_tot²/T ≲ α²L²` is also an *assumption* taken from the upper-bound analysis. No lower-bound instance forces it together with depth `√d`. The two requirements come from different hard instances, and an adaptive method may use different schedules on each.

I am not claiming that an `Õ(n)` algorithm exists. The point is that the corollary does not exclude one. The rigorous statement in this model at `d = n` remains Menart–Nikolov's `Ω̃(n)`.

**Acceptable restatement:** "Within the uniform-batch master template, whose error is controlled by `σ_tot²/T`, depth `T` costs `Q = Ω̃(√(dT)/α)`." That is a remark about a template, not a theorem about private algorithms.

Bubeck et al. (2019) is cited correctly for `min(1/α², √d)` up to logs. The closing message is also off target: Menart–Nikolov note that Carmon et al.'s algorithm is *not* oracle-private, so the current `n^{4/3}` method is already outside the class this barrier discusses.

---

## Theorem 1: details

I checked the localization telescoping, early stopping, smoothing bias, variance and query sum. All hold up to constants.

- **False remark in Step 3.** "`ε₀ = 1` suffices" in the statistical regime is not always true. With `B = 1/(α²T)` it needs `√n·d^{1/4} ≳ ln(1/δ)/ε²`, which fails for example at `ε = n^{-0.4}, d = n^{0.1}`. The result survives because the composition noise is at most `d·ln(n/δ)ln(1/δ)/(ε²n²) ≤ 1/(Cn)`. Argue it that way.
- **Late phases.** Lemma 1 assumes `q ≤ 1/2`, but `B_i` is capped at `n_i`. Treat `B_i > n_i/2` as full batch with plain Gaussian composition.
- **False comparison.** "Beats Carmon et al. whenever `ε ≪ n^{-1/22}`" holds only at the peak `d = ε²n`. At `ε = n^{-0.05}, d = n^{0.43}`, Theorem 1 is worse by `n^{0.015}`. A uniform statement needs about `ε ≲ n^{-1/15}`.

## `verify.py`

The default `python3` lacks numpy, so the script fails there. In a clean environment with numpy and scipy it ran to completion (exit 0, about 14 s CPU). Its output matches Section 8.

- **Only Experiments 1A and 1B contain assertions.** "All verification checks passed" says nothing about the privacy, end-to-end or complexity sections.
- **Exp 1A** uses random losses. The last-iterate gap collapses to 0 for large `T`, so it barely tests the bound. The proof does not need it.
- **Exp 2** tests a different, tighter accounting than Lemma 1: exact Gaussian profile, uncapped `ε₀`, direct replacement adjacency. It therefore missed the wrong `C₁`. RDP is better at `ε = 1` (1.10 against 2.72), which should be disclosed.
- **The floor test** is single-step and reports `K·HS`. It does not catch the null-probability error in 4A.
- **Exp 3B** uses `σ_rel = max(2, …)`, 6 to 33 times below what Lemma 1 prescribes, although the code comment calls it "exact calibrated". A numerical privacy accountant gave `ε ≤ 0.47` for the four phases I tested, so those phases are private. They are not a test of Lemma 1.
- **Exp 4** evaluates the claimed formulas. It is not evidence for them.

---

## Novelty against the literature

| Claim | Assessment |
|---|---|
| Lemma 1(1) as a "key technical discovery" | **Known.** Bassily–Smith–Thakurta (FOCS 2014, Thm 2.1) use exactly Gaussian noise, amplification by sampling with `ε' ≤ 1`, then strong composition. The useful observation is that KLL21's condition `ε ≤ c₁B²T/N²` (Lemma 4.4) is an accounting artifact. |
| Theorem 1 | **Modest but genuine.** The algorithm is KLL21's: ball smoothing, private AC-SA, localization. Better accounting permits smaller batches and improves their rate for `d < n`. |
| Theorem 1 as a *private-oracle* method | **Under-claimed.** Menart–Nikolov list the best private-oracle bounds as the minimum of AFKT21 and KLL21. Theorem 1 appears to improve on that for `d < n`, and this is its best selling point. |
| Theorem 2 | **New as far as I found**, once proved. It is an accounting improvement to Carmon et al., with no new optimization idea. |
| DP-SGD hybrid and "matching" the lower bound | **Not new.** Menart–Nikolov Thm 2 states `√d/α²` for DP-SGD with no separate `ε` dependence, and they state tightness for `d ≳ 1/α⁴`. Credit them. |
| Theorem 3, `d = 1` | **Mostly subsumed.** Any 1D convex loss is a generalized linear loss with feature `x = 1`. Bassily–Guzmán–Menart (2021, Thm 6) give optimal risk in `O(n log n)` for that class. What remains is removing one log and the smoothing, with a neat two-line proof. |
| Theorem 3, `d = 2` | **Appears new, and nice.** BFGT20's lower bounds assume `d ≥ min{T, 1/η²}`. I found no constant-dimension version. |
| Theorem 4 | 4A is folklore-level. 4B is not established. |

My searches found no 2024–2026 paper improving Carmon et al.'s non-smooth rate. That is absence of evidence only. Choquette-Choo–Ganesh–Thakurta (2024) treats `O(1)`-smooth losses, so it does not compete here, but it should be cited.

### Table corrections
- **AFKT21** proves `min(n^{3/2}, n²ε/√d)`. The submission credits it with `min(n√d, ε²n²/√d)`, which needs re-tuned accounting.
- **KLL21** has explicit `ε` dependence: `min(n^{5/4}d^{1/8}√ε, n^{3/2}ε/d^{1/8})`, as tabulated by Carmon et al. Theorem 1 still wins for `d < n`, but the comparison should use this form.

**Side note for the authors.** Menart–Nikolov's Lemma 12 conversion, as I read v2, seems to need `α ≲ α*₁` where it assumes `α ≥ 26α*₁`. If so, Lemma 1(1) gives a clean proof of their `ε`-free DP-SGD rate up to logs. Check this carefully before relying on it.

---

## Required changes

1. Withdraw Corollary 4B as a barrier, or restate it as a remark on uniform-batch templates. Remove it from the title claims and the table.
2. Write a full proof of Theorem 2 covering the multilevel oracle, sampling with replacement, heterogeneous composition and the bias bound. Drop the "exact minimax risk" bullets.
3. Fix Proposition 4A (exponent, null bound, `q ≤ 0.28`), the constant in Lemma 1(1), and the hypotheses of Lemma 1(2).
4. Correct the averaged-iterate statement and the form of `f₁` in Theorem 3.
5. Re-attribute Lemma 1(1), the DP-SGD rate, the lower-bound match and the near-linear `d = 1` result. Fix the AFKT21 and KLL21 rows and the `n^{-1/22}` claim.
6. Add assertions to Experiments 2–4, or describe them as illustrations.

After these changes the defensible core is Theorem 1, a fully proved Theorem 2, and the two-dimensional instability example. That is a solid incremental paper on gradient complexity, not a resolution of the open problem.

## Sources

- [Carmon et al., ReSQue, arXiv 2301.00457](https://arxiv.org/abs/2301.00457)
- [Menart–Nikolov, arXiv 2511.13999](https://arxiv.org/abs/2511.13999)
- [Kulkarni–Lee–Liu, arXiv 2103.15352](https://arxiv.org/abs/2103.15352)
- [Asi–Feldman–Koren–Talwar, arXiv 2103.01516](https://arxiv.org/abs/2103.01516)
- [Bassily–Feldman–Guzmán–Talwar, arXiv 2006.06914](https://arxiv.org/abs/2006.06914)
- [Bassily–Guzmán–Menart, arXiv 2107.05585](https://arxiv.org/abs/2107.05585)
- [Bassily–Smith–Thakurta, arXiv 1405.7085](https://arxiv.org/abs/1405.7085)
- [Bubeck et al., arXiv 1906.10655](https://arxiv.org/abs/1906.10655)
- [Mironov–Talwar–Zhang, arXiv 1908.10530](https://arxiv.org/abs/1908.10530)
- [Choquette-Choo–Ganesh–Thakurta, arXiv 2406.02716](https://arxiv.org/abs/2406.02716)
