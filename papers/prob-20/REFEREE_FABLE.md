# Referee report: Open Problem #20 (poly-time DP learning of GMMs)

**Verdict: MAJOR REVISION**

The core of Theorem 1 is correct, including its privacy proof on worst-case neighbours, and the Hölder–Rényi lemma is correct. The submission still cannot be accepted as written:

1. **Theorem 2 has a real error.** The batch size is too small by a factor `1/w_min`. The stated `k²d² log(R/σ_min)/ε` term is not proved, and the algorithm as specified fails for large `k`.
2. **Theorem 3 has a gap and a hidden restriction.** Stage 1 accuracy `α₀ = 0.01` does not give the component-wise guarantee that is used. The hypothesis also forces the overlap `η ≲ α⁴`, so the result says nothing as `α → 0` for a fixed mixture.
3. **The key black box is attributed to the wrong paper.** The cited theorem has a much worse rate. The rate needed is in Hopkins–Kamath–Majid–Narayanan (HKMN), which is not cited.
4. **The closest prior work is missing.** The FriendlyCore paper already contains essentially all of Theorem 1's Stage 1, under a weaker separation condition. Theorem 4(1) is already Theorem 1.6 of a paper the submission cites (AMN24).

The open problem itself (arbitrary GMMs) is not resolved. The submission says so, and "major partial" is the most its verdict line can claim.

## 1. Soundness by theorem

| Result | Status | Reason |
|---|---|---|
| Lemma 1.1 (heterogeneous `‖Z‖_op`) | **Holds** | Sudakov–Fernique comparison and Lipschitz constant checked |
| Lemma 1.2 (Weyl + MST) | **Holds** | Constants checked; `Δ ≥ 14/√w + 6√k + …` suffices |
| Theorem 1, Stage 1 privacy | **Holds on arbitrary neighbours** | Two cosmetic fixes (§2.1) |
| Theorem 1, Voronoi step | **Holds for every `Σ_i`** | The global `σ_max` in the hypothesis does the work (§2.2) |
| Theorem 1, overall | **Holds after repairing Fact 1** | Wrong citation and adjacency; the "matches minimax whenever" claim is false as stated |
| Theorem 2, privacy | **Holds** | Needs half-open cells |
| Theorem 2, accuracy and sample bound | **Gap: wrong as written** | Batch size short by `1/w_min` (§3) |
| Lemma 3.1 (Hölder–Rényi QDA) | **Holds** | No conflict with `α₀ = 0.01`; one constant is miscited (§4.1) |
| Theorem 3 | **Gap, repairable** | Component-wise accuracy; `η` depends on `α` (§4.2) |
| Theorem 4(1), approximate DP | **Holds after small fixes; known** | AMN24 Theorem 1.6 |
| Theorem 4(2), pure DP | **Holds after small fixes** | Needs `R` large compared with `k√κ` |
| Proposition 5.1 | **Holds, misquoted** | DKS17 gives `2^{d^{Ω(1)}}` queries, not `2^{Ω(d)}` |
| Proposition 5.2 (LDP) | **`d^{Ω(k)}` holds; `1/ε²` unproved** | Wrong simulation tolerance (§5) |
| Proposition 5.3 | **Holds informally** | Follows from AAL23 Theorem 6.2 |

## 2. Theorem 1

### 2.1 Stage 1 privacy on adversarial neighbours: correct

I rechecked the argument with no distributional assumption.

- **Per-batch computation.** SVD, MST and means are a deterministic function of one batch. Replacing one sample changes one `U^(t)` arbitrarily, and nothing else is needed from that step.
- **`Ψ` is 2-Lipschitz.** For `t ≠ t₀` degrees move by at most 1, so `B_{r+1}(U') ⊆ B_r(U) ∪ {t₀}`. This holds for all inputs.
- **Case 2.** At least `0.9T` vertices have full weight, and `t_ref ≠ t₀` is the same point set in both datasets. Every active batch shares more than `5T/8 − 1` neighbours with `t_ref`, so it lies within `2r̂` of the same centres `c_i`, which are `6r̂`-separated. The alignment is therefore canonical, including for an adversarial `t₀`.
- **Sensitivity.** `(8 + 2 + 9)·2r̂/(0.9T) = 42.2 r̂/T ≤ 43 r̂/T`. Correct.
- **Numerical stress test.** 1,500 adversarial pairs (far outliers, boundary batches, coincident points, swapped labels) gave `max |ΔΨ| = 2` and no sensitivity violation among the 439 pairs that fell in Case 2.

Cosmetic fixes:

- Define `b_t` when `D̂_min^(t) = 0`. Adversarial batches can produce this, and the logarithm is then undefined.
- In Case 1, `½exp(−εT/480) ≤ δ/16` does not follow from `T ≥ (400/ε) ln(16/δ)` for small `δ`. Use the available margin `T/25` (valid for `T ≥ 400`) or a larger constant in `T`.
- In Stage 2, if the replaced point stays in the same bucket, add/remove group privacy gives `(1 + e^{ε/8})δ/4`, slightly above `δ/2`. The total budget absorbs this because `S₁` and `S₂` compose in parallel.

### 2.2 Voronoi with anisotropic, ill-conditioned covariances: correct

For `x = μ_i + z`, misrouting to `j` requires `⟨v/‖v‖, z⟩ ≥ ½‖v‖ − 0.1 D_min ≥ 0.3 D_min`. This is a one-dimensional Gaussian with variance `vᵀΣ_i v/‖v‖² ≤ σ_max²`. The tail is therefore at most `exp(−0.045Δ²)` for **every** component, whatever `κ(Σ_i)` is and even if `Σ_i ≪ Σ_j`. Only the operator norm enters, and only in one direction, so there is no `√d` loss. `Δ ≥ 5√log(10kn₂/β)` suffices.

The cost is in the hypothesis. Separation is measured against the **global** `max_ℓ ‖Σ_ℓ‖^{1/2}`. KSSU19, Cohen et al. 2021, FriendlyCore and Bie et al. 2022 all need only the **pairwise** `max(‖Σ_i‖^{1/2}, ‖Σ_j‖^{1/2})`. Two tiny nearby components next to one wide component are covered by those papers and not by Theorem 1. Section 8 mentions the limitation but never says it is a regression from prior work, and the comparison table hides it.

### 2.3 Fact 1 is misattributed

Fact 1(1) cites Alabi et al. (AKT+23, "Theorems 1.1 & 1.2") for `d²/α² + d²/(αε) + log(1/δ)/ε`. What that paper states:

- Theorem 1.2 is **mean** estimation.
- The approximate-DP covariance result is Theorem 1.3, with `n = Õ(d² log⁴(1/δ)/(ε^{4.5} η²))`.
- The pure-DP Theorem 1.1 has `d²/(α²ε)`, not `d²/(αε)`, and robustness error `O(√η)`.

With the cited source, Theorems 1–3 would **not** have the claimed rates. The required statements are **HKMN, "Robustness Implies Privacy in Statistical Estimation", Theorems 1.3 (pure) and 1.4 (approximate)**. These are polynomial-time and tolerate an `η` fraction of corruptions with error `α + Õ(η)`. Substituting them repairs all three theorems. Two details remain:

- HKMN uses fixed `n` and Hamming (replacement) adjacency, while Fact 1 asserts add/remove. Bucket sizes are data-dependent, so truncate or pad each bucket to a size computed from the private `m̃_i`.
- HKMN suppresses a `log κ` dependence in **running time**. "Zero dependence on κ" is true of samples only.

The "self-contained" alternative in the remark after Fact 1 is not established. It assumes a private coarse covariance for unbounded `κ`, which is the hard part.

### 2.4 The optimality condition is false as stated

The claim is that the rate is minimax whenever `d ≥ max(k^{1/3}α^{2/3}log^{1/3}(1/δ), √(α log(1/δ)))`. The term `d log(1/δ)/ε` also needs `d ≥ α log(1/δ)/k`.

Counterexample: `k = 2, α = 0.1, log(1/δ) = 10⁵, d = 100, ε ≤ α`. The stated condition holds, since `max(12.6, 100) ≤ 100`. But `d log(1/δ)/ε = 10⁷/ε`, against `kd²/(αε) = 2·10⁵/ε`. Add the third condition.

## 3. Theorem 2: the batch size is wrong

**The error.** Step 1 needs per-coordinate error at most `0.001 D_min/(k√d)`. Component `i` has only `m_{0,i} ≈ w_i m₀/2` samples in a batch, so the requirement is

`m₀ ≳ k² d log(·) / (w_min Δ²)`.

The submission takes `k² d log(·)/Δ²` and drops `1/w_min`. With `Δ² ≍ 1/w_min` the correct requirement is `m₀ = Õ(k²d + 1/w_min)`, not `Õ(kd + 1/w_min)`.

**It breaks the algorithm, not only the write-up.** Take `Σ_i = I`, `w_i = 1/k`, `d = 100`, `k = 10⁴`, `Δ` at the Lemma 1.2 threshold (about 2,060), and the stated `m₀` with `C₀ = 10⁴`. The per-coordinate standard deviation is about 6 bin widths. No bottom-level cell holds more than about 6.5% of the batches, while survival needs a true count above `T/6`. Every cell is deleted and every cluster is lost. The ratio grows like `√k`.

**Repairs.**

- Use `m₀ = C₀(k²d log(·)/(w_min Δ²) + d + log(·)/w_min)`. For balanced mixtures the Stage 1 cost becomes `Õ(k³d² log(R/σ_min)/ε)`, not `k²d²`. The `α → 0` optimality claim survives.
- Or keep the stated rate and assume `Δ ≳ √(k/w_min)`, which is about `k` for balanced mixtures.

The abstract, both tables and Bottleneck D must change accordingly.

**What is correct.**

- The `≤ 2k` per-level ℓ₁-sensitivity holds on all datasets, **provided cells are half-open**.
- The anti-shaving induction is right. It should say explicitly that a cluster is cut by at most one dyadic boundary, so the majority side persists to the bottom level.
- The inequality "diameter `≤ ¼w_L`" should be `≤ ½w_L`. Only `< w_L` is used.
- Stage 2 is a **black-box** call, not self-contained. It does run in polynomial time with `d²/(αε) + d² log κ/ε`, but by HKMN Theorem 1.3.
- d'Orsi–Novikov–McKelvie (arXiv 2612.11336, December 2026) treats pure-DP covariance release in Schatten norms for bounded data. It is not a substitute for this black box.

`σ_max` is used both as the true maximum and as the a priori bound. Separate the two.

## 4. Theorem 3

### 4.1 Lemma 3.1 is correct

The worry is that a classifier built from estimates with TV error 0.01 cannot have error `η^{1/4} ≪ 0.01`. There is no contradiction. For Gaussians, small TV error forces small relative parameter error, so `p/p̂` is bounded in `L^p` and not only close on average. The perturbation multiplies the Bayes overlap by a constant and does not add 0.01 to it. For arbitrary densities the lemma would be false.

I rechecked:

- the factorisation and the Hölder exponents `(2, 4, 4)`;
- `BC ≤ √(2η)`;
- both closed forms, for `D₃(G‖Ĝ)` and `D₂(Ĝ‖G)`, including their positive-definiteness conditions;
- the final constant, which is about 1.24 against the claimed 2.

A quadrature test on 400 random one-dimensional pairs, with perturbations up to TV 0.01, gave no violation and a maximum ratio to the bound of 0.28.

**Citation gap.** Devroye–Mehrabian–Reddad does not give `‖A − I‖_F ≤ 0.05` from TV `≤ 0.01`. Its constant is 1/100, which is vacuous at that scale. Arbas–Ashtiani–Liaw Theorem 1.8 has constant 1/200 and needs TV below 1/600. Setting the accuracy to an absolute constant such as `2·10⁻⁴` makes the step rigorous. `α₀` does **not** need to depend on `α`.

### 4.2 The theorem built on it has problems

1. **`α₀ = 0.01` is not enough for Stage 1.** Lemma 3.1 needs every component within constant TV and every weight within 1% **relative** error. Mixture-level accuracy 0.01 gives neither: a component of weight 0.001 can be dropped entirely, which leaves final error about 0.001 however large `n₂` is. Require component-wise accuracy `c·w_min`. AAL23 Corollary 6.6 supports this through its parameter distance, and `n_coarse` stays independent of `α`. The statement and proof must say so.
2. **The separation depends on `α`.** The hypothesis is `η ≤ c(w_min/k)²(α/log(1/α))⁴`. For a fixed mixture with `η > 0` the theorem applies only down to `α ≈ √(k/w_min)·η^{1/4}`. "Asymptotically optimal" and "completely decoupling from `1/α`" are therefore misleading. The introduction and table state only `d_TV ≥ 1 − η`. The condition belongs in both.
3. **The gain appears only at very small `α`.** `n_coarse` is `d^{O_k(1)}`, so the optimal term dominates only when `1/α` exceeds a `k`-dependent power of `d`. By item 2, the overlap must then be smaller still.

The contamination bound `6√(k/w_min)·η^{1/4}` and the reduction to robust estimation are correct, given HKMN's robustness.

## 5. Theorem 4 and Proposition 5

- **Theorem 4(1) is known.** AMN24 Theorem 1.6 proves `Ω̃(kd²/α² + kd²/(αε) + k log(1/δ)/(αε))`. The separated, balanced version here is a mild variant and should be presented that way.
- The means `μ_i = R₀e_i` require `k ≤ d`. Use points on a line instead.
- `δ = o(k/n)` is not the cited condition. KMS22 Theorem 4.1 needs `δ ≲ min(1/m, d²/(m log(m/d²)))` with `m ≍ n/k`. Portella–Harvey needs `δ ≤ 1/(3m ln(em))`. The relevant KMS22 result is Theorem 1.1/4.1, not 1.2 (spectral norm), and I found no Theorem 6.1 there.
- The `kd log R` term needs `R` polynomially larger than `k√κ`, so that the sub-cubes stay separated.
- **Proposition 5.2:** the LDP-to-SQ simulation (KLNRS Lemma 5.8) uses tolerance `Θ(β/(e^{2ε}t))` for `t` local queries, not `1/(ε√n)`. This gives `n ≥ d^{Ω(k)}`, while `d^{O(k)} < 2^{d^{Ω(1)}}`, but not the `1/ε²` factor.

## 6. `verify.py`

It runs and all four suites pass (about 8 s of CPU time). NumPy and SciPy must be installed. The checks are weaker than the summary says:

- **The DP Stage 2 test uses the truth.** It preconditions with `S0 = 1.05 * Sigmas_dp[i]` and centres at the true mean plus noise. It does not test a self-contained DP estimator.
- **Stage 2 centres are simulated** from the true means. Stage 1's private output is never used, and the stable histogram, the PTR noise and the aggregation noise are never run.
- **The Theorem 2 test is not private.** It uses Laplace scale 1.0 and `T = 60`. At `ε = 1` the theorem prescribes scale 2,160 and `T ≳ 10⁵` for those parameters.
- **The sensitivity check does not test the algorithm.** It uses a separate half-open histogram. The actual tree uses closed cells (`>= lo` and `<= hi`), so boundary points count twice. With `k = 1`, moving a point from 0 to 4 on a width-2 grid changes the counts by 4, not 2.
- **The batch-size error in §3 is invisible to the test,** because batch means are drawn directly with noise `±0.1·w_bin`.
- The batch mean error ratio is 0.0080, above Lemma 1.2's 0.006, because the test uses `m₀ = 180` rather than the lemma's `m₀`.

## 7. Novelty

| Prior work | What it already has | Effect |
|---|---|---|
| **KSSU19** | General (not only spherical) covariances, pairwise separation, `d²/(w α²) + d²/(w αε) + k^{9.06}d^{3/2}/(w ε)`, polylog in `R` and `σ_max/σ_min` | The leading rate is already known for balanced mixtures. The "focused on spherical/bounded-aspect-ratio" description is wrong |
| **Cohen et al., ICML 2021** (not cited) | Cluster batches non-privately, aggregate the `k`-tuples, Voronoi split, per-bucket DP Gaussian learner | Same two-stage architecture |
| **FriendlyCore, ICML 2022** (algorithm named, paper not cited) | Claim C.19: private perfect Voronoi classifier for general-covariance GMMs, **no bound on the means**, only `log log(σ_max/σ_min)`, pairwise separation, `s = k(d + log)/w_min` samples per batch | Essentially Theorem 1's Stage 1 |
| **Bie–Kamath–Singhal 2022** (not cited) | No range dependence, given `log(k/β)/w_min` public samples; coarse term `k^{2.5}d^{1.5}/ε` | Must be compared |
| **AAL23** | Theorem 6.2 is a reduction with overhead polynomial in `d` **and** `k`; it remarks that Cohen et al. may extend to unbounded parameters, with "subtle challenges" at high condition number | The unbounded extension was anticipated. "Poly only for `k = O(1)`" describes the Moitra–Valiant instantiation, not the reduction |
| **Chen et al. 2023** (not cited) | Unbounded spherical mixtures at separation `√t·k^{1/t}` | Must be compared |
| **Afzali–Ashtiani–Liaw 2024, AMN24** | Statistical bounds without efficient algorithms; AMN24 has the lower bound | Theorem 4(1) is known. AMN24's upper bound is also misquoted: the last term is `k²d/α`, and the `log(1/δ)` factors are missing |

My assessment:

- **Theorem 1: incremental.** New parts are the smaller batch (`d + 1/w_min` in place of `k(d + log)/w_min`), removal of the last `log log` scale dependence, and the clean combined statement with HKMN. The price is a stronger separation assumption.
- **Theorem 2: the most novel claim.** I found no earlier polynomial-time pure-DP learner for separated general-covariance GMMs. The expanded-interval tree is a useful device. This is also the theorem with the error.
- **Lemma 3.1: appears new** and is reusable. Theorem 3 is a reasonable coarse-to-fine corollary.
- **Theorem 4 and Proposition 5: known or direct compositions.**

I found no 2025–2026 paper that subsumes Theorems 1–3. The search covered arXiv and the web and was not exhaustive.

## 8. Required changes

1. Fix `m₀` in Theorem 2 and propagate the new rate, or strengthen the separation.
2. Replace Fact 1 with HKMN Theorems 1.3 and 1.4, and handle adjacency and bucket size.
3. State Theorem 3's Stage 1 guarantee component-wise, fix the TV-to-parameter constant, and show `η ≲ α⁴` wherever the result is advertised.
4. Cite and compare with Cohen et al. 2021, FriendlyCore Claim C.19, Bie et al. 2022 and Chen et al. 2023. Disclose global versus pairwise separation. Ideally, prove Theorem 1 under pairwise separation.
5. Credit AMN24 Theorem 1.6 for Theorem 4(1), and correct the `δ` and `k ≤ d` conditions.
6. Add `d ≥ α log(1/δ)/k` to the optimality condition in Theorem 1.
7. Make `verify.py` run the real private pipeline end to end, with half-open cells and no access to the true parameters.

## Sources

[KSSU19](https://arxiv.org/abs/1909.03951) · [Cohen et al. 2021](https://arxiv.org/abs/2112.14445) · [FriendlyCore](https://arxiv.org/abs/2110.10132) · [Bie–Kamath–Singhal 2022](https://arxiv.org/abs/2208.07984) · [HKMN](https://arxiv.org/abs/2212.05015) · [AKT+23](https://arxiv.org/abs/2212.08018) · [AAL23](https://arxiv.org/abs/2303.04288) · [Chen et al. 2023](https://arxiv.org/abs/2301.04822) · [Afzali–Ashtiani–Liaw 2024](https://arxiv.org/abs/2309.03847) · [AMN24](https://arxiv.org/abs/2411.02298) · [KMS22](https://arxiv.org/abs/2205.08532) · [Portella–Harvey](https://arxiv.org/abs/2404.17714) · [d'Orsi–Novikov–McKelvie 2026](https://arxiv.org/abs/2612.11336) · [DKS17](https://arxiv.org/abs/1611.03473) · [KLNRS](https://arxiv.org/abs/0803.0924)
