# Referee Report: Open Problem #18 (Private APSP)

**Verdict: `MAJOR REVISION`**

The main mechanism (Theorem 1, general graphs) is correct after small repairs, and it does avoid the Campbell–Zhu failure. The report is not `ACCEPT` for two reasons:

1. **Novelty.** The headline `h^{3/4}` terminal bound and `n^{3/7}` APSP bound already appear, with the same parameters and the same mechanism outline, in Fan–Liu–Zou (arXiv:2612.16185, §2.2.1 and footnote 3). The manuscript cites that paper without saying so.
2. **False statements.** Theorems 2 and 4 contain intermediate or stated claims that are false. Most are repairable. Obstruction 4.2's quantitative claim is not.

On novelty alone, a SODA/STOC/FOCS committee would likely reject the current framing of Theorem 1.

---

## 1. Soundness table

| Item | Status | Summary |
| :--- | :--- | :--- |
| Lemma 1.1 (score sensitivity, termination) | **Holds** | Constants check out. |
| Lemma 1.2 (1-Lipschitz certificate) | **Holds** | Constant 1 is attained in tests. |
| Lemma 1.3 (`‖R_w' − R_w‖₂ ≤ 2√T`) | **Statement holds; proof has a gap** | Partials need not exist anywhere on the segment when paths tie. Short fix in §2.1. |
| Thm 1 privacy | **Holds after a constant fix** | `σ₂` is calibrated for `r_max` portals, but adding `u₀` allows `r_max + 1`. Needs `ε ≤ 1`. |
| Thm 1 utility, `h^{3/4}` and `n^{3/7}` | **Holds** | Balancing is correct. |
| Cor 1.1 (planar `n^{3/8}`) | **Result recoverable; proof as written is wrong** | Recursion and geometric-sum claims fail. See §2.2. |
| Lemma 2.1 (rescaling, no switching) | **Holds** | |
| Thm 2 (spectral lower bound) | **Gap** | The privacy step is false for `τ < 1`. Fixable by changing the prior. |
| §4.3 (margin-2 graph, `n^{1/6}`) | **Holds** | Log-free rate needs one extra line. |
| §4.3 (`n^{1/4}` overlap-≤1 wall) | **Proof false, conclusion recoverable** | `L ≤ √m` fails for `m = 1`. |
| Thm 3(1) (approx-DP barrier) | **Holds; known** | |
| Thm 3(2) (volume barrier) | **Holds** | The "Implication" paragraph claims more than is proved. |
| Obs 4.1 (sensitivity polytope) | **Statement false; conclusion holds** | `[-1,1]^m` is never contained. `[-½,½]^m` is. |
| Obs 4.2 (smooth sensitivity) | **False** | Claimed lower bound exceeds the global sensitivity. |
| Obs 4.3 (parallel-edge LP jump) | **Holds** for `T > 1` | Refutes one extension only. |
| Obs 4.4 (spine cascade) | **Holds up to the constant** | `2h²` uses more pairs than exist. |

Airtight as written: Lemmas 1.1, 1.2 and 2.1, Theorem 3(2), and Obstruction 4.3 (for `T > 1`).

---

## 2. Theorem 1

### 2.0 Does it avoid the Campbell–Zhu failure?

**Yes.** arXiv:2407.06913 was withdrawn for assuming that shortest-path-tree topology is public (its notice also cites misuse of its Lemma 2.4). Here no released object or noise scale depends on an unprivatized path:

- Scores and certificates are functions of distances, which are 1-Lipschitz in `‖·‖₁` whichever path is optimal.
- Portals are chosen by the exponential mechanism, so conditioning on them is legitimate.
- Phase 3 noise is gated by a certificate that is Lipschitz on **all** inputs. Privacy does not rely on Phase 1 succeeding.

Steps verified by hand:

- **Detour sensitivity.** A single-coordinate increase `δ` moves `det` by an amount in `[−δ, 2δ]`. Changing coordinates one at a time stays in the nonnegative orthant, so the constant 2 holds for all `ℓ₁`-neighbors.
- **Score sensitivity.** `4/Δ₁` per pair over at most `h²/2` pairs gives `2h²/Δ₁`.
- **Selection error.** `(h²/Δ₁)·√r_max·polylog/ε = h^{9/4}·polylog/(Δ₁ε) ≤ T/4`.
- **Termination.** `supp(φ) ⊆ {ψ = 0}` makes every covered pair lose its full potential. So at most `h²/(2T)` selections occur, and the halting check fits inside `r_max`.
- **Certificate at `Δ₁/4`.** `3.75Δ₁ − 0.2Δ₁ = 3.55Δ₁ > 3Δ₁` forces `ψ = 1`, and `det < Δ₁` forces `φ = 1`. Hence `C ≤ 2T < 4T`.
- **PTR.** If `D(w) < 1`, the pass probability is at most `δ/12` on `w` and `e^{ε/6}δ/12` on `w'`. Otherwise Lemma 1.3 applies. Only one endpoint needs `D ≥ 1`.

### 2.1 Lemma 1.3: gap under ties (repairable)

The proof says `R` is differentiable a.e., so the integral formula holds along `w(t)`. Differentiability a.e. in `ℝ^E` says nothing about one particular segment.

**Counterexample to the step.** Take two parallel edges with weights `(t/2, t/2)`. Then `d = min(w₁, w₂)` has one-sided partials 1 and 0 at *every* `t`, so `∂R/∂w(e)` exists nowhere on the segment. This is precisely the tie case.

**Fix.** For each pair `p`, `t ↦ d_{w(t)}(p)` is a minimum of finitely many affine functions, so it is differentiable for a.e. `t`. At such `t`, every shortest path `P_p(t)` gives the same derivative `Σ_{e∈P_p(t)} (w'_e − w_e)`. Pick any one, and replace the partial derivative by

`g_e(t)_p = 1[e ∈ P_p(t)] · 1[p active at w(t)]`.

Then `dR/dt = −Σ_e (w'_e − w_e) g_e(t)`, `‖g_e(t)‖₂ ≤ √(4T)`, and Minkowski finishes the proof. Ties, zero weights and switching are all covered.

**Second slip in the same proof.** The text bounds the count by `C(w; 1+η)` with `η ↓ 0`. But `D(w) ≥ 1` does not bound `C(w; s)` for `s > 1`. The remark is unnecessary: an active pair has strict gap `> 4Δ₁ − 1` and `det_w(a) ≤ 2 < Δ₁/2 + 2`, so it is counted in `C(w; 1)`. Since `C` is left-continuous in `s`, `C(w; 1) ≤ 4T`.

### 2.2 Corollary 1.1 (planar): needs a real proof

The one-sentence argument has four problems:

1. **Planarity is lost.** Adding a clique on the separator makes the child non-planar, so Lipton–Tarjan cannot be applied to it again. Separators must be computed on the original planar piece.
2. **Errors do not shrink geometrically.** Inherited boundary vertices from all ancestors must also be terminals, and there can be `Θ(√n)` of them at every depth. The sum is `O(log n)` equal terms, not `Σ(2/3)^{3j/8}`.
3. **Noisy clique weights can be underestimates.** A path could then chain many clique edges and accumulate negative error. Shift the weights up by the error bound.
4. **Error doubling is not addressed.** Joining two child estimates naively gives `e_j ≤ 2e_{j+1} + α`, which is polynomial at depth `O(log n)`.

All four are handled by keeping a vertex-to-boundary invariant `f_j ≤ f_{j+1} + α` and combining two such estimates only once. This is Theorem 36 of Fan–Liu–Zou. With it, `n^{3/8}` holds up to polylogs.

### 2.3 Terminal count and non-terminal pairs

- Balancing `n/h = h^{3/4}` gives `h = n^{4/7}` and error `n^{3/7}`. Correct.
- Non-terminal pairs are answered from a noisy `≤ L`-hop walk to the first and last hitting-set vertices plus `D̂(s,t)`. The lower bound holds for all candidates and the upper bound for the true path. Errors add as `2·O(L log n/ε) + α(h)`.
- State explicitly that `D̂(s,s) = 0`, and treat disconnected components separately.

### 2.4 Minor items

- Set `σ₂` using `(r_max + 1)h`.
- Add hypotheses: `ε ≤ 1`, `Δ₁ ≥ 2`, and `D := 0` when the supremum is over an empty set.
- Remove the in-proof aside beginning "(wait: ...". The symbol `D̂` is used for two different objects.
- The Self-Audit Note says global-sensitivity portals "naturally peak at `h^{3/4}`". That reflects this summed score only. Fan–Liu–Zou's order-statistic score has global sensitivity 1 and does not peak there. The manuscript's own certificate `D(w)` is already such an order statistic.

---

## 3. Theorem 2

**Lemma 2.1 holds.** `w(Q) − w(P) ≥ Cγ − ‖Δw‖₁ ≥ 2R`, and all weights stay `≥ R`. There is no switching.

**The privacy step is false for `τ < 1`.** The proof claims `E[x_j Y_j] ≤ O(ετ²)·√E[Y_j²]` with "no group privacy". DP here constrains only pairs at distance up to 1 and gives no better than `ε` at smaller distances.

*Counterexample.* Let `Y` be `ε`-randomized response on `sign(x)`. Then `E[xY] = τ√(2/π)·tanh(ε/2)`, which is `Θ(ετ)`. The ratio to `ετ²√E[Y²]` is 3.9 at `τ = 0.1` and 39 at `τ = 0.01` (`ε = 0.5`).

This matters because `τ = (c₀/ε)√(r/d')` is below 1 whenever `ε > c₀√(r/d')`, which the theorem allows.

**Fix.**

- For `τ ≥ 1`, use group privacy over distance `O(τ)`. This gives `O(ετ(1+τ)) = O(ετ²)`.
- For `τ < 1`, replace the Gaussian by centered `Bernoulli(p)` coordinates with `p(1−p) = τ²`. Then `E[x_j Y_j] = p(1−p)(E[Y|1] − E[Y|0]) = O(ετ²)√E[Y²]`, and the rest of the proof uses only the variance.

The `δ` hypothesis also needs an explicit derivation, since the truncation level `B` depends on `σ_r` and `R`.

**§4.3 construction holds.** The integer argument gives margin at least 2, and the Schatten-norm Hölder step is right. The nuclear-norm form loses a log, so the stated log-free `Ω(n^{1/6}/ε)` needs Paley–Zygmund on the `σ_i²` to find `Ω(n)` singular values of size `Ω(n^{1/6})`.

**The `n^{1/4}` wall proof is false as written.** "`L ≤ √m` for `C₄`-free systems" fails for one path (`m = 1`, `L = n − 1`). The spectral bound is at most `√min(L, mL/d')`, and this quantity is `O(n^{1/4})` by combining `mL² ≤ O(n²)` with KST. Alternatively, cite Theorem 3.

---

## 4. Theorem 3

**Carl–Pajor step: correct.** I checked the factorization `M_k B₁ = T·conv{±u_j}`, the restriction to the row space, the AM–GM bound `det(LLᵀ)^{1/2k} ≤ 1`, and `vol^{1/k} ≤ O(√log(1+d/k)/k)`. State that `d ≥ k`, and that rank-deficient `M_k` have zero volume.

**Discrepancy input: correct.** Bodwin et al. Theorem 1.5 gives `herdisc_e ≤ Õ(n^{1/4})` for the **edge** incidence matrix of undirected graphs. This is the version needed. It fails to transfer to directed graphs, where only `O(m^{1/4})` is known, so "undirected" is essential.

**Overclaim.** The "Implication" says any pure-DP lower bound above `n^{1/4}` must abandon fixed topologies. Theorem 3(2) proves this only for volume bounds on coordinate submatrices `M_k`, not for general projections or other arguments.

**Suggested strengthening (my sketch, not fully checked).** The same calculation works for any projection of any row-weighted `M`. Bhaskara–Dadush–Krishnaswamy–Talwar (STOC 2012) give a pure-DP mechanism within `O(log² d)` in squared error of a sum of such volume bounds over orthogonal subspaces, and those sums are `Õ(γ₂²/ε²)`. Minimax over row weights plus median amplification would then give an actual **pure-DP mechanism** with `ℓ∞` error `Õ(n^{1/4}/ε)` for fixed topologies. That would justify the stated implication in full, and would improve the `Õ(n^{1/3})` pure-DP bound of Deng et al. (arXiv:2212.07997). It would be the most interesting result in the paper.

---

## 5. Theorem 4

- **4.1: false as stated.** For any graph and any neighbors, (largest coordinate increase) + (largest coordinate decrease) `≤ ‖w' − w‖₁ ≤ 1`. So `(1, −1, …)` is never in `K`, and `[-1,1]^m ⊄ K` for `m ≥ 2`. The dumbbell gives `K ⊇ conv([0,1]^m ∪ [-1,0]^m) ⊇ [-½,½]^m`, which is enough for `Ω(h²/ε)` and `Ω(h/ε)`. Those lower bounds concern additive noise independent of `w`. They do not rule out other terminal mechanisms.
- **4.2: false.** The claim `S*_β ≥ Ω(h⁴/(εΔ)) ≫ h²/ε` is impossible, because `S*_β ≤ GS ≤ h²/2`. The error is letting local sensitivity grow linearly forever when it saturates at `GS`. The correct statement is that `S*_β` degenerates to `Θ(h²)`, so smooth sensitivity gives *no gain*, not a blow-up. Even that assumes an unproved linear growth rate and one specific noise-scaling analysis.
- **4.3: correct** for `T > 1`. It should say how `k` copies arise from distinct terminal pairs.
- **4.4: correct in order.** `K·T + T = h²/2 + T` exceeds `C(h,2)`, so the constant 2 is unattainable. I built an explicit graph using bicliques between terminal groups. Every crossing pair shifts by exactly `B/Δ = 4`, giving `Θ(h²)`.

**Scope.** These are obstructions to four specific techniques. "Sharp" and "exact" should be dropped, and 4.3 and 4.4 do not show that no `O(T)`-Lipschitz extension exists.

---

## 6. `verify.py`

It exits 0 (needs `numpy` and `scipy`). Several of its claims go beyond what it tests:

| Claim | What happens |
| :--- | :--- |
| Margin `= 2.000` for `L ∈ {3,4,5,6}` | The script's own table prints **6480, 25600, 75000** and 2.000. For `L ≤ 5`, `s = 2` and no competing slope sequence exists. The "margin = 2.000" line is a hard-coded string. |
| Margin audited on 100% of lines | Only the first 12 pairs are margin-tested. Path matching does cover all lines. |
| `n^{1/6}` scaling | Fitted exponent is **0.0997**, against a theoretical 0.1667. The manuscript does not report this. |
| "End-to-end execution" of the mechanism | Portal selection is noiseless greedy. No Laplace, exponential, Gaussian or PTR step is run. |
| Lipschitz test around `w₀` | Vacuous: the certificate is saturated and the change is exactly 0. The "active" test reaches slope 0.057 only. |
| 4c "confirmed" | Evaluates the formula `K·T·(B/Δ)`. No graph is built. |

**My additional tests**

- 23,999 random instances with integer ties, zero weights, parallel edges, tied-bundle perturbations and `U_pub` placed at the activation threshold. Maximum certificate slope was **1.0000**. On 2,827 PTR-safe instances the maximum `‖ΔR‖₂/(2√T)` was **0.79**. No violations.
- Over 20,000 random neighbor pairs, the maximum of (largest − smallest coordinate change) was 1.0, consistent with the refutation of 4.1.

---

## 7. Novelty and citations

### Theorem 1 is not new in the single-edge model

Fan–Liu–Zou (10 Dec 2026), §2.2.1 "An O(h^{3/4}) error warm-up":

- **Same outline:** greedy private covering by the exponential mechanism, noisy release of terminal-to-cover distances, then a truncated residual released through PTR with a 1-Lipschitz certificate.
- **Same parameters:** influence budget `C = h^{3/2}`, terminal error `h^{3/4}`.
- **Same corollary:** footnote 3 sets `h = n^{4/7}` and states the `n^{3/7}` APSP bound.
- **Same planar exponent:** their Corollary 40 at depth `J = 1` gives `n^{1/4 + 1/8} = n^{3/8}`.

They also report concurrent independent work by Chengyuan Deng reaching `n^{1/3+o(1)}`. I found no public version.

The manuscript must say that its rates coincide with their warm-up. "We break the SODA 2023 barrier" cannot stand as a priority claim.

### What is different, and is undersold

- **Adjacency model.** Fan–Liu–Zou prove privacy only for **single-edge** adjacency and say explicitly that this is weaker than the `ℓ₁` adjacency used in earlier work. Theorem 1 covers full `ℓ₁` adjacency. I found no other published purely additive bound below `√n` in that model for general graphs with unbounded weights (better exponents are known for bounded weights).
- **Consequence for the table.** The "Frontier" column compares different privacy models without saying so. The planar and terminal rows marked "Closed" are closed only for single-edge adjacency.
- **Caveat.** Lemma 1.3's argument probably extends their recursion to `ℓ₁` adjacency as well, giving `n^{1/3+o(1)}`. The authors should try this, since it would supersede their own `n^{3/7}`.
- **Technique.** Vertex portals with a smooth score, rather than edge bundles with an order statistic, is a modest variation.

### Other theorems

- **Theorem 2:** the `n^{1/6}` bound is in Chen et al. (SODA 2023) and is superseded by Bodwin et al. The spectral proof is a useful exposition of standard fingerprinting.
- **Theorem 3(1):** known. Deng et al. give the fixed-topology `Õ(n^{1/4})` mechanism, and Fan–Liu–Zou §7 already says that raising the exponent "requires a technique beyond fixed-path discrepancy".
- **Theorem 3(2):** I found no prior statement of the pure-DP volume version. It is a short combination of known tools, and appears new.
- **Theorem 4:** I found no prior statement of 4.1, 4.3 or 4.4. They are observations about particular approaches, not a barrier theorem.

### Citation audit

| Citation | Finding |
| :--- | :--- |
| Bodwin et al., arXiv:2401.15781 | Content correct. Published at ICALP 2024; v4 (Aug 2026) is a revised version. I could **not confirm** the "SICOMP" label. |
| Fan–Liu–Zou, arXiv:2612.16185 | Rates correct. Omits the single-edge model and the `h^{3/4}` / `n^{3/7}` overlap. |
| Chen et al., SODA 2023 | Correct: `n^{2/3}` pure, `n^{1/2}` approximate, `n^{1/6}` lower bound. |
| Campbell–Zhu, arXiv:2407.06913 | Diagnosis correct. The paper was **withdrawn**, not corrected by "errata". |
| **Missing** | Deng–Gao–Upadhyay–Wang (arXiv:2212.07997); Zou et al. (NeurIPS 2025, arXiv:2504.03354), the source of the recursive-separator framework; Bhaskara et al. (STOC 2012). |

I found no improvement on the pure-DP `Õ(n^{2/3}/ε)` upper bound. That is a search result, not a proof that none exists.

---

## 8. Required changes

1. State the overlap with Fan–Liu–Zou §2.2.1, footnote 3 and Corollary 40, and reposition Theorem 1 around `ℓ₁` adjacency.
2. Add the privacy model to every row of the comparison table.
3. Repair Lemma 1.3 as in §2.1, and fix `σ₂`.
4. Give a full proof of Corollary 1.1, or cite the Fan–Liu–Zou separator theorem.
5. Repair the Theorem 2 privacy step for `τ < 1` and the `L ≤ √m` claim.
6. Correct 4.1 to `[-½,½]^m`, withdraw the 4.2 blow-up claim, and fix the constant in 4.4.
7. Narrow the Theorem 3 implication to what is proved, or prove the pure-DP mechanism sketched in §4.
8. Correct the margin, scaling and "end-to-end" claims about `verify.py`.
