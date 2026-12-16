# Referee report: Batch-2 DP Open Problem #24 (heavy-tailed mean, unknown covariance)

Audited files (unmodified): `SOLUTION.md` (sha256 `96ba08d8…`) and `verify.py` (sha256 `850ce369…`).
Line numbers refer to these versions.

## 1. Verdict: MAJOR REVISION

**The core idea is sound and appears new.** I re-derived the scatter trap, the geodesic stability lemma, the clipping-coupling bound and the Gaussian lemma. Their main inequalities are correct. I could not break the privacy of the exact-arithmetic mechanism once `n` meets an explicit threshold.

**The theorems are not proved as written.** There are five P0 problems:

1. With the stated clipping radius `B`, Algorithms 1 and 2 output `⊥` on simple distributions that satisfy every hypothesis, for every `n`. The utility halves of Theorems 1 and 2 are false for the algorithms given.
2. The bound showing that `n_sm` passes is false for `k ≥ 4.5`, and it uses a matrix inequality that is off by a factor of 4.
3. Both sample-complexity statements omit terms the algorithms need.
4. "No hypercontractivity" is wrong, because Theorem 1 assumes exactly `(C,k)`-hypercontractivity. The uncited HPTR paper already has the optimal rate in this setting, in exponential time.
5. `verify.py` does not implement the algorithm in `SOLUTION.md`. Its Theorem 1 tests use a threshold `R²` about 10^7 times smaller than documented, and the code has a demonstrable one-record privacy failure.

Problems 1–3 have short repairs, given below. After them I expect a correct result of this form: *the first polynomial-time, range-free, `(ε,δ)`-DP Mahalanobis mean estimator for `(C,k)`-hypercontractive distributions, real `k > 2`, with near-optimal dependence on `d, α, ε`, up to logarithms and a `κ_{k,C}` factor*. That is worth publishing. It is not a "full resolution" of the problem, since `k = 2` with unknown `Σ` stays open (the document's own §9).

## 2. Line-by-line status

| Item | Status | Notes |
|---|---|---|
| Lemma 3.1 (Hilbert Bernstein) | Correct | Constants check. |
| Lemma 3.2(a),(b) | Correct | Standard facts; cite prior work. |
| Lemma 3.2(c), no 4th moment | **Correct** | `M² ⪯ ρ² zzᵀ`, the Hölder step, all three Bernstein calls and the Brouwer trap check. It is an inequality, not an "identity". |
| Lemma 3.3 (stability, `Γ₁`) | **Correct** | `5.3η < 6η` verified. Uniqueness for `D'₁` needs one more sentence (P2-1). |
| Lemma 3.4(1) | Correct | `m₂ ≥ 16` is enough. |
| Lemma 3.4(2), coupling | **Correct** | The double use of `N̂` is valid. Its proviso is never checked when it is used (P1-2). |
| Lemma 3.5 | Correct | The terms sum to about `0.67ε`, so there is slack. |
| Theorem 1, privacy | Correct for `n` above a threshold, after repairs | One step does not follow as written (P1-1). "All datasets" needs a halting rule (P1-2). |
| Theorem 1, utility | **False as stated** | P0-1, P0-2, P0-3. |
| Theorem 1, runtime | Not proved | P1-3. |
| Theorem 2, privacy | Correct | Holds for every `n`: if `n < 64` then `Γ ≤ n/66 < 1`. Worth stating. |
| Theorem 2, utility | **False as stated for k > 2** | P0-1, P0-3. The `k = 2` case survives, but its proof step is wrong (P1-5). |
| Corollary 2.1 | Overclaimed | P1-4. |
| Theorem 3A, first claim | Correct | Elementary two-point argument. |
| Theorem 3A, second claim (`ψ₁` collapse) | **False for `D₁` as defined** | P1-6. |
| Theorem 3B | Correct | Known packing argument. The "tightness" sentence is misattributed (P1-7). |

## 3. P0 findings (must fix)

### P0-1. The clipping radius `B` is too small; the algorithms always abort on valid inputs
**Where:** line 224 (Algorithm 1), line 318 (Algorithm 2), line 285 ("as `B ≥ 16√d`"), line 326 ("`16d/B² ≤ 1/8`").

Line 285 uses `B ≥ 16√d`, but the definition gives `B = √2·C√d·(4√2·C/α)^{1/(k-1)}`, which tends to `√2·C√d` as `k` grows. At `k = 4, C = α = 1` it is `2.52√d`.

**Counterexample (both theorems):** `d = 1`, `X = μ ± 1` with equal probability. Then `Σ = 1`, and the moment bound holds with `C = 1` (and `σ = 1`) for every `k`. Take `k = 8`, `α = 0.1`.

| Algorithm | `B` | limiting `p_in` | result |
|---|---|---|---|
| Algorithm 2 | 1.694 | 0 | `Γ = 0` |
| Algorithm 1 | 2.517 | `4(1/2 − 1/B) = 0.411` | `Γ₂ = 0` |

Every sample sits at distance 1 from the centre, while `w_hub` vanishes beyond `B/2`. The mechanism therefore returns `⊥` except with probability below `δ/2`, **for every `n`**. Simulated at `n = 10^6`, Algorithm 2 also fails at `(k,α) = (3,1), (4,0.3), (6,0.1), (8,0.01), (20,0.001)`, and Algorithm 1 at `(4,1)` and `(20,0.001)`.

`verify.py` hides this: its Theorem 2 code uses `B = 4√d/α^{1/(k-1)}`, not the documented `4^{1/(k-1)}√d/α^{1/(k-1)}`.

**Fix:** multiply by 16.
- Algorithm 1: `B := 16√2·C√d·(4√2·C/α)^{1/(k-1)}`
- Algorithm 2: `B := 16√d·(4/α)^{1/(k-1)}`

Then `B ≥ 16√d` always holds. The bias only shrinks, `U_N/B` only shrinks, and `B²/U_N` grows by a constant, so the rates survive. Re-derive every constant that depends on `B`.

### P0-2. The bound `n_sm ≤ U_N` is false for `k ≥ 4.5`, and `F_B² ⪯ B²·1·vvᵀ` is false
**Where:** lines 290–292.

- **Matrix inequality.** At `‖v‖ = B/2`, `F_B(v)² = B⁴ v̂v̂ᵀ` while `B² vvᵀ = (B⁴/4) v̂v̂ᵀ`. The correct bounds are `F_B ⪯ 4·1{‖v‖>B/4} vvᵀ` and `F_B² ⪯ 4B²·1{‖v‖>B/4} vvᵀ`, because `max_s ρ(s)/s² = max_s ρ(s)²/s² = 4`.
- **Moment bound.** Line 291 claims `2C²(8√2C√d/B)^{k-2} ≤ U_N/2`. The left side carries an uncancelled `8^{k-2}`. The ratio LHS/RHS does not depend on `C`, `d` or `α`:

| k | 3 | 4 | 4.5 | 5 | 6 | 8 | 10 |
|---|---|---|---|---|---|---|---|
| LHS/RHS | 0.105 | 0.50 | **1.22** | **3.08** | **21.1** | **1.1·10³** | **6.6·10⁴** |

An "absolute universal constant `c₀`" for all `k > 2` is therefore unsupported.

**Fix:** the same rescaling of `B`. On `‖v‖ > 3B/16` the corrected bound becomes `8C²·3^{-(k-2)}·(α/(4√2C))^{(k-2)/(k-1)} ≤ U_N/2` for all `k > 2`.

**Also missing here:** lines 289–292 bound `G₀(v_i)` and `F_B(v_i)`, but the algorithm evaluates them at `u_i = v_i − y*`. The generic Lipschitz estimate gives `B·α/4`, which is of order `√d` and useless. Use `uuᵀ ⪯ (1+c)vvᵀ + (1+1/c)y*y*ᵀ` with `‖y*‖ ≤ α/2` and recheck the thresholds 3 and 5.

### P0-3. Both sample-complexity statements omit required terms
**(a) Missing `log(1/β)` in the privacy terms.** The proofs use `log(1/(δβ))/ε` (lines 274, 294, 326), but the theorems say `log(1/δ)/ε`. The stated form is false for the algorithm given. In Theorem 2 take `d = α = 1`, `k = 2`, `δ = 1/e`. Since `Γ ≤ n/66` always, `Pr[⊥] ≥ ½·exp(−εn/132)`. The stated `n` is `c₁(log(1/β) + O(1/ε))`, so `Pr[⊥] ≥ c'·β^{c₁ε/132}`, which exceeds `β` once `ε < 132/c₁` and `β → 0`. The Gaussian noise also needs a cross term `√(d·log(1/β)·log(1/δ))/(α^{k/(k-1)}ε)`. The advertised "dimension-free `log(1/β)`, exact `√log(1/δ)`" claim fails in this regime.

**Fix:** state the bound with `log(1/(δβ))` and the cross term, or use truncated Laplace noise in the tests, which removes the first loss but not the second.

**(b) Missing factor `C^{k/(k-1)}` in the `κ` term.** The second component of `Γ₂` is at most `5/(10·U_N·η) = m₁/(20R²U_N)`. Passing needs `m₁ ≳ R²U_N·log(1/δ)/ε`, i.e. `n ≳ κ_{k,C}·C^{k/(k-1)}·α^{(k-2)/(k-1)}·d·log(1/δ)/ε`. Line 294 omits this condition. At `α = 1`, small `ε` and large `C`, the stated `n` is too small and the algorithm always aborts.

**Fix:** add the term, or redesign the `q₀` margin.

### P0-4. "No hypercontractivity" is false, and the closest prior result is missing
**Where:** title claims, line 5, the table at lines 11–24, line 309.

The hypothesis `sup_v E|⟨Σ^{-1/2}(X−μ),v⟩|^k ≤ C^k` **is** `(C,k)`-hypercontractivity (Definition 3.14 of HPTR). What the work avoids is *SoS-certifiable* hypercontractivity and fourth moments. Those are real advantages; claim those.

Uncited and essential: **Liu, Kong, Oh, "Differential privacy and robust statistics in high dimensions", arXiv:2111.06578 (COLT 2022)**. Its Theorem 2 / Corollary 3.16 gives an `(ε,δ)`-DP estimator with unknown `Σ`, no range bound and Mahalanobis error, for hypercontractive distributions with integer `k ≥ 3`, at `n = Õ(d/α² + d/(εα^{k/(k-1)}))` when `δ = e^{-Θ(d)}`. It includes `k = 3`, so `k ∈ (2,4)` was not information-theoretically open. It is computationally inefficient, so the new content here is polynomial time, non-integer `k ∈ (2,3)`, and explicit `δ, β` dependence.

**Fix:** cite it, add a table row, and re-scope the abstract. Replace "Full resolution" with "polynomial-time near-optimal algorithm for `k > 2`".

### P0-5. `verify.py` does not verify this algorithm, and its code is not private
All six suites pass (exit 0; I had to install `numpy` and `scipy`, which the system Python lacks). All printed numbers match §8. The suites nonetheless test a different mechanism:

| Quantity | `SOLUTION.md` | `verify.py` |
|---|---|---|
| `κ` | `4(16C²)^{k/(k-2)}` | `(16C^k)^{2/(k-2)}` |
| `R²` in the end-to-end test (`d=3,k=2.5,C=1.35`) | `2.5·10⁸` | **`15`** (override) |
| `U_N` prefactor | `64·4^{(k-2)/(k-1)}` | `4` (floored at 0.5) |
| `B`, Algorithm 1 | `4^{1/(k-1)}(√2C)^{k/(k-1)}…` | `2C^{k/(k-1)}…`, overridden in the tests |
| `B`, Algorithm 2 | `4^{1/(k-1)}√d…` | `4√d…` |
| `Δ_{D₁}` | `8.6ηU_N/B` | `18ηU_N/B` |
| `Δ_max`, Stage 3 | `ε₃/(7√L)`, `√ε₃/3` | `ε₃/(6√L)`, `√ε₃/2.5` |

- **Documented constants are infeasible.** In that end-to-end setting they require `n ≥ 1.1·10¹²` just for `Γ₁ ≥ T₁`. The test uses `8·10⁵`. Without its overrides the code aborts at Test 1 (`Γ₁ = 0.0006 < 13.3`).
- **The hypotheses are violated in the tests.** Whitened Student-`t(2.8)` has a 2.5-moment norm of 1.499, not the 1.35 used. Test 5d passes the standard deviation 1.53 as `σ` where the 3rd-moment norm is 2.44.
- **One accuracy test fails its own theorem.** Test 5c sets `α = 0.2`, gets error **0.2921**, and passes because the assertion is `< 0.35`.
- **The sensitivity suite is far from adversarial.** It starts from benign data, tries 40 replacements, and reaches at most `|ΔΓ| = 0.0035` against a limit of 1.
- **Privacy failure in the code.** `compute_maronna_tyler` returns `None` when `σ_min/σ_max ≤ 1e-14`, which forces `Γ₁ = 0`. One record of norm `10²⁰` triggers this. On the `n = 800000` test setup, the mechanism released on `D` in **10/10** runs and on the one-record neighbour `D'` in **0/10**. At `m₁ = 200000`, `Γ₁` drops from 72.2 to 0. The theory does not have this defect; the code's `10⁸` outliers are simply too small to expose it.

**Fix:**
- Use one shared parameter function that matches the paper, and remove the overrides or label those runs as heuristic.
- Assert `error ≤ α`.
- Compute valid moment constants for each test distribution.
- Clip each record's influence in a numerically stable way before any rank test.
- Add the P0-1 counterexample as a regression test.

## 4. P1 findings (significant)

### P1-1. The proof that `p_in` moves by at most `2η` does not follow (privacy step)
**Where:** line 262. Inserting `‖δ_μ‖ ≤ 8.6ηU_N/B` gives `(1.3 + 36·U_N/B²)η`. `U_N/B²` is not small: at `d = C = α = 1` it is 11.3 for `k = 3` and 64 for `k = 8`. The chain then yields about `406η` and `2290η`, not `2η`. Rescaling `B` by 16 helps but does not make the chain work.

**The inequality itself is true**, by a direct argument that should replace the current one. Move along the geodesic from `S` to `S'` with velocity `H`, `‖H‖_op ≤ η`. Let `p` be the mass with `‖u‖ < B`, so `p ≥ p_in` and the clipped mass is at most `1−p`.
- Each clipped term changes at rate at most `½‖H‖B` and the Hessian is at least `p·I`, so `‖μ̇‖ ≤ (1−p)B‖H‖/(2p)`.
- Points where `w_hub` has nonzero slope have `‖u‖ ≤ B/2` and total mass at most `p`.
- Hence `|ṗ_in| ≤ (4/B)·p·[B‖H‖/4 + (1−p)B‖H‖/(2p)] = (2−p)‖H‖ ≤ 1.5η` for `p ≥ ½`, leaving room for second-order terms.

A numerical search over 3,575 random configurations plus hill-climbing reached at most `0.75η`.

### P1-2. "Unconditional" privacy is only proved when `n` is large enough
**Where:** lines 41, 244, 180, 263–264. Part I assumes the theorem's sample bound, but Algorithm 1 never checks it. Item 1 of Theorem 1 claims privacy for all datasets.

The proof also uses conditions it does not state:
- The proviso `4.3η‖N̂‖/B ≤ B/8` of Lemma 3.4(2) is never verified. It needs `η ≤ B²/(68.8U_N)`. With the current `B`, `η ≤ 10⁻⁴` suffices uniformly.
- The `(75U_N+160)η` bound fails on paper at the stated limit `η = 1/16`, where the same steps give about `(96U_N+126)η`. It holds for `η ≤ 1/200`.

**Fix:** add Step 0: output `⊥` unless the public quantities `m₁, m₂` satisfy an explicit list, e.g. `m₂ ≥ 64` and `η ≤ min(10⁻⁴, ε₃/(10L₃))`. Also output `⊥` whenever `Γ₁ = 0`, because `S*` may not exist there and Stage 2 is then undefined.

### P1-3. Polynomial time and finite precision are asserted, not proved
**Where:** lines 301–302.
- No convergence rate is given for the fixed-point iteration or for "damped geodesic Newton" on a `C¹` objective that is not `C²`.
- "Absorbed into the slack" is not a privacy proof. On a dataset where the solver has not converged, the computed `Γ` is uncontrolled.
- The solver error is not added to `Δ_μ`, `s_{2a–c}` or the factor 33 in Algorithm 2.

**Fix:** add a certificate. Accept `Ŝ` only if its gradient norm is below an explicit tolerance and the computed `ψ₁(Ŝ)` exceeds ¼; the argument of Lemma 3.3 then places the true minimiser within a known distance. Otherwise set `Γ̂₁ = 0`. Do the same for `ŷ`, and inflate the sensitivities by the tolerance. For the rate, cite or prove an explicit bound for geodesically convex optimisation.

*Improvement:* for Stage 2, gradient descent enters `B(y*, B/2)` in `O(√d)` steps, not `O(d)`. Outside that ball `⟨∇,y−y*⟩ ≥ ‖y−y*‖·B/4`, so the distance drops by at least `3B/32` per step. This gives time `Õ(nd^{1.5})`. The current `O(nd²)` is not "near-linear".

### P1-4. Corollary 2.1's condition does not "hold automatically"
**Where:** line 55. The claim is that `Pr[‖X−X'‖ ≥ c√d·σ] ≥ γ` follows from bounded `σ_k/σ_2`. It fails for `N(0, diag(1, s², …, s²))` with small `s`: the directional moments are bounded by constants, yet `‖X−X'‖ = O(1)`, far below `√d`. The condition needs `tr(Σ) ≥ c'd·σ²`, i.e. near-isotropy in trace. Also, the threshold argument needs a union bound over nonempty bins, which adds a `log m₀` term (about `log(1/ε)`) not covered by `log(1/(δβ))`.

### P1-5. Accuracy constants do not close
- **Theorem 2 (line 326):** bias `α/4` plus deviation `α/4`, divided by strong convexity ¾, gives `2α/3`; adding noise `α/2` gives `7α/6 > α`.
- **Theorem 2 (line 326):** "`16d/B² ≤ 1/8`, valid for `k = 2` too" is false. At `k = 2`, `16d/B² = α²`.
- **Theorem 1 (lines 277–285):** the heading claims `α/4`, the proof gets `5α/12`, then "tightens `B`" without changing Algorithm 1. The final bound survives, since `√2(5/12 + 1/4) = 0.943 < 1`, but the text is inconsistent.

The P0-1 rescaling fixes all three; rewrite the arithmetic with the new `B`.

### P1-6. Theorem 3A's `ψ₁`-collapse claim is false for `D₁` as defined
**Where:** lines 58, 345, 364. `D₁` consists of pairwise differences. At `p = 1/R²` a difference has spike probability about `2p` and squared size about `R²/2`, which is a full inlier (`w_in = 1`). Simulation with 200,000 pairs:

| `d, R²` | raw draws, `p = 1/R²` | pairs, `p = 1/R²` | pairs, `p = 1/(2R²)` |
|---|---|---|---|
| 1, 20 | `ψ₁ = 9·10⁻⁹` | **`ψ₁ = 0.950`** | `0.016` |
| 4, 80 | `ψ₁ = 3·10⁻⁸` | **`ψ₁ = 0.846`** | `0.006` |

`verify.py` samples raw points, so it misses this. Use `p = 1/(2R²)`. The justification "all spikes satisfy `Z²/S*₁₁ ≥ R²`" is also wrong for raw draws at `d = 1`, where `S*₁₁ ≈ 1` and the spikes sit just *below* `R²`.

The claim that 3A "explains" `κ → ∞` is loose, since 3A fixes `k = 2` and has no moment bound. A quantitative version is easy and stronger: a spike of mass `p` is allowed when `p^{1/k−1/2} ≲ C`, so any constant-factor scatter estimator needs `n ≳ C^{2k/(k-2)}`. That matches the `C` exponent of `κ_{k,C}`, though not the `16^{k/(k-2)}` factor.

### P1-7. Literature table and lower-bound attributions are wrong
I checked every cited arXiv ID against arXiv. **All IDs resolve to the intended papers.** The descriptions need these corrections:

| Entry | Problem |
|---|---|
| Ramsay, 2606.12654 | Listed as "Unknown Σ". The paper works in the **known-covariance** setting and names unknown covariance as future work. Title: "Computationally tractable robust differentially private mean estimation". |
| Asi–Ullman–Zakynthinou, 2302.01855 | Credited with a `k`-th moment theorem. The paper only says it *expects* similar results for heavy tails. The inefficient pure-DP statement for bounded `k`-th moments is in Hopkins–Kamath–Majid–Narayanan, 2212.05015 (remark after Lemma 2.1). |
| Kothari–Manurangsi–Velingker, 2112.03548 | Listed at `Õ(d/α² + …)`. Its Theorem 1.2 needs about `d^{4k}` samples, for certifiably subgaussian distributions. Do not merge this row with 2212.05015. |
| Duchi–Haque–Kuditipudi, 2301.07078 | Closest efficient competitor, dismissed too vaguely. It covers `p ≥ 4` moments, unknown `Σ`, range-free, in polynomial time; the authors call it about `(√d/ε)^{1/p}` loose. The COLT version is titled "A Pretty Fast Algorithm for Adaptive Private Mean Estimation", by Kuditipudi, Duchi, Haque. |
| "KSU (2020) lower bound" (line 59) | In high dimension that bound is for **pure** DP only (via Barber–Duchi). The `(ε,δ)` bound needed here is Narayanan, "Better and Simpler Lower Bounds for Differentially Private Statistical Estimation", arXiv:2310.06289, for sufficiently small `δ`. |

Also add:
- Anderson–Bakshi–Majid–Tiegel, arXiv:2503.24321 (efficient covariance-aware mean estimation, Gaussian, `d²` samples).
- Gaucher–Linder–Smith–Ullman–Zakynthinou, arXiv:2611.06615 (Mahalanobis estimation is impossible for `n ≤ d−2`).
- Romanov–Kur–Nadler, arXiv:2206.10167 (non-asymptotic Maronna/Tyler bounds).
- Avella-Medina–Brunel, arXiv:2002.08774 (propose-test-release for heavy-tailed location).

Theorems 1 and 2 are not "tight up to `log(d/β)` and `log(1/δ)`": `κ_{k,C}` and powers of `C` are also unmatched.

## 5. P2 findings (polish)

1. **Lemma 3.3(1), uniqueness:** convexity along rays from `I` does not by itself give a unique minimiser. Add that the inliers stay unclipped throughout the radius-`1/10` ball, so `F_{D'₁}` is strictly convex there.
2. **Huber minimiser (line 174):** it is not unique for arbitrary `D₂`. Note that `p_in > ½` at any minimiser forces uniqueness, so `Γ₂` is well defined under any tie-breaking rule.
3. **Needlessly large first term:** `κ_{k,C}` need not multiply `1/α²`. Stage 1 needs only `κd·log(d/β)`, so the term can be `κd·log(d/β) + d·log(d/β)/α²` up to powers of `C`. At `k = 2.1, C = 1`, `κ` is about `8·10²⁵`, so this matters.
4. **`k` near 2:** `κ` grows like `(16C²)^{2/(k-2)}`. Say plainly that the result is asymptotic and impractical there.
5. **Terminology:** "identity" at lines 27 and 114 should be "inequality"; "near-linear" should be `Õ(nd²)`.
6. **Tone:** remove exclamation marks, "breakthrough", "10-line" and "zero-circularity" from proofs.
7. **Line 216:** "verified in `verify.py`" is not a proof, and the script tests different constants. Give the one-line calculation (total at most `0.7ε`).
8. **Link at line 358:** replace the absolute `file:///` path with a relative one.

## 6. Adversarial tests I ran

| Test | Outcome |
|---|---|
| `Γ₁` under one-point replacement: 1,500 datasets with `ψ₁ > ¼`, `d ≤ 3`, `m₁ ≈ 160R²` or above, replacement norms up to `10⁵√R²` | No violation. Max `d_R/η = 0.39`, max `|ΔΓ₁| = 0.04`. |
| Coupling bound, Lemma 3.4(2): 3,575 configurations plus hill-climbing | No violation. Max ratio to the bound 0.145. |
| `p_in` change under `S → S'` | Max `0.75η`, against the claimed `2η`. |
| Rademacher inputs with the documented `B` | **Both algorithms always abort** (P0-1). |
| Pairwise spike model | **Collapse claim fails** (P1-6). |
| One record of norm `10²⁰` in `verify.py` | **Release 10/10 vs 0/10** (P0-5). |

These are searches, not proofs, and they cover small `d` only. I did not stress-test `q₀` and `n_sm` separately; those bounds I checked by hand.

## 7. Novelty assessment (searched through December 2026)

I found **no paper that already proves or beats Theorem 1's polynomial-time claim**. The closest are HPTR (same rate, exponential time) and Duchi–Haque–Kuditipudi (polynomial time, `p ≥ 4`, suboptimal rate). A search can miss work, so phrase the claim as "to our knowledge".

- **Theorem 2** is incremental. Kamath–Singhal–Ullman give the rate with a range bound and note that the `(ε,δ)` variants differ only in the `R` term. The contribution is a clean range-free estimator.
- **Theorems 3A and 3B** are standard two-point and packing arguments. Present them as remarks.

## 8. Order of repair

1. Rescale `B`; re-derive every dependent constant (P0-1, P0-2, P1-5).
2. Correct both theorem statements (P0-3).
3. Add the Step 0 halting rule and the new `p_in` proof (P1-1, P1-2).
4. Add the solver certificate and a cited convergence rate (P1-3).
5. Fix the hypercontractivity wording, the table, HPTR and Narayanan (P0-4, P1-7).
6. Correct Corollary 2.1 and Theorem 3A (P1-4, P1-6).
7. Rebuild `verify.py` on the paper's parameters (P0-5).
