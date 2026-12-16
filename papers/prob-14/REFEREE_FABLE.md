# Referee report: Open Problem #14 (hidden-state PABI, multi-epoch and non-convex DP-SGD)

## Verdict: MAJOR REVISION

- **Part 1, bounded convex domain (Lemma 1.2, Thms 1.2 and 1.3): correct.** The θ → θ² improvement is real, dimension-free, and I found no hidden bug. This is the publishable core.
- **Thm 2.2: the construction does not prove the theorem.** The potential is not O(β)-smooth, not dissipative and not C¹. The per-epoch bit advantage also vanishes as n → ∞, which is the regime the theorem is about. I give a repair below.
- **Thm 2.3B: the neck is correct**, but the "sharp d = 1 vs d ≥ 2 dichotomy" is not proved, and the comparison to the strongly convex bound uses the wrong constant.
- **One tightness claim in Part 1 is false:** the Gibbs lower bound Ω(θ√log(1/δ)).
- **A directly relevant prior theorem is not addressed:** AT22 and BSA24 claim matching lower bounds for the rate this work improves.

## 1. Soundness table

| Result | Status | Comment |
|---|---|---|
| Thm 1.1 upper bound (cyclic) | **Holds** | Shift schedule checked; constant is right. |
| Thm 1.1 linear lower bound | **Holds** | Exact, for cyclic and shuffled. |
| Thm 1.1 "1/r term is unavoidable" | **Gap** | The example uses (β/2)w² on ℝ, which is not L-Lipschitz, so it is outside the theorem's class. |
| Lemma 1.2(1), TV ≤ 1/2 after ⌈R²/σ̃²⌉ steps | **Holds** | Any d, any time-varying 1-Lipschitz steps. Already known (AT23). |
| Lemma 1.2(2), reflection remark | Plausible, not needed | Checked numerically only. |
| Thm 1.2, (ε,δ)-DP | **Holds** | One small rounding term is missing (§2.4). |
| Thm 1.2, shuffling remark | **Gap** | Repairable for RDP; false as an unconditional (ε,δ) claim (§2.5). |
| Thm 1.3, D_α = O(α²θ² + αL²/(σ²r)) | **Holds** | All steps checked. The burn-in is not even needed. |
| Thm 1.3, "unified" min{α²θ², αθ} bound | **Gap** | Does not follow when αL/(σ√n) > c₀. |
| Gibbs closed form, (2α/3)θ² | **Holds** | Expansion needs αθ ≪ 1, not just θ ≪ 1. |
| Gibbs bound ε_LB(δ) = Θ(θ√log(1/δ)) | **False** | Gibbs is pure 2θ-DP (§2.1). |
| Thm 2.1, double well | **Sketch; needs a hypothesis** | C², β-smooth and dissipative are all verified. The probabilistic part is heuristic. |
| Thm 2.2, clock-locked wells | **False as constructed; repairable** | See §2.2. |
| Thm 2.3A, 1D Poincaré and LSI | **Holds** | Privacy corollary is under-argued. |
| Thm 2.3B(1), neck is PL and smooth | **Holds** | μ_PL = 10⁻³ and β = 4 are exact. The written proof gives only μ_x/2. |
| Thm 2.3B(2), C_P ≥ Ω(s²e^{cd}) | **Holds** | But the written test function gives c ≈ 0.108, not > 0.11. |
| Thm 2.3B(3), D₂ = Ω(d²/n²) | **Holds asymptotically** | Comparison to the strongly convex bound is misleading (§2.3). |
| "Sharp dichotomy d = 1 vs d ≥ 2" | **Not proved** | Only d = 1 vs d → ∞ is shown. |

## 2. Critical checks

### 2.0 Why TV mixing upgrades to small δ and finite Rényi divergence

This was the most suspicious step, and it is sound.

**Lemma 1.2.**
- Start from Diracs at x and y with shift ‖x−y‖ ≤ R, and pay R/M₀ per step.
- This gives KL ≤ R²/(2M₀σ̃²) ≤ 1/2, then Pinsker gives TV ≤ 1/2. Nothing depends on d.
- Non-expansiveness for η ≤ 2/β holds even though f lives only on 𝒦. For C² losses, integrate the Hessian along the segment; for C^{1,1} losses, approximate. One sentence saying this should be added, since Baillon–Haddad is usually stated on all of ℝ^d.

**Theorem 1.2.**
- TV is not converted into (0, θ)-DP. It is driven down to δ/2 by using log₂(2/δ) blocks, which is where the extra log(1/δ) comes from.
- The rest, R_T vs Q_T, starts from the *same* law, so it has zero initial shift and is a pure GDP/RDP bound.
- The hockey-stick split, P − e^εQ = (P − R) + (R − e^εQ), is valid in both directions with the two different intermediates.

**Theorem 1.3.** Each step was re-derived:
1. The recursion d_{m+1} ≤ d_m/2 + (L/σ)√(K₀/n) is correct, and alignment avoids the 1/r term. So p = TV(P, Q) at T_start is O(θ + L/(σ√n)).
2. The smoothing block makes D_j(K_x‖K_y) ≤ j/q ≤ 1 for **every** pair x, y. This is the key point: the p-mass where P and Q differ is spread into something with bounded likelihood moments against the common part.
3. Because E_R[Δ] = 0, the first-order term in p vanishes and the leading term is p². This is exactly why θ² survives and does not degrade to θ.
4. The moment bound E|Δ|^j ≤ (4ep)^j/(2e) and the sum over j are correct when 4eqp ≤ 1. They give D_q ≤ 16e·q·p².
5. The weak triangle inequality is applied with the right orders, 2α and 2α−1.

**Numerical stress test.** I used 40 exact 1D projected chains with random clipped-quadratic convex losses and random η, σ, n, k:

| Quantity | Worst case | Limit |
|---|---|---|
| TV after M₀ steps | 0.205 | 0.5 |
| Exact ε / Thm 1.2 bound | 0.105 | 1 |
| D₂ / (θ² + L²/(σ²r)) | 1.12 | O(1) |

**Simplification.** Since P₀ = Q₀, the recursion starts at d = 0, so the log(1/(θ + …)) burn-in can be dropped.

### 2.1 FALSE: the Gibbs lower bound Ω(θ√log(1/δ))

The log-likelihood ratio between π_D and π_D' is −2λw on [−R/2, R/2], so it is at most λR = 2θ in absolute value. Hence the Gibbs pair is **pure 2θ-DP**, and ε(δ) ≤ 2θ for every δ.

| θ | δ | exact ε(δ)/θ | √log(1/δ) |
|---|---|---|---|
| 0.01 | 10⁻⁵ | 1.91 | 3.39 |
| 0.1 | 10⁻¹⁰ | 2.00 | 4.80 |
| 0.5 | 10⁻¹⁰ | 2.00 | 4.80 |

The true gap between Thm 1.2 and this example is therefore a full **log(1/δ)**, not √log(1/δ). This must be corrected in four places: the executive summary, Thm 1.2's discussion, the lower-bound section and the "micro-gaps". The θ² tightness for fixed α is unaffected.

### 2.2 FALSE AS CONSTRUCTED: Theorem 2.2

I re-implemented the gradients from `verify.py`. There are four independent failures.

**(a) The bit advantage vanishes as n grows.** The gate fires at c ≈ (j−1)D_c but starts to lock only at +0.12D_c, which is about 0.12n steps later. During that time the signal ηL stays fixed while noise accumulates, and then the gentle hold contracts it by 0.995 per step. With K = 2 and L/σ = 0.35 (standard error about 0.003, slightly larger at n = 12000):

| n | gate 1 | gate 2 |
|---|---|---|
| 40 (value used in `verify.py`, there with K = 8) | 0.099 | 0.065 |
| 200 | 0.041 | 0.028 |
| 1000 | 0.014 | 0.014 |
| 4000 | 0.008 | 0.006 |
| 12000 | −0.008 | 0.000 |

- This is roughly 1/√n decay, followed by exponential decay. The claimed Ω(L/σ) per bit is false, and the separation from convex ("→ 0 as n → ∞") disappears with it.
- The cause is structural. Clock uncertainty is √(Kn)ησ while the clock moves D_c/n per step, so the clock cannot resolve fewer than about n/C₀ steps.
- Even at n = 40, SNR/√E falls from 0.175 to 0.135 in the authors' own output. The assertion only requires a ratio above 1.70.

**(b) Not O(β)-smooth.** The gate blends quadratics, so ∂_c²F contains w″(c)·βy²/w_sw², which is unbounded in y. At a release transition the Hessian norm is 2.0, 15, 160 and 16,000 at |y| = r_w, 3r_w, 10r_w and 100r_w.

**(c) Not dissipative.** For the same reason, ⟨∇F, w⟩/‖w‖² is about −6.9 along |y₂| → ∞ with c in gate 2's release window. It also tends to 0 as c → −∞, because the clock potential is linear there.

**(d) Not C¹.** In `verify.py` the clock gradient jumps from −v to 0 at c = K·D_c. SOLUTION.md never specifies the clock potential.

**Missing hypothesis.** O(β)-smoothness of the tilt L·r_w·tanh(y/r_w) needs L ≲ βr_w, that is, L/σ ≲ √(Kn). The theorem says "for any L".

**Suggested repair** (the bit mechanism was tested; global regularity was not):
- Put the reset in z₁'s own loss, on both datasets: f(·; z₁) contains χ_j(c)(βy_j² ± Ly_j). With η = 1/(2β), one step sets y_j to ∓ηL plus fresh noise.
- Let z₂, …, z_n see the double well at all times, so amplification starts immediately.
- Saturate all c-dependent terms for |y_j| ≥ 2r_w, and add quadratic confinement for c < −D_c and c > (K+1)D_c.

With K = 4 and L/σ = 0.35, the per-gate advantage stays between 0.19 and 0.22 for n = 40, 200, 1000 and 4000. I therefore expect the *statement* to be true for L/σ ≲ √(Kn), but it needs this new construction and a real proof.

### 2.3 Theorem 2.3

**Part A (d = 1) holds.** I checked the √F argument, Muckenhoupt, Bobkov–Götze, and the asymmetric median shift. Two caveats apply to the privacy corollary:
- The Rényi-flow argument needs LSI along the *trajectory* of the reference process, not only for its stationary law. A separate argument is needed for intermediate times.
- It covers continuous-time Langevin dynamics, not cyclic DP-SGD. It also needs both averaged objectives to be PL.

**Part B, the neck is truly globally PL.** I scanned x up to ±10⁴ and ‖y‖ up to 10⁴, with a dense grid through the neck and transitions, both for F₀ and for perturbed potentials (n = 2 both signs, 5, 20):
- The minimum of ½‖∇F‖²/F equals μ_x = 10⁻³ to machine precision, attained on y = 0.
- The largest Hessian eigenvalue is 4.0, the smallest is −0.093, and ⟨∇F, w⟩ ≥ 10⁻³‖w‖².

**Analytic PL proof is off by a factor of 2.** Using (a+b)² ≥ a²/2 − b² leaves ¼μ_x²x² against μ·½μ_x x², which yields μ_PL ≥ μ_x/2 only. Fix: keep the cross term. Since |x h′(x)| ≤ 2/e, we have μ_x x·(3/2)h′ψ ≥ −1.104μ_x‖y‖². The requirement becomes ½ ≥ μ_x(½ + 1.5 + 1.104), which holds with room to spare and gives exactly μ_x.

**Exponential lower bound holds, with corrections:**
- "+O(1)" in V_eff is wrong. The ψ(u) ≠ u correction is Θ(d) with a small constant. A Laplace computation confirms the barrier rate 0.205 per dimension.
- With the stated test function clip(x/s, −1, 1), the asymptotic rate is **0.108**, so "c > 0.11" is false for the written proof. The 0.115 at d = 200 is a finite-d value that is still decreasing. Using clip(x/(0.3s), −1, 1) gives 0.195, so the claim itself is easily rescued.
- The Lipschitz bound L₁ ≤ γρ/2 = 0.03125 contradicts the authors' own computed 0.0405. The correct bound is (3√3/8)γρ ≈ 0.0406.

**"Sharp d = 1 vs d ≥ 2 dichotomy" is an overclaim.**
- A bound of the form e^{cd} says nothing at fixed d = 2. For this neck my test functions give C_P lower bounds of only about 6.5, 4.9 and 4.2 (in units of s²) at d = 2, 3 and 5.
- What is proved: no bound polynomial in (d, β/μ) holds *uniformly in d*. Whether d = 2 allows a polynomial bound is left open.
- The statement "refutes polynomial LSI/Poincaré under μ-PL in d ≥ 2" must be withdrawn.

**Privacy separation is compared with the wrong constant.** The benchmark L₁²/(μ_y n²T) uses μ_y = 1, but the class has μ_PL = 10⁻³. A fair benchmark at matched μ is 1000 times larger:

| d | n | D₂ / benchmark with μ_y | D₂ / benchmark with μ_PL |
|---|---|---|---|
| 200 | 2,000 | 18.4 | 0.018 |
| 1,000 | 10,000 | 92.9 | 0.093 |
| 10,000 | 100,000 | 930 | 0.93 |
| 40,000 | 40,000 | 3666 | 3.67 |

The Ω(d) growth is real, but the matched-μ bound is exceeded only for d ≳ 10,800. The reported "10.39×" at d = 200 is really 0.010×. The result also concerns stationary Langevin dynamics, whose mixing time is exponential in d, so it is not a statement about DP-SGD. The authors acknowledge this only in the last line of §4.

### 2.4 Smaller issues

1. **Thm 1.1, 1/r example.** It is valid only approximately, after Huberizing, when L ≳ σ. For L ≪ σ on ℝ^d, unavoidability of 1/r is unproved. On a bounded domain with R ≈ ησ the claim is fine.
2. **Summary table, row 1.** Θ(αL²E/(nσ²)) "cyclic/shuffled" omits the 1/r term for cyclic, and no shuffled upper bound is proved.
3. **Thm 1.2 rounding.** When R < ησ, M₀ = 1 and a term L²log(1/δ)/(σ²n²) is dropped. It is harmless if log(1/δ) ≤ n. Assume that, or R ≥ ησ.
4. **Thm 1.3.** K_last is defined twice (consistently); keep one.
5. **Thm 2.1.** The hypothesis a/(ησ) ≥ 4 does not create a barrier when ηβ is small. At ηβ = 0.1 and a/(ησ) = 4, the TV at the end of epoch 1 is zero to four decimals for n = 1000. Add βa²/(ησ²) ≥ C·log(nE). With a real barrier the claim checks out: TV ≈ 0.7–1.05 × (L/σ)√(ηβ), flat from n = 100 to 10,000. Order-preserving synchronous coupling (w − ηf₀′(w) is increasing for η ≤ 1/β) is a route to a rigorous proof.

### 2.5 Shuffling remark

- **Schedule.** Under reshuffling, the gap between consecutive visits can be 1, so the "s/n per step" schedule does not apply as written. Fix: pay epoch e's shift uniformly over all of epoch e+1. This costs only a constant factor.
- **(ε,δ) claim.** Õ(L/(σ√n)) does not follow. The averaging needs 2α(α−1)L²/σ² ≤ 1, while the conversion needs α ≈ (σ/L)√(n·log(1/δ)). It also fails for L/σ ≫ √log n, because with probability 1/n the differing record is last. State it for RDP with its α restriction only.

### 2.6 Scope of the improvement

- DP under cyclic order must hold for **every** position k, so the honest guarantee has r = 1 and boundary term L²/σ².
- The gain over BSA24 is then visible only when L²/σ² ≪ θ ≪ 1, which requires R ≫ nηL. This should be stated next to the headline.
- AT22 treats *subsampled* batches and has no boundary term. Thms 1.2 and 1.3 do not cover that sampling model, so "improves over AT22" is a comparison across models. An extension to subsampling would strengthen the paper.

## 3. `verify.py`

- It runs to completion with all assertions passing, in about 8 s. The default `python3` on this machine has no NumPy, so I used `uv run --with numpy --with scipy`.
- **Exp. 2(b)** asserts agreement with Gibbs only to within [0.5, 1.15]. The text says "2–10% across θ ∈ [0.04, 4]", but the output at θ = 0.04 is 10.8% off.
- **Exp. 2** never evaluates the Thm 1.2 or 1.3 bounds against the exact chain.
- **Exp. 4** tests one value of n (40). It never tests smoothness, dissipativity or n-dependence, and this is why the failure of Thm 2.2 was missed. The comment "Exact conservative gradient descent on scalar C² potential" is wrong.
- **Exp. 5(b)** checks PL for one n and one sign only, and uses μ_y in the benchmark.

## 4. Novelty

| Contribution | Assessment |
|---|---|
| Lemma 1.2 | **Known.** Altschuler–Talwar 2023 ("Resolving the Mixing Time of the Langevin Algorithm", [2210.08448](https://arxiv.org/abs/2210.08448)) give the same argument: shifted KL with a = D/T, then Pinsker and boosting, noting it covers stochastic gradients. [2501.04134](https://arxiv.org/abs/2501.04134) (JMLR 2025) does likewise. Neither is cited. |
| Thms 1.2 and 1.3 | **Appears new.** I found no prior O(θ²) RDP or O(θ·log(1/δ)) bound for the finite-step projected chain. Combining mixing with zero-shift PABI, and the p² smoothing argument, are neat. The θ scaling for the *exponential mechanism* itself is classical (McSherry–Talwar; see BSA24 §5.2). |
| Thm 1.1 | Incremental. Divergence for unconstrained convex losses is already noted in BSA24 §4. |
| Thm 2.1 | Modest. A clean smooth 1D example. |
| Thm 2.2 | Incremental over Annamalai 2024 ([2407.06496](https://arxiv.org/abs/2407.06496)), which already shows the last iterate can leak as much as the full trajectory for non-convex losses. Smoothness and dissipativity would be the new content, and those are what currently fail. |
| Thm 2.3A | Useful but standard one-dimensional Muckenhoupt/Bobkov–Götze work. |
| Thm 2.3B | **Appears new** as an explicit example. It must be placed against the two papers below. |

**Required discussion 1: AT22 Thm 4.1 and BSA24 Thm C.16.** Both papers describe the αθ rate as tight up to constants. A reader will think Thm 1.3 contradicts them. It does not, because their lower bounds assume large noise-free drift:
- AT22 needs σ² ≤ c_σD²/(η²T̄) with c_σ = 10⁻³, which is θ ≥ 750.
- BSA24 needs σ² ≤ c₀LD/(ηn) with c₀ < 1/5, which is θ > 5.

So the old rate is tight only where privacy is already weak, and the new result fills the high-privacy regime. This strengthens the paper and should be in the introduction.

**Required discussion 2: PL and functional inequalities.**
- Chewi–Stromme 2024 ([2411.11415](https://arxiv.org/abs/2411.11415)) show that for PL with a unique minimizer, the rescaled LSI constant converges to the PL constant as T → 0.
- Chen–Sridharan ([2410.02979](https://arxiv.org/abs/2410.02979)) prove Poincaré and LSI for such functions at inverse temperature Ω(d).
- The neck sits at T = ρ²/(10(d−1)), so it is consistent with both. It suggests the Ω(d) threshold cannot be relaxed by much, which is a better framing than the "dichotomy".

Chien–Li ([2410.01068](https://arxiv.org/abs/2410.01068)), Kong–Ribero ([2407.05237](https://arxiv.org/abs/2407.05237)), Asoodeh–Díaz ([2305.09903](https://arxiv.org/abs/2305.09903)) and Liang et al. ([2502.17772](https://arxiv.org/abs/2502.17772)) give convergent bounds in non-convex or bounded settings. From the abstracts and theorem statements I checked, none appears to contain the θ² result. This was a targeted search, not an exhaustive one.

## 5. Required changes

1. Replace the construction in Thm 2.2 and give a full proof, or remove the theorem.
2. Delete the Ω(θ√log(1/δ)) claim and state the gap as log(1/δ).
3. Retitle Thm 2.3 as "d = 1 vs growing d", and redo the privacy comparison with μ_PL.
4. Explain why AT22 and BSA24's lower bounds do not conflict, and cite AT23 for Lemma 1.2.
5. State the worst-case-k regime in which Part 1 improves on BSA24.
6. Fix the PL constant, the rate c, L₁, the 1/r example, the Thm 2.1 hypothesis, the shuffling remark and the unified bound.

Part 1 alone, with items 2, 4 and 5 fixed, would be a sound and worthwhile short paper. The status line should read "Part 1 bounded domain: proved; Part 2: partial", and "resolving both parts sharply" should go.
