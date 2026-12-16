# Paper 12 | Round 1 Lean 4 audit

**MAJOR REVISION · 0 P0 · 8 P1 · 6 P2**

The file proves a substantial measure-theoretic cancellation theorem, useful schedule and contraction lemmas, and exact Gaussian and truncated Gibbs calculations. The main obstacle to accepting the formalization is the distance between its stated scope and the hypotheses of its headline theorems. In particular, the paper’s stochastic double-well gap and Gibbs odds gap enter as assumptions. The witnesses show that several abstract implications have models, without establishing that the proposed mechanisms satisfy them.

I use P0 for a trust failure, false formal conclusion or fatal vacuity, P1 for missing substantive mathematics or materially misleading coverage, and P2 for local domain, precision and scope issues. I found no P0. The verdict concerns parity with the paper. It does not assert a counterexample to the paper’s main bounds.

L refers to [Paper12_MultiEpochPABI.lean](Paper12_MultiEpochPABI.lean) and T to [prob14_book.tex](../../sources/prob14_book.tex). The overview at L35–160 should distinguish results about the named mechanisms from conditional reductions and scalar estimates. The numbered findings below include the scope issues in the counts.

## Reproducibility and trust checks

Ran the requested command with Lean 4.37.0 on aarch64 Linux. Exit **0**, **0 errors**, **0 warnings**. No leanchecker run. The report is the only project file written by this review.

```bash
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper12_MultiEpochPABI.lean
```

| Target SHA-256 | Digest |
| --- | --- |
| Before | `c2e8725ccd8a7cdec42a8b818bc0337fcacb0ba6551c9ab866776e4708fbd315` |
| After | `c2e8725ccd8a7cdec42a8b818bc0337fcacb0ba6551c9ab866776e4708fbd315` |

**Independent enumeration.** I built a byte-identical copy as module `Paper12` in [scratch](/tmp/astra12.6GNo9f/Paper12.lean). The [separate sweep](/tmp/astra12.6GNo9f/Imported.lean) used the imported module’s own `constNames` array, rather than the in-file gate’s current-environment map or its selected print list. It looked up every name, called `Lean.collectAxioms`, and checked declaration kind, unsafe and partial flags, implementation override and extern status without exemptions. [Full declaration inventory](/tmp/astra12.6GNo9f/imported.log) and [compile output](/tmp/astra12.6GNo9f/compile.log) are temporary audit evidence.

* Sweep exit 0. **556 distinct names**, including 399 private names. All 131 source declarations (32 definitions, 21 lemmas, 78 theorems) matched. The remaining 425 include generated proofs and equations.
* 178 depend only on `propext`. 378 depend on exactly `propext`, `Classical.choice`, and `Quot.sound`. No additional axiom, sorry, unsafe, partial, opaque, implemented-by or extern declaration. No suffix exemption was needed.
* The in-file gate reported the same 556. The final `run_cmd` spans L6187–6214, followed only by whitespace. No declaration follows the gate.

**Adversarial tests.** [Scratch Lean probes](/tmp/astra12.6GNo9f/Probes.lean) import the same copy. All tests below compiled. A successful degenerate instance diagnoses the statement’s domain, not an inconsistency in Lean.

| Probe lines | Checked result |
| --- | --- |
| 5–22 | Arbitrary Bool measures satisfy PABI with a single negative sensitivity. With valid cyclic parameters the zero pair also satisfies PABI. A zero-output mechanism cannot satisfy guarded zCDP. |
| 23–60 | Positive control with E = n = k = η = L = σ = 1. The terminal equation forces payoff 2. For N(0,1) and N(1,1), Dᵣ = r/2 and KL ≤ D₂ ≤ 2. The cyclic wrapper gives ρ = 2 on a nonempty directed adjacency. The hypothesis is satisfiable even for distinct probabilities. |
| 61–74 | Empty adjacency certifies the deterministic identity at ρ = 0. A constant Dirac mechanism with distinct adjacent inputs instantiates the double-well theorem at τ = 0 and B = −1. |
| 75–93 | Opposite Diracs satisfy the clock transfer for every positive E with Δ₀ = 1/4 and δ₀ = 0. Fixed Bernoulli(3/4) versus Bernoulli(1/4) satisfies the stationary logarithmic bound for every d ≥ 2 and n ≥ 1 since the odds 1/3 are below 1/2. |
| 94–113 | A genuinely different pair of residual Gaussians N(±1/2,1) around N(0,1) at p = 1/20 satisfies the q = 4 cancellation theorem. Dⱼ = j/8 ≤ 1 for 2 ≤ j ≤ 4 establishes the moments. |
| 114–119 | With no transverse coordinates the perturbation vanishes. At the origin the strict determinant comparison is false. |

## Findings requiring substantive changes

### P1.1 — Theorem 3.3 takes the hybrid guarantee as input

L1595–1674 versus T375–438. The formula for `muEffSq` has the right cutoff at `min T M ≥ r`, and the bound in `muEffSq_le_theta_sq` is useful. Neither the pair theorem nor `thm_bounded_eps_delta_probApproxDP` uses that definition. The latter takes a free nonnegative real `μ_eff` and asks for each adjacent pair for a probability law within δ/2 in TV of one endpoint and already satisfying the full quadratic Rényi bound against the other. The conversion and δ split are correct. Nothing constructs that law, chooses the two ceilings, or derives its cost for the last visits. Even setting `μ_eff = 0` requires a substantive hypothesis. The header mentions both input bounds but overstates completion.

**Repair.** Construct the hybrid from the common suffix kernel, split on the horizon and last visit, apply the mixing and shift lemmas, and export a result with `μ_eff = √muEffSq`. Until then, label this a conditional hybrid conversion.

### P1.2 — Theorem 3.4 and Proposition A.2 assume more than maximal coupling

L1919–1975, 2710–3012 versus T441–573, 894–970. The scalar recursion starts with the desired one-step inequality. In `prop_real_alpha_ge_two` and `prop_real_alpha_le_two`, the first disjunct of `hCases` already gives a stronger bound on the target divergence. There is no short-horizon condition. The second disjunct supplies the numerical bounds on p, the output decomposition, both absolute continuities, every smoothing moment and a quantitative final hybrid divergence. It never requires p to be the earlier TV distance. Setting p = 0 and all components to the first law leaves a direct higher-order divergence obligation. This is a legitimate sufficient condition, not a bypass for arbitrary outputs.

The real-order calculations do recover 53/198 under the 1/(15√2) condition and 96/180 including KL under 1/(24√2). The wrapper correctly weakens these to 96/198 under its common condition. At α = 2 its conjunction requests both cases although it uses the high-order one. No E, R, η, block kernel or equation defining θ occurs in this wrapper. The “all E” and “zero burn-in” claims require more than a coupling existence theorem.

**Repair.** State a corollary for the actual endpoint family. Derive the short branch from E and the cyclic estimate, the long branch from aligned TV contraction, a pushed-forward common part, moment convexity and the final PABI schedule. Keep the existing mixture theorems as separate results.

### P1.3 — Corollary 3.5 omits the unrestricted KL part and assumes the final shuffle estimate

L3018–3548 versus T574–589, 978–1127. For B ≥ 2 the schedule and squared cost are genuine. B = 1 has a separate simpler cost in the source and could use the cyclic schedule. The harmonic and exponential-average lemmas are useful. `cor_shuffling_rdp_final_block` assumes the averaged moment inequality and enforces c = 2(2α−1)(2α−2)L²/σ² ≤ 1. `cor_shuffling_probRDP` never calls it. The latter assumes the resulting divergence estimate with coefficients 4 and 16 inside `hDecomp`. Its comment names c ≤ 1 but its type omits it. This is sound given that stronger input. It establishes no unconditional removal of c ≤ 1. No random permutations, independence, uniform last visit, or short-horizon construction enter the certificate.

Part (1) averages KL **before** the fixed-permutation order-4 argument, avoiding the extra L/σ restriction. Applying KL ≤ Rényi to the conditional Part (2) certificate does not recover this. **Repair** by proving the separate averaged KL bound and linking the integer RDP certificate to the averaged kernel under the stated c constraint. Mark both missing steps in the overview.

### P1.4 — Theorem 4.1 never produces positive TV for the double well

L3564–4039 versus T629–760. The piecewise cosine/quadratic potential, first and second derivative identities including the junctions, second derivative bound, dissipativity, monotonicity, oddness and local expansion are substantive. A continuous second derivative and a Lipschitz gradient are not separately packaged. `thm_double_well_renyi_separation` is a general Pinsker and KL-to-Rényi consequence. It has no potential, tilt, initial state, visit schedule, Gaussian noise, barrier, n, E or T. The entire stochastic lower bound is `hTV`. The header acknowledges this but still calls separation proved.

At τ = 0 even identical probability outputs fit. Then B < 0 is already excluded by `ProbRDP`. At τ > 0 the result has real content, but nothing makes τ positive or uniform in n. In particular the source epoch condition restricts n for fixed barrier parameters. **Repair** by proving the erf-minus-escape estimate and exhibiting a positive regime satisfying the epoch condition, or describing this as deterministic regularity plus a generic TV transfer.

### P1.5 — Theorem 4.2 starts after the independent-bit separation

L4042–4392 versus T765–790, 1133–1376. The quintic derivative and sensitivity estimates hold. The Gershgorin lemma bounds scalar row sums from assumed entry bounds. The reset identity removes dependence on y and leaves a shifted noise sample, generally nonzero. There is no globally defined clock potential, Hessian derivation, all-pairs sensitivity, dissipativity proof, or common construction valid simultaneously for 1 ≤ E ≤ K.

`clockLocked_dp_lower_bound` assumes the event probability `hPZ`, event likelihood inequality `hLR`, two TV transfers and the calibration for the chosen E. It proves the final event comparison, including the correct δ threshold in terms of ε = Δ₀√E/(4√3). The header uses ε′ instead, a weaker consequence for nonnegative ε′ ≤ ε. The theorem does not prove Paley–Zygmund, bit degradation, the sign law, or a common δ₀. Opposite Diracs with zero transfer error work for every E. **Repair** by constructing the losses and ideal signs, proving the event inequalities and uniform transfer, then composing with postprocessing. Disclose the missing projected-ball and convex comparisons too.

### P1.6 — Entropic Neck calculus stops at candidate gradients and scalar Hessian estimates

L4510–5175 versus T814–832, 1470–1544, 1592–1605. The potentials match. The unique minimum of F₀ and x derivatives are proved. The formulas for both y gradients agree with differentiating ψ by hand, but no y or total Fréchet derivative theorem identifies them. `entropicNeck_F0_PL_exact` proves the candidate-gradient inequality and equality on y = 0. `entropicNeck_perturbed_PL` proves the inequality for the perturbed formulas, even for n ≥ 1 and |sgn| ≤ 1. These are meaningful algebraic results. Neither packages a PL theorem for the actual full derivative.

`entropicNeck_smooth_and_dissipative` only quantifies over v,w ≥ 0. It proves scalar bounds on a,b, an upper determinant test and a radial coefficient. Missing are the Hessian identity, tangential directions, lower spectral bound, operator norm conclusion, inner-product substitution and perturbed smoothness. `entropicNeck_f1_lipschitz` only upper-bounds a candidate squared gradient. Exactness requires a Lipschitz implication and sharpness as tanh tends to ±1 at w = 1/3. Its m = 0 specialization even allows an identically zero function, outside the paper’s d ≥ 2 regime. **Repair** by proving those derivative and norm links and requiring m ≥ 1 for sharpness.

### P1.7 — Neither stationary result is attached to the Entropic Neck Gibbs law

L5176–5740 versus T817–833, 1545–1659. The pointwise neck split, basin exponent estimates and tilt energy lower bound are useful and correctly scaled. They do not appear as premises or derived facts about any Gibbs measure in the final theorems.

* `entropicNeck_poincare_lsi_lower_bound` is over real numbers. Besides `hp_le`, it assumes the already reduced clipped-test inequality and C_P ≤ C_LSI. There is no measure, symmetry, test function, variance, energy or definition of either functional inequality. For s > 0, C_P ≥ 0, pNeck ≤ 0 would make the left side at least one and the right side nonpositive. This is **not** a zero-mass loophole. For any allowed positive pNeck one can choose C_P = C_LSI = 0.09s²(1−pNeck)/pNeck by construction.
* `entropicNeck_stationary_D2_separation` is a valid binary data-processing bound. It assumes complementary event masses and the final odds bound. The latter already implies a positive event gap of the required order. The proof does not derive reflection, normalization, the tilted expectation identity, neck avoidance, stochastic dominance, or the probability of E_*. The two laws can live on Bool for every d,n. The general logarithmic lower bound holds under these premises. The explicit quadratic bound additionally requires 0.0087(d−1) ≤ n.
* `entropicNeck_beats_strongly_convex_probRDP` uses an actual adjacent pair and positive benchmark, so its failure certificate cannot come merely from a negative budget, empty adjacency or zero laws. The parameter s occurs in the benchmark and cancels. No law depends on it by construction. The comparison is to a formula, with no theorem here about strongly convex Gibbs laws.

**Repair.** Define the normalized Gibbs laws on the matching dimension, prove the mass and test-function estimates, then derive the symmetry and odds hypotheses for those same laws. The header discloses integration and MLR gaps but overlooks the additional bridges. T799–842 is a **stationary** result. A discrete projected-SGD convergence theorem is outside this claim. Even stationary identification remains open here.

### P1.8 — Section 6 overstates the witnesses

L5742–6032 promises all headline hypotheses. The five examples have different evidentiary value.

1. L5778 checks a cyclic schedule and Gaussian divergence, without instantiating the PABI hypothesis or zCDP wrapper.
2. L5798 genuinely instantiates both 1D Gibbs results.
3. L5815 uses distinct Gaussian endpoints, but L5872–5923 takes μ = ν₁ = ν₂ = M x in every mixture. Thus Δ ≡ 0 and P = R despite p = 0.001. The independent Gaussian order-3 calculation supplies all the separation. This tests the interface while missing the nonzero cancellation case.
4. L5932 combines deterministic double-well facts with unrelated Bernoulli laws and scalar clock facts. It never invokes the clock DP theorem.
5. L5971 checks F₀ at the origin and candidate bounds in d = 13, defines C_P by division to force equality and sets C_LSI = C_P. It uses unrelated Bernoulli outputs at d = n = 300,000,000. Its statement omits uniqueness away from zero, perturbed PL and the claimed complete pipeline.

**Repair.** Describe these as component tests, add nontrivial mixture and actual wrapper witnesses, and reserve “complete” for a single linked example. There is no corresponding full mixing or bounded approximate-DP witness either.

## Scope and precision corrections

### P2.1 — Give PABIChainBound its actual contract

L959–981, 1300–1349, 1425–1454 versus T219–240. The shift prefix and terminal equations, squared cost, all α > 1 and separate KL endpoint faithfully encode the **conclusion** of Proposition 2.1. The predicate has no projected transition, 1-Lipschitz maps, W∞ assumption, independent Gaussian law, probability guards, positive noise or nonnegative sensitivity requirement. The explicit assumption of PABI is disclosed. It is an endpoint certificate, not a formal statement of the source implication.

A negative first sensitivity at zero initial shift makes every schedule impossible. At zero noise Lean division makes the cost zero. Even with positive noise and an admissible schedule the zero/zero pair passes. The raw `thm_unbounded_cyclic_upper` inherits that weakness. For the intended positive-noise cyclic and one-block calls, the constructed schedules rule out an empty quantifier. The probability-guarded zCDP and Dobrushin results rule out zero outputs. Keep the low-level predicate if desired, but document its domain, guard public endpoint lemmas and supply an explicit chain-to-certificate interface.

### P2.2 — Narrow the Theorem 3.1 lower-bound claim

L1017–1379 versus T277–335. The cyclic upper schedule pays (E−1)/n + 1/(n−k+1), including k = n and E = 1. `thm_unbounded_cyclic_probZCDP` uses one k for all adjacent pairs. A varying position needs a restricted adjacency or worst-case budget. `thm_unbounded_linear_lower_bound` proves the exact 2αL²E/(nσ²) for Gaussians of means w₀ ∓ EηL and variance En(ησ)². Nonzero variance is proved. L = 0 is allowed and gives equality at zero. The Gaussian formula is unconditional for α > 1. Derivation from cyclic and shuffled updates, α = 1 via KL, and the approximate-DP asymptotic are absent. An upper conversion alone would not prove the lower asymptotic.

### P2.3 — Distinguish the exact Gibbs computation from its interpretation

L1679–1917 versus T590–619. The truncated exponential densities are normalized for the nonzero tilts used. `gibbs1D_renyiDiv_exact` gives the stated sinh ratio for positive λ,R and α > 1. `gibbs1D_probPureDP` treats both signs with universal Bool adjacency at 2θ. These are concrete and nonvacuous. The Langevin stationary identification, KL formula and asymptotic expansions remain outside these proofs. List the boundary explicitly.

### P2.4 — Correct the integer order in the overview

L82–88 says q ≥ 2. L2049–2074 and the theorem type require q ≥ 4, as needed in T456–464 and T914–919. The 4.26 coefficient and q = 4 refinement 13.97 are proved in their actual ranges. Correct the overview or add the two missing orders.

### P2.5 — Correct the strict determinant claim

L4910–4924 versus T1500–1510. At v = w = 0, b = 4 and c² = 0. Both sides of the determinant comparison vanish. The comment’s strict inequality fails, as do strict comparisons of vanishing terms in the source derivation. The Lean conclusion uses the correct weak inequality. Use it throughout.

### P2.6 — State the regime and meaning of the benchmark crossing

L146–158, 5578–5590, 5690–5740 versus T827–833, 1654–1659. The overview runs the logarithmic and quadratic bounds together without the quadratic guard. The first is bounded by log(1.25) while the quadratic expression is unbounded in d/n. In the valid regime, dividing the explicit quadratic lower bound by the benchmark gives (d−1)/263,671,875. Strict improvement begins at integer d = 263,671,877 for these two formulas. Lean’s d ≥ 300,000,000 suffices. The source’s roughly 10,800 crossover does not follow from these constants. This comparison cannot determine where the actual divergence crosses an unspecified big-O benchmark. Preserve the file’s warning about the source estimate and add the missing guard.

## Other checks and negative controls

* **Lemma A.1 and conversions pass.** L179–951 versus T174–218, 871–893. `renyiDiv_gen_weak_triangle` has the right coefficient and both orders. It handles missing absolute continuity and infinite moments explicitly, extending the common-support presentation. `probRDP_to_probApproxDP` uses 0 < δ ≤ 1 and the guarded order and budget. `probZCDP_to_probApproxDP` uses μ ≥ 0, 0 < δ′ < 1 and handles μ = 0. Both preserve probability outputs. [Defs.lean](../Defs.lean) L984–1007 and L1117–1123 explain why the raw order-one dummy value and negative-budget clamping cannot certify these wrappers.
* **Lemma 3.2 passes conditionally.** L1385–1593 versus T338–372. For positive block length at least R²/σ̃², uniform payoff and assumed PABI yield KL ≤ 1/2 and TV ≤ 1/2. The measurable probability-kernel bind contraction and `dobrushin_k_blocks` really iterate the uniform coefficient, including k = 0. A specific length-M₀ projected kernel must still be provided. R = 0 gives ceiling zero and would need the singleton case separately.
* **Cancellation passes.** L2060–2701. Both residual laws must be absolutely continuous with respect to the common probability law and satisfy the moment bounds. Smallness ensures 1−p > 0. L2208–2215 and L2613–2618 establish integrability and vanishing of the linear term against the density, avoiding a spurious zero from a nonintegrable Bochner integral. This is substantive even though the built-in witness degenerates.
* **Theorem 4.3A is honestly partial.** L4393–4509 versus T799–813, 1378 onward. Positive-side growth assumes a strictly positive derivative, positivity away from zero and a PL inequality. It proves the square-root and quadratic growth estimates. The functional inequalities for symmetric and asymmetric laws are explicitly deferred.
* **Controls 1–5, L6034–6126.** The deterministic identity fails finite RDP, and the positive-signal Gaussian family defeats fixed Rényi budgets. Control 3 compares only the leading θ terms. Control 4 compares a fixed positive τ to a decaying number without preserving a trajectory regime. Control 5 chooses d = k+1 and n = k and proves arbitrary factor growth of two scalar formulas. The last three do not compare realized mechanisms. As with all relational DP wrappers, an empty relation gives no privacy information. The reported nonconstant witnesses do use actual adjacent pairs.
