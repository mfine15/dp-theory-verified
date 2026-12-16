# Paper 12 · Round 2 Lean 4 audit

**MAJOR REVISION.** The stationary Rényi separation, Fréchet calculus and stochastic double-well gap now have substantive proofs. Two contract failures alone preclude sign-off. The purported chain interface can be refuted with ordinary Gaussians, and the Poincaré predicate excludes every finite constant for the target Gibbs measure. Neither issue implies a contradiction in Lean. The former is an unused definition. The latter makes one advertised implication vacuous.

L refers to [the audited Lean source](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper12_MultiEpochPABI.lean), T to [the paper](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob14_book.tex). I use the [Round-1 report](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/REVIEW_Paper12_ASTRA.md) numbering below. The task groups some new names differently. The chain RDP result belongs to Round-1 P1.2 and the unbounded linear result to P2.2.

## Sign-off blockers

### P2.1 · Guards fixed, chain interface refutable

L2033–2053 correctly require probability laws, nonnegative initial shift and sensitivities, and positive noise scale. The terminal equality and all prefix constraints remain. The old negative-sensitivity, zero-measure and zero-scale examples fail.

**L2056–2079 vs T219–240.** `FMTT18Prop21` takes four independent probability laws. No equality generates either endpoint from its start. There is no coupling bound on the starts, Gaussian constraint on ξ, or relation of ξ to the scale. `oneStepNoisyProjKernel` never occurs in the predicate. Neither definition is invoked by a theorem in the file, contrary to L59–67 and L2060–2065.

Take ℝ, identity projection and steps, ξ = N(0,1), scale 1, equal N(0,1) starts, one step, zero sensitivity and shift. The type permits endpoints N(0,1) and N(1,1). Zero payoff then forces KL ≤ 0, whereas L1903 gives 1/2. This refutes the interface even for its intended noise. The endpoint results below take `PABIChainBound` directly and survive.

**Repair.** Define the recursive projected laws, use them as endpoints, include a coupling supported within the initial radius, and specify the Gaussian covariance and measurability on the intended Euclidean domain. Pass this corrected external proposition explicitly to a bridge deriving the endpoint certificates. Re-proving FMTT18 internally is unnecessary for a clearly conditional result.

### P1.7 · Poincaré vacuity, stationary separation passes

**L12789–12799, L13021–13193, L14482–14498 vs T819–823, T1572–1588.** Quantifying over every bounded continuous, a.e. differentiable function with integrable squared classical derivative is too broad. Let F be the Cantor staircase on [0,1], extended by 0 to the left and 1 to the right. Set g(x,y) = F(x). At stage j the remaining intervals have total length (2/3)^j. Their intersection is null, and F is locally constant off it. Thus the product-null exceptional set is Gibbs-null by L12519–12570. The Fréchet derivative is zero almost everywhere and its squared norm is integrable. The positive Gibbs density gives both x < 0 and x > 1 positive mass. Consequently g is bounded, continuous, has positive variance, and has zero energy. No real C can satisfy the predicate. The witness universally quantifies over the same impossible premise.

The proof itself uses a good test. It proves symmetry, removes the two null boundary hyperplanes, computes the clipped derivative and bounds variance and energy using the genuine neck mass. Restrict tests to bounded Lipschitz functions with the stated derivative conditions, or use a Sobolev formulation. A lower bound for every admissible constant is then appropriate. The flaw is the test class, not the mere presence of a constant as a parameter. No LSI predicate or measure-level implication is proved. L13190 uses the scalar lemma with the two constants equal, and the overview discloses the LSI limitation.

**Stationary D₂ passes.** L12519–12787 use product volume transported to the L² domain, the correct temperature and both signed energies. Positive finite partition functions, probability normalization and reflection are proved. L12804–13020 derive the neck mass bound, including the factor 3 and exponent 0.161. L12122–12518 and L13206–13906 supply the radial tail, monotone likelihood comparison and odds estimate on the actual negative half-space, with 1/2 < p < 1 and reflected mass 1−p. L13907–13950 require no assumed odds, Poincaré or auxiliary event. They give the logarithmic lower bound for d ≥ 33, n ≥ 1, s > 0, the guarded quadratic bound, and failure of order-2 RDP for the actual adjacent Bool pair in the stated benchmark regime. This is stationary, as in T824–833.

### P1.2 · Conditional real-order assembly passes, aligned chain reduction incomplete

L4573–4884 preserve the abstract sufficient conditions. The high branch has 53/198 under 1/(15√2), the low branch gives KL and all 1 < α ≤ 2 with 96/180 under 1/(24√2). The wrapper splits at α = 2 without requiring both cases there. L4920–5246 derive the short case from cyclic PABI and genuinely construct the long-case mixture using TV maximal decomposition, bind, absolute continuity, moment convexity and the final PABI estimate. The exported chain bound is 96/198 for α > 1. The source's KL endpoint under the unscaled smallness condition is only present in the abstract low-order lemma.

Two gaps remain in the advertised full reduction.

1. L4936–4950 and L5229–5237 assume an arbitrary number m, sequence d, initial bound, one-step inequality and TV upper bound. There are no checkpoint laws or prefix kernels. K₀ has only an upper bound and may be zero. No equation links m to E. In particular any prefix TV ≤ b fits with m = 0 and d identically b. The induction is valid, but the contraction and drift giving the recurrence at T479–505 are still inputs.
2. **Suffix accounting differs.** At T472–478, T507–509 and T562–566, the checkpoint is immediately before K_last full inter-visit windows **plus** the final r steps. Its suffix has K_last n + r steps and K_last + 1 visits. L4946–4950 and L5235–5238 ask for K_last n steps of smoothing and `cyclicSensitivity K_last n k`. The latter charges (K_last−1)/n + 1/r. A longer smoothing interval can justify weaker smoothing, but does not erase the extra changed visit. For E = 2, n = 2, k = 1, K_last = 1 the paper starts at time zero and pays two visits. The Lean schedule pays one. The Gaussian probe below shows why simply replacing the certificate is invalid. This does not refute the bounded theorem. Cutting instead at an epoch boundary requires a new prefix proof handling the preceding short r-step visit.

**Repair.** Use the actual checkpoint laws and prove the recurrence from block PABI and Dobrushin. Charge the full suffix, for example via the existing suffix schedule with the exact count, and absorb the ceiling term as in T939–950. Export the low-order chain KL conclusion separately.

### P1.3 · Correct two averaging arguments, prefix bound still assumed

L5620–5706 cover B = 1 and B ≥ 2. L5767–6064 genuinely average KL, with order-4 cancellation for each fixed final schedule, and no separate L/σ restriction. The smallness condition 1/48 remains. L6118–6540 enforce integer α ≥ 2, the 1/24 smallness condition and `hcond`. L6219–6221 call the final-block lemma with the averaged moment derived by joint convexity. The uniform last offset is encoded by the second coordinate of a finite product. The common prefix outside this average provides the required final-block factorization. The old assumed final divergence is gone.

L5784–5799 and L6139–6153 still take the full prefix TV estimate from T1056–1077 as a premise. Neither wrapper derives it by averaging block contraction and KL drift. No construction from a sequence of independent uniform epoch permutations is supplied. The abstract finite-family result is useful and can cover those permutations once the factorization and prefix estimate are proved. State this conditional scope at L120–128 and discharge the missing prefix step for paper parity.

### P1.5 · Global vector fields and ideal bits pass separately

L8194–8294 define two global vector fields and scalar ingredients. L8387–8785 bound the Euclidean squared differences by (2L)² and (4.17βr_w)² under L ≤ βr_w and r_w/D_c ≤ 1/100. L8786–9067 give a common dissipativity offset for the fields at arbitrary K. These are substantial improvements. There is no global scalar base or signed loss whose gradient is proved equal to these fields. The scalar row-sum calculation at L8114 assumes entry bounds. No derived Hessian, global C² or 3β smoothness proof links it to the fields. Existence of B alone also omits its growth bound in T767–768.

L9122–9442 prove the moments, Paley–Zygmund event and Bernoulli likelihood ratio. L9444–9485 supply a common positive calibration. L9600–9632 correctly transfer the lower bound for ε′ ≤ ε and δ < min(1,ε)/80. But Φ is a deterministic measurable map and both TV comparisons to already calibrated product laws are hypotheses. The scalar randomized flip calculation at L9431 is unused. There is no trajectory law, independent sign construction, randomized postprocessing bridge, or derivation of Δ₀ from L/σ. The identity map on the ideal bits at L14440–14458 passes without any clock. The good-event, projected-ball and convex gaps are disclosed at L158–161. The missing calculus and bit linkage also need explicit disclosure and proof to cover T765–790, T1133–1376.

## Remaining Round-1 checks

| ID | Disposition | Evidence and limits |
| --- | --- | --- |
| P1.1 | Closed for the conditional hybrid | L3097–3420 derive the suffix schedule and cost including the no-visit cutoff. L3421–3526 use the short PABI case or build the hybrid by binding Q_pre through the same kδ blocks as P_pre. The TV split now comes from Dobrushin and ceiling arithmetic. The exact square root of `muEffSq` enters `ProbApproxDP`. M₀ is a supplied positive integer above the real threshold. T375–438's ceiling can be selected for R > 0. R = 0 with M₀ = 0 needs the singleton argument. Block and suffix PABI remain hypotheses. |
| P1.4 | Closed | L6547–7023 establish the junction derivatives, continuity of the second derivative, Lipschitz gradient and dissipativity. L7207–7558 define actual Gaussian bind chains, reflection symmetry, upper-set domination, and positive-half odd dominance. The proof uses measure inequalities rather than an explicit joint reflection coupling. L7559–7813 give T643–649's erf minus escape term. L7859–7948 turn a numerical condition on T−1 into positive TV, KL, Rényi and failure of RDP, and show existence of a barrier for every fixed positive horizon. T = En is allowed. No uniformity at fixed barrier for unbounded T follows. |
| P1.6 | Closed | L10429–10672 use the L² product, Riesz-represented total derivatives, PL with equality along y = 0, and perturbed PL. L10771–11186 prove dissipativity, the derivative of the gradient, symmetry, two-sided quadratic control and operator norm ≤ 4. L11205–11501 bound the perturbation Hessian by 1 and the combined norm by 4 + 1/n. L10674–10770 use the global MVT and approach the sharp derivative norm at w = 1/3 for m ≥ 1 and either sign. Sharpness is expressed by arbitrarily close derivative norms. Any smaller global Lipschitz constant would bound those derivatives too. |
| P1.8 | Partly closed | The cancellation and actual-law examples improve substantially. The claim that all hypotheses are discharged at L13958–13962 remains too strong. Details below. |
| P2.2 | Mostly closed, asymptotic claim overstated | L2451–2469 allow varying positions via r = 1. L2491–2678 iterate the Gaussian kernel, prove schedule-independent endpoint laws for every offset sequence, and give equality for all α > 1 and KL. Randomizing offsets thus leaves the law unchanged. L2683–2810 prove **for every ε there exists E** failing approximate DP for all schedules at that E. This alone is unboundedness, weaker than **for every ε, all sufficiently large E** and the Θ rate at T291–296. The proof picks any E above an explicit threshold at L2692–2698. Export that stronger quantifier and qualify the rate claim. |
| P2.3 | Closed | L95–102 delimit L3539–3778's normalized truncated laws, exact sinh ratio and two-sign pure DP from the Langevin identification, KL formula and expansions. |
| P2.4 | Closed | L108–111 and L3920 agree on q ≥ 4, with q = 4 refined at L4295. |
| P2.5 | Closed | L10158–10178 use the weak determinant comparison and explicitly record equality at v = w = 0. |
| P2.6 | Closed | L188–202, L12017–12072 and L13907–13950 distinguish the logarithmic result, the quadratic guard 0.0087(d−1) ≤ n and the formula benchmark. The ratio (d−1)/263,671,875 first exceeds one at integer d = 263,671,877. Lean proves the sufficient d ≥ 300,000,000. No crossing theorem for an unspecified big-O constant or separate strongly convex law is claimed. |

### Witnesses, controls and scope

* L14055–14161 instantiate fixed-position zCDP, exact linear KL/Rényi and the short full approximate-DP wrapper on distinct Gaussian laws. The three-block example uses a constant kernel, which forgets the input in one step. The two examples do not test a long hybrid together.
* L14162–14399 retain the 1D Gibbs example and use different residual Gaussians at p = 1/40 for both cancellation estimates. The p = 1/1000 mixture uses the abstract wrapper, with the second hybrid equal to the second output. It does exercise nonzero cancellation across different inputs. Both shuffle witnesses use E = 1 and R = 0 on unbounded Gaussian outputs. They test the short averaging contracts, including L/σ = 2 for KL, but cannot be projected laws on a diameter-zero domain.
* L14403–14458 use the actual double well at T = 2, n = 10, and separately the global clock fields and ideal bits. L14460–14498 use genuine Gibbs laws, but combine d = 13 and d = 300,000,000. The stated conjunction omits perturbed PL despite its docstring, and the Poincaré clause is an implication. Rename these as component tests or provide a single linked example.
* L14499–14595 correctly distinguish realized failures in controls 1–2 from scalar comparisons in 3–5. Empty adjacency remains possible in abstract positive wrappers. The actual negative examples have adjacent inputs.
* Several overview identifiers do not resolve. Use the KL conjunct of `thm_unbounded_linear_chain_lower_bound`, `doubleWellDeriv2_continuous`, `clockLockedUniformDelta0`, `clockLocked_uniform_delta0_cal`, `hasFDerivAt_entropicF0`, `hasFDerivAt_entropicF1` and `entropicF0GradL2` at L80, L135, L155 and L171–179. Part A's 1D growth-only boundary is still clear.

### Regression checks

The general weak triangle, order monotonicity and probability-guarded conversions remain available. L1026's maximal decomposition and L1202's bind inequality work on arbitrary measurable spaces. The latter uses measurable probability kernels, pairwise absolute continuity and a uniform cross-moment bound. L1456 requires componentwise absolute continuity for the finite Rényi integral average. L1675 gives finite joint KL convexity without that extra premise. No finite-output or standard Borel restriction was smuggled into these results. The serious regressions concern the new interface and the Poincaré test domain, not the underlying divergence definitions.

## Reproduction and declaration audit

Lean 4.37.0 on aarch64 Linux. The requested command exited **0** with **0 errors and 0 warnings**. No leanchecker run. The report is the only project file written by this review. Scratch builds and probes are under `/tmp/p12r2.3KiVU9/`.

```bash
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper12_MultiEpochPABI.lean
```

| Target SHA-256 | Digest |
| --- | --- |
| Before | `822467af8bda4c093973e59da058176c3f4d500354b2433d7aad2ea3a6aaca7e` |
| After | `822467af8bda4c093973e59da058176c3f4d500354b2433d7aad2ea3a6aaca7e` |

The [direct compile log](/tmp/p12r2.3KiVU9/compile) and [scratch build](/tmp/p12r2.3KiVU9/copy.log) both report 1,227. I built a byte-identical [copy](/tmp/p12r2.3KiVU9/Paper12.lean) with `lake env lean -R "$t" -o "$t/Paper12.olean" "$t/Paper12.lean"`. The [independent sweep](/tmp/p12r2.3KiVU9/Sweep.lean) imported this module, enumerated its own `constNames` array, rejected duplicates and missing lookups, and ran `Lean.collectAxioms` on each name. This avoids relying on the module's gate loop or its selected print list. The [full inventory](/tmp/p12r2.3KiVU9/Sweep.log) contains **1,227 distinct declarations**, 803 private. All 304 named source declarations matched, comprising 135 theorems, 82 lemmas, 85 definitions, one abbreviation and one instance.

| Exact dependency set | Count |
| --- | ---: |
| Empty | 21 |
| propext | 330 |
| propext, Quot.sound | 7 |
| propext, Classical.choice, Quot.sound | 869 |

Sweep exit 0. No local axiom, opaque, extern, unsafe, partial or implemented-by declaration. No sorry or other unapproved dependency. I checked the names and flags independently without the gate's suffix exemptions. **Zero** names contain `._unsafe_rec` or `ctorIdx`, so there are no such local companions or implementation overrides to justify. The recursive chains do have ordinary matchers, equations and splitters. The last `run_cmd` starts at L14677, ends at L14704 and is followed only by a blank line. The exported count matches exactly.

## Adversarial Lean evidence

The final [staircase construction](/tmp/p12r2.3KiVU9/Stair.lean) and [combined tests](/tmp/p12r2.3KiVU9/Tests.lean) compiled with exit 0. The [axiom output](/tmp/p12r2.3KiVU9/Tests.log) lists exactly the three allowed axioms for both refutations and the revised Lipschitz-test theorem. To replay after building the scratch module, set `t=/tmp/p12r2.3KiVU9` and run the following from the project root.

```bash
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"
lean -R "$1" -o "$1/Stair.olean" "$1/Stair.lean" &&
lean "$1/Tests.lean" &&
lean "$1/Sweep.lean"' _ "$t"
```

| Tests.lean | Result |
| --- | --- |
| 6–110 | **`noConstant` proves ∀ m ≥ 12, s > 0, C ∈ ℝ, ¬ SatisfiesPoincare (entropicNeckGibbs0 m s) C.** The scratch construction uses the contraction F(x) = (F(3x) + F(3x−2))/2 with fixed outside values. The exceptional set has finite volume at most 2/3 of itself. For the actual law use the odd test F(x/a)−F(−x/a), a = 0.3s. Reflection gives mean zero, the test saturates off the neck, and energy vanishes. The proof uses the neck mass and scalar estimate, never the disputed Poincaré theorem. |
| 114–133 | `impossibleInterface` proves ¬ FMTT18Prop21 id 1 (gaussianReal 0 1). The three repaired endpoint guards reject the old attacks. |
| 136–154 | With two epochs, n = 2 and changing offsets, Dα = 2α for every real α > 1 at unit parameters. At fixed first position, the two-epoch KL is 2 while a one-epoch certificate would force KL ≤ 1. This unbounded diagnostic isolates visit accounting. |
| 157–164 | Positive double-well TV for some a > 0 with n = 2, T = 4, η = 1/2, β = L = σ = 1. This exercises a repeated visit. |
| 167–186 | Generic zero-energy obstruction and strictly positive D₂ on the actual Gibbs pair at d = 33, n = 2, s = 4. |
| 189–213 | Short `thm_bounded_rdp_chain_probRDP` branch on distinct N(±0.001,1) and unequal Bool inputs for every real 1 < α ≤ 3, including both sides of 2. |
| 214 onward | A scratch variant replaces continuity of the tests by Lipschitzness. The clipped test is Lipschitz by linear projection, scaling, min and max. The same exponential lower bound compiles for the revised predicate. This checks a repair without changing the target. |

**Sign-off condition.** Correct the two refuted contracts, supply or explicitly narrow the remaining chain and clock claims, and align witness and asymptotic descriptions with the exported statements. The clean trust sweep does not establish mathematical parity.
