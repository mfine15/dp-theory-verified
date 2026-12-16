# Paper 17 · Round 3 Lean 4 sign-off audit

**MINOR REVISION.** The required build, independent trust checks and all 33 Lean examples pass. The major Round-2 proof gaps have substantive repairs. I found no false guarded Lean theorem. I cannot certify zero regressions in the accompanying claims. The new clipping comment makes a false necessity claim, the probability-space specialization requested in Round 2 is still absent, and the scope summary needs to identify the assumptions connecting several proofs to the paper.

**Before sign-off**

1. Correct L16429–16431. The three vanishing terms suffice. A fixed clip can be unbiased at zero. Probe V proves this for the actual clipping map.
2. Add a probability-space specialization at L19882 and specify joint weak tests and the tail quantifier, or label this as the general outer-measure version and explicitly state how it specializes.
3. At L65–106 distinguish the fixed-latent joint privacy premise from the separate measurement firewalls, name the score differentiation hypothesis of Lemma 1, and give the additional integrability conditions for real risk at L116–121. The verdict credits the narrower reduction and regularity wrapper. Full derivations from the paper’s more primitive premises would require the extra work detailed below.

L denotes [the Lean module](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper17_SyntheticInference.lean), T denotes [the paper](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/paper3_synthetic_inference.tex). IDs follow [Round 2](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/REVIEW_Paper17_ASTRA_R2.md). Lines are one-based. I respected the explicit scope exclusions at L91–127. I tested the claimed reductions themselves, including the exact Gaussian law independently of the excluded limit passage.

## Build and trust evidence

| Check | Result |
|---|---|
| SHA-256 before | `fd2403712b2ccb22b8b4983badef93bebc120a14a2e873d0adab683399543b77` |
| SHA-256 after | `fd2403712b2ccb22b8b4983badef93bebc120a14a2e873d0adab683399543b77` |
| Lean 4.37.0, required compile | Exit 0, 0 errors, 0 warnings, 97 axiom prints, gate passed |
| Independent checker | Exit 0, 1,030 distinct local declarations, 561 without private prefix and 469 private |
| Disallowed transitive axioms and local axioms | 0 each |
| Unsafe, partial, opaque, implemented_by, extern | 0 each, including generated helpers, no exemptions |
| Round-2 comparison | All 818 names and axiom sets retained, 212 additions, no missing names |
| Probes | 11 original, 16 Round-2 and 6 new examples, final runs exit 0 with no diagnostics |

```bash
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper17_SyntheticInference.lean
```

The last theorem begins at L21236. The namespace closes at L21298. Only axiom prints, comments and the gate follow. The final command at L21402–21466 ends with its log and only whitespace remains. No declaration follows the gate. I did not run leanchecker or modify an existing Lean file, configuration, source or report.

I checked a byte-identical prefix in a temporary module before the independent run and again afterward. The appended command iterated the whole environment, excluding imports by module index. It examined metadata and transitive axiom dependencies of each declaration without relying on the module gate’s map or its exceptions. This also found `finProdFinEquiv.eq_1` outside the paper namespace. No sorryAx, proof holes or native_decide surfaced. This is elaboration and environment inspection. Name and axiom preservation do not prove semantic equivalence between revisions.

| Transitive axiom set | Count |
|---|---:|
| Empty | 17 |
| propext | 242 |
| Quot.sound | 2 |
| propext, Quot.sound | 18 |
| propext, Classical.choice | 3 |
| propext, Classical.choice, Quot.sound | 748 |


## Findings by Round-2 ID

### P1-1 · Adaptive composition and simulation proved, conditional firewall application still separate

**L16951–17300, 17302–17665 vs T372–396, 507–516.** `ProbFDP.adaptive_compProd_list` constructs the adaptive law by binding the last history-dependent kernel and appending its output. It handles zero and one round, proves regularity of the iterated curve, and consumes fixed-history privacy, with measurability, validity, continuity and the endpoint at one. Its conclusion uses the actual `tensorList (List.ofFn f)`. The Poisson curve is the supremum of nonincreasing affine minorants of the minimum of the raw curve and its generalized inverse. L17380 proves the bounds, regularity and epigraph symmetry. L17510 checks both orientations including endpoint rates. The older comment at L9562–9568 names a nonexistent `poissonSubsampleOp` over a measure-valued mixture. Point it to `poissonSubsampleCurve` at L17312.

`theorem1_part1_poisson_subsampled_iterated_probFDP` uses occurrence-level Bernoulli sampling on multisets. It couples the common remainder, mixes over the extra coin, bounds the vector shift by c̄/(nσ), and composes at deterministic q̄ and c̄. The realized rates and residuals may depend on history. The caller supplies measurability of each resulting kernel. This closes the missing repeated Poisson guarantee for C = I and add/remove adjacency.

**L17672–18149 vs T499–516.** `theorem1_part1_alternating_adaptive_probFDP` keeps both outputs of every round, with each selection indexed by all preceding pairs and each measurement also indexed by the current selection. Its tensor groups the two curves per round. It never requires privacy of a marginal selector. This is a genuine repair for conditional per-call budgets.

For a single global measurement budget, `alternatingTranscript_eq_bind_latentSim` proves measurability, probability and equality of full laws by induction. `theorem1_part1_alternating_blackwell_reduction` uses the same simulator for both datasets, canonical Q for D and P for D′, composes the product bound with the conditional bound, then forgets the latent vector. The resulting pairwise inequality has the orientation required by [Defs.lean](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Defs.lean:571). The factorization hypotheses at L18096–18097 are consistent with the explicit external Blackwell exclusion at L96–106.

**Remaining boundary.** L18098–18099 assumes `hcond_meas` for the whole simulated transcript at every fixed ω. The simulator still samples selections. L7988 and L8136 certify flattened Gaussian measurement histories under banded column and per-record separation conditions. L17533 certifies a history of vectors. None of those conclusions mentions the joint randomized selection and measurement law at L17687. Fixing ω alone does not fix the simulation coins. A fair bit S and Y = S xor D on a bit dataset have identical Y marginals across datasets while the pair reveals D. This illustrates the logical gap in a marginal argument, without satisfying or refuting the firewall hypotheses. T503 also fixes the seeds. For a full application, exhibit a common public seed representation, reconstruct histories measurably from measurement outputs, apply the pathwise budget at fixed seeds and average the joint laws. Otherwise state the fixed-ω joint bound explicitly in the scope summary. I credit the advertised **reduction**, with no claim that the separate firewall theorems discharge this premise. There is also no general unrestricted lower-triangular operator-norm theorem or padding theorem for arbitrary unequal schedules.

### P1-2 · Closed

**L2901–2922, 9894–10335 vs T403–414, 548–555.** The docstring of `theorem1_part3_sampleSplit_addRemove_probFDP` now correctly describes deterministic value routing, warns that duplicates stay together and points to the occurrence-indexed theorem. The deterministic result returns Y. The randomized paths retain the joint workload and answer, with uniform permutation blocks for replacement and a common-remainder coupling for add/remove. The duplicate singleton probability is 2p(1−p). Fixed public row counts enter the postprocessing theorem. These are privacy guarantees. They do not prove statistical independence of shards for every sampling model.

### P1-3 · Closed for the deterministic expansion and exact Gaussian experiment

**L10338–10384, 18154–18266 vs T817–855.** `mEstimator_root_taylor_linearization` takes an actual score root, coordinate derivatives on the segment, continuity, a directional Lipschitz bound and inverse and perturbation controls. It defines the residual from score values, integrates the derivative difference, bounds its norm by M‖d‖²/2 and derives the expanded equation. The leading minus in the inverse correction is now correct. Probe N still applies to the algebraic helper. It cannot replace the derivative premises here.

**L10696–10704, 10812–10824, 18272–19761 vs T704–708, 957–964.** The statistic uses both the 1+1/B adjustment and (B−p)/(p(B−1)). The reference `centralFMeasure` uses the ratio of independent squared standard Gaussian norms divided by their respective dimensions. It contains no sample covariance or Hotelling pivot. Orthogonal invariance, the symmetric idempotent quadratic-form law, Schur inversion, Gaussian Gram full rank and Helmert rotation precede `sBet_isUnit_det_ae`. In `hotellingFLaw_eq_centralFMeasure`, rotating the rows separates the scaled mean from B−1 residual rows. Conditional alignment with the first axis leaves a residual projection of rank (B−1)−(p−1) = B−p. Both Gram inverses are controlled almost everywhere.

`theorem2_part_a_hotelling_F_exact_law` transports invertibility and both law equalities through every nonsingular A and arbitrary shift for **all 1 ≤ p < B**. Probe M still gives zero on a singular deterministic sample. The theorem excludes that event almost surely under its specified law. The empirical CLT, Slutsky passage and multivariate noncentral coverage comparisons remain outside L107–115.

### P1-4 · Moment argument and both models repaired, probability-space qualification remains

**L11134, 11210, 11361, 19775–20032 vs T1072–1085, 1104–1123.** `tendstoInProb_integral_of_weak_ui` clips a continuous integrand at ±K, applies bounded continuous testing, and controls both tails. `prop1_part1_consistency_of_weak_ui` dominates all three types of matrix entries by the squared-norm envelope, derives the moment limits and invokes the invertibility and positive-trace mapping theorem. It no longer takes the three moment convergences as hypotheses. It starts at the **joint** bounded-test premise of T1104. It does not derive this from separate weak and plug-in limits. Its UI condition chooses one K per ε with probability of a tail above ε tending to zero. This quantifier should be stated explicitly.

The base μ at L19885 has no probability instance. P and all Qₙ do. At μ = 0 every weak test and every random tail condition passes, even for incompatible laws, and every proposed limit satisfies the conclusion. For example take P uniform on ±1, Qₙ = δ₁, constant basis 1 and score x. The envelope is 2, the population Gram and score trace equal 1, and the diagnostic stays at 0 against population value 1. This is harmless for a general outer-measure implication. The Round-2 request for an explicitly guarded probability corollary remains open. Add a specialization with `[IsProbabilityMeasure μ]` and distinguish outer from measurable-event convergence.

**L11637–11654, 20040–20146 vs T1087–1091, 1125.** `prop1_part2_collapsed_Z_plus_U_model_bias` compares means c₀ and 0, gives positive synthetic trace 1+(c₀−θ̄)² and compares zero residual with population √(1/2). `prop1_part2_heteroskedastic_OLS_augmented_basis` extracts y and xy at indices 2 and 4 of [1,x,y,x²,xy,y²]. Both objectives attain zero, traces are 4 and 2, and slope second moments are 3 and 1. The shared first and second moments are in the invoked base theorem. No invertibility of a redundant six-column basis is needed.

### P1-5 · Closed at the score-differentiation interface

**L12001, 12064, 20154–20541 vs T1155–1238.** `lemma1_fvt_chiSq_contraction_of_smooth_family` normalizes smooth box priors, uses −π′/π in the interior, integrates the derivative of the mean error against the prior, sums coordinates, and invokes both ghost lemmas. The weighted identity and ghost conclusions have genuinely left the hypothesis list. The conclusion uses the actual integrated squared errors and prior Fisher terms, with positive-part weights.

At L20272–20373 the family is an arbitrary measure map with supplied scores. There is no likelihood density argument identifying s with ∇ log p. In particular `hdiff_under` supplies the derivative of the expected error as the sum of score correlations minus one. This is a substantive regularity assumption, weaker as a proof obligation than deriving that formula from density differentiation and domination. The wrapper also requires centering, Fisher domination, positive risks, a χ² bound and explicit integrability. State this interface in L52 and L82. The Gaussian application has its own differentiation proof. The GDP coefficient bound at L5163 is sharp by L648 and L4798.

### P1-6 · Closed for the stated risk domains

**L12878, 13547, 14273, 20546–20625 vs T1261–1276, 1332–1399.** The extended risk retains the supremum over the localized ball, GDP, positive parameters, probability laws, finite coordinate moments and measurable means. `theorem3_part1_minimax_W1_bochner_expectation` additionally requires integrability of the squared loss for every D and integrability of its conditional expectation over datasets. It converts both integrals by nonnegativity, proves existence above L²−ε for every ε > 0 and forces every uniform real bound to be at least L², with the correct 1/(2π) factor before squaring. It does not assume attainment. Clarify L116–121 because finite first moments alone do not ensure integrable squared loss. A data-independent random output δₖ with probabilities proportional to k⁻³ has finite moments for each realized point mass and infinite expected squared distance to a centered Gaussian.

### P1-7 · Convergence and separation proved, a new necessity claim fails

**L16425–16443, 20630–20754 vs T1303–1310, 1475–1479.** The finite bound uses √log(1+η). The general sequence theorem assumes fixed d, d/n → 0, C√d/(nμ_DP) → 0 and a diverging margin t with C ≥ R_W+t. `theorem3_part3_localized_chiSq_tendsto_zero_logClip` proves those limits for n = k+2, t = 2√log n and fixed positive privacy. The joint probability includes sample and mechanism randomness. The fixed-radius nonzero-shift counterexample from Round 2 no longer applies to these hypotheses.

**New counterexample to L16429–16431.** At d = 1, μ = 0, R_W = 1, t = 1, C = 2 and μ_DP = 1, the clipped observation is bounded and odd under a symmetric normal law. Its expectation is exactly zero. The private mean has second moment at most 4/n + 16/n², so for every η > 0 its χ² exceedance probability is at most (4/n + 16/n²)/log(1+η) → 0. Yet the displayed clipping term stays at 2√2 exp(−1/4). The comment confuses sufficient conditions for this upper bound with necessary conditions for consistency. Say that vanishing of the three terms suffices and fixed clipping **can** leave bias. This is a documentation defect in the opposite direction from Round 2.

The stronger varying-privacy reading of T1303 is unsupported. For d = 1 and μ_DP,n = √log(n)/n the two paper ratios vanish, yet with C = R_W+2√log n the noise standard deviation tends to 4. The Lean privacy-noise condition correctly rejects this example. The pathwise coupling and conditional-expectation statements at L14510 and L14588 remain separate from any external optimization rates.

**L15142–15376, 20756–20832 vs T1491–1498.** `example1_d100_same_M_ipm_separation` fixes the all-ones vector of norm 10, with M = n = 10000, C = 40 and μ_DP = 1. The transport bound is below 0.3 and the static lower bound exceeds 5, both for expected linear IPM and the same base particle law. The proof uses exp(12.5) > 268000. The final conjunct exposes the weaker strict decimal threshold. This compares expectations, without a samplewise ordering. The static clause requires integrable loss. For transport, L15202 and L15302 use `integral_mono_of_nonneg` with integrable upper bounds. The concrete norm representation makes the loss measurable, but these inequalities alone do not certify integrability of the smaller integrands. Packaging that fact would strengthen reuse.

### P2-1 · Closed at guarded interfaces

**L15379–15517.** Probability and integrable norm guard the real W₁ supremum, with nonempty bounded test values, nonnegativity, symmetry and self-distance zero. The divided pivot equivalence needs positive projected variance. The collapse theorem requires probability and a.s. positive denominators. A and G still reproduce totalization on invalid inputs. A2 and G2 exclude them from the guarded results.

### P2-2 · Closed for the actual randomized barrier and conservative floors

**L6494, 15529, 15927, 20842–20970 vs T1277–1289, 1314–1326.** `theorem3_part2_randomized_mean_ipm_barrier` integrates the deterministic bound over an independent probability seed, with inner and outer integrability. Weights can depend on seed and particles. For nonzero shift and M ≥ 1 it derives both exp(‖μ‖²/8) and exp(KL/4) from half-norm accuracy. This is distinct from the earlier event-hit lemma. `remark4_d100_arbitrary_cloud_W1_floors` bounds every ball by the centered ball, sums over all atoms, then invokes the discrete W₁ inequality at radii 6 and 5. The conclusions are strict 5.8 at 270000 and 4.8 at 10¹² for every shift, arbitrary positions and normalized nonnegative weights. Padding by zero weights also covers 268000.

I reran the Round-2 rational exponential enclosures. The displayed supremum lies in (6.38745, 6.38765) for 268000 and (5.09846, 5.09867) for 10¹². L141–148 correctly flags rounding. These enclosures concern the displayed lower-bound expression only. They are separate from the Lean proofs of the conservative floors.

### P2-3 · Closed with the actual mechanism and split

**L16077–16090, 20974–21295.** The old witness now says arithmetic. `witness_lemma1_clamped_privateMean_informative` uses the cosine product prior with a = 10, d = 1, n = 10000, `privateMeanMech 20 1` and output clamped to [−10,10]. Van Trees supplies strict positivity, the risk estimate gives r < 1 and rJ < 1/4, and the same estimator enters the private contraction theorem. The active left side exceeds 1/4. The risk is the triple integral, with no free numerical substitution.

`negative_bernoulliSplitMultiset_shardSize_leaks_probFDP` maps the split itself at p = 1/2 to inference cardinality. Empty and singleton inputs give δ₀ and (δ₀+δ₁)/2. Testing nonzero size at level zero gives tradeoff at most 1/2 against Gμ(0) = 1 for every real μ. This rules out releasing that exact size. It does not prove that every possible alternative normalization leaks.

### P2-4 and P2-5 · Prior errata retained

**L131–140, 16236–16419 vs T1225–1236, 1285.** The unrestricted square still fails at r = 4, J = λ = n = 1 and κ = 0. Positive-part weighting repairs it. The N(1,1) and δ₁ example still gives zero linear IPM and W₁ > 1/2. The strict lower bound suffices to refute the implication. The safe direction is IPM ≤ W₁.


## Regression probes and reproduction

I reran the [Round-1 examples](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/REVIEW_Paper17_ASTRA.md:159) and [Round-2 additions](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/REVIEW_Paper17_ASTRA_R2.md:182) unchanged. A–K and A2–G2 cover the raw and guarded domains, duplicate routing, zero laws, vacuous identities, actual risk, singular denominators, empty histories, the square erratum and budget enforcement. L–N test support separation, singular samples and the old algebraic helper. O–T check randomized bounds, fixed clipping, zero base, the metric distinction, the vector firewall and arbitrary clouds. Successful negative controls establish the behavior of their exact inputs, including limitations of older helpers.

The new examples U–X below check both smallest B = p+1 cases and the arbitrary nonsingular affine law for p = 2, prove fixed-clip integrability and zero expectation at the origin, expose vacuous weak and tail tests at zero base, and exhibit a Gaussian pair attaining the stated χ² coefficient. The second-moment argument in P1-7 is mathematical analysis beyond the zero-expectation probe.

From the project root, save the new Lean block below as FinalChecks.lean in a fresh temporary directory P. The following commands reproduce the sweep and tests. The checker is extracted from the earlier report and rerun against the current bytes. The numerical check is separate.

```bash
export PATH="$HOME/.elan/bin:$PATH"
F=DPTheory/Papers/Paper17_SyntheticInference.lean
R=DPTheory/Papers/REVIEW_Paper17_ASTRA
sed -n '156,174p' "${R}_R2.md" > "$P/AuditSuffix.lean"
sed -n '160,247p' "$R.md" > "$P/Probes.lean"
sed -n '183,371p' "${R}_R2.md" > "$P/Extra.lean"
cat "$F" "$P/AuditSuffix.lean" > "$P/P17Astra.lean"
cmp -n "$(stat -c%s "$F")" "$F" "$P/P17Astra.lean"
lake env lean -R "$P" -o "$P/P17Astra.olean" "$P/P17Astra.lean" > "$P/sweep.log"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean "$1/Probes.lean" && lean "$1/Extra.lean" && lean "$1/FinalChecks.lean"' _ "$P"
sed -n '380,399p' "${R}_R2.md" | python3
```

<details>
<summary>New Round-3 Lean examples</summary>

```lean
import P17Astra
open MeasureTheory ProbabilityTheory DPTheory DPTheory.Paper17 Filter Set
open scoped ENNReal Topology Matrix

-- U. Smallest legal scalar and nonscalar cases with one residual degree of freedom.
example : hotellingFLaw 2 1 = centralFMeasure 1 1 :=
  hotellingFLaw_eq_centralFMeasure (B := 2) (p := 1) (by decide) (by decide)

example : hotellingFLaw 3 2 = centralFMeasure 2 1 :=
  hotellingFLaw_eq_centralFMeasure (B := 3) (p := 2) (by decide) (by decide)

example (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsUnit A.det) (u : Fin 2 → ℝ) :
    let P := (gaussianVecMeasure (m := 2) 0 1).prod
      (Measure.pi fun _ : Fin 3 => gaussianVecMeasure (m := 2) 0 1)
    (∀ᵐ q ∂P, IsUnit (Matrix.of (sBet (fun b => u + A.mulVec (q.1 + q.2 b)))).det) ∧
    P.map (fun q => hotellingF (fun b => u + A.mulVec (q.1 + q.2 b)) u) = centralFMeasure 2 1 := by
  have h := theorem2_part_a_hotelling_F_exact_law (B := 3) (p := 2) (by decide) (by decide) A hA u
  exact ⟨h.1, h.2.2⟩

-- V. Positive fixed clipping has zero bias at the origin, with integrability.
example (d : ℕ) (j : Fin d) (c : ℝ) (hc : 0 < c) :
    Integrable (fun x => clipL2 c x j) (gaussianVecMeasure 0 1) ∧
    (∫ x, clipL2 c x j ∂(gaussianVecMeasure 0 1)) = 0 := by
  let G := gaussianVecMeasure (m := d) 0 1
  let g := fun x : Fin d → ℝ => clipL2 c x j
  have hm : Measurable g := by
    have hl : Measurable (l2Norm (m := d)) :=
      (Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).pow_const 2).sqrt
    exact Measurable.ite (measurableSet_le hl measurable_const)
      (measurable_pi_apply j) ((measurable_const.div hl).mul (measurable_pi_apply j))
  constructor
  · refine (integrable_const (μ := G) c).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    have hs : (clipL2 c x j)^2 ≤ l2NormSq (clipL2 c x) :=
      Finset.single_le_sum (f := fun i => (clipL2 c x i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    rw [← l2Norm_sq] at hs
    calc |clipL2 c x j| = Real.sqrt ((clipL2 c x j)^2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((l2Norm (clipL2 c x))^2) := Real.sqrt_le_sqrt hs
      _ = l2Norm (clipL2 c x) := Real.sqrt_sq (l2Norm_nonneg _)
      _ ≤ c := l2Norm_clipL2_le hc.le x
  · have hsym : G.map (fun x => -x) = G := by
      simpa [G, Matrix.neg_mulVec] using
        (gaussianVecMeasure_map_orthogonal (d := d) (-1) (by simp))
    have hodd : (fun x => g (-x)) = fun x => -g x := by
      funext x
      have hn : l2Norm (-x) = l2Norm x := by rw [l2Norm, l2NormSq_neg]; rfl
      by_cases h : l2Norm x ≤ c <;> simp [g, clipL2, hn, h]
    have heq : (∫ x, g x ∂G) = -(∫ x, g x ∂G) := by
      calc
        _ = ∫ x, g x ∂(G.map (fun x => -x)) := by rw [hsym]
        _ = ∫ x, g (-x) ∂G := integral_map (by fun_prop : Measurable (fun x : Fin d → ℝ => -x)).aemeasurable hm.aestronglyMeasurable
        _ = _ := by rw [hodd, integral_neg]
    change (∫ x, g x ∂G) = 0
    linarith

-- W. Arbitrary joint weak tests and envelope tails on a zero base.
example (P : Measure ℝ) (Q : ℕ → Unit → Measure ℝ) (θ : ℕ → Unit → ℝ) (u : ℝ) :
    (∀ g : ℝ × ℝ → ℝ, Continuous g → (∃ B : ℝ, ∀ q, |g q| ≤ B) →
      TendstoInProb (0 : Measure Unit) (fun n ω => ∫ x, g (x, θ n ω) ∂(Q n ω)) (∫ x, g (x, u) ∂P)) ∧
    (∀ E : ℝ × ℝ → ℝ, ∀ ε K : ℝ, Tendsto (fun n => (0 : Measure Unit)
      {ω | ε < ∫ x, (if K < E (x, θ n ω) then E (x, θ n ω) else 0) ∂(Q n ω)}) atTop (𝓝 0)) := by
  constructor
  · intro g _ _ ε _
    simp
  · intro E ε K
    simp

-- X. Sharpness with the same orientation as the contraction wrapper.
example (μ : ℝ) :
    (∀ t ∈ Icc (0 : ℝ) 1, gaussianTradeoff μ t ≤
      tradeoffFn (gaussianReal 0 1) (gaussianReal μ 1) t) ∧
    chiSqDiv (gaussianReal μ 1) (gaussianReal 0 1) = ENNReal.ofReal (Real.exp (μ^2) - 1) :=
  ⟨fun t ht => (gaussianTradeoff_symm μ t ht.1).ge, chiSqDiv_gaussianReal_one μ⟩
```

</details>

## Independent declaration inventory

P = propext, C = Classical.choice, Q = Quot.sound, 0 = empty. Names omit the common DPTheory.Paper17 prefix and the private module prefix _private.P17Astra.0 where present. The _root_ marker identifies names outside the paper namespace. Public means no private name prefix. Rows are sorted by prefix class and name.

<details>
<summary>All 1,030 local declarations and their transitive axiom sets</summary>

```text
private PCQ ProbFDP.adaptive_compProd_list._proof_1_10
private PCQ ProbFDP.adaptive_compProd_list._proof_1_11
private PCQ ProbFDP.adaptive_compProd_list._proof_1_12
private PCQ ProbFDP.adaptive_compProd_list._proof_1_6
private PCQ ProbFDP.adaptive_compProd_list._proof_1_7
private PCQ ProbFDP.adaptive_compProd_list._proof_1_8
private PCQ ProbFDP.adaptive_compProd_list._proof_1_9
private PCQ ProbFDP.adaptive_compProd_list.match_1_1
private PCQ adaptiveGaussKernel.match_1.eq_1
private PCQ adaptiveGaussKernel.match_1.eq_2
private PCQ adaptiveGaussKernel.match_1.splitter
private PCQ adaptiveGaussKernel_complex_martingale.match_1_1
private PCQ adaptiveGaussKernel_eq_withDensity.match_1_1
private PCQ adaptiveTranscript.match_1.eq_1
private PCQ adaptiveTranscript.match_1.eq_2
private PCQ adaptiveTranscript.match_1.splitter
private PCQ alternatingTranscript.match_1.eq_1
private PCQ alternatingTranscript.match_1.eq_2
private PCQ alternatingTranscript.match_1.splitter
private PCQ alternatingTranscript_eq_bind_latentSim.match_1_1
private PCQ bandMF_b2_example._proof_1_1
private PCQ bandMF_b2_example.match_1_2
private PCQ bandMF_norm_attained.match_1_1
private PCQ bandMF_norm_sq_eq._proof_1_1
private 0   bernoulliSplitList.match_1.eq_1
private 0   bernoulliSplitList.match_1.eq_2
private 0   bernoulliSplitList.match_1.splitter
private P   bernoulliSplitMultiset_duplicate_card_one._simp_1_1
private PCQ canonicalQ_Ici_of_pos._simp_1_1
private P   canonicalQ_Ici_of_pos._simp_1_2
private P   canonicalQ_Ioi._simp_1_1
private P   canonicalQ_Ioi._simp_1_2
private P   canonicalQ_Ioi._simp_1_3
private P   canonicalQ_Ioi._simp_1_4
private P   canonicalQ_singleton_eq_zero._simp_1_1
private P   canonicalQ_singleton_eq_zero._simp_1_2
private P   cochran_mean_var_indep._simp_1_10
private P   cochran_mean_var_indep._simp_1_4
private P   cochran_mean_var_indep._simp_1_5
private P   cochran_mean_var_indep._simp_1_6
private P   cochran_mean_var_indep._simp_1_7
private P   cochran_mean_var_indep._simp_1_8
private PCQ cochran_mean_var_indep._simp_1_9
private PCQ cochran_mean_var_indep.match_1_1
private P   cosinePriorDensity_integral_eq_one._simp_1_1
private P   cosinePriorDensity_integral_eq_one._simp_1_2
private P   cosinePriorDensity_integral_eq_one._simp_1_3
private P   cosinePriorDensity_integral_eq_one._simp_1_4
private P   cosinePriorDensity_integral_eq_one._simp_1_5
private PCQ cosinePriorDensity_integral_eq_one._simp_1_6
private P   cosinePriorDensity_integral_eq_one._simp_1_7
private PCQ cosinePriorDensity_integral_eq_one._simp_1_8
private P   cosinePriorMeasure_ae_Ioo._simp_1_2
private PCQ cosinePriorMeasure_ae_Ioo._simp_1_3
private P   cosinePriorMeasure_ibp._simp_1_1
private P   cosinePriorMeasure_ibp._simp_1_10
private PCQ cosinePriorMeasure_ibp._simp_1_2
private P   cosinePriorMeasure_ibp._simp_1_4
private P   cosinePriorMeasure_ibp._simp_1_5
private P   cosinePriorMeasure_ibp._simp_1_6
private P   cosinePriorMeasure_ibp._simp_1_7
private P   cosinePriorMeasure_ibp._simp_1_8
private PCQ cosinePriorMeasure_ibp._simp_1_9
private P   cosinePrior_fisherInfo_eq._simp_1_1
private P   cosinePrior_fisherInfo_eq._simp_1_2
private P   cosinePrior_fisherInfo_eq._simp_1_3
private P   cosinePrior_fisherInfo_eq._simp_1_4
private P   cosinePrior_fisherInfo_eq._simp_1_5
private PCQ cosinePrior_fisherInfo_eq._simp_1_6
private P   cosinePrior_fisherInfo_eq._simp_1_7
private PCQ cosinePrior_fisherInfo_eq._simp_1_8
private P   cosinePrior_fisherInfo_from_score._simp_1_1
private PCQ cosinePrior_fisherInfo_from_score._simp_1_10
private P   cosinePrior_fisherInfo_from_score._simp_1_11
private PCQ cosinePrior_fisherInfo_from_score._simp_1_2
private P   cosinePrior_fisherInfo_from_score._simp_1_5
private P   cosinePrior_fisherInfo_from_score._simp_1_6
private P   cosinePrior_fisherInfo_from_score._simp_1_7
private P   cosinePrior_fisherInfo_from_score._simp_1_8
private P   cosinePrior_fisherInfo_from_score._simp_1_9
private P   cosinePrior_ibp._simp_1_1
private P   cosinePrior_ibp._simp_1_2
private P   cosinePrior_ibp._simp_1_3
private P   cosinePrior_ibp._simp_1_4
private P   cosinePrior_ibp._simp_1_5
private PCQ cosinePrior_ibp._simp_1_6
private P   cosinePrior_ibp._simp_1_7
private P   cosinePrior_score_eq_neg_deriv_div._simp_1_1
private P   cosinePrior_score_eq_neg_deriv_div._simp_1_2
private P   cosinePrior_score_eq_neg_deriv_div._simp_1_3
private P   cosinePrior_score_eq_neg_deriv_div._simp_1_4
private P   cosinePrior_score_eq_neg_deriv_div._simp_1_5
private PCQ cosinePrior_score_eq_neg_deriv_div._simp_1_6
private P   cosinePrior_score_eq_neg_deriv_div._simp_1_7
private P   disk_in_square_gaussian._simp_1_3
private P   disk_in_square_gaussian._simp_1_4
private P   disk_in_square_gaussian._simp_1_5
private P   disk_in_square_gaussian._simp_1_6
private P   disk_in_square_gaussian._simp_1_7
private PCQ disk_in_square_gaussian._simp_1_8
private P   disk_in_square_gaussian._simp_1_9
private PCQ disk_in_square_gaussian.match_1_1
private PCQ ensemble_limit_pivot_law_eq._proof_1_1
private PCQ ensemble_limit_pivot_law_eq._simp_1_10
private P   ensemble_limit_pivot_law_eq._simp_1_11
private P   ensemble_limit_pivot_law_eq._simp_1_5
private P   ensemble_limit_pivot_law_eq._simp_1_6
private P   ensemble_limit_pivot_law_eq._simp_1_7
private P   ensemble_limit_pivot_law_eq._simp_1_8
private P   ensemble_limit_pivot_law_eq._simp_1_9
private PCQ ensemble_limit_pivot_law_eq.match_1_12
private PCQ ensemble_limit_pivot_law_eq.match_1_2
private PCQ example1_d100_joint_separation_aux._proof_1_1
private PCQ example1_d100_joint_separation_aux._proof_1_2
private PCQ example1_d100_same_M_ipm_separation._proof_1_1
private PCQ fairSign_Z_plus_U_exact_moments.match_1_1
private PCQ fairSign_Z_plus_U_exact_moments.match_1_3
private PCQ filter_budget_telescoping._proof_1_1
private PCQ filter_budget_telescoping._proof_1_2
private PCQ filter_budget_telescoping._proof_1_3
private PCQ gaussianMatrix_gram_isUnit_ae._abel_1_3
private PCQ gaussianMatrix_gram_isUnit_ae._proof_1_4
private PCQ gaussianMatrix_gram_isUnit_ae._proof_1_6
private PCQ gaussianMatrix_gram_isUnit_ae._simp_1_5
private PCQ gaussianMatrix_gram_isUnit_ae._simp_1_7
private P   gaussianReal_Iic_eq_stdNormalCDF._simp_1_1
private P   gaussianReal_Iic_eq_stdNormalCDF._simp_1_2
private P   gaussianReal_Iic_eq_stdNormalCDF._simp_1_3
private PCQ gaussianReal_abs_le._simp_1_1
private PCQ gaussianReal_anderson_strict._simp_1_1
private P   gaussianReal_anderson_strict._simp_1_2
private P   gaussianReal_laplace_sq._simp_1_1
private P   gaussianReal_laplace_sq._simp_1_2
private P   gaussianReal_laplace_sq._simp_1_3
private P   gaussianReal_laplace_sq._simp_1_4
private P   gaussianReal_laplace_sq._simp_1_5
private PCQ gaussianReal_laplace_sq._simp_1_6
private P   gaussianReal_laplace_sq._simp_1_7
private PQ  gaussianSampleMeasure_eq_withDensity._simp_1_1
private PCQ gaussianSampleMeasure_eq_withDensity._simp_1_2
private PQ  gaussianVecMeasure_ac_and_rnDeriv._simp_1_1
private PCQ gaussianVecMeasure_ac_and_rnDeriv._simp_1_2
private PQ  gaussianVecMeasure_eq_withDensity._simp_1_1
private PCQ gaussianVecMeasure_eq_withDensity._simp_1_2
private PCQ gaussianVecMeasure_map_dotProd._simp_1_1
private PCQ gaussian_max_exp_bound._proof_1
private P   gram_schur_inv_zero_zero._simp_1_1
private PCQ gronwall_ode_W1_coupling_bound._simp_1_1
private P   gronwall_ode_transport_bound._simp_1_1
private P   gronwall_ode_transport_bound._simp_1_2
private P   gronwall_ode_transport_bound._simp_1_3
private P   gronwall_ode_transport_bound._simp_1_4
private P   gronwall_ode_transport_bound._simp_1_5
private PCQ gronwall_ode_transport_bound._simp_1_6
private P   gronwall_ode_transport_bound._simp_1_7
private PCQ helmertHouseholder_props.match_1_1
private PCQ hotellingFLaw_eq_centralFMeasure._abel_1_25
private PCQ hotellingFLaw_eq_centralFMeasure._proof_1_1
private PCQ hotellingFLaw_eq_centralFMeasure._proof_1_2
private PCQ hotellingFLaw_eq_centralFMeasure._proof_1_22
private PCQ hotellingFLaw_eq_centralFMeasure._proof_1_23
private PCQ hotellingFLaw_eq_centralFMeasure._proof_1_24
private PCQ hotellingFLaw_eq_centralFMeasure._proof_1_26
private PCQ hotellingFLaw_eq_centralFMeasure._proof_1_3
private PCQ hotellingFLaw_eq_centralFMeasure._proof_1_4
private P   hotellingFLaw_eq_centralFMeasure._simp_1_10
private P   hotellingFLaw_eq_centralFMeasure._simp_1_11
private P   hotellingFLaw_eq_centralFMeasure._simp_1_12
private P   hotellingFLaw_eq_centralFMeasure._simp_1_13
private PCQ hotellingFLaw_eq_centralFMeasure._simp_1_14
private P   hotellingFLaw_eq_centralFMeasure._simp_1_15
private PQ  hotellingFLaw_eq_centralFMeasure._simp_1_17
private PQ  hotellingFLaw_eq_centralFMeasure._simp_1_18
private PCQ hotellingFLaw_eq_centralFMeasure._simp_1_19
private P   hotellingFLaw_eq_centralFMeasure._simp_1_21
private P   hotellingFLaw_eq_centralFMeasure._simp_1_9
private PCQ hotellingFLaw_eq_centralFMeasure.match_1_6
private PQ  householderMat_mulVec_eq._simp_1_1
private P   householderMat_symm_ortho._simp_1_1
private PQ  householderMat_symm_ortho._simp_1_2
private PCQ isProbabilityMeasure_adaptiveGaussKernel.match_1_1
private PCQ isProbabilityMeasure_adaptiveTranscript.match_1_1
private 0   isProbabilityMeasure_bernoulliSplitList.match_1_1
private PCQ latentSimTranscript.match_1.eq_1
private PCQ latentSimTranscript.match_1.eq_2
private PCQ latentSimTranscript.match_1.splitter
private PCQ lemma1_fvt_chiSq_contraction._simp_1_1
private PCQ lemma1_fvt_chiSq_contraction._simp_1_2
private PCQ lemma1_fvt_chiSq_contraction._simp_1_3
private P   lemma1_weight_optimization._simp_1_1
private P   lemma1_weight_optimization._simp_1_2
private P   lemma1_weight_optimization._simp_1_3
private P   lemma1_weight_optimization._simp_1_4
private P   lemma1_weight_optimization._simp_1_5
private PCQ lemma1_weight_optimization._simp_1_6
private P   lemma1_weight_optimization._simp_1_7
private PQ  lsObjectiveQ_eq_trace_expand._simp_1_1
private P   measurable_canonicalInv._simp_1_1
private P   measurable_canonicalInv._simp_1_2
private P   measurable_canonicalInv._simp_1_3
private P   measurable_canonicalInv._simp_1_5
private P   measurable_canonicalInv._simp_1_6
private P   measurable_canonicalInv._simp_1_7
private PCQ measurePreserving_prod_pi.match_1_1
private P   measurePreserving_transpose_pi._simp_1_3
private PQ  measurePreserving_transpose_pi._simp_1_4
private P   measurePreserving_transpose_pi._simp_1_5
private P   measurePreserving_transpose_pi._simp_1_6
private 0   measurePreserving_transpose_pi.match_1_1
private P   negative_single_table_ci_undercoverage._simp_1_1
private P   negative_single_table_ci_undercoverage._simp_1_2
private PCQ p17_rawBar_sq_int._proof_1_1
private PCQ privateMeanMech_probFDP._proof_1_1
private PCQ privateMeanMech_probFDP._proof_1_4
private PQ  prop1_part1_consistency_of_weak_ui._simp_1_1
private P   prop1_part1_singular_gram_seq_counterexample._simp_1_1
private P   prop1_part1_singular_gram_seq_counterexample._simp_1_2
private P   prop1_part1_singular_gram_seq_counterexample._simp_1_3
private P   prop1_part1_singular_gram_seq_counterexample._simp_1_4
private P   prop1_part1_singular_gram_seq_counterexample._simp_1_5
private PCQ prop1_part1_singular_gram_seq_counterexample._simp_1_6
private P   prop1_part1_singular_gram_seq_counterexample._simp_1_7
private PCQ prop1_part2_collapsed_Z_plus_U_model.match_1_1
private PCQ prop1_part2_collapsed_Z_plus_U_model.match_1_3
private PCQ prop1_part2_heteroskedastic_OLS_model.match_1_1
private PCQ prop1_part2_heteroskedastic_OLS_model.match_1_3
private PCQ remark2_contrast_only_bias_insufficient._proof_1_1
private PCQ remark3_slow_derivative_drift._proof_1_1
private PCQ remark3_slow_derivative_drift._proof_1_2
private PCQ remark4_d100_arbitrary_cloud_W1_floors._proof_1_1
private PCQ remark4_gaussian_centered_ball_le._proof_1_7
private PCQ remark4_gaussian_centered_ball_le._proof_1_8
private PCQ remark4_gaussian_centered_ball_le._proof_1_9
private P   remark4_gaussian_centered_ball_le._simp_1_1
private P   remark4_gaussian_centered_ball_le._simp_1_2
private P   remark4_gaussian_centered_ball_le._simp_1_3
private P   remark4_gaussian_centered_ball_le._simp_1_4
private PCQ remark4_gaussian_centered_ball_le.match_1_5
private PCQ remark4_gaussian_chiSq_chernoff._simp_1_2
private PQ  rhoUnrep_eq_schur._simp_1_4
private PQ  rhoUnrep_eq_schur._simp_1_5
private PCQ sBet_isUnit_det_ae._proof_1_1
private PCQ sBet_isUnit_det_ae._proof_1_17
private PCQ sBet_isUnit_det_ae._proof_1_2
private PCQ sBet_isUnit_det_ae._proof_1_3
private PCQ sBet_isUnit_det_ae._proof_1_4
private PCQ sBet_isUnit_det_ae._proof_1_6
private P   sBet_isUnit_det_ae._simp_1_10
private P   sBet_isUnit_det_ae._simp_1_11
private P   sBet_isUnit_det_ae._simp_1_12
private PCQ sBet_isUnit_det_ae._simp_1_13
private P   sBet_isUnit_det_ae._simp_1_14
private PQ  sBet_isUnit_det_ae._simp_1_15
private PQ  sBet_isUnit_det_ae._simp_1_16
private P   sBet_isUnit_det_ae._simp_1_8
private P   sBet_isUnit_det_ae._simp_1_9
private PCQ sampleVar_pos_ae._proof_1_1
private PCQ sampleVar_pos_ae._proof_1_2
private P   sampleVar_pos_ae._simp_1_3
private 0   sampleVar_pos_ae.match_1_4
private P   smoothPrior1D_ibp._simp_1_1
private P   smoothPrior1D_ibp._simp_1_2
private P   smoothPrior1D_ibp._simp_1_3
private P   smoothPrior1D_ibp._simp_1_4
private P   smoothPrior1D_ibp._simp_1_5
private PCQ smoothPrior1D_ibp._simp_1_6
private P   smoothPrior1D_ibp._simp_1_7
private P   smoothPrior1D_integral_eq._simp_1_1
private P   smoothPrior1D_integral_eq._simp_1_2
private P   smoothPrior1D_integral_eq._simp_1_3
private PCQ studentPivot_gaussian_limit_eq._proof_1_1
private PQ  studentPivot_smul_pos._simp_1_1
private P   studentT_coverage_strictAnti_scale._simp_1_1
private P   studentT_coverage_strictAnti_scale._simp_1_2
private P   studentT_coverage_strictAnti_scale._simp_1_7
private P   studentT_coverage_strictAnti_scale._simp_1_8
private PCQ studentT_coverage_strictAnti_scale.match_1_3
private PCQ studentT_coverage_strictAnti_scale.match_1_5
private P   symm_idempotent_quadForm_law._simp_1_1
private PQ  symm_idempotent_quadForm_law._simp_1_2
private PQ  tendstoInProb_integral_of_weak_ui._simp_1_1
private P   tendstoInProb_prodMk._simp_1_1
private P   tendstoInProb_prodMk._simp_1_2
private P   tendstoInProb_table_of_entries._simp_1_1
private PCQ tensorList.match_1.eq_1
private PCQ tensorList.match_1.eq_2
private PCQ tensorList.match_1.eq_3
private PCQ tensorList.match_1.splitter
private PC  tensorList.match_1.splitter._sparseCasesOn_5
private PCQ tensorList_regular.match_1_1
private PCQ theorem1_part1_adaptiveGaussFilter_probFDP._proof_1_1
private PCQ theorem1_part1_adaptiveGaussFilter_probFDP._proof_1_2
private PCQ theorem1_part1_alternating_adaptive_probFDP._proof_1_1
private PCQ theorem1_part1_alternating_adaptive_probFDP._proof_1_4
private PCQ theorem1_part1_alternating_adaptive_probFDP._proof_1_5
private PCQ theorem1_part1_alternating_adaptive_probFDP._proof_1_6
private PCQ theorem1_part1_firewall_addRemove_probFDP._proof_1_4
private P   theorem1_part1_firewall_addRemove_probFDP._simp_1_10
private P   theorem1_part1_firewall_addRemove_probFDP._simp_1_11
private P   theorem1_part1_firewall_addRemove_probFDP._simp_1_12
private P   theorem1_part1_firewall_addRemove_probFDP._simp_1_13
private P   theorem1_part1_firewall_addRemove_probFDP._simp_1_14
private PCQ theorem1_part1_firewall_addRemove_probFDP._simp_1_15
private P   theorem1_part1_firewall_addRemove_probFDP._simp_1_16
private PCQ theorem1_part1_firewall_addRemove_probFDP.match_1_6
private PCQ theorem1_part1_firewall_replace_probFDP._proof_1_4
private PCQ theorem1_part1_firewall_replace_probFDP._proof_1_8
private PCQ theorem1_part1_firewall_replace_probFDP._proof_1_9
private P   theorem1_part1_firewall_replace_probFDP._simp_1_12
private P   theorem1_part1_firewall_replace_probFDP._simp_1_13
private P   theorem1_part1_firewall_replace_probFDP._simp_1_14
private P   theorem1_part1_firewall_replace_probFDP._simp_1_15
private P   theorem1_part1_firewall_replace_probFDP._simp_1_16
private PCQ theorem1_part1_firewall_replace_probFDP._simp_1_17
private P   theorem1_part1_firewall_replace_probFDP._simp_1_18
private PCQ theorem1_part1_firewall_replace_probFDP.match_1_10
private PCQ theorem1_part3_fixedSplit_joint_replace_probFDP._proof_1_3
private PCQ theorem1_part3_fixedSplit_joint_replace_probFDP._proof_1_4
private PCQ theorem1_part3_fixedSplit_joint_replace_probFDP._proof_1_5
private PCQ theorem1_part3_fixedSplit_joint_replace_probFDP._proof_1_6
private PCQ theorem1_part3_fixedSplit_joint_replace_probFDP._proof_1_7
private PCQ theorem1_part3_fixedSplit_joint_replace_probFDP._proof_1_8
private PCQ theorem1_part3_fixedSplit_joint_replace_probFDP._simp_1_1
private PCQ theorem1_part3_fixedSplit_joint_replace_probFDP._simp_1_2
private PCQ theorem1_part3_sampleSplit_replace_probFDP._proof_1_1
private PCQ theorem1_part3_sampleSplit_replace_probFDP._proof_1_2
private PCQ theorem1_part3_sampleSplit_replace_probFDP._proof_1_3
private PCQ theorem1_part3_sampleSplit_replace_probFDP._proof_1_4
private PCQ theorem1_part3_sampleSplit_replace_probFDP._proof_1_5
private PCQ theorem1_part3_sampleSplit_replace_probFDP._proof_1_6
private PCQ theorem2_part_a_exact_calibration_iff._proof_1_1
private PCQ theorem2_part_a_hotelling_F_exact_law._proof_1_4
private 0   theorem2_part_a_hotelling_F_exact_law._simp_1_5
private PCQ theorem2_part_a_hotelling_F_exact_law._simp_1_6
private PCQ theorem2_part_a_hotelling_F_exact_law.match_1_1
private PCQ theorem2_part_a_hotelling_F_reduction._proof_1_1
private P   theorem2_part_a_hotelling_F_reduction._simp_1_2
private P   theorem2_part_a_hotelling_F_reduction._simp_1_3
private P   theorem2_part_a_hotelling_F_reduction._simp_1_4
private P   theorem2_part_a_hotelling_F_reduction._simp_1_5
private P   theorem2_part_a_hotelling_F_reduction._simp_1_6
private PCQ theorem2_part_a_hotelling_F_reduction._simp_1_7
private P   theorem2_part_a_hotelling_F_reduction._simp_1_8
private PCQ theorem2_part_b_Z_plus_U_model._proof_1_1
private PCQ theorem2_part_b_mechanism1_overcoverage._proof_1_1
private P   theorem2_part_c_fixed_bias_collapse._simp_1_1
private P   theorem2_part_c_fixed_bias_collapse._simp_1_2
private P   theorem2_part_c_fixed_bias_collapse._simp_1_3
private P   theorem2_part_c_local_bias_undercoverage._simp_1_1
private P   theorem2_part_c_local_bias_undercoverage._simp_1_2
private P   theorem2_part_c_local_bias_undercoverage._simp_1_3
private P   theorem2_part_c_local_bias_undercoverage._simp_1_4
private P   theorem2_part_c_local_bias_undercoverage._simp_1_5
private PCQ theorem2_part_c_local_bias_undercoverage._simp_1_6
private P   theorem2_part_c_local_bias_undercoverage._simp_1_7
private P   theorem2_part_c_local_bias_undercoverage._simp_1_8
private P   theorem2_part_c_local_bias_undercoverage._simp_1_9
private PCQ theorem2_part_d_mech3_conditioning_blowup._proof_1_1
private PCQ theorem2_part_d_mech3_limit_ne_studentT._proof_1_1
private PCQ theorem2_part_d_mech3_limit_ne_studentT._proof_1_2
private P   theorem2_part_d_mech3_limit_ne_studentT._simp_1_10
private P   theorem2_part_d_mech3_limit_ne_studentT._simp_1_11
private P   theorem2_part_d_mech3_limit_ne_studentT._simp_1_12
private P   theorem2_part_d_mech3_limit_ne_studentT._simp_1_13
private PCQ theorem2_part_d_mech3_limit_ne_studentT._simp_1_14
private P   theorem2_part_d_mech3_limit_ne_studentT._simp_1_3
private P   theorem2_part_d_mech3_limit_ne_studentT._simp_1_8
private P   theorem2_part_d_mech3_limit_ne_studentT._simp_1_9
private 0   theorem2_part_d_mech3_limit_ne_studentT.match_1_4
private PCQ theorem2_part_e_mechanism4_undercoverage._proof_1_1
private PCQ theorem3_part1_clamped_fvt.match_1_1
private PCQ theorem3_part1_clamped_fvt.match_1_3
private PCQ theorem3_part1_minimax_W1_end_to_end._proof_1_1
private PCQ theorem3_part1_minimax_W1_end_to_end._proof_1_2
private PCQ theorem3_part1_minimax_W1_end_to_end._proof_1_3
private PCQ theorem3_part1_minimax_W1_lower_bound._proof_1_1
private PCQ theorem3_part1_minimax_W1_lower_bound._proof_1_2
private PCQ theorem3_part1_minimax_W1_lower_bound._simp_1_3
private PCQ theorem3_part3_joint_private_transport_ipm_upper._proof_1_1
private PCQ theorem3_part3_joint_private_transport_ipm_upper._proof_1_2
private PCQ theorem3_part3_localized_chiSq_tendsto_zero_logClip._proof_1_1
private PCQ theorem3_part3_localized_chiSq_tendsto_zero_logClip._proof_1_9
private P   theorem3_part3_localized_chiSq_tendsto_zero_logClip._simp_1_2
private P   theorem3_part3_localized_chiSq_tendsto_zero_logClip._simp_1_3
private P   theorem3_part3_localized_chiSq_tendsto_zero_logClip._simp_1_4
private P   theorem3_part3_localized_chiSq_tendsto_zero_logClip._simp_1_5
private P   theorem3_part3_localized_chiSq_tendsto_zero_logClip._simp_1_6
private PCQ theorem3_part3_localized_chiSq_tendsto_zero_logClip._simp_1_7
private P   theorem3_part3_localized_chiSq_tendsto_zero_logClip._simp_1_8
private P   theorem3_part3_particles_ipm_upper._simp_1_2
private P   theorem3_part3_particles_ipm_upper._simp_1_3
private P   theorem3_part3_particles_ipm_upper._simp_1_4
private P   theorem3_part3_particles_ipm_upper._simp_1_5
private P   theorem3_part3_particles_ipm_upper._simp_1_6
private PCQ theorem3_part3_particles_ipm_upper._simp_1_7
private P   theorem3_part3_particles_ipm_upper._simp_1_8
private P   tradeoffFn_canonicalPair_eq._simp_1_1
private P   tradeoffFn_canonicalPair_eq._simp_1_10
private P   tradeoffFn_canonicalPair_eq._simp_1_11
private P   tradeoffFn_canonicalPair_eq._simp_1_14
private P   tradeoffFn_canonicalPair_eq._simp_1_15
private P   tradeoffFn_canonicalPair_eq._simp_1_16
private P   tradeoffFn_canonicalPair_eq._simp_1_17
private P   tradeoffFn_canonicalPair_eq._simp_1_18
private PCQ tradeoffFn_canonicalPair_eq._simp_1_19
private P   tradeoffFn_canonicalPair_eq._simp_1_2
private P   tradeoffFn_canonicalPair_eq._simp_1_20
private P   tradeoffFn_canonicalPair_eq._simp_1_21
private P   tradeoffFn_canonicalPair_eq._simp_1_22
private P   tradeoffFn_canonicalPair_eq._simp_1_23
private PCQ tradeoffFn_canonicalPair_eq._simp_1_24
private P   tradeoffFn_canonicalPair_eq._simp_1_25
private P   tradeoffFn_canonicalPair_eq._simp_1_28
private P   tradeoffFn_canonicalPair_eq._simp_1_3
private P   tradeoffFn_canonicalPair_eq._simp_1_8
private P   tradeoffFn_canonicalPair_eq._simp_1_9
private PCQ tradeoffFn_canonicalPair_eq.match_1_12
private PCQ tradeoffFn_canonicalPair_eq.match_1_26
private PCQ tradeoffFn_canonicalPair_eq.match_1_4
private PCQ tradeoffFn_canonicalPair_eq.match_1_6
private P   tradeoffFn_compProd_ge_tensor._simp_1_1
private P   tradeoffFn_compProd_ge_tensor._simp_1_10
private P   tradeoffFn_compProd_ge_tensor._simp_1_13
private P   tradeoffFn_compProd_ge_tensor._simp_1_14
private P   tradeoffFn_compProd_ge_tensor._simp_1_15
private P   tradeoffFn_compProd_ge_tensor._simp_1_2
private P   tradeoffFn_compProd_ge_tensor._simp_1_20
private P   tradeoffFn_compProd_ge_tensor._simp_1_21
private P   tradeoffFn_compProd_ge_tensor._simp_1_3
private P   tradeoffFn_compProd_ge_tensor._simp_1_4
private P   tradeoffFn_compProd_ge_tensor._simp_1_5
private P   tradeoffFn_compProd_ge_tensor._simp_1_6
private P   tradeoffFn_compProd_ge_tensor._simp_1_7
private P   tradeoffFn_compProd_ge_tensor._simp_1_8
private P   tradeoffFn_compProd_ge_tensor._simp_1_9
private PCQ tradeoffFn_compProd_ge_tensor.match_1_11
private PCQ tradeoffFn_compProd_ge_tensor.match_1_16
private PCQ tradeoffFn_compProd_ge_tensor.match_1_18
private P   tradeoffFn_gaussianReal_eq._simp_1_1
private P   tradeoffFn_gaussianReal_eq._simp_1_2
private P   tradeoffFn_gaussianReal_eq._simp_1_3
private P   tradeoffFn_gaussianReal_eq._simp_1_4
private P   tradeoffFn_gaussianReal_eq._simp_1_5
private PCQ tradeoffFn_gaussianReal_eq._simp_1_6
private P   tradeoffFn_gaussianReal_eq._simp_1_7
private P   tradeoffFn_gaussianVecMeasure_eq._simp_1_2
private P   tradeoffFn_gaussianVecMeasure_eq._simp_1_3
private P   tradeoffFn_gaussianVecMeasure_eq._simp_1_4
private P   tradeoffFn_gaussianVecMeasure_eq._simp_1_5
private P   tradeoffFn_gaussianVecMeasure_eq._simp_1_6
private PCQ tradeoffFn_gaussianVecMeasure_eq._simp_1_7
private P   tradeoffFn_gaussianVecMeasure_eq._simp_1_8
private P   tradeoffFn_map_ge._simp_1_1
private PCQ tradeoffFn_pi_canonical_ge_tensorList._proof_1_1
private PCQ tradeoffFn_pi_canonical_ge_tensorList._proof_1_3
private PCQ tradeoffFn_pi_canonical_ge_tensorList._proof_1_4
private PCQ tradeoffFn_pi_canonical_ge_tensorList._proof_1_5
private PCQ tradeoffFn_pi_canonical_ge_tensorList._proof_1_6
private P   tradeoffFn_pi_canonical_ge_tensorList._simp_1_7
private PQ  tradeoffFn_pi_canonical_ge_tensorList._simp_1_8
private P   tradeoffFn_pi_canonical_ge_tensorList._simp_1_9
private PCQ wasserstein1_gaussianVec_one._simp_1_1
private PCQ wasserstein1_wellDefined_of_hasFiniteFirstMoment._simp_1_1
private PCQ witness_lemma1_clamped_privateMean_informative._proof_1_1
private P   witness_lemma1_clamped_privateMean_informative._simp_1_2
private PCQ witness_theorem1_part1_adaptiveGaussFilter._proof_1
private PCQ witness_theorem1_part1_adaptiveGaussFilter._proof_1_1
private P   witness_theorem1_part2_nonconstant_pureDP._simp_1_1
private PCQ witness_theorem3_part1_minimax_W1._simp_1_1
public  PCQ HasFiniteFirstMoment
public  PCQ HasFiniteFirstMoment.coord_integrable
public  PCQ IsBBandedLowerTri
public  PCQ IsBMinSep
public  PCQ ProbFDP.adaptive_compProd
public  PCQ ProbFDP.adaptive_compProd_list
public  PCQ ProbFDP.adaptive_compProd_list._unary
public  PCQ ProbFDP.postprocess_bind
public  PCQ ProbFDP.postprocess_map
public  PCQ ProbPureDP.toProbFDP_gaussian
public  PCQ TendstoInProb
public  PCQ _root_.finProdFinEquiv.eq_1
public  PCQ abs_dotProd_le
public  PCQ abs_dotProd_le_l2Norm_mul
public  PCQ abs_integral_mul_le_sqrt_mul_sqrt
public  PCQ abs_integral_sub_le_sqrt_chiSq
public  PCQ ac_of_tradeoffFn_zero_ge_one
public  PCQ adaptiveGaussKernel
public  PCQ adaptiveGaussKernel._f
public  PCQ adaptiveGaussKernel._sunfold
public  PCQ adaptiveGaussKernel.eq_1
public  PCQ adaptiveGaussKernel.eq_2
public  PCQ adaptiveGaussKernel.eq_def
public  PCQ adaptiveGaussKernel.match_1
public  PCQ adaptiveGaussKernel.match_1.congr_eq_1
public  PCQ adaptiveGaussKernel.match_1.congr_eq_2
public  PCQ adaptiveGaussKernel_complex_martingale
public  PCQ adaptiveGaussKernel_complex_martingale._f
public  PCQ adaptiveGaussKernel_eq_withDensity
public  PCQ adaptiveGaussKernel_eq_withDensity._f
public  PCQ adaptiveMartingale
public  PCQ adaptiveMartingale.eq_1
public  PCQ adaptiveQuadVar
public  PCQ adaptiveQuadVar.eq_1
public  PCQ adaptiveQuadVar_nonneg
public  PCQ adaptiveTranscript
public  PCQ adaptiveTranscript._f
public  PCQ adaptiveTranscript._sunfold
public  PCQ adaptiveTranscript.eq_1
public  PCQ adaptiveTranscript.eq_2
public  PCQ adaptiveTranscript.eq_def
public  PCQ adaptiveTranscript.match_1
public  PCQ adaptiveTranscript.match_1.congr_eq_1
public  PCQ adaptiveTranscript.match_1.congr_eq_2
public  PCQ alternatingTranscript
public  PCQ alternatingTranscript._f
public  PCQ alternatingTranscript._sunfold
public  PCQ alternatingTranscript.eq_def
public  PCQ alternatingTranscript.match_1
public  PCQ alternatingTranscript_eq_bind_latentSim
public  PCQ alternatingTranscript_eq_bind_latentSim._f
public  PCQ bandMF_b2_example
public  PCQ bandMF_norm_attained
public  PCQ bandMF_norm_sq_eq
public  PCQ bandMF_replace_norm_sq_le
public  PCQ bandMF_restrictedStrategyNorm_le
public  PCQ bernoulliBoolMeasure
public  PCQ bernoulliSplitList
public  PCQ bernoulliSplitList._f
public  PCQ bernoulliSplitList._sunfold
public  PCQ bernoulliSplitList.eq_1
public  PCQ bernoulliSplitList.eq_2
public  PCQ bernoulliSplitList.eq_def
public  0   bernoulliSplitList.match_1
public  0   bernoulliSplitList.match_1.congr_eq_1
public  0   bernoulliSplitList.match_1.congr_eq_2
public  PCQ bernoulliSplitList_perm
public  PCQ bernoulliSplitMultiset
public  PCQ bernoulliSplitMultiset.congr_simp
public  PCQ bernoulliSplitMultiset_cons
public  PCQ bernoulliSplitMultiset_duplicate_card_one
public  PCQ canonicalInv
public  PCQ canonicalInv.eq_1
public  PCQ canonicalInv_eval_eq
public  PCQ canonicalInv_mem_Icc
public  PCQ canonicalP
public  PCQ canonicalP.eq_1
public  PCQ canonicalQ
public  PCQ canonicalQ_Icc_zero
public  PCQ canonicalQ_Ici_of_pos
public  PCQ canonicalQ_Ioi
public  PCQ canonicalQ_singleton_eq_zero
public  PCQ centralFMeasure
public  PCQ chiSqDiv_add_one_eq_two_mul_sq
public  PCQ chiSqDiv_gaussianReal_one
public  PCQ chiSqDiv_gaussianVec_one
public  PCQ chiSqDiv_le_exp_sq_sub_one_of_gdp
public  PCQ chiSqDiv_le_of_tradeoffFn_ge
public  PCQ classical_van_trees_of_cs
public  PCQ clipL2
public  PCQ clipL2.eq_1
public  PCQ clippedMean
public  PCQ clippedMean.eq_1
public  PCQ clippedRecordContrib
public  PCQ cochran_mean_var_indep
public  PCQ cochran_mean_var_indep._proof_1
public  PCQ coe_nnL2NormSq
public  PCQ coe_nnSq
public  PCQ colNormSq
public  PCQ colNormSq.eq_1
public  PCQ constant_centering_addRemove_at_most_2x
public  PCQ constant_centering_replace_zero_gain
public  PCQ continuousOn_gaussianTradeoff
public  PCQ continuousOn_tensorTradeoff
public  PCQ continuousOn_tradeoffFn
public  PCQ cosinePriorDensity
public  PCQ cosinePriorDensity.eq_1
public  PCQ cosinePriorDensity_endpoints
public  PCQ cosinePriorDensity_integral_eq_one
public  PCQ cosinePriorDensity_nonneg
public  PCQ cosinePriorMeasure
public  PCQ cosinePriorMeasure.eq_1
public  PCQ cosinePriorMeasure_ae_Ioo
public  PCQ cosinePriorMeasure_ibp
public  PCQ cosinePriorMeasure_integral_eq
public  PCQ cosinePriorScore
public  PCQ cosinePriorScore.eq_1
public  PCQ cosinePrior_fisherInfo_eq
public  PCQ cosinePrior_fisherInfo_from_score
public  PCQ cosinePrior_ibp
public  PCQ cosinePrior_score_eq_neg_deriv_div
public  PCQ cov_U0_eq_Vtot_sub_SigmaPerp
public  PCQ crossMat
public  PCQ crossMat.eq_1
public  PCQ disk_in_square_gaussian
public  PCQ dotProd
public  PCQ dotProd.eq_1
public  PCQ dotProd_comm
public  PCQ dotProd_self
public  PCQ dotProd_sq_le
public  PCQ ensembleMean
public  PCQ ensembleMean.eq_1
public  PCQ ensemble_limit_pivot_law_eq
public  PCQ erratum_ipmLin_does_not_imply_wasserstein1
public  PCQ erratum_lemma1_square_before_pospart_false
public  PCQ example1_d100_joint_separation
public  PCQ example1_d100_joint_separation_aux
public  PCQ example1_d100_num_bound
public  PCQ example1_d100_same_M_ipm_separation
public  PCQ example1_d100_separation
public  PCQ exp_div_one_add_exp_mem_Ioo
public  PCQ expectedW1SqRisk
public  PCQ fairSignLaw
public  PCQ fairSign_Z_plus_U_exact_moments
public  PCQ filter_budget_telescoping
public  PCQ firewallFlatQuery
public  PCQ firewallFlatQuery.congr_simp
public  PCQ firewallMeasureKernel
public  PCQ fixedSizeEnsembleKernel
public  0   flatCoord
public  0   flatCoord._proof_1
public  0   flatCoord.congr_simp
public  0   flatCoord.eq_1
public  PCQ flatRound
public  PCQ flatRound._proof_1
public  PCQ flatRound._proof_2
public  PCQ flatRound.congr_simp
public  PCQ flatRound.eq_1
public  PCQ flow_matching_pythagorean
public  PCQ flow_matching_pythagorean_condExp
public  PCQ fullRoundHist
public  0   fullRoundHist._proof_1
public  PCQ gaussianMatrix_gram_isUnit_ae
public  PCQ gaussianPDFReal_one_le_dom
public  PCQ gaussianReal_Iic_eq_stdNormalCDF
public  PCQ gaussianReal_abs_le
public  PCQ gaussianReal_ac_and_rnDeriv_one
public  PCQ gaussianReal_anderson_strict
public  PCQ gaussianReal_exp_sq_div_four
public  PCQ gaussianReal_laplace_sq
public  PCQ gaussianReal_map_affine
public  PCQ gaussianSampleMeasure_eq_withDensity
public  PCQ gaussianSample_hasDerivAt_and_continuous_deriv
public  PCQ gaussianSample_score_integrable
public  PCQ gaussianTradeoff
public  PCQ gaussianTradeoff_antitone_mu
public  PCQ gaussianTradeoff_eq_cdf
public  PCQ gaussianTradeoff_le_epsDeltaSymTradeoff_iff
public  PCQ gaussianTradeoff_one_arg
public  PCQ gaussianTradeoff_one_sub_cdf
public  PCQ gaussianTradeoff_symm
public  PCQ gaussianTradeoff_zero_arg
public  PCQ gaussianVecMeasure
public  PCQ gaussianVecMeasure_ac_and_rnDeriv
public  PCQ gaussianVecMeasure_eq_withDensity
public  PCQ gaussianVecMeasure_l2NormSq_pos_ae
public  PCQ gaussianVecMeasure_map_add
public  PCQ gaussianVecMeasure_map_dotProd
public  PCQ gaussianVecMeasure_map_orthogonal
public  PCQ gaussianVecMeasure_one_coord_integrable
public  PCQ gaussianVecMeasure_one_l2Norm_integrable
public  PCQ gaussianVecMeasure_one_meanVec
public  PCQ gaussianVecMeasure_one_translate
public  PCQ gaussianVecMeasure_zero_l2Norm_le
public  PCQ gaussianVecMech_probFDP
public  PCQ gaussianVec_clip_tail_bound
public  PCQ gaussianVec_exp_normSq_div_four
public  PCQ gaussianVec_score_moments
public  PCQ gaussian_max_exp_bound
public  PCQ gaussian_max_exp_bound._proof_2
public  PCQ gramMat
public  PCQ gramMat.eq_1
public  PCQ gram_schur_inv_zero_zero
public  PCQ gronwall_ode_W1_coupling_bound
public  PCQ gronwall_ode_transport_bound
public  PCQ h3_automatic_of_bounded_cond
public  PCQ hasDerivAt_gaussianPDFReal_mean
public  PCQ hasDerivAt_stdNormalCDF
public  PCQ helmertHouseholder
public  PCQ helmertHouseholder_props
public  PCQ hockeyStick_properties
public  PCQ hotellingF
public  PCQ hotellingFLaw
public  PCQ hotellingFLaw_eq_centralFMeasure
public  PCQ hotellingF_affine_invariance
public  PCQ hotellingT2
public  PCQ householderMat
public  PCQ householderMat_mulVec_eq
public  PCQ householderMat_symm_ortho
public  PCQ iidStdNormal
public  PCQ instIsProbabilityMeasureCanonicalP
public  PCQ instIsProbabilityMeasureFairSignLaw
public  PCQ instIsProbabilityMeasureGaussianVecMeasure
public  PCQ instIsProbabilityMeasureIidStdNormal
public  PCQ instIsProbabilityMeasureJointLimitLaw
public  PCQ instIsProbabilityMeasureNonCentralT
public  PCQ instIsProbabilityMeasureRademacher
public  PCQ instIsProbabilityMeasureSampleVarLaw
public  PCQ instIsProbabilityMeasureStudentT
public  PCQ instIsProbabilityMeasureUniformFintype
public  PCQ integrable_eval_pi
public  PCQ integrable_id_gaussianReal_one
public  PCQ integrable_mul_eval_pi
public  PCQ integral_dotProd_eq
public  PCQ integral_gaussianSampleMeasure_eq_volume
public  PCQ integral_gaussianVecMeasure_eq_volume
public  PCQ integral_pow_four_stdNormal
public  PCQ integral_sq_stdNormal
public  PCQ integral_sqrt_le_sqrt_integral
public  PCQ integral_stdNormalPDF
public  PCQ ipmLin
public  PCQ ipmLin_eq_l2Norm_mean_diff
public  PCQ ipmLin_le_wasserstein1
public  PCQ isProb_map
public  PCQ isProbabilityMeasure_adaptiveGaussKernel
public  PCQ isProbabilityMeasure_adaptiveGaussKernel._f
public  PCQ isProbabilityMeasure_adaptiveTranscript
public  PCQ isProbabilityMeasure_adaptiveTranscript._f
public  PCQ isProbabilityMeasure_bernoulliBoolMeasure
public  PCQ isProbabilityMeasure_bernoulliSplitList
public  PCQ isProbabilityMeasure_bernoulliSplitList._f
public  PCQ isProbabilityMeasure_bernoulliSplitMultiset
public  PCQ isProbabilityMeasure_canonicalQ
public  PCQ isProbabilityMeasure_cosinePriorMeasure
public  PCQ isProbabilityMeasure_kurt3Measure
public  PCQ isProbabilityMeasure_radMeasure
public  PCQ isProbabilityMeasure_staticReweightMeasure
public  PCQ isValidTradeoff_gaussianTradeoff
public  PCQ isValidTradeoff_tensorTradeoff
public  PCQ jointLimitLaw
public  PCQ jointLimitLaw.eq_1
public  PCQ klDiv_gaussianReal_one
public  PCQ klDiv_gaussianVec_one
public  PCQ kurt3Measure
public  P   kurt3Measure._proof_1
public  P   kurt3Measure._proof_2
public  PCQ l2Norm
public  PCQ l2Norm.eq_1
public  PCQ l2NormSq
public  PCQ l2NormSq.eq_1
public  PCQ l2NormSq_eq_zero_iff
public  PCQ l2NormSq_neg
public  PCQ l2NormSq_nonneg
public  PCQ l2NormSq_smul
public  PCQ l2NormSq_zero
public  PCQ l2Norm_add_le
public  PCQ l2Norm_clipL2_le
public  PCQ l2Norm_clippedRecordContrib_le
public  PCQ l2Norm_eq_zero_iff
public  PCQ l2Norm_nonneg
public  PCQ l2Norm_smul
public  PCQ l2Norm_sq
public  PCQ l2Norm_sub_eq_norm_neg
public  PCQ l2Norm_sub_le
public  PCQ l2Norm_zero
public  PCQ latentSimTranscript
public  PCQ latentSimTranscript._f
public  PCQ latentSimTranscript._sunfold
public  PCQ latentSimTranscript.eq_def
public  PCQ latentSimTranscript.match_1
public  PCQ lemma1_fvt_chiSq_contraction
public  PCQ lemma1_fvt_chiSq_contraction_of_smooth_family
public  PCQ lemma1_ghost_sq_of_fisher_bound
public  PCQ lemma1_ghost_zero_of_score_mean_zero
public  PCQ lemma1_weight_optimization
public  PCQ lintegral_fin_prod_pi
public  PCQ lintegral_pi_prod
public  PCQ lintegral_posPart_sub_eq_half_sq
public  PCQ lintegral_rnDeriv_sq_eq_hockeyStick
public  PCQ lsObjective
public  PCQ lsObjectiveQ
public  PCQ lsObjectiveQ_eq_trace_expand
public  PCQ lt_canonicalInv_iff
public  PCQ mEstimator_root_taylor_linearization
public  PCQ mEstimator_studentized_linearization
public  PCQ matApply
public  PCQ matApply.eq_1
public  PCQ matVec
public  PCQ meanVec
public  PCQ meanVec.eq_1
public  PCQ measurable_adaptiveGaussStep
public  PCQ measurable_canonicalInv
public  PCQ measurable_cosinePriorDensity
public  PCQ measurable_cosinePriorScore
public  PCQ measurable_finCons
public  PCQ measurable_finSnoc
public  PCQ measurable_integral_of_bounded
public  PCQ measurable_map_prodMk
public  PCQ measurable_prefixHist
public  PCQ measurable_privateMeanMech
public  PCQ measurePreserving_pi_comp
public  PCQ measurePreserving_prod_pi
public  PCQ measurePreserving_prod_pi._f
public  PCQ measurePreserving_transpose_pi
public  PCQ measurePreserving_transpose_pi._f
public  PCQ mech3LimitPivot
public  PCQ minimaxW1Risk
public  PCQ negative_addRemove_variable_size_fails_probFDP
public  PCQ negative_bernoulliSplitMultiset_shardSize_leaks_probFDP
public  PCQ negative_bernoulliSplit_shardSize_leaks_probFDP
public  PCQ negative_constant_centering_zero_replace_gain
public  PCQ negative_deterministic_not_probFDP_gaussian
public  PCQ negative_naive_single_table_ci_undercoverage
public  PCQ negative_single_table_ci_undercoverage
public  PCQ negative_single_table_ci_undercoverage._proof_1
public  PCQ negative_zero_measure_not_probFDP
public  PCQ negative_zero_measure_not_probPureDP
public  PCQ nnL2NormSq
public  PCQ nnSq
public  PCQ nnSq._proof_1
public  PCQ nnSq_ne_zero
public  PCQ nonCentralTMeasure
public  PCQ nonCentralTMeasure_zero
public  PCQ orthogonal_score_decomposition_and_cov_splitting
public  PCQ p17_integrable_eval_pi
public  PCQ p17_rawBar_sq_int
public  PCQ pathwise_sensitivity_addRemove
public  PCQ pathwise_sensitivity_replace
public  Q   permSplitInf
public  Q   permSplitSel
public  PCQ pivotScale
public  PCQ pivotScale.eq_1
public  PCQ pivotScale_gt_one
public  PCQ pivotScale_lt_one
public  PCQ pivotScale_one
public  PCQ pivotScale_pos
public  PCQ poissonSubsampleCurve
public  PCQ poissonSubsampleCurve_le_both_orientations
public  PCQ poissonSubsampleCurve_properties
public  PCQ poissonSubsampleMix
public  PCQ poissonSubsampleRaw
public  PCQ poissonSubsampleRawInv
public  PCQ poissonSubsampleRawInv_props
public  PCQ poissonSubsampleRaw_props
public  PCQ poisson_subsample_both_orientations
public  PCQ poisson_subsample_tradeoff_ge
public  PCQ prefixHist
public  0   prefixHist._proof_1
public  PCQ prefixHist.eq_1
public  PCQ prefixHist_finSnoc_castSucc
public  PCQ prefixHist_finSnoc_last
public  PCQ privateMeanMech
public  PCQ privateMeanMech_joint_expected_l2_error
public  PCQ privateMeanMech_probFDP
public  PCQ prop1_part1_consistency
public  PCQ prop1_part1_consistency_in_prob
public  PCQ prop1_part1_consistency_of_weak_ui
public  PCQ prop1_part1_schur_minimizer
public  PCQ prop1_part1_singular_gram_counterexample
public  PCQ prop1_part1_singular_gram_seq_counterexample
public  PCQ prop1_part2_collapsed_Z_plus_U
public  PCQ prop1_part2_collapsed_Z_plus_U_model
public  PCQ prop1_part2_collapsed_Z_plus_U_model_bias
public  PCQ prop1_part2_heteroskedastic_OLS
public  PCQ prop1_part2_heteroskedastic_OLS_augmented_basis
public  PCQ prop1_part2_heteroskedastic_OLS_model
public  PCQ pureDPToGDP
public  P   pureDPToGDP._proof_1
public  PCQ pureDPToGDP_le
public  PCQ pureDPToGDP_nonneg
public  PCQ quadForm
public  PCQ quadForm_sBet_eq_sampleVar
public  PCQ radMeasure
public  PCQ rademacherMeasure
public  PCQ remark2_contrast_only_bias_insufficient
public  PCQ remark3_slow_derivative_drift
public  PCQ remark4_d100_arbitrary_cloud_W1_floors
public  PCQ remark4_d100_numerical_floor
public  PCQ remark4_discrete_W1_ball_lower_bound
public  PCQ remark4_gaussian_centered_ball_le
public  PCQ remark4_gaussian_chiSq_chernoff
public  PCQ rhoUnrep
public  PCQ rhoUnrep_eq_schur
public  PCQ roundHist
public  PCQ roundHist._proof_1
public  PCQ roundHist._proof_2
public  PCQ roundHist.congr_simp
public  PCQ roundHist_prefixHist
public  PCQ sBet
public  PCQ sBet.eq_1
public  PCQ sBet_isUnit_det_ae
public  PCQ sBet_shift_invariant
public  PCQ sampleMean
public  PCQ sampleMean.eq_1
public  PCQ sampleVar
public  PCQ sampleVarLaw
public  PCQ sampleVarLaw_pos_ae
public  PCQ sampleVar_nonneg
public  PCQ sampleVar_pos_ae
public  PCQ scoreMat
public  PCQ scoreMat.eq_1
public  PCQ smoothPrior1D
public  PCQ smoothPrior1D_ibp
public  PCQ smoothPrior1D_integral_eq
public  PCQ smoothPrior1D_isProb
public  PCQ sq_integral_le_integral_sq
public  PCQ staticReweightMeasure
public  PCQ staticReweightMeasure._proof_1
public  PCQ staticReweightMeasure_coord_integrable
public  PCQ stdNormalCDF
public  PCQ stdNormalCDF_continuous
public  PCQ stdNormalCDF_eq_setIntegral
public  PCQ stdNormalCDF_le_one
public  PCQ stdNormalCDF_lt_one
public  PCQ stdNormalCDF_neg
public  PCQ stdNormalCDF_nonneg
public  PCQ stdNormalCDF_pos
public  PCQ stdNormalCDF_stdNormalQuantile
public  PCQ stdNormalCDF_strictMono
public  PCQ stdNormalCDF_sub_eq_intervalIntegral
public  PCQ stdNormalCDF_surjOn_Ioo
public  PCQ stdNormalCDF_tendsto_atBot
public  PCQ stdNormalCDF_tendsto_atTop
public  PCQ stdNormalCDF_zero
public  PCQ stdNormalPDF
public  PCQ stdNormalPDF.eq_1
public  PCQ stdNormalPDF_continuous
public  PCQ stdNormalPDF_eq
public  PCQ stdNormalPDF_integrable
public  PCQ stdNormalPDF_neg
public  PCQ stdNormalPDF_pos
public  PCQ stdNormalQuantile
public  PCQ stdNormalQuantile_half
public  PCQ stdNormalQuantile_stdNormalCDF
public  PCQ stdNormalQuantile_strictMonoOn
public  PCQ stdNormalQuantile_symm
public  PCQ studentPivot
public  PCQ studentPivot_abs_le_iff_of_pos
public  PCQ studentPivot_gaussian_limit_eq
public  PCQ studentPivot_smul_pos
public  PCQ studentTMeasure
public  PCQ studentT_coverage_strictAnti_scale
public  PCQ studentized_taylor_remainder_bound
public  PCQ sum_fin_mul_eq_double_sum
public  PCQ symm_idempotent_quadForm_law
public  PCQ tendstoInProb_comp_continuousAt
public  PCQ tendstoInProb_integral_of_weak_ui
public  PCQ tendstoInProb_prodMk
public  PCQ tendstoInProb_table_of_entries
public  PCQ tensorList
public  PCQ tensorList._f
public  PC  tensorList._sparseCasesOn_1
public  PC  tensorList._sparseCasesOn_1.else_eq
public  PCQ tensorList._sunfold
public  PCQ tensorList.eq_1
public  PCQ tensorList.eq_2
public  PCQ tensorList.eq_3
public  PCQ tensorList.eq_def
public  PCQ tensorList.match_1
public  PCQ tensorList.match_1.congr_eq_1
public  PCQ tensorList.match_1.congr_eq_2
public  PCQ tensorList.match_1.congr_eq_3
public  PCQ tensorList_regular
public  PCQ tensorList_regular._f
public  PCQ tensorTradeoff
public  PCQ tensorTradeoff_one_eq_zero
public  PCQ theorem1_part1_adaptiveGaussFilter_probFDP
public  PCQ theorem1_part1_alternating_adaptive_probFDP
public  PCQ theorem1_part1_alternating_blackwell_reduction
public  PCQ theorem1_part1_firewall_addRemove_probFDP
public  PCQ theorem1_part1_firewall_replace_probFDP
public  PCQ theorem1_part1_interleaved_blackwell_probFDP
public  PCQ theorem1_part1_poisson_subsampled_iterated_probFDP
public  PCQ theorem1_part3_bernoulliSplit_addRemove_probFDP
public  PCQ theorem1_part3_fixedPubSizeEnsemble_probFDP
public  PCQ theorem1_part3_fixedSplit_joint_replace_probFDP
public  PCQ theorem1_part3_randomPermSplit_replace_probFDP
public  PCQ theorem1_part3_sampleSplit_addRemove_probFDP
public  PCQ theorem1_part3_sampleSplit_replace_probFDP
public  PCQ theorem1_part3_zeroEpsEnsemble_probFDP
public  PCQ theorem2_part_a_exact_calibration_iff
public  PCQ theorem2_part_a_hotelling_F_exact_law
public  PCQ theorem2_part_a_hotelling_F_reduction
public  PCQ theorem2_part_b_Z_plus_U_model
public  PCQ theorem2_part_b_mechanism1_overcoverage
public  PCQ theorem2_part_c_fixed_bias_collapse
public  PCQ theorem2_part_c_fixed_bias_pivot_collapse_div
public  PCQ theorem2_part_c_local_bias_undercoverage
public  PCQ theorem2_part_d_mech3_conditioning_blowup
public  PCQ theorem2_part_d_mech3_exact_root
public  PCQ theorem2_part_d_mech3_limit_ne_studentT
public  PCQ theorem2_part_e_heteroskedastic_OLS
public  PCQ theorem2_part_e_mechanism4_undercoverage
public  PCQ theorem3_part1_clamped_fvt
public  PCQ theorem3_part1_clamped_vanTrees
public  PCQ theorem3_part1_minimax_W1_bochner_expectation
public  PCQ theorem3_part1_minimax_W1_end_to_end
public  PCQ theorem3_part1_minimax_W1_lower_bound
public  PCQ theorem3_part2_randomized_mean_ipm_barrier
public  PCQ theorem3_part2_randomized_static_reweighting_barrier
public  PCQ theorem3_part2_static_reweighting_barrier
public  PCQ theorem3_part3_joint_private_transport_ipm_upper
public  PCQ theorem3_part3_localized_chiSq_prob_bound
public  PCQ theorem3_part3_localized_chiSq_tendsto_zero
public  PCQ theorem3_part3_localized_chiSq_tendsto_zero_logClip
public  PCQ theorem3_part3_particles_ipm_upper
public  PCQ tradeoffFn_bind_ge_of_pointwise
public  PCQ tradeoffFn_canonicalPair_eq
public  PCQ tradeoffFn_compProd_ge_tensor
public  PCQ tradeoffFn_eq_of_gaussian_llr
public  PCQ tradeoffFn_gaussianReal_eq
public  PCQ tradeoffFn_gaussianVecMeasure_eq
public  PCQ tradeoffFn_map_ge
public  PCQ tradeoffFn_one_eq_zero
public  PCQ tradeoffFn_pi_canonical_ge_tensorList
public  PCQ tradeoffSet_bddBelow'
public  PCQ tradeoffSet_nonempty'
public  PCQ transportedCloud
public  PCQ uniformFintypeMeasure
public  PCQ uniformFintypeMeasure.congr_simp
public  PCQ wasserstein1
public  PCQ wasserstein1_gaussianVec_one
public  PCQ wasserstein1_wellDefined_of_hasFiniteFirstMoment
public  PCQ wasserstein2
public  PCQ wasserstein2_gaussianVec_one
public  PCQ witness_lemma1_clamped_privateMean_informative
public  PCQ witness_lemma1_fvt_chiSq_contraction
public  PCQ witness_lemma1_informative_contraction
public  PCQ witness_prop1_schur_and_consistency
public  PCQ witness_theorem1_part1_adaptiveGaussFilter
public  PCQ witness_theorem1_part1_adaptiveGaussFilter._proof_2
public  PCQ witness_theorem1_part1_bandMF
public  PCQ witness_theorem1_part2_nonconstant_pureDP
public  PCQ witness_theorem1_part2_pureDPToGDP
public  PCQ witness_theorem1_part3_randomized_splits
public  PCQ witness_theorem1_part3_randomized_splits._proof_1
public  PCQ witness_theorem1_part3_sampleSplit_and_zeroEpsEnsemble
public  PCQ witness_theorem2_parts_a_b_c_d_e
public  PCQ witness_theorem3_part1_minimax_W1
public  PCQ witness_theorem3_part1_minimax_W1_end_to_end
public  PCQ witness_theorem3_parts_2_3_and_example1
```

</details>
