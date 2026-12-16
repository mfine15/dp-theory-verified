# Paper 12 · Round 3 Lean 4 sign-off audit

**MINOR REVISION.** Both Round-2 refutations are closed. The aligned suffix, chain KL, shuffled prefix, clock calculus and randomized degradation repairs are substantive. I found no counterexample to the revised Lean conclusions. Sign-off still requires correcting the claimed scope of the clock result and two numerical claims in the documentation. Full parity with the paper would require additional work beyond those corrections.

L denotes the [audited Lean file](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper12_MultiEpochPABI.lean), T the [source](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob14_book.tex). IDs follow the [Round-2 audit](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/REVIEW_Paper12_ASTRA_R2.md). I judge conditional results by their explicit hypotheses and distinguish mathematical non-vacuity from existence proved in this module.

## Findings to resolve before sign-off

1. **Theorem 4.2 is a conditional transfer from product approximations.** L169–201 and L13234–46 describe a link to the potentials and an end-to-end lower bound. L13246–82 takes arbitrary endpoint laws on an arbitrary measurable space, a measurable extractor, arbitrary positive remaining lengths, barrier inequalities and **both** TV estimates against heterogeneous products. Its type contains neither potential, clock velocity, gate spacing, initialization, trajectory nor relation between the lengths and the epoch count. The proof never uses the gradient theorems. L9542 cancels a scalar update given the reset derivative. It does not derive that derivative along the clock path. The stated exclusion of a good-event probability bound is useful, but even supplying that number would leave the coupling, independence and endpoint identifications at T1287–1345 to prove. Call this a conditional product-law transfer and list those inputs in the overview. Keep the global regularity theorem separate.

   **Watch the period.** At T1325–1344 each coordinate receives a single kick, then base updates only. L8606–10 adds a kick at *every* multiple of its period. For two epochs of length two, the first coordinate runs four steps. Passing period two adds an extra kick at local time two. This does not invalidate the conditional theorem. Its period is free. Use a common auxiliary period at least the maximum remaining length, e.g. E times the dataset size, or use the auxiliary chain explicitly. The [clock probe](/tmp/p12r3.UBAKvu/Clock.lean) proves equality with the single-kick auxiliary law for either sign whenever the horizon does not exceed that period. The file supplies no such specialization.
2. **L117 drops a factor in the reported checkpoint estimate.** L5660–61 gives TV ≤ 2b for b = (L/σ)√(K₀/n). L4214–20 and the two uses at L5815–18 and L6031–34 give 2b ≤ 2√2 (θ + L/(σ√n)), as at T499–505. Replace the overview formula with that bound. With R = 0, n = η = σ = L = 1 and K₀ = 2, the allowed scalar range gives 2b = 2√2 > 2. This tests the claimed inference from 2b, not the actual TV of a singleton. The proof uses the correct factor.
3. **L228 and L17814 overstate the tilted neck subresult.** T1625 states a strict bound below 1/4 for d ≥ 17. The internal estimate at L17976–78 is ≤ 1/4 times the positive-side normalizer under d ≥ 33. L18178–89 actually uses m ≥ 32 to infer 0.157m ≥ 5. There is no exported d ≥ 17 theorem. State the weaker internal estimate or factor it out with a strict estimate using 0.157 × 16 = 2.512. The final stationary separation requires d ≥ 33 throughout and is unaffected.

## Round-2 blockers

### P2.1 · Endpoint substitution closed

L2072–93 keeps all four guards, nonnegative payoffs, every prefix constraint and terminal equality. L2096–2132 builds each successive law by binding the previous one through a projected update with fresh noise. The noise is the transported product of centered Gaussians of variance σ̃². The coupling has two specified marginals and the a.e. norm bound. The nonexpansion hypotheses imply continuity on the Euclidean Borel space. L2162 supplies kernel measurability.

L2188–2204 allows no independent endpoint arguments. Starting both identity chains at the same Gaussian literally gives the same expression on both sides. A common pushforward cannot simultaneously be N(0,1) and N(1,1), by KL = 0 versus 1/2. Neither the old free noise nor the endpoint substitution survives. Nonexpansion and positive scale are antecedents, so a vacuous external proposition at invalid parameters cannot be used to obtain the guarded certificate. The bridge L2822–47 actually applies it with identity projection and a diagonal coupling.

L2212ff proves the full schedule-quantified certificate for all positive lengths in one Euclidean coordinate by transporting to ℝ, iterating Gaussian convolution, bounding mean displacement and applying Cauchy–Schwarz. L18673–99 uses three steps, starts 1 and 0, drifts ±1/2, z₀ = σ̃ = 1 and unit sensitivities. The endpoints have means 5/2 and −3/2, variance 3 and KL 8/3. This witnesses the endpoint predicate. General FMTT remains external. Bounded wrappers consume block certificates directly. T219–240 allows maps on the convex set, while this interface asks for globally nonexpansive maps. Precomposing with projection is the natural extension for starts in the set.

### P1.7 · Cantor obstruction closed

L16449–55 requires a probability measure, nonnegative constant, global C¹ regularity, bounded values and a bounded Fréchet derivative. Both integrals are finite for such tests. A function locally constant almost everywhere can no longer hide variation on a null set. The [staircase proof](/tmp/p12r3.UBAKvu/Reject.lean) uses the [Round-2 fixed point](/tmp/p12r3.UBAKvu/Stair.lean) and proves that the exact odd staircase fails C¹. Restricting the scaled multivariate test to the rescaled first axis recovers this staircase.

The [full-support probe](/tmp/p12r3.UBAKvu/Support.lean) gives a stronger check on the **actual Gibbs law**. Product volume charges every nonempty open set, the L² transport is continuous and onto, the density is positive and the normalization is nonzero. A continuous derivative vanishing almost everywhere therefore vanishes everywhere. The mean-value theorem forces every such C¹ test to be constant. This rules out the whole zero-derivative attack for m ≥ 1 and s > 0.

L16468–17168 proves the cube result by interval and product estimates and transport of coordinate derivatives, for every m at C = 1/2. L16951 calls the transport isometric in a comment. The ordinary product has the max norm and the codomain the L² norm. The actual proof uses a √(m+1) bound and then controls the sum of squared directional derivatives. Correct that comment.

L17393–17652 proves matching values and derivatives at ±0.99 and ±1, oddness, saturation and derivative bound 200/199. L17653–17803 tests the composition with x/(0.3s), uses reflection for zero mean, bounds variance below by 1 minus the neck mass and energy above by (200/199)² times that mass divided by 0.09s². The neck estimate gives variance ≥ 19/34 for m ≥ 12. The rounded slope is paid for in the arithmetic, since (19/34)(199/200)² × 0.03 > 0.015.

**Existence boundary.** L19195ff still quantifies over admissible Gibbs constants. The cube proves existence for a different measure. There is no Lean existence theorem for a finite Gibbs constant or measure-level LSI implication. The lower bound for every admissible constant is meaningful. Here is an independent mathematical check of finiteness outside Lean. Remove the last term of L13423–25 to obtain a product Gaussian γ with largest covariance eigenvalue 1000T. The removed energy ranges from 0 to 3ρ²/2, so the ratio of upper to lower bounds on dπ₀/dγ is at most exp(15m). For independent X,Y with law γ, rotate to X cos t + Y sin t on [0,π/2]. The velocity is independent of the position and has the same covariance. Integrating the directional derivative, applying Cauchy–Schwarz and taking half the expected squared endpoint difference gives a Gaussian Poincaré constant at most (π²/8)1000T. Comparing variance via the best constant approximation and comparing energies gives a finite constant at most exp(15m) times that value for π₀. This argument does not rely on the disputed lower bound.

## Chain and reshuffling reductions

**P2.2 passes.** L2989–3103 derives the actual Gaussian endpoints for every offset sequence and exact real-order Rényi and KL divergences. L3104–24 chooses E₀ above max(1, Cnσ²/L²) once, with C = max(2, 2(max(ε,0)+log 4)), then takes arbitrary E ≥ E₀ and arbitrary v. The failure direction is the minus chain against the plus chain, sufficient to refute symmetric privacy. The statement even allows arbitrary real ε and δ < 1/4. L81–90 correctly leaves the Θ-rate at T291–296 informal.

**P1.2 passes under block PABI.** Compare T472–509 and T939–950 with L5333–5716, L5722–5912 and L5919–6207.

* K₀ ≥ 1 and both bounds on K₀ are enforced in the exports. The quotient and remainder of E−1−K_last determine m and e₀. The initial prefix has length e₀n+k−1. For zero remainder the laws agree. Otherwise the proof pays e₀ full windows. Each checkpoint advances through its respective measurable probability kernel. Same-kernel row PABI yields the half contraction, and aligned common-input PABI yields drift ≤ b via KL and Pinsker. Induction gives 2b. The old arbitrary sequence and free m have disappeared.
* L3521 uses global time modulo n. Both the same-data smoothing and cross-data certificates use K_last n+r. L5595–5629 splits into K_last full windows and the last r steps, giving squared payoff s²(K_last/n+1/r). Admissibility is used separately. The ceiling increment is absorbed using r ≤ n. Both branches invoke the cost identity at L5882 and L6098. For E = n = 2, k = K_last = 1, r = 2 and s = 2, visits occur at offsets 0 and 2. Squared cost 4 gives unit-scale KL budget 2, exactly the two-epoch diagnostic. The old one-visit budget 1 still fails as it should.
* L5722–63 exports KL and every 1 < α ≤ 2 with 96/180 under the unscaled 1/(24√2) condition. L5919 and L6162 give the joint 96/198 real-order chain result under scaled 1/(24√2). The stronger high-order 53/198 under 1/(15√2) belongs to the abstract L4997 result. At α = 2 the general chain uses the high branch. The low export also covers 2. Long-case maximal decomposition, absolute continuity and moment convexity are proved. The final cross-data PABI certificate relates the hybrid to Q_T directly. There is no derivation of all blocks from a single projected SGD instance.

**P1.3 passes for the disclosed finite-family scope.** T1056–77 is no longer an assumed TV inequality. L6841–7054 derives the remainder bound and the averaged recurrence from the quotient of E−K_last by K₀, per-realization contraction, TV convexity and KL averaging before Pinsker. The drift is (L/σ)√((K₀+1+Hₙ)/n). L7236 and L7688 use the resulting prefix estimate in both long branches. KL uses joint convexity and a fixed-realization order-four cancellation argument with no separate L/σ cap, retaining smallness 1/48 and constants 180/690. Integer RDP retains α ≥ 2, scaled smallness 1/24 and 2(2α−1)(2α−2)L²/σ² ≤ 1, averages the final moment and yields 141/562.

**Permutation qualification.** L6771 proves uniformity of the inverse image of a fixed record by a swap bijection. The prefix theorem itself is over an arbitrary finite nonempty index times Fin n, with the last offset specified by the second coordinate. The permutation lemma is not invoked by the wrappers. Marginal uniformity alone would not represent a kernel depending on the entire permutation. The [permutation probe](/tmp/p12r3.UBAKvu/Perm.lean) checks a genuine reindexing by an involution on permutation–offset pairs. It preserves any measure-valued average on that padded space and forces the specified offset. This confirms compatibility, while construction and factorization of E independent permutations remain outside the file, as L149–152 discloses.

## Clock and witnesses

**P1.5 passes for the analytic and channel components.** L9618ff and L10662ff implement the drift potential, disjoint plateau gates, saturated reset and tilt in T1133–1209. L11727–11972 defines scalar losses on the L² product, identifies their Riesz gradients and derivatives, and proves global C². L12010–12354 bounds the active coordinate, uses disjointness to isolate one clock-coordinate interaction and controls the full operator on arbitrary vectors. The base and signed bounds are β and 3β. The global Lipschitz conclusions follow by the mean-value argument. L9970 proves the two squared sensitivity bounds corresponding to 2L and 4.17βr_w, assuming positive scales, 0 ≤ L ≤ βr_w and r_w/D_c ≤ 1/100. L10198–10556 gives a common explicit offset at slope β/2. Under |v_clk| ≤ 2βD_c it is nonnegative and at most 6β(K+2)²D_c². The paper's v_clk = 2βD_c/n meets this condition.

L12919–13020 proves randomized postprocessing and TV data processing. L13021–13134 constructs a product Markov kernel, factors its bind and uses the same coordinate flip probabilities for p and 1−p. L13145 uses the actual 1D chain, reflection, γ = 1+1/π and the escape bound to derive Δ₀ = erf(0.65L/(√2σ))/2 and the required bias. L13193–13282 transfers both TV comparisons through the channel and composes the likelihood-ratio and Paley–Zygmund estimates for all ε′ ≤ Δ₀√E/(4√3) and δ < min(1,ε)/80. L12732 uses 1/40 in the numerator rather than T1137's minimum with 100Δ₀ and 1/80 numerator. The proved calibration at L12736 suffices because the TV error on each side is δ₀/2. The paper's smaller allowance is compatible. Neither this calculation nor the scalar reset establishes the missing trajectory hypotheses in finding 1.

**P1.8 and regression checks.** The witness descriptions are substantially more accurate. Read them as component tests.

| Lines | What the witness exercises |
| --- | --- |
| 18673–18759 | Recursive positive-shift PABI, cube Poincaré in both dimensions, concrete cyclic zCDP and exact Gaussian lower results. |
| 18769–18840 | Clipping the mean to [−1/2,1/2] gives distinct Gaussian rows at opposite extremes. Pinsker and KL yield three-block TV ≤ 1/8. A separate one-step pair exercises the short approximate-DP wrapper. This does not exercise a long hybrid jointly. |
| 18842–19077 | Exact 1D Gibbs example, nonidentical residuals at p = 1/40 and distinct mixtures at p = 1/1000. Both shuffle examples still use E = 1 and R = 0 on unbounded Gaussians. These test short abstract certificates, including L/σ = 2 for KL. They cannot be output laws projected to a diameter-zero set. |
| 19089–19163 | Actual double well at T = 2, period 10, K = 4 scalar regularity, signed-pair sensitivity, base dissipativity and heterogeneous bit success probabilities 0.625 through 0.7. Identity extraction gives zero TV on those ideal laws. The BSC is substantive, but the witness does not generate bits from the clock. |
| 19165–19215 | Single m = 299,999,999, d = n = 300,000,000, s = 4, unique base minimum, base and positive-perturbation PL, base Hessian bound, global and sharp perturbation Lipschitz, cube existence, Gibbs implication, and actual adjacent Bool-pair RDP failure. The earlier mixed dimension and absent perturbed PL are fixed. |
| 19216–19312 | Controls 1–2 refute actual mechanism guarantees. Controls 3–5 compare scalar formulas. Empty adjacency remains possible in abstract positive statements. |

## Other Round-2 dispositions

* **P1.1 and P2.3–4.** L3280–3420 and L3521–3970 retain the probability-kernel Dobrushin proof and suffix hybrid, including zero visits, positive M₀ above threshold and exact square-root conversion. The R = 0 singleton remains separate. L3971–4190 retains the truncated Gibbs normalization, sinh ratio and pure DP with the stationary-limit, KL and expansion exclusions. L4344 and L4719 keep q ≥ 4, 3qp ≤ 1 and the special order-four refinement.
* **P1.4.** The 1D Markov laws, symmetry, dominance and escape argument remain at L8583–9315ff. The existence result selects a barrier for each fixed positive horizon. T = En is allowed. A single fixed barrier for unbounded T does not follow.
* **P1.6, P2.5.** L13823ff retains the weak determinant comparison including equality at the origin. L14292–14858ff still uses total Fréchet derivatives, equality on the base axis, perturbed PL, global and sharp Lipschitz estimates, dissipativity and Hessian control. Part A remains limited to growth.
* **P1.7 stationary and P2.6.** L16172–16448, L17173ff, L17816–18562 prove normalization, symmetry, neck mass, reflected negative-half-space odds and the binary Rényi lower bound on the actual laws. No Poincaré hypothesis enters this separation. The logarithmic estimate holds for d ≥ 33, n ≥ 1 and s > 0. The quadratic form needs 0.0087(d−1) ≤ n. Against the explicit formula (67500/128)(d−1)/n², the guaranteed quadratic ratio is (d−1)/263671875. The first strict integer crossing of those formulas is d = 263671877. Lean proves sufficiency at d ≥ 300000000. Neither T1659's approximate crossing nor a statement against an unspecified big-O multiplier follows. The LSI comparison L15417 is scalar and assumes the ordering.
* **Infrastructure.** L580–928 retains order, triangle and conversion tools. L1066, L1242, L1496 and L1715 retain maximal TV decomposition, kernel moment convexity and the two finite averaging inequalities with their respective probability and absolute continuity hypotheses. I found no new finite-output restriction. The identifiers called out in Round 2 now resolve. The “Lemma 3.6” label in L18855 is a local reference to cancellation, not a separately numbered lemma in the supplied TeX.

## Reproduction and trust checks

Lean 4.37.0, aarch64 Linux. The [requested compile](/tmp/p12r3.UBAKvu/compile) and [scratch module build](/tmp/p12r3.UBAKvu/build) each exited **0 with 0 errors and 0 warnings**. Both logs contain two informational ring_nf suggestions, the selected axiom printouts and a passing gate at 1,580. I did not run leanchecker. This report is the only project file written by the audit.

| SHA-256 of target | Digest |
| --- | --- |
| Before | `9ba2ece4a09fc33f56e2c5c38d10ae2c36e0e9d37c595c6a90ee03cae00b6dc0` |
| After | `9ba2ece4a09fc33f56e2c5c38d10ae2c36e0e9d37c595c6a90ee03cae00b6dc0` |

The [independent sweep](/tmp/p12r3.UBAKvu/Sweep.lean) imports a [byte-identical scratch copy](/tmp/p12r3.UBAKvu/Paper12.lean), reads its module-specific constNames, rejects duplicates, checks ownership and lookup and runs Lean.collectAxioms on every name. This uses Lean's imported axiom metadata independently of the source gate's map₂ loop and print list. The [full inventory](/tmp/p12r3.UBAKvu/Sweep.log) has **1,580 unique names, 1,011 private**, exit 0. No local axiom, opaque, unsafe, partial, extern or implemented-by declaration. No sorryAx or other extra dependency. No name contains `._unsafe_rec` or `ctorIdx`, hence zero companions and no implementation aliases to exempt. Ordinary recursion matchers and equation lemmas were included. The final run_cmd occupies L19415–19442. L19443 is blank, then EOF.

| Exact transitive axiom set | Count |
| --- | ---: |
| Empty | 22 |
| propext | 411 |
| propext, Quot.sound | 10 |
| propext, Classical.choice, Quot.sound | 1,137 |

The [source comparison](/tmp/p12r3.UBAKvu/compare.py) against the [Round-2 copy](/tmp/p12r2.3KiVU9/Paper12.lean) with the earlier reported digest found all 304 prior named declarations, 120 additions and no removals. All 424 source names matched the emitted inventory, comprising 163 theorems, 141 lemmas, 117 definitions, two abbreviations and one instance. The [comparison log](/tmp/p12r3.UBAKvu/comparison.log) lists changed source blocks. Retention of names does not imply backward-compatible types. The revised chain and shuffle interfaces require new arguments.

### Adversarial replay

The [combined probes](/tmp/p12r3.UBAKvu/Probes.lean) compiled against the Round-3 module with exit 0. The [probe log](/tmp/p12r3.UBAKvu/Probes.log) and [odd staircase log](/tmp/p12r3.UBAKvu/Reject.log) show exactly the three allowed axioms for each printed proof.

| Probe lines | Result |
| --- | --- |
| 6–37, 62–71 | Identity-chain specialization, impossibility of the independent Gaussian endpoints, rejection of the exact scaled odd staircase in every dimension and all four endpoint guard attacks. |
| 38–55, 73–92 | Correct two-visit cost, overview scalar mismatch, eventual failure at δ = 1/8 for arbitrary ε, changing-offset Dα = 2α and rejection of the old one-visit certificate. |
| 94–135 | Repeated-visit double-well positive TV, positive stationary D₂ at d = 33, n = 2, s = 4, and distinct-output short chain RDP on both sides of α = 2. |
| 138–207 | Single-kick period specialization, full Gibbs support, impossibility of nonconstant C¹ tests with a.e. zero derivative and full-permutation reindexing. |
| 208–end | New long KL exercise with E = 3, n = k = K₀ = K_last = 1, R = 1/2, L = 1/1000, η = σ = 1. One actual prefix bind gives distinct checkpoint laws with means 0 and 0.002. A constant smoothing kernel and two-visit suffix give outputs N(0,2) and N(0.004,2). This tests the conditional long interface, with no claim that these unbounded Gaussians are projected to diameter 1/2. |

Replay from the project root using the scratch files while available.

```bash
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper12_MultiEpochPABI.lean
d=/tmp/p12r3.UBAKvu
cmp DPTheory/Papers/Paper12_MultiEpochPABI.lean "$d/Paper12.lean" &&
lake env bash -c '
  set -e
  d="$1"
  export LEAN_PATH="$d:$LEAN_PATH"
  for name in Paper12 Stair Reject Sweep Probes; do
    lean -R "$d" -o "$d/$name.olean" "$d/$name.lean"
  done
' _ "$d"
```

**Sign-off condition.** Correct the three findings above and qualify the witness language. The two refuted contracts do not need another redesign. A claim of full clock-SGD parity would additionally require the missing trajectory-to-product proof.
