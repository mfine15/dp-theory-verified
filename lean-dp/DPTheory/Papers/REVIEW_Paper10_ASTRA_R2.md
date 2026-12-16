# Paper 10 · Round-2 Lean 4 sign-off audit

**Verdict — MINOR REVISION.** The proof and trust checks pass. The adaptive transcript, concrete noise-floor violation and finite 2D barrier are substantive. Three claims still need correction before sign-off. The optimizer and privacy theorems count scheduled slice sizes without proving executed calls or connecting risk to that run. The telescope docstring gives a wrong step size. The “full” KLL21 comparison adds the same term to both sides. Narrowing those claims and the rounded-schedule description is sufficient for sign-off **as a collection of component theorems**. This audit does not certify end-to-end population guarantees for the paper's optimizers.

L numbers refer to [the audited Lean module](Paper10_NonSmoothSCO.lean). TeX numbers refer to [the source paper](../../sources/prob12_book.tex). I checked every P1 and P2 item in [Round 1](REVIEW_Paper10_ASTRA.md).

## Integrity and independent checks

| SHA-256 | Digest |
|---|---|
| Lean before | `d7290bb833877154552a005b1965a6d9e00454d2356e4f973653b0c8e9f07872` |
| Lean after | `d7290bb833877154552a005b1965a6d9e00454d2356e4f973653b0c8e9f07872` |
| TeX | `fbb839cd19f842f9a91ab72913802e2120ffc6d586e359cb9d8f4ed38c32158a` |
| Round 1 | `6accc59c819e8ad9482f8b7afddbeaa9612a0828f2fbc9b5e923bf9ccbd5a7c7` |

Lean 4.37.0, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. **Exit 0, 0 errors, 0 warnings** for the requested command. The log contains three informational ring_nf suggestions, 47 selected axiom reports and the successful 592-declaration gate. No existing project files were edited. I did not run leanchecker.

```bash
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper10_NonSmoothSCO.lean
```

I verified the byte-identical source prefix of a temporary module and appended an independent enumeration. It required 592 names, inspected each local constant including private and generated declarations, and used no suffix exceptions. I parsed every emitted row separately, required uniqueness and checked the exact transitive axiom sets again. The temporary module name changes private name prefixes. The check relies on Lean's imported axiom metadata and does not replay dependencies.

| Exact transitive axiom set | Count |
|---|---:|
| Empty | 22 |
| propext | 136 |
| propext, Quot.sound | 5 |
| propext, Classical.choice, Quot.sound | 429 |
| **Total** | **592** |

There were zero local axiom or opaque declarations, zero unsafe flags, zero implemented_by mappings and zero extern flags. The only partial flag was `DPTheory.Paper10.sgd1dIter._unsafe_rec`. I printed both definitions. The logical parent at L2135 reduces via `Nat.brecOn` and `sgd1dIter._f`. The generated helper has the same type and implements the same zero and successor branches, recursively calling on the predecessor. No user definition references it. No ctorIdx exemption was needed.

A nested-comment and string stripped source scan found no executable sorry, admit, sorryAx, axiom, unsafe, partial, opaque, implemented_by, extern, native_decide, ofReduceBool, ofReduceNat, macro, syntax, elab, initialize or set_option. The only run_cmd is the gate at L6846–6873. Its final log and trailing whitespace end the original file. The independent enumeration agrees with the gate after that command.

## Findings that still affect sign-off

**R2.1 · P1.2 and P1.3, the risk inputs and executed calls are not linked to the private run.** L100–117, 129–132, 2866–2885, 3134–3138 and 3315–3339 overstate the interface. The privacy proof really does use the specified dyadic slices. Its last conjunct is a natural-number sum. The optimizer takes arbitrary real sequences `n_i`, `Fbar`, `Fw` and a scalar `Fstar`. It never mentions the transcript, its output law, the data, the loss, or a call trace. The theorem correctly labels the phase bounds as hypotheses. The remaining work extends beyond the i.i.d. identity.

* At n = 4, k = 3, the depth test passes and the scheduled lengths are 2, 1, 0. The third length cannot satisfy the positive lower bound 4/16. The same optimized theorem accepts `n_i ≡ 999` with zero scalar risks and reports the sum 3 < 4. Both facts are probed below. Even the positive witness at L6682–6702 uses 4, 2, 1 for the risk denominators versus 8, 4, 2 for the counted slices. Smaller denominators can give valid upper bounds, but the substitution needs justification.
* L2135–2158 defines a sum of separately indexed iterates. A streaming implementation can share all prefixes and use at most m calls. A singleton pre-average requires no oracle call at all. Evaluating each prefix independently, even sharing within each prefix, could use m(m−1)/2 calls. No execution strategy or cost semantics is part of the proof. The schedule bound is useful, but “total executed” is unsupported.
* **Fix** the scope table and docstrings to say “scheduled slice-size sum” and “conditional scalar risk.” List the missing schedule instantiation, conditional fresh-sample step, projected Gaussian second/first moment bounds and link to final expected loss. If retaining the stronger claim, specialize to the paper's k = floor(log₂ n), prove size and depth constraints, and give a counted streaming fold equivalent to the pre-average. A population theorem would additionally require suitable data measurability and integrability.

**R2.2 · P1.2, incorrect step-size advice.** L3167–3171 still recommends (R/L) min(1/√n, 1/(c_priv √n)). For R = L = 1, c_priv = √n and n a power of four, this gives η = 1/n. With first slice n/2 the initial term alone equals 1. Constant phase and output risks 1 above a zero optimum satisfy all three scalar inequalities, while the advertised rate tends to zero. At n = 4096 the optimized RHS would be 38/64. This is a counterexample to the inference from the scalar premises, not to the proved theorem. Replace that sentence with a reference to L3322, whose actual choice 1/(√n + c_priv) in these units is sound. Require the depth test for the final noise term.

**R2.3 · P1.5, Remark 1 comparison.** Let A = min(n, ε²n²/d), B be the second minimum in TeX 341–344, and K the KLL21 minimum in TeX 355–363. L5413–5426 proves A + B ≤ A + K, exactly equivalent to the earlier B ≤ K. It also genuinely proves strictness for ε < 1 and εn < d. KLL21 has no A in the displayed source bound. Adding A on both sides does no work toward absorbing A. At n = d = ε = 1 the literal A + B ≤ K would say 2 ≤ 1. This does not refute an asymptotic comparison. Rename the result as a comparison after adding the same term and delimit the remaining regimes. For a full constant-factor comparison prove A ≤ K too, yielding A + B ≤ 2K. For the first KLL term, divide by n and use min(1, (ε√n)²) ≤ √(ε√n) and d ≥ 1. For the second, A ≤ √(n · ε²n²/d) ≤ ε n^(3/2)/d^(1/8). The strict result should be labeled as a subregime, not the full paper claim.

## Round-1 disposition and source checks

### P1.1 · Closed for the corrected statement

TeX 523–532 and 616–631 fail for arbitrary supporting slopes. L2083–2123 verifies both the constant relative example and the ambient convex extension max(0,−10x). At 0 and 1/10 the slopes −10 and 0 give distance 9/10 against 1/5. The extension is globally 10-Lipschitz, just not globally 1-Lipschitz. L2026, 2125 and 2349 derive the corrected bounds. The global versions obtain the norm bound via L1735 from full-space support and full-space Lipschitzness. The latter covers all times and both averages, using Hamming adjacency. Say these conditions “suffice” at L89 and 2024. The example rules out the unrestricted theorem, without classifying every stable oracle.

### P1.2 · Indexing fixed, conditional utility only

L2202–2225 implements the sign oracle for absolute loss at zero on [−1,1]. For one draw the post-update excess is 1, the pre-update excess 0 and the target 1/2. L2156 takes indices 0 through m−1 and returns the initial point when empty. L2319 proves sensitivity. L2968 and 3043 use pre-update regret and Jensen for m ≥ 1. The Jensen theorem requires every chosen slope to support **one common F**. Ordinary sampled subgradients need not support population F. L3082 gives a post-update sum of realized sample losses with charge 3ηL²/2 per step via the ηL displacement bound. It supplies no independence for the updated iterate. L3172 and 3322 do prove the conditional telescope and optimized constants 4 and 34. See R2.1–2.2 for what remains.

### P1.3 · Adaptive privacy closed

I traced `adaptivePi` in [Composition.lean](../Composition.lean#L700) through the joint measure and measurable `Fin.snoc`. L2565–2611 identifies an equal prefix, integrates the changed kernel's pointwise event inequality once against that probability law, then applies common history-dependent kernels to the close laws. Equality is of kernels at fixed histories, so the two marginal suffix laws can differ. L2619 derives the affected-block condition from injectivity within slices, cross-slice disjointness and Hamming distance ≤ 1, including unused changes.

L2683–2742 proves measurability in the mean, history and starting point for each fixed dataset. L2746–2815 implements actual disjoint offsets. L2817–2864 reads and projects the previous coordinate, uses η/4ʲ, pre-averages the corresponding slice, adds Gaussian noise of standard deviation 4ηⱼL√log(2/δ)/ε, and projects. This differs deliberately from TeX 639–655 in averaging and calibration. L2873–2937 proves normalized transcript privacy for every k and final-coordinate privacy for k ≥ 1, with measurable bounded oracle, 0 < ε ≤ 1 and 0 < δ < 1/2. The dummy branch j ≥ k is proved irrelevant. There is no measurable-space assumption on Z and no joint dataset measurability theorem. This suffices for fixed-input event DP. Empty slices and k = 0 are allowed for privacy. They supply no utility guarantee.

### P1.4 · Closed on the stated product law and concrete mechanism

L1290–1342 proves measurable prefix restriction and its exact product marginal. L1343–1543 uses the exceedance event on k = ⌈1/q⌉ coordinates, with Q-tail > 0.9309, mixture-event probability > 0.6055 and scaled baseline probability < 0.125. The gap exceeds 0.4805, sufficient even though the intermediate bounds differ from TeX 1697–1707. Both probabilities are pulled back to every T ≥ k. L1546 handles δ ≤ 0.48 including equality, L1581 specializes to k. Negative δ is clamped by `ENNReal.ofReal` and adds no meaningful budget.

L1594–1693 uses an independent Bernoulli mask per record, a Gaussian centered on the masked true count and an independent product over steps. For every n ≥ 1 the all-false and one-true inputs are adjacent. The proof reduces the two laws to P and (1−q)P + qQ by computing the mask coordinate marginal, then contradicts one directed inequality. No independence is inferred from sensitivity alone. This realizes TeX 1652–1663 for the concrete mechanism and handles the whole stated q, σ, ε, T range. Extending to an abstract mechanism would require its joint-law reduction. I also checked normalization for arbitrary input in the probes.

### P1.5 · Accounting scope largely fixed, schedule and comparison need narrower labels

* L214, 334, 342, 379 and 434 separate probability-guarded conversions, conservative Gaussian calibration and full-batch arithmetic. L479 and 641 export both directions, the latter with all four baseline comparisons, q ≤ 1/2, ε₀ ≤ 1 and budgets 2(e−1)qε₀ and 3qδ₀. L662 and 850 check the two numerical calibrations. L49–57 now distinguishes DR14, adaptive advanced composition, the 16αq²/s² single-step estimate and the replacement lift to 18αq²/σ_rel². These remain unproved inputs to a paper-level account (TeX 269–281, 772–977). No T-step adaptive vector privacy claim follows just from the scalar conversions.
* L4707–4885 gives transfer, containment, radius and variance arithmetic. L4846 derives both lower bounds from a ceiling, and handles full batch with its actual algebraic scale. It normalizes C₃ to one (positive raw value already rounds to ≥ 1), omits the half-sample switch, and still assumes a noise upper envelope. TeX 1005–1014 and 1088ff use C₃ and calibration constants such as 5 and 14. They cannot simply be dropped when instantiating the envelope. Label this a **conditional two-case variance bound**. It does not derive a rounded private schedule from Lemma 1.
* L1871 is stability for supplied minimizers. L4930, 5148 and 5241 telescope assumed bounds, establish a stopping implication and sum a query envelope. L134–149 now explicitly limits Theorem 1 to components. Execution, private-proxy access, smoothed oracle, AC-SA convergence, three stochastic regimes and comparisons with Menart–Nikolov and Carmon et al. remain outside scope. See R2.3 for KLL21.

### P1.6 · Closed as component claims

* **Lemma 2.** L5478, 5597 and 5611 supply the directed and symmetric small-mixture inequalities and geometric sum. Reversing uses the other two directed premises. The common law R and branches P,Q must be probabilities, 0 ≤ s ≤ 1/50. At zero weight the identical-law case is legitimate. TeX 1161–1273 also needs conditioning, dense sampling, pairwise privacy and execution of Algorithms 2-reg and 3, now expressly excluded.
* **Lemma 3.** L5648 requires nonnegative inputs at the relevant levels. At V₀ = 0 only the non-strict bound applies. L5731 requires V₀ > 0 for strictness. L5761 genuinely sums the law with geometric tail folded into zero and derives both the mean and the squared correction moment for deterministic levels, including truncation at zero. This matches the level distribution in TeX 1275–1309. It leaves the scalar MSE arrays independent of x. The probes get a true correction moment of 2,000,000 while a separate valid budget is zero. No conclusion in Lean equates the two. Random calls, optimizer bias, variance reduction from independent averaging, privacy and worst-case cost are still absent. L5824 depends on a pointwise event and implements no abort logic.
* **Restarts.** L5863, 5900, 6006 and 6076 give confinement, Huber agreement/convexity/Lipschitzness, radius contraction and majority geometry. L6126 blocks the old negative-input attack. L6176 substitutes the actual terminal radius into the good term, retaining the union, good-risk and decomposition premises and a sufficient logarithmic depth. The strict lower and upper initial-radius constraints together force κ > 864. This is the nontrivial branch in TeX 1564–1577, not every κ > 432. The two easy branches and exact n-dependent counts at TeX 1548–1555 are not packaged. No stochastic success, center propagation or seed coupling is proved.
* **Theorem 2, Corollary 1, Remark 2.** L6204, 6219, 6241 and 6282 retain cancellation, ≤ 2n comparisons and the m + 1 round perfect-square identities. The header uses `thm:resque`, drops the differentiability overclaim and disclaims the algorithmic guarantees and uniform-template lower bound (TeX 442–477, 1513–1521, 1709ff).

### P2.1 · Closed, no regression in the 2D barrier

L3419–3636 defines the Euclidean plane, radial projection and one shared sequence of tilted directions. Only the initial linear signs differ. L3684, 3786, 3861, 3963 and 4099 control norm growth, reflection, cone and first coordinate. L4186 retains positive parameters, the inclusive step cap, R/4 containment inside radius R/2, actual supporting slopes, the last-iterate bound and **both** finite averaged inequalities of TeX 534–547. The sharper average remains positive at T = 1 even though the simplified factor 1−3/(2T) is negative.

L4398–4410 is an ordinary projected solver with post-update averaging. L4493 encodes distinct first labels 0 and 1 followed by identical labels i+1, fixes one oracle, proves Hamming adjacency, unit hinge directions, convexity, Lipschitzness and both trajectory equalities through T. Strictly opposite inner-product signs avoid the hinge kink. L4412–4480 and 4627ff give Fréchet derivatives and uniqueness for global supporting vectors at each queried point. The implication for uniqueness is backed by the linear and hinge support proofs at L3511–3525 and L4255ff. L4676ff reindexes the actual solver averages. The generic wrapper exports the weaker finite average, with the sharper one available via trajectory equality and L4186. L4366 covers every ε > 0 by clipping to min(ε,1/4) and using half this tolerance with threshold max(1,⌈3/min(ε,1/4)⌉), of order 1/ε near zero.

### P2.2 · Closed for the narrowed witness claims

L6325–6397 tests T = 4 directly and through the solver, plus T = 16 with ε = 1/2. L6399 tests the fixed product and the n = 4, T = 6 mechanism at δ = 0.48. L6435 uses a distinct-mean Bool singleton **post**-average, Gaussian zCDP and projected DP, plus the same oracle in an adaptive n = 8, k = 2 **pre**-average transcript. I separately tested a changing pre-average with two records. L6471 exercises both calibrations. L6505 uses κ = 1024, four contractions, positive failure allowance and the linked terminal radius. Its majority example remains separate. L6558 checks the corollary arithmetic. L6582 and 6667 now use positive privacy costs, errors and risks. They witness scalar feasibility only. The coverage list at L183–191 no longer promises every theorem. L6708, 6746 and 6772 cover two-step divergence, one specific unnoised nonconstant query and a stipulated 1/κ penalty above κ = 10370 respectively. The last control constructs no failed restart, as now acknowledged.

## Zero-measure and vacuity audit

[Defs.lean](../Defs.lean#L227) allows raw event inequalities for the zero law. L247 of that file adds normalization and nonnegative budgets. The probes distinguish the two directly.

| Path in the audited module | Guard checked |
|---|---|
| L214, 334, 342 | Both laws or every mechanism output are probabilities. The RDP bridge permits δ ≥ 1, a trivial regime, alongside meaningful small δ. |
| L379, 2371, 2417 | Gaussian probability law, positive calibrated variance, measurable projection. Pre-average release also bundles normalized DP. |
| L479, 607, 641, 5478, 5597 | Probability instances for all mixture components and weights in range summing to one. |
| L2469 | Every slice is probability-valued. The old product theorem still leaves δ unrestricted. |
| L2520–2555 | The changing-kernel lemma requires a probability prefix and Markov transitions. The shared-kernel lemma permits s-finite prefixes and the map lemma arbitrary measures. These preserve a given inequality, and make no standalone normalization claim. |
| L2565, 2619, 2873 | Markov kernels normalize the adaptive law. The final coordinate is a measurable pushforward. All three conclusions use ProbApproxDP. |
| L1343–1693 | Normalized mixtures, mask laws and Gaussian products. The explicit witness uses different adjacent inputs, and a measurable separating event. |

I found no zero-law bypass in any advertised probability result. Arbitrary empty adjacency is possible for abstract conversions. Concrete Hamming tests and the two distinct inputs of the noise-floor argument avoid that loophole.

## Reproduction and adversarial probes

All **17 examples passed** in the final temporary probe run, exit 0 with no diagnostics. They exercise zero mass, invalid indexing, singleton and nonconstant pre-averages, distinct histories, simultaneous σ and δ endpoints at the minimum horizon and n = 1, normalization for all Boolean inputs, T = 1 at the maximal 2D step, infeasible and unrelated phase sizes, independent scalar and vector MSEs, the KLL comparison boundary, restart feasibility, a rounded batch and the docstring step size. The positive and negative probes distinguish limitations of the interfaces from counterexamples to proved propositions.

To reproduce from the project root, save the two blocks below as Inventory.txt and Probes.lean inside a fresh temporary directory referenced by `a`.

```bash
export PATH="$HOME/.elan/bin:$PATH"
a=$(mktemp -d)
# Save the two blocks in "$a" before continuing.
cat DPTheory/Papers/Paper10_NonSmoothSCO.lean "$a/Inventory.txt" > "$a/Audit.lean"
lake env lean -R "$a" -o "$a/Audit.olean" "$a/Audit.lean" > "$a/check"
lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean -j2 "$1/Probes.lean"' _ "$a"
```

<details>
<summary>Inventory.txt</summary>

```lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let cs := env.constants.map₂.toList
  unless cs.length == 592 do throwError "count {cs.length}"
  for (n,i) in cs do
    let ax ← liftCoreM (Lean.collectAxioms n)
    unless ax.all (fun v => [`propext,`Classical.choice,`Quot.sound].contains v) do throwError "bad {n}"
    let impl := Lean.Compiler.getImplementedBy? env n
    logInfo m!"ROW {n}|{ax}|{i.isUnsafe} {i.isPartial} {impl} {Lean.isExtern env n} ENDROW"
    if i.isUnsafe || i.isPartial || impl.isSome || Lean.isExtern env n then
      logInfo m!"FLAG {n} {i.type} {impl}"
    match i with
    | .axiomInfo _ | .opaqueInfo _ => throwError "forbidden {n}"
    | _ => pure ()

```

</details>

<details>
<summary>Probes.lean</summary>

```lean
import Audit
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
open MeasureTheory DPTheory DPTheory.Paper10
open scoped NNReal ENNReal

example : ApproxDP (fun _ : Bool => (0 : Measure ℝ)) (fun _ _ => True) 0 0 ∧
    ¬ ProbApproxDP (fun _ : Bool => (0 : Measure ℝ)) (fun _ _ => True) 0 0 := by
  constructor
  · intro _ _ _ s _
    simp
  · intro h
    have hu := (h.1 true).measure_univ
    simp at hu

example : ¬ Function.Injective (fun _ : Fin 2 => (0 : Fin 1)) := by
  intro hi
  have he : (0 : Fin 2) = 1 := hi rfl
  exact (by decide : (0 : Fin 2) ≠ 1) he

example : ¬ (∀ i j : Fin 2, i ≠ j → ∀ _ _ : Fin 1, (0 : Fin 1) ≠ 0) := by
  intro h
  exact h 0 1 (by decide) 0 0 rfl

example (g : Bool → ℝ → ℝ) (x : ℝ) (S : Fin 1 → Bool) :
    sgd1dPreAvg 0 1 1 g x S = x := by simp [sgd1dPreAvg, sgd1dIter]

example : let g := fun (b : Bool) (_ : ℝ) => if b then (0 : ℝ) else -1
          let S := fun _ : Fin 2 => true
          let D := Function.update S 0 false
          HammingAdj S D ∧ sgd1dPreAvg 0 1 1 g 0 S = 0 ∧
            sgd1dPreAvg 0 1 1 g 0 D = 1/2 := by
  intro g S D
  refine ⟨hammingAdj_update S 0 false, ?_, ?_⟩ <;>
    norm_num [Function.update, sgd1dPreAvg, Fin.sum_univ_two, sgd1dIter, g, D, S, DPTheory.Paper10.projIcc, max_def, min_def]

example : prevIterate 0 1 0 1 (fun _ => 0) ≠ prevIterate 0 1 0 1 (fun _ => 1) := by
  norm_num [prevIterate, DPTheory.Paper10.projIcc]

example : ¬ ApproxDP (poissonSubsampledGaussianMech 1 4 (1/4)
    (1 / (2 * Real.sqrt (2 * Real.log (2 / (1/4)))))) HammingAdj 1 (48/100) := by
  refine subsampling_noise_floor_mechanism_not_approxDP (n := 1) (T := 4) (q := 1/4) (ε := 1) (by decide) (by norm_num) le_rfl
    (by norm_num) le_rfl le_rfl ?_ le_rfl ?_
  · have h : 0 < Real.log (2 / (1/4 : ℝ)) := Real.log_pos (by norm_num)
    positivity
  · rw [show (1 / (1/4 : ℝ)) = (4 : ℕ) by norm_num, Nat.ceil_natCast]

example (n T : ℕ) (S : Fin n → Bool) (q σ : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    IsProbabilityMeasure (poissonSubsampledGaussianMech n T q σ S) := by
  let : IsProbabilityMeasure (bernoulliBool q) := bernoulliBool_isProb hq hq'
  unfold poissonSubsampledGaussianMech poissonSubsampledGaussianStep
  have h : Measurable (fun mask : Fin n → Bool =>
      ProbabilityTheory.gaussianReal (∑ i : Fin n, if mask i && S i then (1:ℝ) else 0)
        (⟨σ^2, sq_nonneg σ⟩ : ℝ≥0)) := Measurable.of_discrete
  have := isProbabilityMeasure_bind (m := Measure.pi (fun _ : Fin n => bernoulliBool q))
    h.aemeasurable (Filter.Eventually.of_forall (fun _ => ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _))
  infer_instance

example : (3/2 : ℝ) ≤ ‖zigzagDiff 1 1 ((1/4)/3/(4*1*Real.sqrt 1)) 1‖ := by
  have h := d2_zigzag_stability_barrier (T := 1) (R := 4) (L := 1) (η := 1) (ε := 1/4)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  have hl := h.2.2.2.2.2.2.2.1
  norm_num at hl ⊢
  exact hl

example : ¬ (∀ i < (3 : ℕ), (4:ℝ) / 2^(i+2) ≤ ((4 / 2^(i+1) : ℕ) : ℝ)) := by
  intro h
  have hh := h 2 (by decide)
  norm_num at hh

example : (∑ j ∈ Finset.Icc 1 (1:ℕ), (2:ℝ)^j * ‖((j:ℝ)*1000) - (((j-1:ℕ):ℝ)*1000)‖^2) = 2000000 ∧
    (∑ j ∈ Finset.Icc 1 (1:ℕ), (2:ℝ)^j * 0) ≤ 6 * ((1:ℕ):ℝ) * 0 := by
  have h := multilevel_estimator_bounds (j_max := 1) (V₀ := 0) (by decide) le_rfl
    (fun j => (j:ℝ)*1000) (fun _ => 0) (by simp) (by simp) (fun _ => 0) (by simp) (by simp)
  exact ⟨by norm_num [Real.norm_eq_abs], h.2.1⟩

example : (1 : ℝ) + min (1 ^ (3/4:ℝ) * 1 ^ (5/8:ℝ))
    (1 ^ (3/2:ℝ) * 1 ^ (3/2:ℝ) / 1 ^ (1/8:ℝ)) >
    min (1 ^ (5/4:ℝ) * 1 ^ (1/8:ℝ) * 1 ^ (1/2:ℝ))
      (1 * 1 ^ (3/2:ℝ) / 1 ^ (1/8:ℝ)) := by norm_num

example (κ R : ℝ) (h : κ ≤ 864) (hp : 432 < κ) (hl : 864 * 1 / (1 * κ) < R)
    (hu : R ≤ 1 / 1) : False := by
  have hh := (div_lt_iff₀ (by linarith : 0 < 1 * κ)).mp hl
  nlinarith

example : (∑ i ∈ Finset.range 3, 4 / 2^(i+1) : ℕ) < 4 ∧
    (0:ℝ) ≤ 4 * 1 * 1 / Real.sqrt (4:ℝ) + 34 * 1 * 1 * 1 / (4:ℝ) := by
  have h := phasedSGD1d_optimized_risk_and_queries (n_nat := 4) (k := 3)
    (R := 1) (L := 1) (c_priv := 1) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; rw [Real.sqrt_le_iff]; norm_num)
    (fun _ => 999) (by
      intro i hi
      push_cast
      rw [div_le_iff₀ (by positivity)]
      have ht : (1:ℝ) ≤ 2 ^ (i+2) := one_le_pow₀ (by norm_num)
      linarith)
    (fun _ => 0) (fun _ => 0) 0
    (by rw [sub_zero]; positivity)
    (by
        intro η i _ _
        rw [sub_zero]
        have hη : 0 < η := by unfold η; positivity
        positivity)
    (by rw [sub_zero]; positivity)
  exact ⟨h.2, by simpa using h.1⟩

example : (∑ j ∈ Finset.range (1+1),
     (if j = 0 then (1/2:ℝ)^1 else (1/2:ℝ)^j) *
       ‖if j = 0 then (0:ℝ) else (2:ℝ)^j • (((j:ℝ)*1000) - (((j-1:ℕ):ℝ)*1000))‖^2) = 2000000 := by
  have h := (multilevel_discrete_level_expectation (j_max := 1) (fun j => (j:ℝ)*1000)).2.2.2
  exact h.trans (by norm_num [Real.norm_eq_abs])

example : let B := (Nat.ceil (max (1 / ((1:ℝ)^2*1)) (1 * Real.sqrt 1 / (1 * Real.sqrt 1))) : ℝ)
          1 / (B * 1) + 4 * 1 * (1:ℝ)^2 / (B^2 * 1) ≤ 9 * 1^2 + 16 * 1 * 1 / (1^2 * 4^2) := by
  intro B
  have h := dp_ac_sa_rounded_schedule_variance (α := 1) (T := 1) (d := 1)
    (σ_floor := 1) (ε := 1) (n := 4) (L_log := 1) (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num)
  exact h.1 1 (by norm_num) (le_add_of_nonneg_right (by positivity))

-- Bad step size from the telescope docstring, with sqrt n = c = 64.
example : let η := (1:ℝ) * min (1/64) (1/(64*64))
          (1:ℝ) ≤ 1 / (2 * η * 2048) + η/2 ∧
          4/64 + 34*64/4096 < (1:ℝ) := by
  norm_num [min_def]

```

</details>
