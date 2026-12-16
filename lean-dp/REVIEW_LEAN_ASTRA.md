# DPTheory independent Lean and mathematical audit

**Verdict — MAJOR REVISION**

The build and transitive axiom checks pass. The most serious failure is semantic. At order 1 the public RDP predicate certifies a deterministic release of the entire input at budget zero. The finite KL and Pearson functions also silently drop singular mass. I found no false theorem under the hypotheses actually checked, including the adaptive composition theorems. Fix the public domains before using this stack to state paper results.

All paths below are relative to `/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/`. Line numbers refer to the reviewed sources. I changed no Lean source, build configuration or toolchain.

## P0 — RDP accepts every mechanism at every order ≤ 1

**DPTheory/Defs.lean:573–583, 607–613, 681–694**, also **DPTheory/Composition.lean:63–66**.

Both divergences deliberately return zero outside their implemented domain. `RDP` lacks the corresponding guard. These examples compiled against the root import.

```lean
import DPTheory
open DPTheory MeasureTheory
example {α β : Type*} [MeasurableSpace β] (M : α → Measure β) (A : α → α → Prop)
    (r ε : ℝ) (hr : r ≤ 1) : RDP M A r ε := by
  intro x y _
  simp [renyiDiv, not_lt.mpr hr]

example : RDP (fun x : Bool => Measure.dirac x) (fun _ _ => True) 1 0 ∧
    ¬ ApproxDP (fun x : Bool => Measure.dirac x) (fun _ _ => True) 0 0 := by
  constructor
  · intro x y _
    simp [renyiDiv]
  · exact deterministic_not_approxDP (f := id) (x := true) (y := false)
      (Adj := fun _ _ => True) trivial (by decide) 0 zero_lt_one
```

This uses probability outputs, the discrete Boolean space and full symmetric adjacency. At order 1 the continuous extension is KL, infinite for these Diracs. [Mironov, §III, Definitions 3–4](https://arxiv.org/pdf/1702.07476#page=3) uses orders above 1 and discusses the endpoint. I separately proved in Lean that the same ordered pair has divergence ⊤ for every r > 1. The absolute continuity and infinite moment guards work. `ZCDP` explicitly restricts orders and escapes this bug.

**Fix** — Put `1 < r ∧ …` in `RDP` or use an order subtype consistently in both divergence functions and RDP. An implication would still certify invalid orders. Carry the proof through `RDP.mono` and `zcdp_iff_forall_rdp`. If supporting order 1, use Mathlib KL and test singular and equal measures. Retain the Boolean example as a negative regression.

## P1 — Domain and verification gaps

### Singular finite distributions can have negative KL

**DPTheory/Information.lean:619–633, 635–671, 696–699, 739–742, 844–846, 868–871**.

Lean sets real division by zero and `Real.log 0` to zero. Consequently these finite probability examples compiled after the import above.

```lean
noncomputable def p (x : Bool) : ℝ := if x then 1 else 0
noncomputable def q (x : Bool) : ℝ := if x then 0 else 1
example : klDivFin p q = 0 ∧ chiSqFin p q = 1 ∧ hellingerSqFin p q = 1 ∧ tvFin p q = 1 := by
  norm_num [klDivFin, chiSqFin, hellingerSqFin, tvFin, p, q]
example : klDivFin (fun _ : Bool => 1/2) q < 0 := by
  norm_num [klDivFin, q]
  exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))
```

Both KL and χ² should be infinite in both examples. The second raw KL equals −log(2)/2. The first would violate both finite Pinsker and TV² ≤ χ²/4 if their support hypotheses were removed. The actual lemmas require q strictly positive throughout. This also excludes harmless shared zeros. A zero numerator with positive denominator is fine.

**Fix** — Expose PMF versions returning ℝ≥0∞, branch to ⊤ on any q = 0 < p, and prove agreement with the real sums under support inclusion. Keep the real sums as explicitly documented auxiliary formulas. Restrict to the support of q to reuse the existing proofs. Bridge finite KL to Mathlib `klDiv` and finite TV to `tvProb`. Never use an unconditional conversion through `⊤.toReal`.

### Raw measures and real budgets admit misleading certificates

**DPTheory/Defs.lean:169–194, 357–376, 574–583, 681–694**, **DPTheory/Composition.lean:616–629**.

* A zero measure family satisfies pure and approximate event bounds. Scaling opposite Diracs by c ∈ (0,1) gives (0,c)-DP even though normalization perfectly reveals the input. The inequalities are useful for arbitrary measures, but do not establish that the outputs are laws.
* For an infinite point mass at each input, every bounded measurable test integrates to zero under Lean's Bochner convention. A nonzero value at the atom makes the integral nonintegrable, and a zero value makes the test zero almost everywhere. Thus T = 1 on [0,1] even for distinct atoms. This passes `FDP` with f(t) = 1−t. The two equivalence theorems require probabilities and are protected.
* Even for valid orders, scaling affects Rényi certificates. Take P = (3/4,1/4), Q its reversal and multiply both by c = 3⁻¹⁰. In either direction the moment is at most c·3ʳ. For 1 < r ≤ 10 the clipped divergence is zero. For r > 10 it is at most r·log(3)/9. This yields raw zCDP at ρ = log(3)/9. After normalization D₂ = log(7/3) > 2ρ. This is a finite-measure calculation independent of any infinite-integral convention.
* `ENNReal.ofReal` clips negative δ, RDP ε and ρ. Lean accepted a constant probability Dirac at (0,−1), whereas the literal real inequality fails on ∅. `PureDP.approxDP` accepts arbitrary δ. The parallel approximate docstring mentions δ ≥ 0 without requiring it. Pure DP uses exp ε, so a negative ε fails on the full space for probability outputs with an edge. At δ ≥ 1 approximate privacy is automatically true for probability outputs, as expected.

**Fix** — Keep the general event inequalities as low-level lemmas. Provide public predicates over probability-valued mechanisms with nonnegative budgets and a separate δ < 1 requirement for results needing nontrivial privacy. Require valid tradeoff curves when claiming the full f-DP definition. A kernel or explicit measurability proof is needed when integrating over random datasets. The pointwise event statements need no input σ-algebra.

### Axiom audit omits 34 public lemmas and does not enforce the allowlist

**DPTheory/Audit.lean:7–18, 18–36, 39–66, 69–85, 88–106**, **DPTheory.lean:7–10**, **lakefile.toml:1–3**.

Lean and Mathlib v4.37.0. Ran `lake build` (6,703 jobs) followed by `lake env lean DPTheory/Audit.lean`. Both exited 0. I stopped a concurrent replay under memory pressure, then ran `lake env leanchecker -v DPTheory.<module>` sequentially for Defs, Composition, Mechanisms and Information. All four passed. This replays project declarations with Lean’s own kernel against their imports. It does not independently reverify Mathlib or the compiler. All 83 printed results used exactly propext, Classical.choice and Quot.sound. The root does not import the audit. Printing a dependency does not fail a build on an unexpected axiom.

I independently enumerated explicit public theorem and lemma declarations, generated fresh fully qualified `#print axioms` commands under /tmp, and ran them against `import DPTheory`. All 82 declarations spelled `theorem` are covered, plus one of 35 public declarations spelled `lemma`. Both keywords produce theorems. Four private helper lemmas and generated recursors are outside this count. I checked the Gaussian probability instance separately. It uses the allowed triple and is also absent from the audit (DPTheory/Mechanisms.lean:725).

| Source | Covered | Omitted public declarations by line |
|---|---:|---|
| DPTheory/Defs.lean | 19/33 | 53 HammingDist_self, 56 HammingDist_comm, 59 HammingDist_triangle, 64 HammingDist_eq_zero, 71 hammingAdj_refl, 74 hammingAdj_symm, 77 hammingAdj_update, 92 AdjChain.single, 96 AdjChain.trans, 105 AdjChain.mono, 115 AdjChain.symm, 191 approxDP_toReal, 585 renyiDiv_of_ac, 616 lintegral_pmf_toMeasure |
| DPTheory/Composition.lean | 28/28 | None |
| DPTheory/Mechanisms.lean | 17/27 | 95 rrBoolPMF_apply, 202 rrFinPMF_apply, 371 expPartition_pos, 386 boltzmannPMF_apply, 580 discLapWeight_nonneg, 588 hasSum_discLapWeight, 642 discLapPMF_apply, 651 discLapMech_apply, 731 gaussianReal_absolutelyContinuous, 748 gaussianReal_rnDeriv_gaussianReal |
| DPTheory/Information.lean | 19/29 | 191 tvProb_nonneg, 194 tvProb_comm, 198 tvProb_self, 201 tvProb_triangle, 206 tvProb_le_one, 289 three_mul_sq_le_klFun, 635 chiSqFin_nonneg, 638 hellingerSqFin_nonneg, 641 tvFin_nonneg, 645 klDivFin_eq_sum_klFun |

Of 117 results, 113 used the triple. AdjChain.single used none and AdjChain.trans, mono and symm used only propext. No forbidden dependency. Scanned the root and all five module sources for `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern` and `partial`. Only audit prose and print commands matched. No custom elaboration or trust override surfaced.

**Fix** — Add the missing entries and run an explicit CI gate over project-owned public proof declarations using `Lean.collectAxioms`. Fail on any name outside the allowlist or missing coverage. Accept proper subsets. Run the audit after the library build.

## Mathematical checks that survived counterexamples

### Definitions and testing

* **DPTheory/Defs.lean:45–159** — Hamming distance counts unequal coordinates on fixed-size indexed data. Adjacency permits self-loops and one substitution. The induction fixes one unequal coordinate, erases exactly one index and pads equality with loops. For n = 0 only equality remains. AdjChain has exactly k directed steps. Padding requires reflexivity and reversal requires symmetry. The converse Hamming bound follows by triangle inequality. No insertion or deletion model is implicit.
* **DPTheory/Defs.lean:171–179, 212–305, 317–347** — Ordered event inequalities are correct. Pure PMF equivalence uses measurable singletons. An empty relation is vacuous, a directed relation supplies one direction only, and the trivial σ-algebra cannot distinguish Boolean Diracs. These are choices of model. Use symmetric adjacency and a separating output space for release claims. Layer cake charges δ once over thresholds in (0,1] and allows unbounded nonnegative functions only in the pure version.
* **DPTheory/Defs.lean:357–376, 378–459, 461–563** — With P = M y and Q = M x, tests minimize 1−E_Q φ subject to E_P φ ≤ t. The zero test ensures nonemptiness, bounded tests under probabilities are integrable, and indicator tests recover the event at t = P(E). Thus `approxDP_iff_fdp` is the directed lower bound. Applying reverse privacy to 1−φ gives 1−E_Q φ ≥ exp(−ε)(1−δ−t). Together with zero and 1−δ−exp(ε)t this matches [Dong–Roth–Su, equation (5) and Proposition 2.5](https://arxiv.org/pdf/1905.02383#page=9) in `approxDP_iff_sym_fdp`. Symmetry matters. For Q a point mass and P uniform on two points, Q ≤ 2P but T(P,Q)(1/2) = 0, below the symmetric 1/4 at ε = log 2 and δ = 0. No reversed sign or accidental symmetry. The generic predicate accepts arbitrary functions, including trivially weak negative bounds.
* **DPTheory/Defs.lean:577–613, 632–679** — For probability laws and r > 1, Jensen gives moment ≥ 1 under absolute continuity. The PMF test rejects positive p on zero q before dividing. Shared zeros contribute zero. The discrete bridge proves the density identity and handles failed domination separately.

### Composition

**DPTheory/Composition.lean:295–299, 332–369, 396–433**. The adaptive statements hold with their printed hypotheses.

| Joint / marginal lines | Check |
|---|---|
| 332–337 / 396–402 | Probability first stage, Markov kernel or measurable probability family per dataset, nonnegative δ values, second-stage DP for every fixed history b. This includes unreachable histories and is stronger than an on-path claim. It permits dependence on b and x. |
| 338–345 / 403–410 | Expand the event probability. The joint event has measurable sections S_b and measurable section probabilities by the kernel lemma. Bind uses the same fixed event for all b. Set u = min(fx, exp(ε₂)fy). |
| 346–352 / 411–416 | 0 ≤ u ≤ fx ≤ 1 and fx ≤ u + δ₂ by second-stage privacy, with the same b in both laws. No common exceptional set is needed. |
| 353–358 / 417–422 | Integrate against M₁ x. Unit mass gives exactly one δ₂. Apply first-stage layer cake to u to pay δ₁ once. |
| 359–369 / 423–433 | Bound u by exp(ε₂)fy under M₁ y. Pull out the constant, combine exponentials and use nonnegative δ values to combine the casts. No exponential multiplies either δ. |

For a genuine adaptive instance, use Boolean RR first, then RR on x XOR b. Each fixed b is an input relabeling, and the joint release includes b. Neither proof assumes independent outputs or privacy of the pair as a premise.

**DPTheory/Composition.lean:209–265, 562–614, 618–669**. Group slack starts at zero and satisfies dₖ₊₁ = exp(ε)dₖ + δ. The quotient is correct for ε ≠ 0, including k = 0. At ε = 0 use kδ. Both parallel proofs split off the changed coordinate by measurable equivalence and use equality of the remaining product. The unchanged branch uses ε ≥ 0 and covers m = 0. Pure allows σ-finite factors. Approximate needs the remaining probability mass bounded by one. Product independence matters since two uniform bit marginals (R, R XOR x) can jointly reveal x.

### Mechanisms

* **DPTheory/Mechanisms.lean:48–73, 83–126, 170–235** — The singleton containing f x has masses 1 and 0, defeating all finite ε and δ < 1 on a differing edge. The Boolean scratch witness realizes the premises. Write a = exp ε. RR weights are a for truth and 1 otherwise, normalized by a+1 or D = a+k−1. The output x attains ratio a on a distinct edge. k = 1 has no such edge and ε = 0 gives uniform output.
* **DPTheory/Mechanisms.lean:128–166, 237–305** — Signed debiasing gives second moment ((a+1)/(a−1))², hence variance 4a/(a−1)². The indicator estimator has variance D²p(1−p)/(a−1)² with p = a/D or 1/D. Numerators are a(k−1) and a+k−2. For k = 2 these are one quarter of signed variance. For k = 1 variance vanishes. All unbiasedness and variance claims exclude ε = 0.
* **DPTheory/Mechanisms.lean:367–405, 451–500, 503–555** — The positive finite partition includes a maximizing term. General score sensitivity pays exp(ε/2) twice for weight and inverse partition. The monotone disjunction is outside the output quantifier, so one ratio is at most one, allowing ε/Δ. Mixed-sign shifts do not qualify. Each bad output has mass at most exp(−εt/(2Δ)), so the cardinality multiplier and weak tail event are correct. For t ≤ 0 or ε = 0 the bound can be trivial.
* **DPTheory/Mechanisms.lean:575–649, 651–714** — With s = exp(−ε/Δ), the sum of s^|k| is (1+s)/(1−s). The reciprocal normalizer, shift k−q(x), integer sensitivity and positive rate are correct. Reverse triangle bounds the log ratio by ε.
* **DPTheory/Mechanisms.lean:720–768, 774–827, 829–863** — Mathlib confirms v is variance in `.lake/packages/mathlib/Mathlib/Probability/Distributions/Gaussian/Real.lean:544–573`. Positive densities justify the RN ratio for v ≠ 0. Completing the square gives mean rμ₁+(1−r)μ₂ and log moment r(r−1)(μ₁−μ₂)²/(2v). Hence Dᵣ = r(μ₁−μ₂)²/(2v). Both v ≥ Δ²/(2ρ) and equality calibration are correct. The latter requires Δ,ρ > 0. No claim covers distinct means with zero variance.

### Information theory

* **DPTheory/Information.lean:61–176** — Chains go from each packed dataset to the common center. Disjointness bounds the center sum by one, so only center normalization is needed. Approximate privacy charges one group slack per index, giving N(1−β−δₖ) ≤ exp(kε). Empty packing, β ≥ 1 or δₖ ≥ 1−β can give no information. For N = 2, k = 1 and β = δ = 0, the bound forces ε ≥ log 2.
* **DPTheory/Information.lean:186–285, 289–290, 390–497, 502–521, 526–609** — Half the variation norm gives event TV. The elementary inequality integrates with mean density one, giving 2 TV² ≤ KL in nats. Infinite KL is handled before conversion to real. Le Cam sums errors for E accepting H₀, hence 1−TV with no extra half. Equal priors would halve both sides. Pure DP gives domination, absolute continuity and density t ≤ exp ε. Integrating klFun(t) ≤ εt + 1−t gives KL ≤ ε, including t = 0. Integrability is established.
* **DPTheory/Information.lean:645–924** — The KL rewrite cancels equal total masses. The linear and logarithmic upper bounds use ∑p²/q = 1+χ² and handle p = 0. With H² = half the squared root difference sum, 2H² ≤ KL, H² ≤ TV, TV² ≤ 2H², TV² ≤ χ²/4 and 2TV² ≤ KL all have consistent factors. Hellinger versus TV allows shared or singular zeros. Weighted Cauchy–Schwarz for χ² only needs positive normalized q. The missing p assumptions there are legitimate.

## P2 — Documentation and paper-facing API

* **DPTheory/Defs.lean:25–26, 212, 286 and DPTheory/Composition.lean:21–33, 134–176, 458–518, 530–555** — Replace nonexistent lifting names with the actual lemmas. Supply standalone PMF.map wrappers and ApproxDP.parallel_prod or narrow the overview. The discrete adaptive wrappers cover pure joint and approximate marginal only. Add the complementary pair using a shared PMF-to-measure bind identity. Describe composition and utility as upper bounds. Constant mechanisms show why “exact” need not mean optimal.
* **DP PAC packing and matroids — DPTheory/Information.lean:96–107, 163–176 and DPTheory/Defs.lean:88–124**. Add disjointness from separation > 2r, a positive-slack logarithmic corollary, a sampling-to-deterministic-witness lemma preserving the radius, and exchange-chain bounds for bases. A basis swap changes two incidence bits.
* **Boolean-cube Parseval — DPTheory/Mechanisms.lean:128–154 and DPTheory/Information.lean:619–633**. Connect uniform cube expectation to normalized sums, prove Walsh orthogonality and Parseval, and identify χ² against uniform with the nonconstant Fourier energy of the likelihood ratio.
* **Shuffle DP — DPTheory/Composition.lean:148–176, 618–669**. Add a uniform-permutation kernel, permutation invariance, histogram pushforward and a finite hockey-stick positive-part sum characterization. Post-processing alone gives no amplification.
* **Interactive LDP — DPTheory/Composition.lean:332–369, 396–433, 495–518**. Add finite-round transcript recursion, a history-indexed kernel interface and per-user budget accounting. Preserve prior outputs when the adversary sees them.
* **2P-CDP — DPTheory/Defs.lean:171–179, 375–376 and DPTheory/Composition.lean:106–131**. Specify each party’s view including coins, own input and transcript, plus adjacency fixing that input. For computational guarantees quantify over efficient observers with auxiliary input and negligible slack.
* **Computational f-DP — DPTheory/Defs.lean:360–376, 444–464**. Parameterize admissible test families by security parameter and prove closure under efficient post-processing. State the quantifier order for negligible error explicitly. Pointwise infima over all measurable tests cannot represent this restriction.

## Release criteria

Enforce the order domain, protect the probability and support boundaries, and automate complete axiom coverage. Re-run the Boolean witnesses, singular support cases, the library build and the allowlist gate. The P2 extensions can be staged by paper.

