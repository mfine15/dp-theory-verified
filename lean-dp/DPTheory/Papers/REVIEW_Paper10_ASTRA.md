# Paper 10 · Independent Lean and source audit

**Verdict — MAJOR REVISION.** The finite-T two-dimensional barrier is genuine. The operative gap is between the paper-level claims and the Lean statements. In particular, two literal steps of the one-dimensional source argument have concrete counterexamples, and the general private optimizers are not established end to end.

| Priority | Result |
|---|---|
| P0 · Trust failure or vacuous central construction | None found |
| P1 · Material statement or coverage gap | Bounded-oracle restriction, mismatch of averaging conventions, adaptive composition, Proposition 4 scope, and incomplete algorithmic guarantees for Theorems 1 and 2 |
| P2 · Presentation or test weakness | Asymptotic interface, scope labels and degenerate witnesses |

Line references use L for [Paper10_NonSmoothSCO.lean](Paper10_NonSmoothSCO.lean) and TeX for [prob12_book.tex](../../sources/prob12_book.tex). Bare Lean line numbers also refer to the former. Audited SHA-256 digests follow in that order.

```text
1d85af4eed70a4c886f1c523fac1a63cb1fb46e13e32d48ece5dadf2fd330fd4
fbb839cd19f842f9a91ab72913802e2120ffc6d586e359cb9d8f4ed38c32158a
```

## Kernel and source hygiene

Lean 4.37.0, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d. From the project root, the requested command exited **0 with zero errors and zero warnings**.

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake env lean DPTheory/Papers/Paper10_NonSmoothSCO.lean
```

The output includes three informational ring_nf suggestions, 27 selected axiom printouts and the 381-declaration success line. The selected printouts alone would be insufficient. The source gate at L4807–4835 enumerates the local environment, allows compiler-specific suffixes for some flags, and checks for a nonempty inventory. It is the final command. A separate comment/string-stripped scan returned zero executable occurrences of sorry, admit, axiom, native_decide, unsafe, partial, opaque, implemented_by or extern. No local elaborator or tactic replacement was found.

For an independent check I copied the exact 4,836-line source to a temporary module, verified the prefix digest, and appended a second command. It recorded every local constant, including private and generated declarations, without exempting any suffix. I parsed the inventory after joining wrapped output, required 381 unique names and checked each axiom set against the whitelist.

| Exact transitive axiom set | Count |
|---|---:|
| Empty | 16 |
| propext | 94 |
| propext, Quot.sound | 1 |
| propext, Classical.choice, Quot.sound | 270 |
| **Total** | **381** |

There were no local axioms, opaque declarations, unsafe flags, implemented_by mappings or extern flags. The only partial flag was on **DPTheory.Paper10.sgd1dIter._unsafe_rec**, generated for the ordinary structurally recursive definition at L1674. No user-authored partial definition or invocation of this helper occurs. There were no declarations after the gate in the original file. This is a separate enumeration using Lean's collectAxioms with trusted imported axiom metadata. It is not a full replay of Mathlib. No project Lean, toolchain or Lake file was edited.

<details>
<summary>Independent inventory command appended only in the temporary copy</summary>

```lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let locals := env.constants.map₂.toList
  unless locals.length == 381 do throwError "bad count {locals.length}"
  for (n,i) in locals do
    let ax ← liftCoreM (Lean.collectAxioms n)
    let impl := Lean.Compiler.getImplementedBy? env n
    logInfo m!"ROW {n} | {ax} | {i.isUnsafe} {i.isPartial} {impl} {Lean.isExtern env n}"
    if i.isUnsafe || i.isPartial || impl.isSome || Lean.isExtern env n then
      logInfo m!"REVIEW {n} {impl}"
    match i with
    | .axiomInfo _ | .opaqueInfo _ => throwError "forbidden {n}"
    | _ => pure ()

```

</details>

## Privacy and zero-measure attacks

[Defs.lean](../Defs.lean) 217–229 and 1104–1114 define unbundled inequalities. The identically zero measure passes raw ApproxDP on every Bool pair at (0,0). It fails IsProbabilityMeasure. I traced normalization separately for each bridge.

| Declaration and line | Guard and effective conclusion |
|---|---|
| epsDeltaClose_of_renyiDiv_le 158, rdp_to_approxDP 278 | Both laws or every mechanism output must be probability measures. RDP supplies order > 1, γ ≥ 0 is explicit. δ > 0 admits trivial δ ≥ 1 uses, but also all meaningful small δ |
| zcdp_to_approxDP 286 | Same output guard, ρ > 0 and 0 < δ < 1 |
| gaussianMech_approxDP 323 | [Mechanisms.lean](../Mechanisms.lean) 1201–1206 gives gaussianReal and its probability instance. Positive sensitivity upper bound, nonzero variance, calibration and 0 < δ < 1/2 |
| poisson_subsampling_amplification_pair 423 | Both components guarded. Weights 1−q and q are nonnegative and total one. Both directed premises and conclusions are present |
| replacement_subsampling_amplification 551 | All three laws guarded. One directed comparison, with the reverse obtainable by swapping inputs |
| phasedSGD1d_slice_privacy 1791 | Actual Gaussian law at positive variance followed by measurable interval projection (1620). Raw zCDP and projected ApproxDP are distinct conclusions |
| disjoint_slices_parallel_approxDP 1839 | Every slice on every input is probability-valued. Finite product preserves normalization. Within-block injection and cross-block disjointness prevent duplicate use of a changed record |
| resque_mixture_amplification 3817 | All three laws guarded, 0 ≤ s ≤ 1/50. At s = 0 both equal the same probability law. Only the stated direction follows from the two premises |

**No zero-measure exploit in these theorems.** Arbitrary adjacency can be empty in generic conversions. The slice application uses actual Hamming adjacency. The parallel theorem assumes ε ≥ 0 but does not restrict δ. ENNReal.ofReal clamps negative δ to zero and δ ≥ 1 makes the event inequality trivial for probabilities. Use 0 ≤ δ < 1 in application-facing statements. None of these edge cases invalidates the small-budget results. The fixed product in Proposition 4 is treated separately below.

## P1 · Theorem 3(1) differs materially from the source

**P1.1 — The bounded oracle is essential.** TeX 523–532 and 616–631 say *any* subgradient selection under Lipschitzness on the interval. Lean 1313–1323 distinguishes relative and global subgradients correctly. Lines 1626–1632 require both norm bounds separately, and 1701, 1791 and 1892 require a uniformly bounded oracle. The global norm lemma at 1343 does not remove this extra condition for relative subgradients.

Take the constant zero loss on [0,1], L = 1, η = 1/10. Select −10 at 0 and zero elsewhere. These are valid relative supporting slopes. From 0 and 1/10 the projected updates are 1 and 1/10. Their distance 9/10 exceeds max(1/10, 2ηL) = 1/5. Even for ambient subgradients, the convex extension max(0,−10x) is constant on the interval and allows the same choices. The source needs a bounded oracle or a suitable global Lipschitz extension with subgradients taken from that extension. Lean proves the corrected bounded version. Labelling it the exact statement obscures a real counterexample to the literal source.

**P1.2 — There is a false step in the proposed online-to-batch bridge.** TeX 633–661 and Lean 1684–1686 average the updated iterates x₁,…,xₘ. The loss sum at 1892–1901 evaluates x₀,…,xₘ₋₁. Only the latter evaluation automatically has the fresh-sample independence needed for the usual regret argument. Lean 2000–2018 assumes inequalities for unrelated real sequences Fbar and Fw.

For a point-mass sample distribution, take f(x) = |x| on [−1,1], x₀ = u = 0, m = η = L = 1, and slope +1 at zero. This globally valid bounded oracle gives post-update average −1, hence excess 1. The source's claimed bound is 1/2. Pre-update regret is zero. This refutes the exact per-slice bridge even without randomness. It does not refute the asymptotic rate. Average pre-update iterates and reprove sensitivity for that average, or charge up to ηL² extra using Lipschitzness and the step length, then propagate the constants.

**P1.3 — Adaptive phases are missing.** At 1791–1833 the initial point is fixed. At 1839–1850 each mechanism receives only its own slice and the joint law is a product. In TeX 639–655 the next phase starts from the previous private output. For example, a second phase that copies the first noisy output has a diagonal joint law, generally different from a product. This is a distinction between joint distributions, not a privacy attack. Prove adaptive disjoint-block composition with measurable history-dependent transition kernels and instantiate it on the recursion. The same issue applies to TeX 1026–1036. The slice noise is also different. Lean uses 4ηL√log(2/δ)/ε versus 2ηL√(2 log(1.25/δ))/ε in TeX. The conservative calibration preserves the order. The floor sum at 1965 is genuine, but no theorem counts executed oracle calls and optimizes η for a final mechanism. Header 72–94 understates these omissions by singling out just the expectation identity.

## Theorem 3(2) · Genuine finite-horizon construction

**Pass on the mathematical core.** Compare TeX 534–547 and 663–760 with Lean 2165–2442 and 2532–3105.

- The space is EuclideanSpace over Fin 2 with the usual inner product. Coordinate zero is the first coordinate. The absolute inner-product loss, linear losses, global supporting inequalities, convexity and norm-based Lipschitz predicate have the intended meanings. The radial projection at 2203 is correct for the positive radius used here.
- The recursion starts at two zeros and then ±ηL e₁. The first slopes are proved separately at 2257–2271. Thereafter one shared direction is computed deterministically from the prior difference. The entire loss sequence is fixed by the public construction parameters before either run. Only the initial loss differs. No branch chooses a different hinge for each trajectory.
- The sign choice in orthDir makes its negative point weakly towards the first coordinate. The positive tilt gives opposite strict inner-product signs (3000–3014). Nonzero differences and unit directions are derived, not assumed in the main theorem. The updates subtract η times genuine opposite subgradients. The R/4 bounds imply that projection at R/2 is inactive, including at the largest allowed step size.
- The exact recurrence at 2430, norm estimates at 2607, angle reflection and cone bound at 2532 and 2709, and coordinate estimate at 2845 address cancellation in the average. The final norm is of the sum over 1 through T. Both finite inequalities, including the T = 1 endpoint, have the right factors. The T = 4 witness forces three shared hinges and positive divergence. No zero-step or assumed-divergence loophole was found.

**P2.1 — Export the exact scope.** The theorem packages an explicit trajectory and subgradient facts. It does not package two Hamming-adjacent loss arrays run through a generic projected solver, unit lengths as a separate output, or differentiability and uniqueness at the visited points. The signs and recurrence justify the intended construction. An explicit solver-equivalence corollary would make it easier to reuse. At 3110–3117 the conclusion is **1−ε**, stronger than the header's 1−2ε, using the construction with ε/2. The proof chooses max(1,⌈3/ε⌉), while the statement exposes only existence of a positive threshold. It restricts ε to (0,1/4]. TeX quantifies over all positive ε and specifies the threshold order. Export the explicit threshold and handle larger ε by weakening the small-ε result.

## P1 · Proposition 4 is narrower than advertised

**P1.4 — The fixed product result is substantive. The “completely proved” claim at 55–61 is inaccurate.** Lean 1107–1300 constructs P and Q as Gaussian laws with means 0 and 1 and variance σ², verifies normalization of μ, and proves a directed failure of EpsDeltaClose for μᵏ versus Pᵏ at k = ⌈1/q⌉. One direction suffices for a DP violation on an adjacent pair. The event is a measurable exceedance in at least one coordinate. The complement product and the union bound use actual probabilities. The ranges of q, ε, σ and δ match the fixed-product claim, including δ = 0.

TeX 1652–1662 and 1697–1707 also quantify over T ≥ k and claim hockey-stick divergence above 0.48. The Lean proof gets >0.595 and <0.13 (1197, 1276ff), hence a gap >0.465, enough for δ < 0.4. The paper uses >0.606 and <0.125. Lean exports only the failure below 0.4. No theorem projects a longer transcript to that prefix or realizes the pair as neighboring inputs of a specified mechanism. Add a measurable prefix map and prove the marginal identities, or assume these laws explicitly for an abstract transcript. Marginal sensitivity alone does not establish a product law. Strengthen the numerical argument separately or disclose the missing 0.48 result.

## P1 · End-to-end claims and the scope table

**P1.5 — Lemma 1 and Theorem 1 are components of proofs.** The header correctly disclaims advanced composition, some smoothing and optimization results, and the final expectation wrapper. Further gaps matter.

- **Lemma 1** (TeX 269–281, 772–977). Lean 378, 423, 551, 586 and 769 prove full-batch budget arithmetic, both directions for a mixture against its baseline, a directed replacement bound, and the two calibrations with the stated constants. No adaptive T-step vector mechanism has an ApproxDP conclusion. The scalar Gaussian theorem at 323 needs standard deviation at least 2Δ√log(2/δ)/ε. This does not certify the smaller DR14 threshold used at TeX 780–790 and in the part 1 arithmetic. Part 2 in TeX actually develops the forward add/remove moment estimate 16λq²/s², then uses symmetry and a weak triangle inequality to get the replacement constant 18. Header 49–53 conflates these stages and treats the omitted derivation as an external citation. The calibration proves the numerical implications conditional on the intended privacy accounting. It neither derives that bound nor composes the adaptive mechanism.
- **Theorem 1** (TeX 326–353, 979–1145). Lean 3150–3279 proves approximation transfer, containment, radius decay and scalar variance arithmetic under explicit premises. The variance lemma assumes the batch lower bounds and an upper envelope on noise. It does not derive these from both branches of the rounded schedule. The ERM stability theorem at 1479 is deterministic for supplied minimizers. Lines 3326, 3544 and 3637 telescope assumed phase bounds, derive a stopping inequality and sum an assumed geometric envelope. There is no Phased DP-AC-SA execution, proof of its private-proxy access model, adaptive privacy, or derivation of the three expected risk and query regimes.
- **Remark 1** (TeX 355ff). Lean 3740 compares just the second minimum in part 2 with KLL21. The additive min(n, ε²n²/d), strict comparisons and comparisons to Menart–Nikolov and Carmon et al. are absent. State the termwise inequality precisely.

**P1.6 — Theorem 2 and the boosted restarts are conditional arithmetic and geometry.** TeX 442–477 and 1147–1646 require a private algorithm with population risk and deterministic worst-case queries.

- **Lemma 2.** Lean 3817 and 3932 cover a directed small-mixture inequality given two directed closeness premises and the geometric sum. These do not derive the conditioning event, the pairwise premises, the dense regime or the privacy of Algorithms 2-reg and 3.
- **Lemma 3.** At 3959–3976 the vector sequence is independent of the scalar error inputs. The telescoping identity is exact. The weighted sum and the 14 and 16 bounds apply to expressions built from assumed errors. No random level law, expectation, bias relative to an optimizer, independent averaging variance identity, or per-draw privacy and cost is established. Even negative adjacent errors satisfy the one-sided premise. L3956–3958 also advertises a strict bound and bias bound. The actual last inequality is non-strict, necessarily so for zero errors at the allowed V₀ = 0. At 4043 the presampling count bound is conditional on pointwise inequalities. No abort rule or worst-case run cost is implemented.
- **Restarts.** Lines 4082, 4119, 4225 and 4295 genuinely prove confinement, quadratic agreement/convexity/Lipschitzness, radius contraction under a log threshold, and the majority selection result. The header's C¹ descriptor is not a differentiability theorem. At 4339 the failure union bound, final radius bound, good contribution and full risk decomposition are hypotheses on reals. The proof checks the consequences including 5184 + 5/8 < 5185. It does not derive conditional success, event propagation, good/bad expectations, or a link to the schedule and selected centers. The missing steps extend beyond the acknowledged concentration and seed coupling. State the scalar lemma as conditional, or relate these quantities to actual events, random variables and solver calls.
- **Theorem 2, Corollary 1, Remark 2.** At 4386 the cancellation holds under the stated κ bound. Lines 4400 and 4421 verify the ≤2n arithmetic outside the window. They confer no risk or DP guarantee. At 4461 the perfect-square schedule uses m+1 rounds and proves the two sums exactly. It does not derive the uniform-template lower bound or analyze a stochastic estimator. The source label is thm:resque, not thm:resque-tight.

## P2 · Section 6 controls and coverage

**P2.2 — Seven witnesses and three controls exist. “Every major theorem” at 4484 is too broad.**

| Lean line | What the witness exercises | Limitation |
|---|---|---|
| 4499 | T = 4, R = 16, L = η = 1, ε = 1/4. Last ≥ 3 and average ≥ 5/4 | A real, nontrivial instance |
| 4529 | q = 1/4, σ = 1/5, ε = 1, δ = 1/3 | Genuine four-coordinate violation |
| 4555 | Projected Gaussian slice and separate n = 16 query sum | Unit data and zero gradient. No distinct neighbors or sensitivity stress |
| 4576 | Both calibrations at T = 4, q = 1/10 | Budget checks alone |
| 4606 | Majority among 0, 1, 100 and a separate scalar risk instance | κ = 2 falls in the paper's immediate-return case. R_final = 400 cannot arise from the nontrivial schedule with L = λ = 1 and R₁ ≤ 1 |
| 4643 | Two n = 16 query comparisons | No optimizer |
| 4665 | Stopping and telescope for n = 12 | Zero risks and M_priv = 0 bypass the privacy cost |

The controls at 4691 and 4727 genuinely show two-step growth and the failure of a specific noiseless Bool query on adjacent singleton datasets. The latter does not generalize to constant queries. At 4754 the inequality compares a stipulated 1/κ penalty scenario against one fixed constant. It neither constructs a failing restart nor proves that unboosted runs incur that probability. Add a noisy Bool witness with distinct means, a nondegenerate schedule with κ > 864, and positive privacy and error terms. Either include explicit tests for the parallel, multilevel, schedule and 1D risk lemmas or narrow the coverage sentence.

## Disposition

Keep the finite-horizon zig-zag result and the probability-guarded bridges. Before presenting this as a formalization of the full paper, repair the 1D source assumptions and indexing, show the adaptive privacy argument, and close or explicitly delimit the missing parts of Proposition 4. For Theorems 1 and 2, distinguish each deterministic implication from a mechanism guarantee. A clearly scoped collection of component theorems would be valuable on its own. Deferred Lake wiring is outside this verdict.

## Reproducible probes

The following checks are outside the submitted module. For reproduction from the project root, copy the audited source to a temporary module and save the Lean block below as /tmp/pa10astra/Probes.lean. The independent enumeration block above can be appended to the temporary copy before compiling. No project edits are needed.

```bash
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p /tmp/pa10astra
cp DPTheory/Papers/Paper10_NonSmoothSCO.lean /tmp/pa10astra/Audited.lean
lake env lean -j3 -R /tmp/pa10astra -o /tmp/pa10astra/Audited.olean /tmp/pa10astra/Audited.lean
lake env bash -c 'LEAN_PATH="/tmp/pa10astra:$LEAN_PATH" lean -j1 /tmp/pa10astra/Probes.lean'
```

All 13 examples passed against the compiled temporary module. The adversarial instantiations with negative quantities demonstrate lack of probabilistic semantics in the scalar statements. They do not disprove the inequalities. The additional noisy Bool example pairs distinct query values with the actual privacy theorem, and κ = 1024 exercises the nontrivial radius schedule.

<details>
<summary>Lean probe source</summary>

```lean
import Audited
open MeasureTheory DPTheory DPTheory.Paper10
open scoped NNReal ENNReal

example : ApproxDP (fun _ : Bool => (0 : Measure ℝ)) (fun _ _ => True) 0 0 := by
  intro _ _ _ s _
  simp

example : ¬ IsProbabilityMeasure (0 : Measure ℝ) := by
  intro h
  have hh := h.measure_univ
  simp at hh

example (q : Bool → ℝ) (v : ℝ≥0) (b : Bool) :
    IsProbabilityMeasure ((gaussianMech q v b).map (DPTheory.Paper10.projIcc 0 1)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_projIcc 0 1).aemeasurable).mpr inferInstance

example (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (q : ℝ) (h : 0 ≤ q) (h' : q ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1-q) • P + ENNReal.ofReal q • Q) := by
  constructor
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) h]
  simp

-- A constant loss on [0,1] with valid relative subgradients.
example : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun _ => (0:ℝ)) ∧
    IsLipschitzOn (fun _ : ℝ => (0:ℝ)) (Set.Icc 0 1) 1 ∧
    IsSubgradientOn (fun _ : ℝ => (0:ℝ)) (Set.Icc 0 1) 0 (-10) ∧
    IsSubgradientOn (fun _ : ℝ => (0:ℝ)) (Set.Icc 0 1) (1/10) 0 ∧
    max |(0:ℝ)-1/10| (2*(1/10)*1) <
      |DPTheory.Paper10.projIcc 0 1 (0-1/10*(-10)) - DPTheory.Paper10.projIcc 0 1 (1/10-1/10*0)| := by
  refine ⟨convexOn_const _ (convex_Icc _ _), ?_, ?_, ?_, ?_⟩
  · intro x _ y _
    simp
  · intro y hy
    simp only [Real.inner_apply, sub_zero, zero_add]
    linarith [hy.1]
  · intro y _
    simp
  · norm_num [DPTheory.Paper10.projIcc, max_def, min_def]

noncomputable def signG (_ : Unit) (x : ℝ) : ℝ := if x < 0 then -1 else 1

example : (∀ x : ℝ, IsSubgradient (fun y : ℝ => |y|) x (signG () x) ∧ |signG () x| ≤ 1) ∧
    (0:ℝ)^2 / (2*1*1) + 1*1^2/2 <
      |sgd1dAvg (-1) 1 1 signG 0 (fun _ : Fin 1 => ())| - |(0:ℝ)| := by
  constructor
  · intro x
    unfold signG
    split_ifs with hx
    · refine ⟨?_, by norm_num⟩
      intro y
      simp only [Real.inner_apply, abs_of_neg hx]
      linarith [neg_le_abs y]
    · refine ⟨?_, by norm_num⟩
      intro y
      simp only [Real.inner_apply, abs_of_nonneg (le_of_not_gt hx)]
      linarith [le_abs_self y]
  · norm_num [sgd1dAvg, sgd1dIter, signG, DPTheory.Paper10.projIcc, max_def, min_def]

-- No link from errors to levels, even negative 'adjacent MSE' works.
example : (0:ℝ) + ∑ j ∈ Finset.Icc 1 (1:ℕ),
    ((1/(2:ℝ)^j) • ((2:ℝ)^j • (((j:ℝ)*1000) - (((j-1:ℕ):ℝ)*1000)))) = 1*1000 := by
  have h := multilevel_estimator_bounds (j_max := 1) (V₀ := 0) (by decide) le_rfl
    (fun j => (j:ℝ)*1000) (fun _ => 0) (by simp) (by simp) (fun _ => -1) (by norm_num)
  simpa only [Nat.cast_zero, Nat.cast_one, zero_mul] using h.1

example : (-1:ℝ) < 1 / (4 * (1:ℝ)^2) ∧
    (-9:ℝ) < 5185 * (1:ℝ)^2 / (1 * 1^2) := by
  exact boosted_restart_expected_excess_risk (k_sc := 1) (m_sc := 32)
    (n := 1) (κ := 1) (L := 1) (lam := 1) (R_final := -1) (p_fail := -1)
    (E_good := -6) (E_total := -9) (by decide) (by norm_num) (by norm_num)
    le_rfl le_rfl (by norm_num)
    (by norm_num; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- Test both updates as genuine SGD algebra.
example (L η τ : ℝ) (t : ℕ) :
    let p := zigzagPair L η τ (t+1)
    let u := zigzagDir L η τ (t+1)
    zigzagPair L η τ (t+2) = (p.1 - η • (L • u), p.2 - η • ((-L) • u)) := by
  simp only [zigzagPair, zigzagDir, zigzagDiff, smul_smul, smul_neg, neg_smul, sub_neg_eq_add]

-- Same nonconstant query as the noiseless control.
example :
    let g : Bool → ℝ → ℝ := fun b _ => if b then 0 else -1
    let q := fun S : Fin 1 → Bool => sgd1dAvg 0 1 1 g 0 S
    let σ := 4 * (1:ℝ) * 1 * Real.sqrt (Real.log (2/(1/10))) / 1
    q (fun _ => true) ≠ q (fun _ => false) ∧
      ApproxDP (fun S => (gaussianMech q ⟨σ^2, sq_nonneg σ⟩ S).map (DPTheory.Paper10.projIcc 0 1))
        HammingAdj 1 (1/10) := by
  intro g q σ
  constructor
  · norm_num [q, g, sgd1dAvg, sgd1dIter, DPTheory.Paper10.projIcc, max_def, min_def]
  · have h := phasedSGD1d_slice_privacy (Z := Bool) (a := 0) (b := 1) (η := 1) (L := 1)
      (ε := 1) (δ := 1/10) (m := 1) (x₀ := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun b x => if b then 0 else -x) g
      (by
        intro z x _ y _
        cases z <;> simp [g])
      (by intro z x _; cases z <;> norm_num [g]) (by norm_num)
    exact h.2

example : restartRadius 1 1 1024 1 4 < 864 * 1 / (1 * 1024) := by
  have h := restart_radius_schedule_bound (κ := 1024) (L := 1) (lam := 1) (R₁ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply h.2.2 4
  rw [show (1024:ℝ) = 2 ^ 10 by norm_num, Real.log_pow, div_le_iff₀ (Real.log_pos (by norm_num))]
  push_cast
  linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]

example (k : ℕ) (M : Fin k → Measure ℝ) [∀ j, IsProbabilityMeasure (M j)] :
    IsProbabilityMeasure (Measure.pi M) := by infer_instance

-- The strict "< 16 V₀" in the docstring fails at the allowed V₀ = 0.
example :
    let a := fun _ : ℕ => (0:ℝ)
    let e := (0:ℝ) / 2^1 + (2*a 0 + 2*(∑ j ∈ Finset.Icc 1 (1:ℕ), (2:ℝ)^j * a j)) / (1:ℝ)
    e ≤ 16 * 0 ∧ ¬ e < 16 * 0 := by
  intro a e
  constructor
  · have h := multilevel_estimator_bounds (j_max := 1) (V₀ := 0) (by decide)
      le_rfl a a (by simp [a]) (by simp [a]) a (by simp [a])
    simpa only [Nat.cast_one] using h.2.2.2
  · simp [e, a]

```

</details>
