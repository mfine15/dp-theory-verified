# Paper 16 · Hostile Round 1 Lean 4 audit

**MAJOR REVISION — 0 P0, 3 P1, 4 P2.** The scalar conditional-CMI frontier and the group results have substantial, non-vacuous proofs. The polynomial sparse-PCA privacy certificate concerns a sampling law that can repeat indices. The conditional converse drops the paper's vector conclusion from its public statement, and the capped asymptotics are only partially covered.

P0 denotes a trust failure or a fatal counterexample to a central formal claim. P1 denotes material divergence from a claimed paper result. P2 denotes a narrower statement, a risk of misuse or documentation/test defect that leaves the main mathematical result intact. Counts are by numbered finding. The coverage and witness tables supply supporting evidence.

Reviewed 2026-12-16. L references [Paper16_Waterfilling.lean](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper16_Waterfilling.lean), T references [paper1_waterfilling_book.tex](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/paper1_waterfilling_book.tex), and Defs references [Defs.lean](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Defs.lean).

## Reproduction and integrity

* Ran the requested command from the project root with Lean 4.37.0, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d. **Exit 0, errors 0, warnings 0.** The [compiler transcript](/tmp/a16astra/compile) includes two informational ring_nf suggestions, 29 printed axiom reports and the built-in gate. No leanchecker run.
* Before SHA-256 `38544f783f44a8646e2601d44289c9a8d13395ddd6c85ff5b2ecda848937b8f2`
* After SHA-256 `38544f783f44a8646e2601d44289c9a8d13395ddd6c85ff5b2ecda848937b8f2`
* No existing Lean, Lake configuration or source files edited. All probe and build work was in /tmp/a16astra. The project deliverable is this report.

```bash
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper16_Waterfilling.lean
```

**Independent sweep.** I compiled a byte-identical copy as module Audit under /tmp, checked it with cmp and SHA-256, then imported the complete module including private declarations. I enumerated the serialized ModuleData.constants array, independent of the source gate's map₂ loop and its exceptions. Every name was inspected with Lean.collectAxioms, ConstantInfo kind and safety flags, Lean.isExtern and Lean.Compiler.getImplementedBy?. The [declaration ledger](/tmp/a16astra/list.tsv) contains name, kind, unsafe, partial, extern, implemented-by, forbidden dependencies and complete axiom set. Its SHA-256 is `476cec4e4602e58964c2a913ffbf31b4c4be9268370ca18d3da01feab59b11a6`. Module-local private names carry the temporary module prefix.

| Check | Independent result |
|---|---|
| Local kernel declarations | 976 distinct names = 814 theorems + 159 definitions + 1 inductive + 1 constructor + 1 recursor |
| Axiom sets | 14 empty, 275 propext only, 14 propext and Quot.sound, 673 all three including Classical.choice |
| Unsafe / partial / opaque / implemented_by / extern | 0 / 0 / 0 / 0 / 0, with no exemptions |
| Local axioms / forbidden transitive dependencies | 0 / 0, including no sorryAx |
| End of file | Last declarations end before #print axioms at L17503. The gate runs at L17534–17597. Only two newlines follow. Serialized count agrees with gate count. |

The [sweep output](/tmp/a16astra/Sweep.log) additionally lists ten code-generator names for unitScalarModel, insertBlock and insertAt. These are boxed, reduced-argument and closed-value symbols in extraConstNames, outside the kernel declarations. None is a declared unsafe or partial helper. Source inspection also found no trust bypass, native_decide, admission or post-gate command. This is a compilation and dependency audit using Lean's own APIs.

## Adversarial probes

All three final probe files compiled successfully with no warnings. The printed dependencies of the probe theorems stay within the same three axioms. The reproduction appendix includes their code so the report remains useful after temporary files expire.

| Probe | Outcome |
|---|---|
| repeatPositive | **Attack succeeds.** For arbitrary dimension, data, real tuning parameters, history and an index into that history, the actual next-step kernel gives that previous choice positive singleton mass. |
| zeroPass / zeroFail | **Raw definitions accept the attack.** Zero weighted risk and CMI feasibility even at a negative budget. IsMarkovKernel is impossible for this kernel, so the converse cannot be invoked. |
| endpoint | **Domain attack contained.** In the unit model the floor maps to a=1, both costs return zero, and 1 is outside the exact feasible interval. |
| fisherL2 | **Admissibility verified.** Every legal Fisher allocation gives a square-integrable estimator on its joint law. This closes the missing membership check externally. |
| hitPilot / pilotBound | **Active branch reachable.** d=1, n=20000, τ²=4, λ=w=1, B=2, both β values 1/4, ρ=8L_clip. Effective budget 1, one active wide mode and eight bins. Both thresholds hold and the full active risk inequality compiles. This deliberately large budget tests consistency, not utility tightness. |

## Findings

### P1-1 — Theorem 4(2a) certifies a different sampling law

The paper requires **k distinct coordinates** (T1232–1240). At L16121–16127 the step kernel keeps all d candidates and gives a previously drawn index score zero. Its unnormalized weight is exp(0) = 1. The denominator is a finite sum of strictly positive weights. At L16174–16180 each new index is appended without rejection. For zero data all rounds are uniform, so even with unused coordinates available the probability of a repeat on draw two is 1/d. This also happens with positive probability on arbitrary data. The discrepancy survives in the supported regime k = 2 and arbitrarily large d.

L16335 certifies the privacy of this tuple and its noisy symmetrized matrix. Repeated entries duplicate coordinates, so the restricted identity covariance used at T1248 no longer follows. The privacy proof for this variant remains meaningful. It cannot certify the paper's distinct-support mechanism by an appeal to deterministic post-processing of that tuple. This matters independently of the excluded utility analysis and directly contradicts the scope assurance at L112–116.

**Repair.** Require k ≤ d. At draw r < k use the nonempty complement of the history as the Gibbs outcome type, push the draw back into Fin d, and prove injectivity almost surely by induction. Use the same history on both inputs in each adaptive privacy comparison. Add a two-round test with positive probability of *every* legal second index and zero probability for the first index. Alternatively label this variant explicitly and remove the claim of paper-equivalent polynomial mechanism privacy.

### P1-2 — Theorem 1(1) loses the distortion-vector converse

T200–211 requires strict coordinate floors and a nonlinear sum bound on the clipped risks of the **supplied estimator**. The docstring at L6366–6372 lists three results. Only the scalar inequality on weighted risk appears after the colon at L6380. The proof really does work with the posterior mean. It establishes coordinate bounds at L6410ff and a budget at L6974ff for its own allocation, then uses KKT to discard that information. The statement of L7005 repeats only the scalar lower bound. Corollary 1's strict floor at L9737 requires zCDP, which is stronger than the hypothesis at issue.

A fixed weighted comparison alone cannot test the vector budget. For example take two unit modes, n = 1, ρ = 1/2, w = (1,100), risks (0.51,1). The corresponding first allocation is 49/51, with cost log(51/2)/2 > 1/2. Yet the weighted risk 100.51 exceeds the feasible value 1 + 100·(2/3) from allocating (0,1/2). This is a separation of conditions, not a purported counterexample mechanism.

**Repair.** Export the posterior bounds before the final KKT step. Transfer them using posterior risk ≤ min(r,τ²), antitonicity of the effective size in positive risk, and monotonicity of φ on [0,n). Return the strict floor, domain membership and sum bound on the actual estimator. Derive the existing scalar theorem as a corollary.

### P1-3 — Capped scaling and permanent flattening are overstated

T1176–1189 and T1334–1373 give capped rates across regimes. L95–102 and L119–124 suggest all core rates are covered. The accurate local restriction in L16769–16780 is absent from that summary.

* L16612 proves a useful finite-d two-sided non-private rate under d ≥ n^(1/β). There is no infinite-dimensional model here.
* L16775 requires 2 ≤ t* ≤ n^(1/β). It omits both the prior cap and the large-budget floor regime. At β = 2, n = 16, d = 4, ρ = 1, t* = 8 > 4. At ρ = 1/1024, t*³ = 1/2 < 8. Both are legal paper instances. Even the fixed-positive-budget asymptotic eventually leaves this theorem's range since 2/(β+1) > 1/β. The definition of powerLawZeta at L16444 is unused downstream.
* L17002 constructs one positive cutoff allocation and gives a CMI upper bound on its risk. For retained modes substitution into L4036 yields exactly the common variance. The k = 0 cap, optimization over cutoffs, and matching lower bound are absent. The geometric-mean equality (L16567) and exponent comparisons (L16599) involve only real arithmetic. Neither constrains an estimator. A slower upper bound alone cannot prove permanent flattening. The strict isotropic calibration at T1373 is also absent.

**Repair.** Complete the outer regimes, define the isotropic class and prove a uniform lower bound including discarded tails and the k > d/2 case. Otherwise describe precisely the finite-d intermediate regime, positive-cutoff upper bound and algebraic lemmas, and list the missing results in the exclusions.

### P2-1 — The infimum statement omits admissibility of its attainer

L7005–7016 uses a lower bound plus equality formulation, which is sufficient in principle. Its first half requires coordinate MemLp 2, while its second half supplies CMI and equality alone. A real Bochner integral defaults to zero on nonintegrable functions. Thus the missing membership deserves an explicit check. Here each attained coordinate MSE at L4105 is strictly positive by the model assumptions, forcing integrability of the squared error. The error plus the parameter (L5609) is in L². Add this lemma to the admissibility conjunction. No change of optimum is indicated. The objective is a Bayes infimum for a fixed prior. The header's “minimax” wording has no corresponding supremum.

### P2-2 — Harmonic collapse covers the spectral representation only

L15901 and L15977 prove a lower bound for positive variance and a feasible calibration, with the correct harmonic mean and constants. T1104–1111 also quantifies over U in O(d). L140 has a diagonal model only. There is no pushforward by U, CMI invariance under the coordinate changes, or formal derivation of the claimed power-law blowup. The mathematical coordinate reduction is natural here. State it as external, or formalize it. Also clarify that the degenerate η² = 0 case is outside the lower-bound binder.

### P2-3 — Witness and control descriptions exceed their propositions

The universal results are generally stronger than their tests. L103–105 and L17207 overstate direct witness coverage. The most serious examples are a tuning witness that projects out only the interval for γ and a polynomial estimator witness whose conclusion allows every private mechanism of the right output type. See the inventory below. Retain the actual construction and substantive inequalities in each test, or narrow the descriptions.

### P2-4 — Unguarded primitives admit meaningless inputs

The bare predicate at L1993 accepts a zero kernel and clamps negative budgets to zero. The raw risk at L1937–1947 then vanishes. At the exact posterior floor the effective size equals n, but total real division makes φ and the group cost zero there. These are hazards for reuse. They do **not** refute a headline theorem. The conditional converse requires a Markov kernel, positive budget and L². Exact allocation theorems use the half-open interval. L8502 treats infinite group CMI trivially and derives strictness in the finite branch (L8532, L8564, L8706, L9150ff). L9737 exports strictness for zCDP. Prefer a bundled admissibility predicate or document the guards next to the definitions, and expose finite-CMI strictness independently.

## Result-by-result cross-check

The following assessments refer to the declarations themselves. Where a proof establishes an intermediate fact only locally, I do not count it as a separate exported theorem.

| Paper and Lean anchors | Assessment |
|---|---|
| Model T78–142, L140–250, L1820–1947 | Positive dimension, sample size, variances, precisions and weights. Product priors, independent Gaussian rows and a dataset-only kernel give the intended Markov law. The loss is the actual weighted sum of integrals. |
| Information T128–142, L1402, L1976–2039, L7148 | The independent comparison law redraws Z given Y and runs the same kernel on the redraw. LOO conditions on the parameter and other records. Group CMI marginalizes the parameter first and disintegrates the complementary split. The average uses powersetCard and the binomial denominator. The ENNReal KL preserves infinity. See P2-4. |
| Lemma 1(i) T144–151, L322, L670–703, L848 | lemma1_zcdp_group_renyi works for Hamming distance ≤ k and every order r > 1, with r k²ρ. lemma1_zcdp_group_kl removes r. The imported HammingAdj includes equality, harmless for probability laws. ProbZCDP explicitly demands probability outputs and a nonnegative budget (Defs L78 and L1113–1122). |
| Lemma 1(ii) L2042, L2063, L2081 | lemma1_zcdp_cond_cmi, lemma1_zcdp_avg_cond_cmi and lemma1_zcdp_group_cmi prove the individual, summed and per-subset bounds. The latter is stronger than the average. Markov and CountableOrCountablyGenerated hypotheses are explicit. Standard Euclidean outputs qualify. |
| Lemma 1(iii) L1007–1029, L1345 | lemma1_zcdp_adaptive_comp keeps the transcript and requires uniform second-stage privacy at each fixed first answer. It adds budgets under the stated measurability condition. gaussianVecMech_probZCDP uses positive coordinate variances and the summed squared-shift cost divided by twice each variance. The hypothesis is sensitivity, not the desired privacy conclusion. |
| Theorem 1(2) T212–240, L2114–2315, L2338–2373, L2437, L2648, L2788–2900 | Correct inactive cutoff, quadratic root, active square-root identity and strict subgradient argument. theorem1_water_level_exists_unique restricts ν to the open interval and exhausts ρ. theorem1_kkt_strict_optimal compares every distinct feasible vector. The frontier is evaluated at the constructed optimizer. |
| Theorem 1(3–4) T241–276, L2925–3147, L3268, L4036–4108, L4494, L4748 | theorem1_linear_relaxation_sandwich retains the additive floor and factor 2. theorem1_factor_two_tight proves the scalar limit at 1/(2n). The linear problem permits saturation. Fisher zero modes are deterministic, active modes add the specified variance to the mean and then shrink. theorem1_attainability_mse and theorem1_attainability_cmi treat every legal allocation and every record. theorem1_attainability_exactFrontier specializes to the optimum. |
| Theorem 1(1) and infimum L5588–5744, L6221, L6373, L7005 | Actual disintegration, posterior orthogonality and KL lower bounds, with no assumed converse. theorem1_exact_converse and theorem1_exact_infimum support the scalar result subject to P1-2 and P2-1. |
| Theorem 2 T463–475, L7139–7151, L7960, L8502, L9180, L9647 | theorem2_group_cmi_converse uses the supplied risks and the b(1+bλvₙ₋ᵦ) multiplier. theorem2_group_cmi_attainability and theorem2_avg_group_cmi_attainability use one kernel independent of b and S. The first gives exact equality for every nonempty subset. |
| Corollary 1 T587–603, L9666, L9697, L9737, L9895 | corollary1_zcdp_group_hierarchy sandwiches the actual group average. corollary1_indirect_rd_floor returns strictness and the collapsed ≤ n²ρ inequality. The middle term is retained in the hierarchy at b=n as group CMI, with no separate ordinary-MI identification needed for the bound. corollary1_strictly_dominates_classical_rd requires a strict floor and at least one active mode, as needed to avoid equality at the prior. |
| Proposition 1 T611–624, L9947, L9973, L10121, L10200, L10330, L10361, L10404 | Real interval normalization linked to the natural formula, convexity, active strict convexity, and both endpoint inequalities. proposition1_F1_strictly_dominates_cond_cmi gives the strict comparison of costs. At n=1 convexity alone would be vacuous, but the strict cost comparison still has content. |
| Proposition 2 T652–665, L10678, L10797, L11402 | proposition2_symmetrized_kl_bound uses the standardized sample and actual product of marginals. proposition2_n1_strict_looseness defines the conditional mean by disintegration, proves h ∈ [0,1), the h⁴/32 penalty, root comparison and strict risk separation. Requires countably generated output and a measurable L² estimator. No assumption of the target gap. |
| Appendix A T806–811, T830–832, L11659, L11780–11795 | lemmaA1_weighted_chi2_tail uses genuine standard Gaussian product measure, positive total weight and t > 0. lemmaA2_gibbs_probZCDP uses finite nonempty discrete outputs and actual Boltzmann probabilities at η/n. Exact means the stated upper certificate, with no assertion of minimal privacy loss. |
| Theorem 3(1) T872–910, L12893–12923, L13374, L13837–13852, L14099 | theorem3_part1_probZCDP and theorem3_part1_risk_bound concern the same projected kernel. Correct ρ/(4L), radius, ideal size, active-only localization and tail coefficients. The probability and no-clipping hypotheses of the auxiliary three-event lemma are discharged in the application at L14255ff. Projection bounds the output, preventing infinite-MSE artifacts. |
| Theorem 3(2) T911–963, L14276–14325, L14558, L14597, L14674, L14984, L15520–15706 | theorem3_part2_probZCDP and theorem3_part2_risk_bound share the allocation at ρ/(8L). Skip retains it and uses full budget. Pilot uses all bins, variance 2k/ρ, then radius n√ρ/2. The threshold is exactly the disjunction with constants 79 and 40. The private active-branch lemma is actually invoked. locFrontier_scaling_le handles all c ≥ 1. |
| T964–972, L12254, L15712 | theorem3_part2_noncircular_tuning gives valid parameters and the complete excess inequality for every k ≤ KWide. Prior positivity follows from L228. The active set is a subset of the allocation-independent wide set by its filter. This is a composable tuning lemma. The sample threshold remains applicable to the risk theorem. |
| Theorem 4 T1101–1189, L15977–17002 | theorem4_harmonic_mean_collapse has the scope in P2-2. theorem4_sparsePCA_gibbs_probZCDP gives privacy for any finite nonempty embedding, including a net, with truncated squared projection and n√(2ρ). No net utility follows. theorem4_sparsePCA_poly_probZCDP uses the paper's split, temperatures, clipping, noise and symmetrization, subject to P1-1. The released pair precedes eigenvector post-processing. For theorem4_power_law_nonDP, theorem4_power_law_wf, theorem4_power_law_iso_upper, theorem4_power_law_geom_mean_identity and theorem4_power_law_exponent_flattening see P1-3. |

## Witness inventory

There are **eight** declarations prefixed witness_ in seven subject groups, plus five prefixed neg_ctrl_. These tests are evidence about particular inputs. They are separate from the universal proofs.

| Lines | What the positive test actually retains |
|---|---|
| 17211 | Unit clipped channel, probability privacy, average LOO and full-subset upper bound. No explicit multi-step Rényi test. |
| 17226 | Anisotropic 2D water-level uniqueness, sandwich endpoints and optimum attainment. No quantified infimum or competing allocation in this witness. |
| 17242 | Positive scalar Fisher equality and a zero estimator for the indirect floor. Its logarithmic left side is zero. No interior group size. |
| 17265 | Strict cost gap at a=1/2, root uniqueness and strict scalar floor comparison. The estimator is zero and n=1 has no interior endpoint test. |
| 17287 | Valid nonzero two-weight tail. Constant Gibbs score makes the output data-independent. |
| 17302 | Both privacy and risk bounds plus scaling. k=0 explicitly skips the pilot. With B=2 and β₀=1/4 the failure term alone is four times prior risk. |
| 17338 | Only 0 < γ ≤ 1 survives projection. No excess inequality in the statement. |
| 17351 | Feasible harmonic calibration, identical nonunit Gibbs candidates, existential private output at k=1, exponent inequality, selected rate lower bounds, and existential CMI feasibility. The latter admits the zero allocation. The existential private output admits a constant channel. The proof uses real constructions, but its final type forgets them. |

All five negative controls compile. L17399 rejects the zero law via probability mass. L17409 rejects the identity release by singularity at order two. At L17436 the unclipped unit Fisher release with a=1/2 fails for every finite budget via an unbounded shift. This does not prove that every possible alternative must use two stages. L17473 proves strict suboptimality of zero allocation in the anisotropic example. L17487 proves only exp(−1) < 1/2. The docstring's second comparison with the strengthened floor is absent from this last statement.

The exclusions at L107–125 correctly identify sparse-PCA utility, hardness and dense lower bounds, the strict water-filling logarithmic corollary, compute heuristic and numerical scripts. They need the qualifications in P1-1, P1-3 and P2-2. The finite-risk and transcript assumptions should also be visible in the summary.


## Reproduction appendix

The paths below are temporary. To reproduce, create a fresh temporary directory, copy the target verbatim into it as Audit.lean, compile with the project Lean environment and add that directory to LEAN_PATH. Save and run the three blocks separately. The sweep writes its ledger in /tmp/a16astra, so create that directory or change the output path if necessary.

```bash
p=$(mktemp -d)
cp DPTheory/Papers/Paper16_Waterfilling.lean "$p/Audit.lean"
lake env lean -R "$p" -o "$p/Audit.olean" "$p/Audit.lean"
export LEAN_PATH="$p:$(lake env printenv LEAN_PATH)"
lean "$p/Sweep.lean"
lean "$p/Probe.lean"
lean "$p/Active.lean"
```

<details>
<summary>Sweep · Lean source</summary>

[Sweep.lean](/tmp/a16astra/Sweep.lean) · [output](/tmp/a16astra/Sweep.log)

```lean
module
import all Audit
meta import Lean
meta import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let e ← getEnv
  let some idx := e.getModuleIdx? `Audit | throwError "absent"
  let md := e.header.moduleData[idx.toNat]!
  let mut rows : Array String := #[]
  for info in md.constants do
    let nm := info.name
    let ax ← liftCoreM (Lean.collectAxioms nm)
    let forbidden := ax.filter fun a => !#[`propext, `Classical.choice, `Quot.sound].contains a
    let kind := match info with
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
      | .quotInfo _ => "quotient"
    let impl := (Lean.Compiler.getImplementedBy? e nm).isSome
    rows := rows.push s!"{nm}\t{kind}\t{info.isUnsafe}\t{info.isPartial}\t{Lean.isExtern e nm}\t{impl}\t{forbidden}\t{ax}"
  IO.FS.writeFile "/tmp/a16astra/list.tsv" (String.intercalate "\n" rows.toList ++ "\n")
  logInfo m!"records={rows.size} extras={md.extraConstNames}"
```

</details>

<details>
<summary>Probe · Lean source</summary>

[Probe.lean](/tmp/a16astra/Probe.lean) · [output](/tmp/a16astra/Probe.log)

```lean
import Audit
open MeasureTheory ProbabilityTheory InformationTheory DPTheory DPTheory.Paper16
open DPTheory.Paper16.SpectralModel DPTheory.Paper16.CompiledWitnesses
open scoped ENNReal NNReal
theorem repeatPositive {d n k : ℕ} (hd : 0 < d) (B η : ℝ)
    (D : Fin n → Fin d → ℝ) (S : Fin k → Fin d) (i : Fin k) :
    0 < sparsePCAPeelStepKernel hd B η (D, S) {S i} := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  rw [sparsePCAPeelStepKernel_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  unfold gibbsPMF
  rw [boltzmannPMF_apply]
  exact ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) (expPartition_pos _ _ _))

abbrev Data1 := Fin 1 → Fin 1 → ℝ
theorem zeroPass (ρ : ℝ) :
    unitModel1D.InAvgCondCMI (0 : Kernel Data1 ℝ) ρ ∧
    unitModel1D.estimatorWeightedRisk (0 : Kernel Data1 ℝ) (fun _ _ => 0) = 0 := by
  simp [InAvgCondCMI, condLOOCMI, condMI, Kernel.comap_zero,
    estimatorWeightedRisk, estimatorCoordRisk, jointLaw]
theorem zeroFail : ¬ IsMarkovKernel (0 : Kernel Data1 ℝ) := by
  intro h
  have hh := h.isProbabilityMeasure (fun _ _ => 0)
  have := hh.measure_univ
  simp at this
theorem endpoint : phiCost 1 1 = 0 ∧ unitModel1D.groupCost 1 0 1 = 0 ∧
    unitModel1D.effSampleSize 0 (unitModel1D.postVar 1 0) = 1 ∧
    (1 : ℝ) ∉ Set.Ico (0 : ℝ) 1 := by
  norm_num [phiCost, groupCost, unitModel1D, postVar, effSampleSize]
theorem fisherL2 {d n : ℕ} (M : SpectralModel d n) (a : Fin d → ℝ)
    (ha : ∀ j, a j ∈ Set.Ico 0 (n : ℝ)) (j : Fin d) :
    MemLp (fun ω => M.fisherBayesEstimator a ω.2 j) 2 (M.jointLaw (M.fisherGaussianKernel a)) := by
  let K := M.fisherGaussianKernel a
  let e := fun ω : ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) × (Fin d → ℝ) =>
    M.fisherBayesEstimator a ω.2 j - ω.1.1 j
  have h : MemLp e 2 (M.jointLaw K) := by
    have hm : Measurable e := ((measurable_pi_apply j).comp
      ((M.measurable_fisherBayesEstimator a).comp measurable_snd)).sub
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
    by_contra hn
    have hz : M.estimatorCoordRisk K (M.fisherBayesEstimator a) j = 0 := integral_undef hn
    rw [M.theorem1_attainability_mse ha j] at hz
    have ht := M.htauSq j
    have hl := M.hlam j
    have h0 := (ha j).1
    exact (show 0 < M.coordRisk j (a j) from inv_pos.mpr
      (add_pos_of_pos_of_nonneg (inv_pos.mpr ht) (mul_nonneg hl.le h0))).ne' hz
  have hh := h.add (M.theta_memLp_and_sq K j).1
  simpa [e, Pi.add_def, K] using hh
#print axioms repeatPositive
#print axioms fisherL2
#print axioms zeroPass
#print axioms zeroFail
#print axioms endpoint
```

</details>

<details>
<summary>Active · Lean source</summary>

[Active.lean](/tmp/a16astra/Active.lean) · [output](/tmp/a16astra/Active.log)

```lean
import Audit
open DPTheory.Paper16 DPTheory.Paper16.SpectralModel
noncomputable def wide : SpectralModel 1 20000 where
  hd := le_rfl
  hn := by decide
  tauSq := fun _ => 4
  lam := fun _ => 1
  w := fun _ => 1
  htauSq := fun _ => by norm_num
  hlam := fun _ => zero_lt_one
  hw := fun _ => zero_lt_one
noncomputable def budget : ℝ := 8 * twoStageClipFactor 20000 (1/4)
lemma budget_ge : 1 ≤ budget := by
  unfold budget twoStageClipFactor
  nlinarith [Real.sqrt_nonneg (2 * Real.log (2 * (20000 : ℕ) / (1 / 4 : ℝ)))]
lemma hb : 0 < budget := zero_lt_one.trans_le budget_ge
lemma hp : (0 : ℝ) < 1 / 4 := by norm_num
lemma hs : (1 / 4 : ℝ) < 1 := by norm_num
lemma active : wide.wideActiveSet hb hp hs = Finset.univ := by
  have he : twoStageEffBudget 20000 budget (1/4) = 1 := div_self hb.ne'
  have hu := twoStageEffBudget_pos wide.n_pos hb hp hs
  have hz : wide.locWaterLevel _ hu = 0 := by
    rcases (Classical.choose_spec (wide.locWaterLevel_exists hu)).2.2 with h|h
    · have h := h.1
      rw [he] at h
      norm_num at h
    · exact h.2
  have hj := wide.locBudgetAt_zero
  simp [locBudgetAt] at hj
  ext j
  rw [Fin.eq_zero j]
  simp only [wideActiveSet, locOptAlloc, hz]
  norm_num [ show wide.lam 0 = 1 from rfl, show wide.tauSq 0 = 4 from rfl]
  rw [hj]; norm_num
lemma bins : wide.totalHistBins hb hp hs 2 = 8 := by
  have h : Real.sqrt 4 = 2 := by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  unfold totalHistBins
  rw [active]
  norm_num [wideHalfBins, wide, h]
theorem hitPilot :
    (wide.wideActiveSet hb hp hs).card = 1 ∧
    79 * Real.log (4 * (wide.totalHistBins hb hp hs 2 : ℝ) / (1/4)) ≤ (20000 : ℕ) ∧
    40 * Real.sqrt (((wide.wideActiveSet hb hp hs).card : ℝ) / budget *
      Real.log (4 * (wide.totalHistBins hb hp hs 2 : ℝ) / (1/4))) ≤ (20000 : ℕ) := by
  have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 128 by norm_num)
  have hc : (wide.wideActiveSet hb hp hs).card = 1 := by rw [active]; simp
  rw [hc,bins]
  norm_num
  constructor
  · linarith
  · have hh : budget⁻¹ * Real.log 128 ≤ 127 := by
      rw [inv_mul_le_iff₀ hb]
      linarith [budget_ge]
    have hh' : Real.sqrt (budget⁻¹ * Real.log 128) ≤ 12 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    linarith
#print axioms hitPilot
open DPTheory.Paper16
theorem pilotBound :
    wide.estimatorWeightedRisk (wide.twoStageKernel hb hp hs 2) id ≤
    wide.locFrontier (twoStageEffBudget 20000 budget (1/4))
      (twoStageEffBudget_pos wide.n_pos hb hp hs) + wide.nonDPRisk +
    (4 * (2 : ℝ)^2 * ((2 * (1 : ℝ) * Real.exp (-(((2 : ℝ)-1)^2) / 2) + 1/4) + 1/4)
      + 8 * (2 * stdNormalPDF 2 + (1 - stdNormalCDF 2))) *
      ∑ j : Fin 1, wide.w j * wide.tauSq j := by
  have ht := wide.theorem3_part2_risk_bound hb hp (by norm_num) hp (by norm_num)
    (B := 2) le_rfl (Or.inr hitPilot.2)
  simp only [hitPilot.1, Nat.one_ne_zero, ↓reduceIte, Nat.cast_one] at ht
  exact ht
#print axioms pilotBound
```

</details>
