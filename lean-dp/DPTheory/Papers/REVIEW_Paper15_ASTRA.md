# Paper 15 · Hostile Round 1 audit

**MAJOR REVISION — 0 P0, 6 P1, 4 P2.** The most consequential mismatch is in the support sampler. Even with two coordinates and two selections, the Lean sampler can select the same coordinate twice. The paper requires both coordinates. The privacy calculation for the implemented sampler survives, but it does not certify the paper's algorithm.

I count a P0 for a trust failure, false formal conclusion or fatal loophole in the stated privacy guarantee, a P1 for a mechanism mismatch or missing central implication that affects the claimed coverage, and a P2 for narrower scope, documentation or regression-test issues. The ten numbered findings below are the complete count. Line references use L for `DPTheory/Papers/Paper15_SparsePCA.lean` and T for `sources/prob21_book.tex`. The standard for acceptance is correspondence to the supplied paper. Several results are good standalone lemmas.

## Findings and result-by-result review

### Section 2 · Privacy primitives and definitions

The guards in `DPTheory/Defs.lean` 242–249 and 1113–1122 require probability mass one at every input and nonnegative budgets. Hamming adjacency counts at most one differing row (Defs 59–79, T169). The Rényi definition (Defs 990–997) assigns infinity for failure of absolute continuity or infinite moment when the order exceeds one. The order guard excludes the dummy branch. There is no local weaker shadow definition. The vector geometry uses support cardinality, squared Euclidean norm and the projective sine on unit vectors. Symmetry, PSD, trace one and entrywise ℓ₁ bound all occur in `InKs` (L369–377).

* `laplaceMech_probPureDP` (L661–814) normalizes a continuous density with positive scale, proves the event inequality from sensitivity and Δ/ε ≤ b, and retains probability outputs. The two-sided tail is independently computed. A negative Δ cannot meet sensitivity on a reflexive nonempty input. The product Gaussian theorem (L1075–1115) requires positive variance and compares squared Euclidean sensitivity to 2ρ times variance.
* `ProbPureDP.toProbZCDP` (L1193) uses symmetric adjacency for both likelihood-ratio bounds and gives ε²/2. Hamming satisfies that requirement. `ProbZCDP.toProbApproxDP` (L1357) chooses order 1 + √(log(1/δ)/ρ), splits the likelihood-ratio tail and gives exactly the T180 conversion in its positive-ρ domain.
* `ProbPureDP.adaptive_parallel_pi` and `ProbApproxDP.adaptive_parallel_pi` (L1752,1842) genuinely use `DPTheory.adaptivePi` from Composition 700–711. The recursion appends the next output via kernel composition and measurable mapping. Every stage is Markov for every batch, and per-history raw DP is therefore guarded in effect. The neighboring pair must have all blocks equal or one adjacent block and all others equal. Prefix induction handles the differing round and later common kernels, paying δ once. The empty prefix has unit mass. These results match the abstract disjoint-batch principle (T179–183). The separate adaptive zCDP results concern discrete PMFs and a countable first stage, not unrestricted continuous adaptive composition.

**P2-1 · Budget boundaries.** The ρ = 0 endpoint of the zCDP conversion is missing. Approximate DP in the stack permits δ ≥ 1. At δ = 1 even a deterministic identity release passes. This is a true but uninformative bound, relevant to L4160 and m = n at L5490. The concrete Gaussian batch enforces 0 < δ < 1/2. State the restrictions in the coverage summary, add a zero-ρ lemma and specialize algorithm statements to meaningful parameter ranges. No zero-measure escape was found on inhabited domains.

### Section 3 · TruncSDP-Detect

* `mills_ratio_lower_bound` (L2085) proves aφ(a)/(1+a²) ≤ Q(a) by integrating a derivative and controlling the endpoint. The unused sign premise is harmless. `lemma_3_1_gauss_trunc` (L2148–2305, T258–265) uses the actual Gaussian of variance σ², scales by σ, proves integrability of the transformed loss by the second moment, splits the two tails and uses a = √B/σ ≥ 1. The bias bound and its θ/20 specialization (L2391) have the correct constants. No reliance on a default zero integral for divergent functions was evident.
* `truncSDP_s1_interior_counterexample` (L2430, T786–797) has two orthogonal rows scaled by √(2B). Half the identity is feasible and scores B versus B/2 for each vertex when B > 0. This is the unmodified quadratic example. To use it after radial clipping take R₀ ≥ √(2B). The actual `DetectSet` (L2786) branches to vertices at s = 1.
* `truncDetectStat_sensitivity` (L2820–2905) proves nonemptiness and boundedness before reasoning about the supremum. PSD and truncation bound each summand in [0,B], giving B/n in both directions. The supremum avoids a need for attainment in this proof. `thm_1_truncSDP_detect_probPureDP` (L2943–2986, T218–245) adds two B/(10n) solver errors, uses scale 6B/(5nε) and maps to the measurable ≥ threshold. The exact statistic satisfies the uniform solver premise. Privacy is meaningful even for arbitrary fixed radius or threshold. Existence of an efficient solver does not follow.

**P1-1 · Detection accuracy stops at scalar inequalities.** `thm_1_detection_margin_separation` (L3021–3040) assumes upper and lower bounds on unrelated real numbers and four perturbation bounds. They yield 1 + 17θ/40 and 1 + 11θ/20 on opposite sides of the threshold. Neither n nor B controls those numbers. One can set n = 1, B = 0, θ = 1 and the two exact scores to 1 and 2, although an actual zero-cap statistic would vanish. The privacy theorem excludes that cap. L3045 separately bounds a centered Laplace tail. Neither result defines the two data laws, connects the solver and translated noise to the decision under those laws, or proves the β error guarantee from T246–256, 371–429. The header does disclose concentration and runtime omissions. Even granting those estimates, the probability argument is missing. Add an event-level conditional theorem on the actual detector with explicit error budgets, sample-size implication and union bound. Distinguish real-arithmetic runtime in T248 from the separate bit-complexity issue.

### Section 4 · GSPPM and the two corollaries

`lemma_4_1_minkowski_swapping` (L3295, T485–495) genuinely proves both selected-mass inequalities and the complement bound at k = s. `IsTopK` requires exactly k indices and permits ties. The coordinatewise sum of absolute errors ≤ τ follows from the paper's sum of suprema, so this generalization is sound. Positive λ and k ≥ 1 exclude the singular cases.

**P1-2 · The private selection law allows repeats.** T181 and T457–465 require top-k without replacement. L3527–3547 builds `adaptivePMFPi` of `expMechPMF` over all of `Fin d` at each step. Mechanisms 405–431 assigns strictly positive mass to every finite real score. Even a very negative history-dependent score cannot exclude the previously selected index. L1627 appends indices without checking uniqueness. At d = k = 2 a repeated sequence has positive mass for every score function, whereas every true top-two set has size two. With equal scores and no history dependence, repetition has probability 1/2. Gaussian perturbation then reads a repeated coordinate. The proof of the two ε²/(32 log(1/δ)) costs is valid for this transcript, including duplicates. The distributional link to the deterministic swapping lemma fails. Restrict each conditional law to remaining indices, prove support cardinality and establish the Gumbel order law or separately analyze the implemented law. Require k ≤ d. The k = 1 witness cannot detect this.

**P1-3 · Neither multi-batch theorem instantiates the named estimator.** L4103 proves the useful Hamming split for an injection of batch slots. `thm_2_gsppm_multi_batch_probApproxDP` (L4160) and `cor_2_1_pure_gsppm_multi_batch_probPureDP` (L4190) accept arbitrary Markov kernels with the required stage privacy supplied as `hstage`. They work even at R = 0. For positive R a constant output kernel also qualifies. Neither result constructs the diagonal anchor, T+2 schedule, history-dependent normalized vector, fallback, or final output. In particular no pure ℓ₂-ball Laplace vector release with the T669–680 calibration is constructed. The scalar Laplace result cannot supply that law. The batch-weight inequalities, including L3852 conditional on a bound on T, do not implement the partition. L3905 and L3940 give a dense budget calculation and a deterministic recurrence, leaving the hybrid selection and privacy pipeline of T682–689, 906–1040 uninstantiated. Define the actual kernels, prove their measurability in past outputs, discharge the stage obligations and post-process to the sphere. Until then label these generic composition specializations. The header's “end-to-end” language at L95–100 overstates coverage.

**P1-4 · No estimator-to-risk implication.** `gsppm_doubling_step` (L3678) uses the selected mass ≥ (3/4)√(k/s) and relative error ≤ 1/6, giving the desired next correlation and nonzero norm. It does not derive these inputs from a sampler. `thm_2_gsppm_final_refinement` (L3779) uses a genuine sparse unit vector, top-s set, γ ≥ 1/2 and an assumed total error budget. It normalizes the abstract vector v restricted to the set plus an externally supplied error. Neither the error nor γ is tied to a batch transcript. The α = 0 noiseless case is satisfiable. `majority_ball_consensus_boosting` (L3995) proves existence and accuracy of any majority center by intersection and triangle inequality given a strict majority within α/3. It proves no probability of a majority. Supply a joint good-event theorem carrying the anchor through T steps and final refinement, derive budgets from T470–483, 597–654, and give the independent-run tail and risk conversion. These are missing even if textbook concentration is treated as an input.

**P2-2 · Window and peak are proxy calculations.** `open_window_exact_thresholds` (L4042) uses max(d/θ²,s/(θε)), compares individual terms by strict inequalities, and evaluates a ratio at one real-valued point. T744–765 uses a sum up to constants, asymptotic separation and a piecewise ratio. For d = 100, s = 11, θ = 1, ε = 1/10 the max is 110 < 121 but the sum is 210. This illustrates why strict inequalities cannot be interchanged with the asymptotic claim. Evaluation at s = d^(2/3) does not prove a global maximum. Qualify “exact” and “peak” or provide the uniform upper bound and matching example.

### Section 5 · Theorem 3 and Appendix D

**P1-5 · The statistical lower bounds and the net detection result have no connecting theorem.** Compare L4224–5683 with T691–717 and T1044–1249.

* `cosineSqPrior_fisher_info` (L4586) is the correct π²/γ² interval integral for γ > 0. The cosine formula is periodic outside the interval, but the integrals restrict to the correct interval and the endpoint 0/0 convention is immaterial almost everywhere. The projection and tangent lemmas are substantive deterministic geometry. `approxDP_clipped_expectation_bound` (L4776) requires two probability laws, both directions of the event inequality, integrability, a centered reference and positive cutoff. It bounds the mean using the reference absolute moment, 2δT and both tails. It does not construct resampled attack laws.
* `thm_3a_score_attack_sample_lower_bound` (L4942) proves the stated constant 3√(1+θ)(s−1)/(17.6θαε) and small-δ₀ arithmetic, assuming both the total lower bound and every per-row upper bound on a free array of reals. There is no estimator, data distribution, risk, actual δ, DP or expectation in the type. The numeric witness demonstrates consistency. The score identities, moment and tail estimates (including T1138–1159), and the passage from estimator risk and privacy to those two premises remain unproved.
* The inverse/trace algebra (L5117) and lifted vector geometry (L5220) are real results. `thm_3a_pureDP_packing_bound` (L5391) invokes the library Hamming packing theorem for deterministic datasets within k of one reference and disjoint measurable success sets. It yields M(1−β) ≤ exp(kε). An empty packing or β ≥ 1 makes it trivial. Even with M large, a pointwise Hamming radius is different from expected distance in a coupling. The theorem supplies neither packing size, average-risk decoding, Gaussian KL/TV laws nor a coupled Fano conclusion. The header acknowledges several of these ingredients. No statistical or logarithmically strengthened private rate follows in Lean.
* `rem_3_1_subsampling_probApproxDP` (L5490) genuinely samples uniformly over size-m subsets and releases an indexed mask. It proves the upper guarantee (0,m/n). It does not prove optimality for every input alphabet (a singleton alphabet already gives δ = 0), PCA risk, the asymptotic counterexample, or the positive approximate-Fano extension of T1203–1208. In using that extension one must justify moving from a random Hamming distance to group privacy, for example by truncating the distance and accounting for the tail. Substituting its expectation into an exponential cannot be justified by Jensen in the desired direction.
* `thm_3b_known_v_kl_and_binary_lb` (L5411) gives scalar inequalities. `thm_3b_pureDP_kl_hamming_bound` (L5473) gives a genuine KL bound between two fixed-input output laws. There is no mixed output-law KL or testing lower bound. The separate quarter-net detector of T1215–1231, including its B/(nε) noise scale, is absent. The two-branch `DetectSet` cannot be instantiated with that arbitrary finite net.

Add explicit estimator-level implications for each claimed rate, even if some intermediate probabilistic statements are named hypotheses. Provide a separate net statistic and privacy proof. Otherwise mark these endpoints as outstanding.

**Tournament check under P1-5.** `thm_3b_tournament_probPureDP` (L5930) is valid worst-case privacy for the actual exponential mechanism over a fixed finite family with nonempty fixed opponents. Clipping and the minimum give sensitivity 2B/n. Privacy alone admits a zero vector as sole self-opponent, with division by zero giving zero in Lean. `thm_3b_tournament_separation_and_utility` (L5950) correctly closes that loophole for accuracy by requiring unit vectors, positive α, exact eligibility and a close candidate. The uniform pairwise error ≤ θα/16 is assumed. The margins +θα/16 and −3θα/8 yield gap 7θα/16 and conditional failure ≤ N exp(−7εnθα/(64B)). The bound can exceed one for small n. For consistency take v = e₀, candidates e₀,e₁, θ = 1, α = 1/5, B = 4, every row e₀ and each opponent the other candidate. The two averages are ±1/2, exactly their target means, and the second candidate is bad. The premise is therefore meaningful even with a bad candidate. L5791 covers nonemptiness at α < 1/4 as in T1252. The requisite net construction and cardinality, population expectation from a Gaussian law, clipping bias, probability of uniform accuracy and integration to a β guarantee are missing. L5704 rewrites an expectation formula algebraically.

**P1-6 · Low-degree arithmetic lacks a likelihood to bound.** `thm_3c_low_degree_term_and_sum_bound` (L6171) correctly bounds the explicit T1390–1400 majorant by r^m and its finite sum by r/(1−r) under r < 1, D ≥ 2. At r ≥ 1 only the termwise claim applies. L6092 proves a factorial ratio inequality. L6132 proves the ordinary binomial theorem via `add_pow`. Neither supplies the overlap law, Rademacher comparison, factorial moment identity, Stirling expansion or coefficient bound in T1370–1388. Even assuming Hermite orthogonality leaves these steps and the tensor coefficient sum outstanding. `thm_3c_low_degree_cauchy_schwarz_test` (L6288) has meaningful probability and integrability guards but accepts arbitrary f, L and a real alternative mean with the projection identity assumed. It has no degree, prior, likelihood, alternative measure or connection to the finite sum. No little-o or polynomial-test conclusion is established. L6068 proves only exp(2d) ≤ n implies 2^d ≤ n, without the regime, exhaustive algorithm or recovery in T1317–1328. The Planted Clique reduction is expressly excluded. Supply the intermediate inequalities, link the two results for the same finite polynomial projection and state the asymptotic implication. At θ = 1 use finite polynomial moments as in T1359, avoiding any assumption that the full density ratio belongs to L².

### Section 6 · Non-vacuity, controls and scope

**P2-3 · Witness coverage.** All seven proofs invoke their intended helper. Some exported types lose the identity of the construction. Stronger regression tests should expose the actual mechanisms and cover k ≥ 2, two nonempty adaptive stages and a bad tournament candidate.

| Lean witness | What it establishes | Boundary of evidence |
|---|---|---|
| L6402 `nonvac_thm_1_truncSDP_detect` | d=2, n=4, s=1, B=8, R₀=4, θ=1/2, ε=1, exact vertex solver | Privacy only, no s≥2 SDP or calibrated risk |
| L6415 `nonvac_lemma_4_1_minkowski` | e₀, k=s=1, zero errors, mass one and tail zero | No actual swap |
| L6432 `nonvac_thm_2_gsppm_batch` | m=8, d=2, k=1, absolute iterate score, ε=1/2, δ=1/10 | Proof uses the batch, existential type admits a constant law |
| L6454 `nonvac_thm_3a_score_attack` | 100 entries of 0.01 at s=2, θ=ε=1, α=1/64 | Satisfies arithmetic premises, no realizing attack demonstrated |
| L6496 `nonvac_thm_3b_tournament` | Two orthogonal candidates, opposite opponents, n=4 | Concrete private score, no covering or utility claim |
| L6511 `nonvac_thm_3c_low_degree` | n=1, s=10, d=100, D=4, θ=0.01 | r<1 with two nonempty terms, no likelihood |
| L6532 `nonvac_rem_3_1_subsampling` | m=2 of n=4 Boolean rows, discrete output, δ=1/2 | Proof uses subsampling, existential type admits a constant law |

Both negative controls are effective. L6544 uses adjacent zero and single-e₀-row datasets, producing 0 versus at least 1/2. Their Dirac score laws violate every finite pure budget and every approximate budget with δ < 1. L6630 uses the same change to move coordinate zero of the clipped power iterate from −1 to −1/2. Singular Dirac laws defeat zCDP and pure DP. These controls concern raw scalar outputs. They do not prove failure of every possible thresholding or normalization.

**P2-4 · The scope inventory is incomplete.** L36–178 accurately discloses several concentration, solver, Stein, code, coupling, Planted Clique and Hermite omissions. “Every theorem, lemma, corollary, remark, and appendix” is too strong. Missing entries include the robustness and truncated-noise remark T431–435, risk conversion and s = 1 identification T724–729, and the net detector. The text conflates absence of an object with parameterizing a theorem by a hypothesis about that object. Replace the blanket inventory with separate entries for proved statements, conditional reductions, different mechanisms and omitted results, including the gaps above. The existing probability guards are a genuine strength.

## Verification record

I ran the following standalone command under Lean 4.37.0 (8ace68f13a4e75a6379035dc8cb6366221ca8c1d). Exit **0**, **0 errors**, **0 warnings**. Output comprised 31 axiom reports and the successful gate message. I did not run leanchecker or modify existing Lean, Lake configuration or source files.

```bash
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper15_SparsePCA.lean
```

| Target SHA-256 | Digest |
|---|---|
| Before | `95aeb93a449b0fca4f82b0f131796692dcd005a7bd5fea8e2225b0f68437242a` |
| After | `95aeb93a449b0fca4f82b0f131796692dcd005a7bd5fea8e2225b0f68437242a` |

The gate is the final command, ending on L6728. No declaration follows. A separate local run compiled a byte-for-byte copy with an extra command after that gate, and emitted the name, kind, four safety flags and transitive axiom set of every local constant. I checked the emitted records independently of the gate's counters, without namespace filtering or any exception for generated partial companions. This reuses Lean's `collectAxioms` API and is not an independent kernel implementation. The temporary module is named `Audit15`, hence the private prefixes in the inventory. Four generated congruence theorems outside the paper namespace are included.

* **474 distinct declarations** comprise 63 definitions and 411 theorem entries including generated auxiliaries. Zero custom axioms, unsafe, partial (including companions), opaque, externally implemented or `implemented_by` entries. The source scan excluding comments and strings also found no such authored declarations, `sorry`, `admit` or `native_decide`.
* **Axiom sets** comprise 9 empty, 90 propext only, 4 propext and Quot.sound, 371 propext, Classical.choice and Quot.sound. No other dependency occurred.

## Adversarial Lean probes

The final probe file compiled in `/tmp/astra15.rQJB9g` with exit 0 and no diagnostics. The probes prove repeated selection is possible, exclude zero measures for all three guarded predicates, show the δ = 1 boundary, instantiate the scalar margins with a zero cap, discharge an empty packing, allow a singleton degenerate tournament for privacy, instantiate both empty transcripts, and demonstrate exact noiseless refinement. No inconsistency was derived. These probes test the scope of the statements. Degenerate cases of general lemmas do not invalidate their nondegenerate instances.

<details>
<summary>Reproducible sweep and probes</summary>

Run from the lean-dp root with Elan on PATH. The source copy and all generated files stay in a fresh temporary directory.

```bash
a=$(mktemp -d)
cp DPTheory/Papers/Paper15_SparsePCA.lean "$a/Audit15.lean"
cat >> "$a/Audit15.lean" <<'LEAN'

open Lean Elab Command in
run_cmd do
  let e ← getEnv
  for (n,i) in e.constants.map₂.toList do
    let ax ← liftCoreM (Lean.collectAxioms n)
    let kind := match i with
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "def"
      | .thmInfo _ => "thm"
      | _ => "other"
    IO.println s!"ENTRY|{n}|{kind}|{i.isUnsafe}|{i.isPartial}|{Lean.isExtern e n}|{(Lean.Compiler.getImplementedBy? e n).isSome}|{ax.toList}"
LEAN
lake env lean -R "$a" -o "$a/Audit15.olean" "$a/Audit15.lean" > "$a/run.log"
grep '^ENTRY|' "$a/run.log" | cut -d'|' -f2 | sort -u | wc -l
grep '^ENTRY|' "$a/run.log" | cut -d'|' -f3-8 | sort | uniq -c
cat > "$a/Probes.lean" <<'LEAN'
import Audit15
open DPTheory DPTheory.Paper15 MeasureTheory ProbabilityTheory
open scoped ENNReal

-- Arbitrary finite history-dependent scores. Even d = k = 2 allows (0,0).
example {A : Type} (q : ∀ j : ℕ, A → (Fin j → Fin 2) → Fin 2 → ℝ)
    (Δ ε : ℝ) (x : A) :
    ∃ h ∈ (adaptivePMFPi (fun j D h => expMechPMF (fun X i => q j X h i) Δ ε D) 2 x).support,
      h 0 = h 1 := by
  have pos (j : ℕ) (h : Fin j → Fin 2) :
      (0 : Fin 2) ∈ (expMechPMF (fun X i => q j X h i) Δ ε x).support := by
    rw [PMF.mem_support_iff, expMechPMF, boltzmannPMF_apply]
    exact (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) (expPartition_pos _ _ _))).ne'
  let a : Fin 0 → Fin 2 := Fin.elim0
  let b := Fin.snoc (α := fun _ => Fin 2) a 0
  refine ⟨Fin.snoc (α := fun _ => Fin 2) b 0, ?_, by rfl⟩
  rw [adaptivePMFPi, PMF.mem_support_bind_iff]
  refine ⟨b, ?_, ?_⟩
  · rw [adaptivePMFPi, PMF.mem_support_bind_iff]
    refine ⟨a, ?_, ?_⟩
    · simp [adaptivePMFPi, a]
    · rw [PMF.mem_support_map_iff]
      exact ⟨0, pos 0 a, rfl⟩
  · rw [PMF.mem_support_map_iff]
    exact ⟨0, pos 1 b, rfl⟩

example (e : ℝ) : ¬ ProbPureDP (fun _ : Unit => (0 : Measure Bool)) (fun _ _ => True) e := by
  intro h
  have h1 := (h.1 ()).measure_univ
  simp at h1

example (e δ : ℝ) : ¬ ProbApproxDP (fun _ : Unit => (0 : Measure Bool)) (fun _ _ => True) e δ := by
  intro h
  have h1 := (h.1 ()).measure_univ
  simp at h1

example (r : ℝ) : ¬ ProbZCDP (fun _ : Unit => (0 : Measure Bool)) (fun _ _ => True) r := by
  intro h
  have h1 := (h.1 ()).measure_univ
  simp at h1

example : ProbApproxDP (fun b : Bool => Measure.dirac b) (fun _ _ => True) 0 1 := by
  refine ⟨fun _ => inferInstance, le_rfl, zero_le_one, ?_⟩
  intro x y _ s _
  simp only [Real.exp_zero, ENNReal.ofReal_one, one_mul]
  exact (show Measure.dirac x s ≤ 1 from prob_le_one).trans (le_add_self)

example : (1 : ℝ) + 0 < 1 + 1 / 2 ∧ (1 : ℝ) + 1 / 2 < 2 + 0 := by
  exact thm_1_detection_margin_separation (n := 1) (B := 0) (θ := 1) (T_H0 := 1)
    (T_H1 := 2) (T_hat_H0 := 1) (T_hat_H1 := 2) (ξ0 := 0) (ξ1 := 0)
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- Empty packing, positive ambient and sample dimensions, nontrivial beta.
example {M : (Fin 1 → Fin 2 → ℝ) → Measure (Fin 2 → ℝ)}
    (h : ProbPureDP M HammingAdj 1) : (0 : ℝ) * (1 - 1/5) ≤ Real.exp (0 * 1) := by
  simpa only [Nat.cast_zero] using thm_3a_pureDP_packing_bound (M_pack := 0) (k := 0)
    (β := 1/5) h 0 Fin.elim0 (fun i => Fin.elim0 i) Fin.elim0
    (fun i => Fin.elim0 i) (fun {i} => Fin.elim0 i) (fun i => Fin.elim0 i)

example : ProbPureDP (fun X : Fin 1 → Fin 2 → ℝ =>
    (expMechPMF (tournamentScore 1 (fun _ : Fin 1 => (0 : Fin 2 → ℝ))
      (fun _ => {0}) (fun _ => by simp)) (2 * 1 / (1 : ℕ)) 1 X).toMeasure) HammingAdj 1 := by
  exact thm_3b_tournament_probPureDP (n := 1) (by decide) zero_lt_one zero_le_one _ _ _

-- No observations, no stages, no stage assumptions to discharge.
example : ∃ M : (Fin 1 → Fin 2 → ℝ) → Measure (Fin 0 → Bool),
    ProbApproxDP M HammingAdj 0 0 ∧ ProbPureDP M HammingAdj 0 := by
  let sz : ℕ → ℕ := fun _ => 0
  let slot : ((r : Fin 0) × Fin (sz r)) ↪ Fin 1 :=
    ⟨fun p => Fin.elim0 p.1, fun p => Fin.elim0 p.1⟩
  let κ : ∀ j : ℕ, (Fin (sz j) → Fin 2 → ℝ) → Kernel (Fin j → Bool) Bool :=
    fun _ _ => Kernel.const _ (Measure.dirac true)
  have : ∀ j b, IsMarkovKernel (κ j b) := fun j b => by unfold κ; infer_instance
  have ha := thm_2_gsppm_multi_batch_probApproxDP sz slot κ
    (ε := 0) (δ := 0) le_rfl le_rfl (fun r => Fin.elim0 r)
  have hp := cor_2_1_pure_gsppm_multi_batch_probPureDP sz slot κ
    (ε := 0) le_rfl (fun r => Fin.elim0 r)
  exact ⟨_, ha, hp⟩

example : l2Norm (restrictVec ({0} : Finset (Fin 2)) basisE0 + 0) ≠ 0 ∧
    sinAngle ((l2Norm (restrictVec ({0} : Finset (Fin 2)) basisE0 + 0))⁻¹ •
      (restrictVec ({0} : Finset (Fin 2)) basisE0 + 0)) basisE0 ≤ 0 := by
  refine thm_2_gsppm_final_refinement (s := 1) (u := basisE0) (G := 0)
    (θ := 1) (γ_T := 1) (τ := 0) (by decide) basisE0_isSparseUnit zero_lt_one
    (by norm_num) le_rfl zero_lt_one ?_ (by simp) (by simp) ?_
  · refine ⟨by simp, ?_⟩
    intro i hi j hj
    fin_cases i <;> fin_cases j <;> simp [basisE0] at hi hj ⊢
  · simp [l2Norm, normSq]
LEAN
LEAN_PATH="$a${LEAN_PATH:+:$LEAN_PATH}" lake env lean "$a/Probes.lean"
```

</details>

<details>
<summary>Complete independent inventory of 474 local declarations</summary>

Each row gives the declaration kind, dependency set and full name. 0 means no axioms, P means propext, C means Classical.choice and Q means Quot.sound. All four flags (unsafe, partial, extern and implemented_by) are false in every row.

```text
thm PCQ DPTheory.HammingAdj.congr_simp
def PCQ DPTheory.Paper15.DetectSet
thm PCQ DPTheory.Paper15.DetectSet.eq_1
def PCQ DPTheory.Paper15.InKs
def PCQ DPTheory.Paper15.IsPSDMat
def PCQ DPTheory.Paper15.IsSparseUnit
def PCQ DPTheory.Paper15.IsSymmMat
def PCQ DPTheory.Paper15.IsTopK
def PCQ DPTheory.Paper15.IsUnitVec
thm PCQ DPTheory.Paper15.IsUnitVec.l2Norm_eq_one
thm PCQ DPTheory.Paper15.ProbApproxDP.adaptive_parallel_pi
thm PCQ DPTheory.Paper15.ProbPureDP.adaptive_parallel_pi
thm PCQ DPTheory.Paper15.ProbPureDP.toProbZCDP
thm PCQ DPTheory.Paper15.ProbZCDP.adaptive_pmf_compProd
thm PCQ DPTheory.Paper15.ProbZCDP.adaptive_pmf_pi
thm PCQ DPTheory.Paper15.ProbZCDP.prod_comp
thm PCQ DPTheory.Paper15.ProbZCDP.toProbApproxDP
thm PCQ DPTheory.Paper15.abs_clipScalar_le
thm PCQ DPTheory.Paper15.abs_dot_le_l2Norm_mul
thm PCQ DPTheory.Paper15.abs_frobInner_le_frobNorm_mul
def PCQ DPTheory.Paper15.adaptivePMFPi
def PCQ DPTheory.Paper15.adaptivePMFPi._f
def PCQ DPTheory.Paper15.adaptivePMFPi._sunfold
thm PCQ DPTheory.Paper15.adaptivePMFPi.eq_1
thm PCQ DPTheory.Paper15.adaptivePMFPi.eq_2
thm PCQ DPTheory.Paper15.adaptivePMFPi.eq_def
def 0   DPTheory.Paper15.adaptivePMFPi.match_1
thm 0   DPTheory.Paper15.adaptivePMFPi.match_1.congr_eq_1
thm 0   DPTheory.Paper15.adaptivePMFPi.match_1.congr_eq_2
thm PCQ DPTheory.Paper15.approxDP_clipped_expectation_bound
thm PCQ DPTheory.Paper15.approxSolver_sensitivity
def PCQ DPTheory.Paper15.basisE0
thm PCQ DPTheory.Paper15.basisE0.eq_1
thm PCQ DPTheory.Paper15.basisE0_isSparseUnit
def PCQ DPTheory.Paper15.basisE1
thm PCQ DPTheory.Paper15.basisE1_isUnit
thm PCQ DPTheory.Paper15.bousquet_rescaling_amgm
def PCQ DPTheory.Paper15.clipL2
thm PCQ DPTheory.Paper15.clipL2_dist_le_of_mem
thm PCQ DPTheory.Paper15.clipL2_eq_self
def PCQ DPTheory.Paper15.clipScalar
thm PCQ DPTheory.Paper15.clipScalar_eq_self
thm PCQ DPTheory.Paper15.cor_2_1_pure_gsppm_multi_batch_probPureDP
def PCQ DPTheory.Paper15.cosineSqPrior
thm PCQ DPTheory.Paper15.cosineSqPrior.eq_1
def PCQ DPTheory.Paper15.cosineSqPriorDeriv
thm PCQ DPTheory.Paper15.cosineSqPrior_boundary_zero
thm PCQ DPTheory.Paper15.cosineSqPrior_fisher_info
thm PCQ DPTheory.Paper15.cosineSqPrior_integral_eq_one
thm PCQ DPTheory.Paper15.dense_power_iteration_recurrence
thm PCQ DPTheory.Paper15.dense_step_zcdp_budget_lt_eps
thm PCQ DPTheory.Paper15.detectSet_isPSD
thm PCQ DPTheory.Paper15.detectSet_nonempty
thm PCQ DPTheory.Paper15.disjoint_batch_hamming_split
def PCQ DPTheory.Paper15.dot
thm PCQ DPTheory.Paper15.dot.eq_1
thm PCQ DPTheory.Paper15.dot_add_left
thm PCQ DPTheory.Paper15.dot_comm
thm PCQ DPTheory.Paper15.dot_neg_left
thm PCQ DPTheory.Paper15.dot_neg_right
thm PCQ DPTheory.Paper15.dot_self
thm PCQ DPTheory.Paper15.dot_smul_left
thm PCQ DPTheory.Paper15.dot_sq_le_normSq_mul
thm PCQ DPTheory.Paper15.dot_sub_left
thm PCQ DPTheory.Paper15.dual_geom_batch_weights_sum_lt_one
thm PCQ DPTheory.Paper15.dual_geom_reverse_weight_lower
thm PCQ DPTheory.Paper15.factorial_ge_div_exp_pow
def PCQ DPTheory.Paper15.fallingFact
thm PCQ DPTheory.Paper15.fallingFact.eq_1
def PCQ DPTheory.Paper15.frobInner
thm PCQ DPTheory.Paper15.frobInner.eq_1
def PCQ DPTheory.Paper15.frobNorm
def PCQ DPTheory.Paper15.frobNormSq
thm PCQ DPTheory.Paper15.frobNormSq_nonneg
thm PCQ DPTheory.Paper15.frobNormSq_outerProd_sub
thm PCQ DPTheory.Paper15.frobNorm_add_le
thm PCQ DPTheory.Paper15.frobNorm_nonneg
thm PCQ DPTheory.Paper15.frobNorm_sq
def PCQ DPTheory.Paper15.gaussianVecMech
thm PCQ DPTheory.Paper15.gaussianVecMech_probZCDP
thm PCQ DPTheory.Paper15.gsppm_batch_probZCDP_and_probApproxDP
thm PCQ DPTheory.Paper15.gsppm_batch_weights_sum_lt_one
thm PCQ DPTheory.Paper15.gsppm_doubling_step
thm PCQ DPTheory.Paper15.gsppm_powerIterate_sensitivity
thm PCQ DPTheory.Paper15.gsppm_ratio_cancel
thm PCQ DPTheory.Paper15.gsppm_zcdp_budget_lt_eps
thm PCQ DPTheory.Paper15.hasDerivAt_cosh_real
thm PCQ DPTheory.Paper15.hasDerivAt_cosineSqPrior
thm PCQ DPTheory.Paper15.hasDerivAt_sinh_real
thm PCQ DPTheory.Paper15.hasDerivAt_stdGaussPDF
thm PCQ DPTheory.Paper15.hypergeom_falling_factorial_le_poisson
thm PCQ DPTheory.Paper15.inKs_inner_ball
thm PCQ DPTheory.Paper15.inKs_outer_radius
thm PCQ DPTheory.Paper15.instIsProbabilityMeasureGaussianVecMech
thm PCQ DPTheory.Paper15.integrable_sq_mul_stdGaussPDF
thm PCQ DPTheory.Paper15.integrable_stdGaussPDF
thm PCQ DPTheory.Paper15.integral_Ioi_exp_neg_mul
thm PCQ DPTheory.Paper15.integral_Ioi_sq_mul_stdGaussPDF
thm PCQ DPTheory.Paper15.integral_laplacePDFReal
thm PCQ DPTheory.Paper15.isProbabilityMeasure_laplaceMeasure
def PCQ DPTheory.Paper15.l1Norm
thm PCQ DPTheory.Paper15.l1Norm_le_sqrt_mul_l2Norm
def PCQ DPTheory.Paper15.l2Norm
thm PCQ DPTheory.Paper15.l2Norm.eq_1
thm PCQ DPTheory.Paper15.l2Norm_add_le
thm PCQ DPTheory.Paper15.l2Norm_clipL2_le
thm PCQ DPTheory.Paper15.l2Norm_nonneg
thm PCQ DPTheory.Paper15.l2Norm_sq
thm PCQ DPTheory.Paper15.l2Norm_sub_le
def PCQ DPTheory.Paper15.laplaceMeasure
thm PCQ DPTheory.Paper15.laplaceMeasure_abs_tail_eq
def PCQ DPTheory.Paper15.laplaceMech
thm PCQ DPTheory.Paper15.laplaceMech_probPureDP
def PCQ DPTheory.Paper15.laplacePDFReal
thm P   DPTheory.Paper15.laplacePDFReal._proof_1
thm PCQ DPTheory.Paper15.laplacePDFReal.eq_1
thm PCQ DPTheory.Paper15.laplacePDFReal_pos
thm PCQ DPTheory.Paper15.lemma_3_1_gauss_trunc
thm PCQ DPTheory.Paper15.lemma_4_1_minkowski_swapping
thm PCQ DPTheory.Paper15.lemma_4_1_minkowski_tail
def PCQ DPTheory.Paper15.liftedPackingVec
thm PCQ DPTheory.Paper15.liftedPackingVec._proof_2
thm P   DPTheory.Paper15.liftedPackingVec._proof_3
thm P   DPTheory.Paper15.liftedPackingVec._proof_4
thm PCQ DPTheory.Paper15.liftedPackingVec.congr_simp
thm PCQ DPTheory.Paper15.liftedPackingVec.eq_1
thm PCQ DPTheory.Paper15.liftedPackingVec_geometry
thm PCQ DPTheory.Paper15.liftedPackingVec_geometry._proof_2
thm PCQ DPTheory.Paper15.log_cosh_sub_le_half_sq_sub
thm PCQ DPTheory.Paper15.majority_ball_consensus_boosting
def PCQ DPTheory.Paper15.matL1Norm
def PCQ DPTheory.Paper15.matTrace
thm PCQ DPTheory.Paper15.measurable_laplacePDFReal
thm PCQ DPTheory.Paper15.mills_ratio_lower_bound
thm PCQ DPTheory.Paper15.neg_control_unnoised_powerIterate_not_zcdp
thm PCQ DPTheory.Paper15.neg_control_unnoised_truncDetect_not_dp
thm PCQ DPTheory.Paper15.nonvac_lemma_4_1_minkowski
thm PCQ DPTheory.Paper15.nonvac_rem_3_1_subsampling
thm PCQ DPTheory.Paper15.nonvac_thm_1_truncSDP_detect
thm PCQ DPTheory.Paper15.nonvac_thm_2_gsppm_batch
thm PCQ DPTheory.Paper15.nonvac_thm_3a_score_attack
thm PCQ DPTheory.Paper15.nonvac_thm_3b_tournament
thm PCQ DPTheory.Paper15.nonvac_thm_3b_tournament._proof_1
thm PCQ DPTheory.Paper15.nonvac_thm_3c_low_degree
def PCQ DPTheory.Paper15.normSq
thm PCQ DPTheory.Paper15.normSq.eq_1
thm PCQ DPTheory.Paper15.normSq_add
thm PCQ DPTheory.Paper15.normSq_neg
thm PCQ DPTheory.Paper15.normSq_nonneg
thm PCQ DPTheory.Paper15.normSq_restrictVec
thm PCQ DPTheory.Paper15.normSq_smul
thm PCQ DPTheory.Paper15.normSq_sub
thm PCQ DPTheory.Paper15.normSq_sub_eq_radial_add_sinSqAngle
thm PCQ DPTheory.Paper15.open_window_exact_thresholds
def PCQ DPTheory.Paper15.outerProd
thm PCQ DPTheory.Paper15.outerProd.eq_1
thm PCQ DPTheory.Paper15.outerProd_mem_Ks
thm PCQ DPTheory.Paper15.poly_regime_necessary_counterexample
def PCQ DPTheory.Paper15.powerIterate
thm PCQ DPTheory.Paper15.psd_entry_sq_le_diag_mul
def PCQ DPTheory.Paper15.quadForm
thm PCQ DPTheory.Paper15.quadForm.eq_1
thm PCQ DPTheory.Paper15.quadForm_clipL2_le
thm PCQ DPTheory.Paper15.quadForm_outerProd
thm PCQ DPTheory.Paper15.rem_3_1_subsampling_probApproxDP
thm PCQ DPTheory.Paper15.rem_3_1_subsampling_probApproxDP._proof_1
thm PCQ DPTheory.Paper15.rem_3_1_subsampling_probApproxDP._proof_2
thm PCQ DPTheory.Paper15.renyiDiv_map_equiv
thm PCQ DPTheory.Paper15.renyiDiv_pi_le_sum
thm PCQ DPTheory.Paper15.renyiDiv_prod_le_add
def PCQ DPTheory.Paper15.restrictVec
thm PCQ DPTheory.Paper15.restrictVec.eq_1
def PCQ DPTheory.Paper15.riemannianSpike
thm PCQ DPTheory.Paper15.riemannianSpike._proof_2
thm PCQ DPTheory.Paper15.riemannianSpike.congr_simp
thm PCQ DPTheory.Paper15.riemannianSpike.eq_1
thm PCQ DPTheory.Paper15.riemannianSpike_mem_sparseUnit
def PCQ DPTheory.Paper15.riemannianTangentVec
thm PCQ DPTheory.Paper15.riemannianTangentVec.congr_simp
thm PCQ DPTheory.Paper15.riemannianTangentVec.eq_1
thm PCQ DPTheory.Paper15.riemannianTangentVec_ortho_and_normSq
thm PCQ DPTheory.Paper15.riemannian_proj_sinAngle_bound
thm PCQ DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_2
thm PCQ DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_4
def PCQ DPTheory.Paper15.risingFact
thm PCQ DPTheory.Paper15.risingFact_le_add_pow
def PCQ DPTheory.Paper15.sinAngle
thm PCQ DPTheory.Paper15.sinAngle_comm
thm PCQ DPTheory.Paper15.sinAngle_neg_left
thm PCQ DPTheory.Paper15.sinAngle_nonneg
thm PCQ DPTheory.Paper15.sinAngle_normalize_le_l2Norm_sub
thm PCQ DPTheory.Paper15.sinAngle_sq
thm PCQ DPTheory.Paper15.sinAngle_triangle
def PCQ DPTheory.Paper15.sinSqAngle
thm PCQ DPTheory.Paper15.sinSqAngle.eq_1
thm PCQ DPTheory.Paper15.sinSqAngle_comm
thm PCQ DPTheory.Paper15.sinSqAngle_nonneg
def PCQ DPTheory.Paper15.spikedCovInvMat
def PCQ DPTheory.Paper15.spikedCovMat
thm PCQ DPTheory.Paper15.spikedCov_sherman_morrison_and_trace
def PCQ DPTheory.Paper15.stdGaussPDF
thm PCQ DPTheory.Paper15.stdGaussPDF.eq_1
thm PCQ DPTheory.Paper15.stdGaussPDF_eq_gaussianPDFReal
thm PCQ DPTheory.Paper15.stdGaussPDF_pos
def PCQ DPTheory.Paper15.stdGaussTail
thm PCQ DPTheory.Paper15.stirling_binomial_moment_bound
def PCQ DPTheory.Paper15.supportCard
thm PCQ DPTheory.Paper15.supportCard.eq_1
thm PCQ DPTheory.Paper15.tendsto_mul_stdGaussPDF_atTop
thm PCQ DPTheory.Paper15.thm_1_detection_margin_separation
thm PCQ DPTheory.Paper15.thm_1_laplace_tail_bound
thm PCQ DPTheory.Paper15.thm_1_truncSDP_detect_probPureDP
thm PCQ DPTheory.Paper15.thm_2_gsppm_final_refinement
thm PCQ DPTheory.Paper15.thm_2_gsppm_multi_batch_probApproxDP
thm PCQ DPTheory.Paper15.thm_3a_pureDP_packing_bound
thm PCQ DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound
thm PCQ DPTheory.Paper15.thm_3b_known_v_kl_and_binary_lb
thm PCQ DPTheory.Paper15.thm_3b_pureDP_kl_hamming_bound
thm PCQ DPTheory.Paper15.thm_3b_tournament_probPureDP
thm PCQ DPTheory.Paper15.thm_3b_tournament_separation_and_utility
thm PCQ DPTheory.Paper15.thm_3c_low_degree_cauchy_schwarz_test
thm PCQ DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound
thm PCQ DPTheory.Paper15.topK_normSq_ge_ratio
def PCQ DPTheory.Paper15.tournamentOrthoA
def PCQ DPTheory.Paper15.tournamentOrthoB
def PCQ DPTheory.Paper15.tournamentPairAvg
def PCQ DPTheory.Paper15.tournamentScore
thm PCQ DPTheory.Paper15.tournamentScore.congr_simp
thm PCQ DPTheory.Paper15.tournamentScore_sensitivity
def PCQ DPTheory.Paper15.tournamentStat
thm PCQ DPTheory.Paper15.tournament_eligible_nonempty
thm PCQ DPTheory.Paper15.tournament_ortho_decomp
def PCQ DPTheory.Paper15.truncB
thm P   DPTheory.Paper15.truncB._proof_1
thm PCQ DPTheory.Paper15.truncB_H1_bias_lt
thm PCQ DPTheory.Paper15.truncB_H1_bias_lt._proof_1
thm PCQ DPTheory.Paper15.truncB_bounds
def PCQ DPTheory.Paper15.truncDetectStat
thm PCQ DPTheory.Paper15.truncDetectStat_sensitivity
def PCQ DPTheory.Paper15.truncObj
thm PCQ DPTheory.Paper15.truncObj_concave_and_lipschitz
def PCQ DPTheory.Paper15.truncSDPDetectMech
def PCQ DPTheory.Paper15.truncSDPNoisyScore
thm P   DPTheory.Paper15.truncSDPNoisyScore._proof_1
thm P   DPTheory.Paper15.truncSDPNoisyScore._proof_2
thm PCQ DPTheory.Paper15.truncSDP_s1_interior_counterexample
thm PCQ DPTheory.expMechPMF.congr_simp
thm PCQ DPTheory.optScore.congr_simp
thm PCQ ProbabilityTheory.Kernel.ofFunOfCountable.congr_simp
def 0   _private.Audit15.0.DPTheory.Paper15.ProbApproxDP.adaptive_parallel_pi.match_1_1
def 0   _private.Audit15.0.DPTheory.Paper15.ProbPureDP.adaptive_parallel_pi.match_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.ProbPureDP.toProbZCDP._simp_1_1
def PCQ _private.Audit15.0.DPTheory.Paper15.ProbPureDP.toProbZCDP.match_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.ProbZCDP.adaptive_pmf_pi._proof_1_4
def 0   _private.Audit15.0.DPTheory.Paper15.ProbZCDP.adaptive_pmf_pi.match_1_2
thm 0   _private.Audit15.0.DPTheory.Paper15.adaptivePMFPi.match_1.eq_1
thm 0   _private.Audit15.0.DPTheory.Paper15.adaptivePMFPi.match_1.eq_2
def 0   _private.Audit15.0.DPTheory.Paper15.adaptivePMFPi.match_1.splitter
thm P   _private.Audit15.0.DPTheory.Paper15.approxDP_clipped_expectation_bound._simp_1_1
thm P   _private.Audit15.0.DPTheory.Paper15.approxDP_clipped_expectation_bound._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.approxDP_clipped_expectation_bound._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.approxDP_clipped_expectation_bound._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.approxDP_clipped_expectation_bound._simp_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.approxDP_clipped_expectation_bound._simp_1_6
thm P   _private.Audit15.0.DPTheory.Paper15.approxDP_clipped_expectation_bound._simp_1_7
thm P   _private.Audit15.0.DPTheory.Paper15.approxSolver_sensitivity._simp_1_1
thm P   _private.Audit15.0.DPTheory.Paper15.approxSolver_sensitivity._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.approxSolver_sensitivity._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.approxSolver_sensitivity._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.approxSolver_sensitivity._simp_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.approxSolver_sensitivity._simp_1_6
thm P   _private.Audit15.0.DPTheory.Paper15.approxSolver_sensitivity._simp_1_7
thm P   _private.Audit15.0.DPTheory.Paper15.cosineSqPrior_fisher_info._simp_1_1
thm P   _private.Audit15.0.DPTheory.Paper15.cosineSqPrior_fisher_info._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.cosineSqPrior_fisher_info._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.cosineSqPrior_fisher_info._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.cosineSqPrior_fisher_info._simp_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.cosineSqPrior_fisher_info._simp_1_6
thm P   _private.Audit15.0.DPTheory.Paper15.cosineSqPrior_fisher_info._simp_1_7
thm P   _private.Audit15.0.DPTheory.Paper15.cosineSqPrior_integral_eq_one._simp_1_1
thm P   _private.Audit15.0.DPTheory.Paper15.cosineSqPrior_integral_eq_one._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.cosineSqPrior_integral_eq_one._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.cosineSqPrior_integral_eq_one._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.cosineSqPrior_integral_eq_one._simp_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.cosineSqPrior_integral_eq_one._simp_1_6
thm P   _private.Audit15.0.DPTheory.Paper15.cosineSqPrior_integral_eq_one._simp_1_7
thm PCQ _private.Audit15.0.DPTheory.Paper15.detectSet_nonempty._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.detectSet_nonempty._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.detectSet_nonempty._simp_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.disjoint_batch_hamming_split._proof_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.disjoint_batch_hamming_split._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.disjoint_batch_hamming_split._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.disjoint_batch_hamming_split._simp_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.disjoint_batch_hamming_split._simp_1_4
thm PCQ _private.Audit15.0.DPTheory.Paper15.dual_geom_reverse_weight_lower._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.dual_geom_reverse_weight_lower._proof_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.gsppm_doubling_step._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.gsppm_powerIterate_sensitivity._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.gsppm_powerIterate_sensitivity._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.gsppm_powerIterate_sensitivity._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.hasDerivAt_cosineSqPrior._simp_1_1
thm P   _private.Audit15.0.DPTheory.Paper15.hasDerivAt_cosineSqPrior._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.hasDerivAt_cosineSqPrior._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.hasDerivAt_cosineSqPrior._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.hasDerivAt_cosineSqPrior._simp_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.hasDerivAt_cosineSqPrior._simp_1_6
thm P   _private.Audit15.0.DPTheory.Paper15.hasDerivAt_cosineSqPrior._simp_1_7
thm PCQ _private.Audit15.0.DPTheory.Paper15.hypergeom_falling_factorial_le_poisson._proof_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.hypergeom_falling_factorial_le_poisson._proof_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.hypergeom_falling_factorial_le_poisson._proof_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.inKs_inner_ball._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.instIsProbabilityMeasureGaussianVecMech._proof_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.l1Norm_le_sqrt_mul_l2Norm._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.l1Norm_le_sqrt_mul_l2Norm._simp_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.l1Norm_le_sqrt_mul_l2Norm._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.laplaceMeasure_abs_tail_eq._simp_1_1
thm P   _private.Audit15.0.DPTheory.Paper15.laplaceMeasure_abs_tail_eq._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.laplaceMeasure_abs_tail_eq._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.laplaceMeasure_abs_tail_eq._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.lemma_3_1_gauss_trunc._simp_1_1
thm P   _private.Audit15.0.DPTheory.Paper15.lemma_3_1_gauss_trunc._simp_1_10
thm P   _private.Audit15.0.DPTheory.Paper15.lemma_3_1_gauss_trunc._simp_1_11
thm P   _private.Audit15.0.DPTheory.Paper15.lemma_3_1_gauss_trunc._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.lemma_3_1_gauss_trunc._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.lemma_3_1_gauss_trunc._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.lemma_3_1_gauss_trunc._simp_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.lemma_3_1_gauss_trunc._simp_1_6
thm P   _private.Audit15.0.DPTheory.Paper15.lemma_3_1_gauss_trunc._simp_1_7
thm P   _private.Audit15.0.DPTheory.Paper15.lemma_3_1_gauss_trunc._simp_1_9
thm PCQ _private.Audit15.0.DPTheory.Paper15.lemma_4_1_minkowski_swapping._proof_1_1
thm P   _private.Audit15.0.DPTheory.Paper15.lemma_4_1_minkowski_swapping._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.lemma_4_1_minkowski_swapping._simp_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.lemma_4_1_minkowski_swapping._simp_1_4
thm PCQ _private.Audit15.0.DPTheory.Paper15.lemma_4_1_minkowski_swapping._simp_1_5
thm P   _private.Audit15.0.DPTheory.Paper15.lemma_4_1_minkowski_swapping._simp_1_6
thm PCQ _private.Audit15.0.DPTheory.Paper15.lemma_4_1_minkowski_tail._proof_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.lemma_4_1_minkowski_tail._simp_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.lemma_4_1_minkowski_tail._simp_1_4
thm PCQ _private.Audit15.0.DPTheory.Paper15.lemma_4_1_minkowski_tail._simp_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.liftedPackingVec._proof_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.liftedPackingVec_geometry._proof_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.liftedPackingVec_geometry._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.liftedPackingVec_geometry._proof_1_12
thm PCQ _private.Audit15.0.DPTheory.Paper15.liftedPackingVec_geometry._proof_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.liftedPackingVec_geometry._proof_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.liftedPackingVec_geometry._proof_1_4
thm PCQ _private.Audit15.0.DPTheory.Paper15.liftedPackingVec_geometry._proof_1_6
thm PCQ _private.Audit15.0.DPTheory.Paper15.liftedPackingVec_geometry._proof_1_7
thm PCQ _private.Audit15.0.DPTheory.Paper15.liftedPackingVec_geometry._proof_1_8
thm PCQ _private.Audit15.0.DPTheory.Paper15.liftedPackingVec_geometry._simp_1_10
thm PCQ _private.Audit15.0.DPTheory.Paper15.liftedPackingVec_geometry._simp_1_9
def PCQ _private.Audit15.0.DPTheory.Paper15.liftedPackingVec_geometry.match_1_13
thm PCQ _private.Audit15.0.DPTheory.Paper15.majority_ball_consensus_boosting._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.majority_ball_consensus_boosting._proof_1_4
thm PCQ _private.Audit15.0.DPTheory.Paper15.majority_ball_consensus_boosting._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.majority_ball_consensus_boosting._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.mills_ratio_lower_bound._simp_1_1
thm P   _private.Audit15.0.DPTheory.Paper15.mills_ratio_lower_bound._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.mills_ratio_lower_bound._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.mills_ratio_lower_bound._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.mills_ratio_lower_bound._simp_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.mills_ratio_lower_bound._simp_1_6
thm P   _private.Audit15.0.DPTheory.Paper15.mills_ratio_lower_bound._simp_1_7
thm PCQ _private.Audit15.0.DPTheory.Paper15.minkowski_swap_pointwise
thm P   _private.Audit15.0.DPTheory.Paper15.neg_control_unnoised_truncDetect_not_dp._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_rem_3_1_subsampling._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_rem_3_1_subsampling._proof_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_thm_1_truncSDP_detect._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_thm_1_truncSDP_detect._proof_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_thm_2_gsppm_batch._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_thm_3b_tournament._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_thm_3c_low_degree._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_thm_3c_low_degree._proof_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_thm_3c_low_degree._proof_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.normSq_sub_eq_radial_add_sinSqAngle._simp_1_1
thm P   _private.Audit15.0.DPTheory.Paper15.normSq_sub_eq_radial_add_sinSqAngle._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.normSq_sub_eq_radial_add_sinSqAngle._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.normSq_sub_eq_radial_add_sinSqAngle._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.normSq_sub_eq_radial_add_sinSqAngle._simp_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.normSq_sub_eq_radial_add_sinSqAngle._simp_1_6
thm P   _private.Audit15.0.DPTheory.Paper15.normSq_sub_eq_radial_add_sinSqAngle._simp_1_7
def PCQ _private.Audit15.0.DPTheory.Paper15.open_window_exact_thresholds.match_1_1
thm PQ  _private.Audit15.0.DPTheory.Paper15.psd_entry_sq_le_diag_mul._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.rem_3_1_subsampling_probApproxDP._proof_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.rem_3_1_subsampling_probApproxDP._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.rem_3_1_subsampling_probApproxDP._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.rem_3_1_subsampling_probApproxDP._simp_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.rem_3_1_subsampling_probApproxDP._simp_1_4
thm PCQ _private.Audit15.0.DPTheory.Paper15.rem_3_1_subsampling_probApproxDP._simp_1_6
thm PCQ _private.Audit15.0.DPTheory.Paper15.renyiDiv_extract
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannianSpike._proof_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannianSpike_mem_sparseUnit._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannianSpike_mem_sparseUnit._proof_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannianSpike_mem_sparseUnit._proof_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannianSpike_mem_sparseUnit._proof_1_6
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannianSpike_mem_sparseUnit._proof_1_7
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannianSpike_mem_sparseUnit._proof_1_8
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannianSpike_mem_sparseUnit._simp_1_10
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannianSpike_mem_sparseUnit._simp_1_9
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannianTangentVec_ortho_and_normSq._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannianTangentVec_ortho_and_normSq._proof_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannianTangentVec_ortho_and_normSq._proof_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannianTangentVec_ortho_and_normSq._proof_1_6
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannianTangentVec_ortho_and_normSq._proof_1_7
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_10
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_11
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_12
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_13
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_4
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_6
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_7
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_8
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_9
thm PCQ _private.Audit15.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_3
thm PQ  _private.Audit15.0.DPTheory.Paper15.spikedCov_sherman_morrison_and_trace._simp_1_1
thm PQ  _private.Audit15.0.DPTheory.Paper15.spikedCov_sherman_morrison_and_trace._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_1_truncSDP_detect_probPureDP._simp_1_1
thm PQ  _private.Audit15.0.DPTheory.Paper15.thm_1_truncSDP_detect_probPureDP._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.thm_2_gsppm_final_refinement._simp_1_1
thm P   _private.Audit15.0.DPTheory.Paper15.thm_2_gsppm_final_refinement._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.thm_2_gsppm_final_refinement._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.thm_2_gsppm_final_refinement._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.thm_2_gsppm_final_refinement._simp_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_2_gsppm_final_refinement._simp_1_6
thm P   _private.Audit15.0.DPTheory.Paper15.thm_2_gsppm_final_refinement._simp_1_7
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_2_gsppm_final_refinement._simp_1_9
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound._simp_1_1
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound._simp_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound._simp_1_6
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound._simp_1_7
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_10
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_11
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_12
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_4
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_6
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_7
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_8
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_9
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._simp_1_13
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._simp_1_14
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._simp_1_15
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._simp_1_16
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._simp_1_17
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._simp_1_18
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._simp_1_19
thm PCQ _private.Audit15.0.DPTheory.Paper15.topK_normSq_ge_ratio._proof_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.topK_normSq_ge_ratio._proof_1_6
thm PCQ _private.Audit15.0.DPTheory.Paper15.topK_normSq_ge_ratio._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.topK_normSq_ge_ratio._simp_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.topK_normSq_ge_ratio._simp_1_4
thm PCQ _private.Audit15.0.DPTheory.Paper15.tournament_eligible_nonempty._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.tournament_eligible_nonempty._proof_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.truncB_H1_bias_lt._simp_1_1
thm P   _private.Audit15.0.DPTheory.Paper15.truncB_H1_bias_lt._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.truncB_H1_bias_lt._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.truncB_H1_bias_lt._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.truncB_H1_bias_lt._simp_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.truncB_H1_bias_lt._simp_1_6
thm P   _private.Audit15.0.DPTheory.Paper15.truncB_H1_bias_lt._simp_1_7
thm PCQ _private.Audit15.0.DPTheory.Paper15.truncDetectStat_sensitivity._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.truncDetectStat_sensitivity._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.truncDetectStat_sensitivity._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.truncSDP_s1_interior_counterexample._simp_1_1
```

</details>
