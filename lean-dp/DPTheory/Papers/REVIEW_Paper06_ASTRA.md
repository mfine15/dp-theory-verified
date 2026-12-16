# Paper 06 hostile Round 1 audit

**MAJOR REVISION · 2 P0 · 3 P1 · 3 P2**

The exact single-round privacy proof and the deterministic cone-growth proof survive review. The file does not establish that the same adaptive learner is private and succeeds with the claimed sample complexity. The gaps are in the theorem statements and how the results are connected. I found no kernel-level contradiction.

P0 blocks the headline algorithm claim. P1 is a substantive missing guarantee or vacuity in a purported application. P2 is a localized specification, documentation or source correction. Each numbered finding is counted once. References L and T denote lines of [Paper06_Halfspaces.lean](Paper06_Halfspaces.lean) and [prob06_book.tex](../../sources/prob06_book.tex).

## Mechanical audit

- Lean 4.37.0, aarch64 Linux. The requested command below exited **0** with **0 errors and 0 warnings**. No leanchecker. Existing Lean files, build configuration and paper sources were left untouched.
- Target SHA-256 before and after the checks was identical.

```text
before  8f172a0f9d46c7a026f7b3c340ed54b5ac8be4b205eadb68598879ecde04161c
after   8f172a0f9d46c7a026f7b3c340ed54b5ac8be4b205eadb68598879ecde04161c
TeX     9a60f64f6f364fe344f5d1c724c6833e50d5f58e3d9c210be8d7160d9023fff3
```

```bash
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper06_Halfspaces.lean
```

I appended a separate environment traversal to a temporary copy after the original gate. I collected each local constant's name, kind, safety flags, extern status, implementation override and transitive Lean.collectAxioms result. I parsed the multiline results independently, checked distinct names and rejected any unrecognized axiom or flag. This uses Lean's own dependency collector, with no reliance on the target's exemptions or printed count. The last original command starts at L5566–67 and ends at EOF L5630. No declaration follows it.

| Local inventory | Count |
|---|---:|
| Theorems, including generated proofs | 319 |
| Definitions, including helpers | 106 |
| Inductives / constructors / recursors | 3 / 3 / 3 |
| **Distinct total** | **434** |
| No axioms | 3 |
| propext only | 40 |
| propext and Quot.sound | 2 |
| propext, Classical.choice and Quot.sound | 389 |

Zero axiom or opaque declarations, zero unsafe, partial, extern or implemented_by entries, including generated entries. The three structures' ctorIdx definitions are safe with no override. No ctorIdx._impl or _unsafe_rec was present. The lcState recursion, match, unfolding and proof helpers and private match declarations were included. Source inspection found no user escape commands, sorry, admit or native_decide. Literal mentions in prose and audit diagnostics are harmless. The complete independent inventory and executable probes are included below.

## Findings

### 1 · P0 · The concrete outer transcript cannot implement the prescribed feedback

**L45, L2176–2297, L2370–2542, L4710–11 vs T306–331, T339–374.** The next round in the paper uses the previous noisy mass and matrix to update the basis. In the concrete theorem, B has type `Fin R → Matrix …` and the law is `Measure.pi (fun r => alg1RoundMeasure sp (B r) S)`. At fixed S these rounds are independent. “Public” in the paper means known after conditioning on a prefix. A fixed sequence has no such argument.

For example, take D = 2, B₀ = I, a row (1,1) and a continuing history. A scalar rescaling preserves that row's normalized direction. Unequal diagonal scaling changes it and hence the next first-gradient mean at x = 0. Both behaviors have distinguishable neighborhoods of noisy matrices at positive mass above the abort threshold, with positive Gaussian support. A fixed B₁ gives one conditional mean. Decoding the product after sampling does not establish equality with the required adaptive law.

The generic `probZCDP_adaptive_pi_of_density` really composes Markov kernels by adjoining each release and bounding the conditional density moment. The two adaptive Theorem 1 wrappers assume `hdens` for all prefixes and all orders. Neither constructs Algorithm 1's kernels nor supplies that proof. Fixed-B single-round zCDP alone does not exhibit the jointly measurable likelihood ratios used there. The schedule theorem gives zCDP for the transcript and approximate DP for a measurable decode. There is no concrete halted-output zCDP conclusion. Publishing unused accesses can be justified by padding, but padding needs an actual decoder and a law argument.

**Repair.** Define the measurable state recursion starting at I, including symmetrization, the mass guard, spectral update, both stops and exhaustion. Prove the conditional round law and its jointly measurable density bound, or use an applicable general composition theorem. Prove the output law and both privacy predicates for this mechanism. Until then label the results fixed-schedule privacy and conditional adaptive composition. Retract the unconditional Algorithm 1 claim in the map and the simultaneous-privacy assertion above Part 1.

### 2 · P0 · Part 1 assumes the execution and statistical bridge

**L4263–4691, L4697–4794 vs T608–755.** Alg1Trace has a basis sequence starting at I, flags and candidate vectors. Its n parameter is unused in the fields. There is no distribution on noise or link to a transcript. For every good outcome and every round, hGood_round supplies invertibility, a matching trajectory, the already bounded residual, both scalar bounds, an operator bound, the halting equivalence, the output and the update. These include algorithm invariants. They go well beyond cited concentration inequalities. hGood_prob supplies the entire joint failure budget.

The proof genuinely uses Lemmas 1 and 3 and volume contradiction to produce a successful index. Even the apparently weak universal quantifier over a Hermitian proof is discharged by Lemma 3. But there is no first-halt return map, representation of abort or exhausted output, or construction of a padded execution after stopping. The conclusion bounds failure of existence of a successful round. No input privacy parameters, threshold on n beyond positivity, prescribed K, or invocation of Table 2 connects this to the paper's sample theorem. K = 1 already makes the good residual impossible at D = 2, γ = 1/16, since the nonnegative residual starts at 32. This does not invalidate the implication.

**Repair.** Derive traces from the same law as finding 1. Split deterministic invariants from explicit event tails. Instantiate β₀ = β/(10R), S₀ = n√ρ/√R and the prescribed K. Transport noise bounds into rAGD, union-bound five events over R rounds, prove no abort before success and identify the first returned output. State a theorem at the explicit sample threshold. If tails stay external, assume precisely the per-event bounds on this law and label the result conditional.

### 3 · P1 · Both utility bounds admit zero mass

**L4712–4744, L4827–4856.** Both take arbitrary measures. The privacy guards in Section 5 do not extend to either utility statement. Probe lines 7–31 instantiate Part 1 with a genuine ball for a single (1,1) row, D = 2, α = β = ρ₀ = 1/4, K = 1, identity bases, every flag false, all outputs zero, Good empty and μ zero on Unit. Every outcome fails. The inequality still holds. Part 2 accepts constant population error 1 at α = 1/4 under the same zero measure. These are valid measure inequalities and provide no probability of success. Part 1 also lacks a β range and ofReal truncates negative values to zero.

**Repair.** Keep general measure lemmas as helpers. Require IsProbabilityMeasure and paper parameter ranges for the applications. Supply measurable events or explicitly use outer failure bounds and justify the probability interpretation. Regression-test rejection of the never-halting example.

### 4 · P1 · Part 2 proves a union bound without a PAC learner

**L4827–4856 vs T622–643, T757–765.** S, w_out and popErr are free functions. No labeled distribution, signed lifting, IID sample, realizability, proper output, tie convention for prediction or actual distributional error is defined. hPart1 already bounds the selected output under the joint law, while Part 1 concerns a fixed S and existence of an index. The passage requires a selector and averaging over samples. hVC already states the desired uniform implication outside a small exceptional set. There is no VC sample threshold or derivation of the Boolean or grid rates.

Probes 33–36 and 101–104 use a probability Dirac measure and constant “error” −42. One uses n = 0 and zero output, exploiting real division by zero in empErr. The other uses n = 1 and a correctly classified nonzero row. Normalization alone leaves this gap.

**Repair.** Define population error as the probability of a classification event, link the sample and learner randomness to their joint law, handle failure outputs, derive hPart1 and specialize a precise VC statement with sample size. Keep the existing lemma as a generic transfer result.

### 5 · P1 · The finite-precision conditioning and growth claims stop at scalar inequalities

**L52, L4898–4910, L4977–4997, L5186–5197 vs T897–932, T1070–1092.** The first result proves numerical slack and an induction for any nonnegative sequence κ with κ₀ = 1 **assuming** κ(r+1) ≤ 3.03·1.0001·κ(r). No stored matrix, condition number, singular values or rounding map occurs. The recurrence for all natural r is stronger than needed for a finite run. A constant sequence 1 satisfies it independently of any basis. The scalar bound involving P = 8R + 20D does not derive a relative matrix perturbation.

The perturbed lemma genuinely proves the quadratic comparison, trace lower bound and 16/15 surrogate sandwich under row proximity, norm bounds, nonnegative weights and positive mass. It does not derive these from finite precision or give the returned-output guarantee. The growth lemma has only D and δ_eig as numerical inputs and no cone or measure. It cannot certify fallback avoidance, nonabort or stored-cone expansion. The map correctly says “numerical volume factors” but overstates unconditional conditioning. Excluding an implementation does not identify the missing mathematical implications.

**Repair.** State matrix perturbation assumptions explicitly, derive the recurrence and singular-value bounds, and transport a determinant and distortion bound through both perturbations as in Lemma 3. Otherwise label the three results scalar induction, conditional perturbation inequalities and numerical factors.

### 6 · P2 · The standard privacy-budget bound is underproved and misdiagnosed

**L41, L1256–1314 vs T185–191.** The exact inversion and denominator 4(L+ε) are proved. The denominator 8L theorem adds ε ≤ L, with L = log(1/δ). The comments suggest the paper needs this restriction and promise an additional denominator 10L result absent from the declaration. The paper's stronger range is valid. For ρ = rhoBudget, (ε−ρ)² = 4ρL, so ε² = ρ(4L+2ε−ρ) ≤ 8ρL since L ≥ 1/2 and ε ≤ 1. Probe 114 onward proves the full range in Lean using only the existing inversion and log inequality. Replace the comments and strengthen the corollary.

### 7 · P2 · The concrete privacy witness's type forgets the mechanism

**L5417–5426.** The proof does instantiate the one-round mechanism. Its existential conclusion can also be proved by a fixed Dirac transcript ignoring S, as probe 38–49 shows. One round cannot test feedback. Probe 106–112 also instantiates the public schedule at R = 2 with zero matrices and a constant decoder. This permissiveness is legitimate for generic privacy. It is weak evidence for algorithm fidelity. State the actual law in the witness and add a two-round test with genuinely varying bases.

### 8 · P2 · A source rounding error is correctly bypassed in Lean

**T1081–1091 vs L5186–5197.** The printed 1.9970/1.4722 is approximately 1.3564733, below 1.3565. Lean correctly proves exp(99/256) < 1.47216 and 1.9970/1.47216 > 1.3565. Preserve this tighter denominator and flag the false intermediate inequality explicitly in the source errata. The eventual numerical slack above 1.352 survives.

## Mathematical cross-checks and scope

### Section 1 · Losses and roundness

L366–480 and L653–747 agree with T145–168 and T246–295. The clip, three hinge branches, q² cap, strict feasibility and tie-as-error agree, including at 0 and γ. The identity retains γq²/2. The empirical sandwich has the right direction and H(0) = 1 for positive n. Convexity and smoothness are given as supporting-plane and quadratic upper inequalities with the intended gradient. These suffice for the optimization proof. The file proves scalar Lipschitz bounds, without separate derivative or empirical Lipschitz declarations.

L752–918 versus T197–244 uses EuclideanSpace with the correct norm and distance. Given a margin-one vector of norm at least one and bounded row norms, the radius 1/(2U√D‖w*‖) is positive and strictly below 1/2. The center is shrunk so even the closed ball lies in the open cone. The coordinate bound yields the advertised smaller radius. The volume theorem is a cross-multiplied Lebesgue lower bound, with radius zero allowed in isolation. Its use in termination has positive radius. The Boolean log formula is exact. The labeled-grid reduction, integral witness and vertex extraction are absent, as acknowledged for witness extraction. The witness [1,1] gives radius 1/4 at D = 2.

### Section 2 · Privacy components

Checked [Defs.lean](../Defs.lean) lines 78, 247, 990 and 1121 and [Composition.lean](../Composition.lean) around 700. Adjacency is Hamming distance at most one. Probability is required at every input. Singular divergence and infinite moments at order greater than one become infinity. The Rényi conversion L1160–1253 uses order 1 + √(log(1/δ)/ρ). No zero-output-measure bypass appeared. The composition proof L1049–1112 combines the prefix Radon–Nikodym derivative with a jointly measurable conditional density and integrates the moment. The adaptive induction L2412–2460 appends a genuine conditional release.

L1799–2034 normalizes Bᵀa row by row with a zero branch. For fixed history the unchanged rows cancel, even for singular B, zero rows or contradictory data. Access 1 bounds the difference of two norm-at-most-one weighted rows by 2/n. Accesses 2 and 3 use [0,1] range, giving 1/n each. The triangular weights sum to one for K > 0. Access 4 uses the Frobenius norm of the weighted outer product and a bijective flattening, giving 2/n. L2040–2113 and L2258–2405 match the 3/8, 1/8, 1/8, 3/8 split, including 2K/(n²ρ₁) gradient variance. lcState and lcAllQueryPoints use only earlier noisy gradients, reset at the start of a round, and feed the correct y_K and x sequence to subsequent accesses. This is the intended inner feedback. The missing outer connection is finding 1.

### Section 3 · Optimization, spectral algebra and volume

**Lemma 2 and Remark 1, L2554–3168 vs T381–498.** LCTrajectory enforces positive γ, n and K, row norm bounds, both initial states, the convex combination and both projected noisy steps with the same perturbation. rAGD has the initial term and all three noise terms, including the predictable z before the step. The proof uses projection optimality, the proximal comparison, Young's inequality and telescoping, and handles p = 0 separately from u = p/‖p‖. The conclusion is the actual primal-dual inequality. The sum of squared weights is 2(2K+1)/(3K(K+1)), yielding the claimed 8/(3n²ρ₁) variance proxy. This arithmetic does not itself prove a distributional identity.

**Spectral algebra, L3172–3518.** MatLe is quadratic-form order and OpNormLe bounds all vectors. det_le_det_of_loewner assumes Hermitian matrices and a positive definite lower matrix. This is essential and holds in its use. Conjugation by the inverse square root yields determinant monotonicity in that domain. For arbitrary Hermitian H, clipping gives two inverse identities, det L ≥ 1 and squared-norm bounds [1/7,1] for the inverse. The adversarial diagonal witness tests both ends of clipping.

**Lemma 3, L3538–4141 vs T499–601.** The assumptions include nonzero rows, invertible B, a matching trajectory, the prescribed γ, Hermitian E and all four noise bounds. They do not assume the growth conclusion.

1. Invertibility preserves row nonzeroness. Positive normalization preserves the sign of the original score, including ties. On halt, H ≤ 7α_emp/8 gives strict error and excludes zero output.
2. On continuation, H > 5α_emp/8 forces Ψ > 5γα_emp/16. Lemma 2 gives γZ − ‖p‖ > 3γα_emp/16, so Z > 3α_emp/16 and the noisy mass exceeds 5α_emp/32, above abort. Division is justified on this branch.
3. The normalized weighted moment is positive semidefinite with trace one. Perturbation and the shift sandwich H_mat between M and M + 2τI, hence clipping is inactive. Comparing I + 3M with the squared rescaling and using the product lower bound yields det L ≥ 2. Positive unit-direction scores bounded by one give the quadratic estimate via p/Z, hence distortion squared below 1 + 3/(4D).
4. L4030–4141 transports L by a linear equivalence to EuclideanSpace ℝ (Fin D), preserves its determinant and proves the scaled image inclusion in the actual next cone defined by B L⁻¹. Haar image scaling for L and the scalar dilation costs cᴰ ≤ exp(3/8). Both the exact 2/exp(3/8) and 1.35 multiplicative bounds are proved. No counting measure, fabricated volume functional or assumed expansion was used.

**Empty-cone attack.** Probe 51–99 constructs opposite rows, B = I, D = n = 2, K = 640, γ = α_emp = 1/16, all-zero iterates and noise. The gradient cancels, H = 1, and Lemma 3's continuation conclusion applies despite the proved empty cone. Both volumes are zero. This is a legitimate generalization of a multiplicative inequality. A quotient interpretation requires positive initial volume. In the actual termination reduction the ball and positive finite unit volume exclude this attack.

**Realizable sanity checks, mathematical rather than Lean probes.** At the same parameters, use rows (±√(1−t²),t) for t = 10⁻⁶ and noise (0,t) at every gradient step. This cancels the gradient at zero, keeps H = 1 and leaves a strict separator (0,1). The residual is at most 64/(640·641) + (γ/2)640t² + t < 1/2048, with zero other noises. Thus continuation is possible with positive volume. For identical unit rows and zero noise, ‖p‖ = Z, so the certificate forces Ψ ≤ rAGD and H ≤ α_emp/4. This yields a genuine halt. Neither construction is a probability estimate.

### Section 4 · Termination, constants, runtime and appendices

- L4152–4261 proves the ceiling inequality and uses c > 1.35 and R ≥ 1 to get strict contradiction even at ceiling equality. The unit ball's volume is proved positive and finite before strict comparison.
- L4270–4292 and L4510–4530 correctly bound the deterministic envelopes. Continuous K and initial error, quadratic E₁, common E₂/E₃, both scalar thresholds E₄ and Gordon envelope E₅ match T648–742. Discrete E₁ scales by cal, the other bounds by √cal, and E₅ uses 2.58 with cal ≤ 1.001 as in T1156–1192. The five tail events, martingale law, calibration construction, covering argument and probabilistic union over rounds are absent. An aggregate good-event hypothesis does not encode each of those results.
- L4797–4819 assumes the large-n empirical inequality and bounds the small branch using error ≤ 1. It proves a count bound for arbitrary candidate vectors, without enforcing a unit vector, privacy or a probability law. L4859–4869 gives correct polynomial dominance under D ≤ K,n. It does not derive costs from an implementation or substitute the sample bounds.
- L5276–5372 proves the single nearby vector estimate for an extremal eigenpair, including w ⟂ u, vanishing cross term, ‖w‖² ≤ 1/16 and the 7/8 lower bound. The square-root log constant is below 2.58. These are faithful parts of Remark 2. No finite net or discrete mechanism is produced.

### Section 5 · Controls and disclosure

The Bool zero-measure controls use unit mass on the universe. The identity Dirac control uses failure of absolute continuity at order two on distinct neighbors. It tests that example, without asserting a universal result for arbitrary adjacency. The spectral, ball and one-step trajectory witnesses are concrete. The one-step witness tests recurrence consistency only. The strong residual hypotheses received separate checks above.

The scope block L30–60 is candid about missing integer extraction, external literature, machine operations and discrete sampling. Its claim of fully instantiated adaptive privacy is false. Its description of utility omits the missing execution law, parameter linkage and sample-to-population construction. The probability-guard statement is accurate for privacy alone. The automated gate checks logical dependencies and declaration metadata. It cannot certify any of these semantic connections.

**Acceptance criterion.** A revision claiming the paper's main theorem should expose a single law for the adaptive transcript and returned learner, prove privacy for that law, and derive its utility at the stated sample threshold under clearly enumerated residual external assumptions. Otherwise narrow the advertised scope to the verified component results.

## Reproduction appendix

The temporary directory was `/tmp/round1p06.txwa3P`. The unmodified target was copied to Target.lean and compiled there with `lake env lean -R "$p" -o "$p/Target.olean" "$p/Target.lean"`. With that directory prepended to the lake environment's LEAN_PATH, the exact Probe.lean below exited 0 with no diagnostics. Probe numbers refer to lines within this block. Temporary files are unnecessary for interpreting the results.

<details>
<summary>Adversarial Lean probes and full-range budget proof</summary>

```lean
import Target
open DPTheory DPTheory.Paper06 MeasureTheory
open scoped ENNReal Matrix
noncomputable section
set_option maxRecDepth 8192

def never (R : ℕ) : Alg1Trace 2 1 R :=
  ⟨fun _ => 1, rfl, fun _ => False, fun _ => 0⟩

example : (0 : Measure Unit) {_ω | ¬ ∃ r : Fin (roundCount 2 (1/4)),
    (never _).halted r ∧ (never _).w_out r ≠ 0 ∧
    empErr (fun _ : Fin 1 => ![(1:ℝ),1]) ((never _).w_out r) < (1/4:ℝ)/4} ≤
    ENNReal.ofReal ((1/4:ℝ)/2) := by
  have b := witness_lemma1_bool_d2
  let v : Fin 2 → ℝ := ![1,1]
  have e : 1 / (2 * (1:ℝ) * Real.sqrt 2 * l2Norm v) = 1/4 := by
    norm_num [v, l2Norm, normSq, Fin.sum_univ_two, mul_assoc, Real.mul_self_sqrt]
  change 0 < 1 / (2 * (1:ℝ) * Real.sqrt 2 * l2Norm v) ∧ _ at b
  have ball := b.2.2
  simp only [v] at e
  rw [e] at ball
  exact theorem2_part1_homogeneous_lp (0 : Measure Unit) (D:=2) (n:=1) (K:=1)
    (α:=1/4) (β:=1/4) (ρ₀:=1/4) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => ![(1:ℝ),1]) (by intro i h; have := congrFun h 0; simp at this)
    _ ball (fun _ => never _) ∅ (by simp) (by simp)

example : (0 : Measure Unit) { _ω | (1:ℝ) > 1/4 } ≤ ENNReal.ofReal (1/4) :=
  theorem2_part2_pac_halfspaces (0 : Measure Unit) (D:=2) (n:=1)
    (α:=1/4) (β:=1/4) (by norm_num) (fun _ => 0) (fun _ => 0)
    (fun _ => 1) (by simp) (by simp)

example : (Measure.dirac ()) { _ω | (-42:ℝ) > 1/4 } ≤ ENNReal.ofReal (1/4) :=
  theorem2_part2_pac_halfspaces (Measure.dirac ()) (D:=2) (n:=0)
    (α:=1/4) (β:=1/4) (by norm_num) (fun _ => 0) (fun _ => 0)
    (fun _ => -42) (by norm_num [empErr]) (by norm_num)

example : ∃ (M : (Fin 10 → Fin 2 → ℝ) → Measure (Fin 1 → RoundTranscript 2 2)),
      ProbZCDP M HammingAdj (rhoBudget 1 (1 / 4)) ∧
      ProbApproxDP (fun S => (M S).map id) HammingAdj 1 (1 / 4) := by
  let M : (Fin 10 → Fin 2 → ℝ) → Measure (Fin 1 → RoundTranscript 2 2) :=
    fun _ => Measure.dirac (fun _ => (((0,0),0),0))
  have hz : ProbZCDP M HammingAdj (rhoBudget 1 (1/4)) := by
    refine ⟨fun _ => by unfold M; infer_instance,
      (rhoBudget_props (by norm_num) (by norm_num) (by norm_num)).1.le, ?_⟩
    intro x y _ r hr
    simp [M]
  exact ⟨M, hz, probApproxDP_postprocess_map
    (probZCDP_toProbApproxDP_calibrated (by norm_num) (by norm_num) (by norm_num) hz) measurable_id⟩

def bad : Fin 2 → Fin 2 → ℝ := ![![1,0], ![-1,0]]
lemma badNorm (i : Fin 2) : l2Norm (bad i) = 1 := by
  fin_cases i <;> norm_num [bad,l2Norm,normSq,Fin.sum_univ_two]
lemma badGrad : gradEmpPsi (1/16) bad 0 = 0 := by
  ext i
  fin_cases i <;> norm_num [gradEmpPsi, bad, Fin.sum_univ_two, dot, qGamma,clip]
def badTr : LCTrajectory 2 2 640 where
  γ := 1/16
  hγ := by norm_num
  hn := by decide
  hK := by decide
  S_tilde := bad
  hnorm := fun i => (badNorm i).le
  ξ := fun _ => 0
  y := fun _ => 0
  z := fun _ => 0
  x := fun _ => 0
  hy0 := rfl
  hz0 := rfl
  hx_def := by simp
  hy_step := by simp only [badGrad]; simp [projBall]
  hz_step := by simp only [badGrad]; simp [projBall]

example : feasibleCone bad = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro u h
  have a := h 0
  have b := h 1
  norm_num [bad,dot,Fin.sum_univ_two] at a b
  linarith

example : (5/32:ℝ)*(1/16) < empDualMass badTr.γ badTr.x badTr.S_tilde + 0 := by
  have pre : badTr.S_tilde = precondDataset 1 bad := by
    funext i
    change bad i = _
    simp [precondDataset,normalizeVec,badNorm]
  have hi : rAGD badTr ≤ (1/16) * badTr.γ / 8 := by
    norm_num [rAGD,badTr,l2Norm,normSq,dot]
  have hg := lemma3_cone_volume_growth (by decide : 2 ≤ 2) (by decide : 0 < 2)
    (by decide : 0 < 640) (α_emp:=1/16) (by norm_num) (by norm_num)
    bad (fun i h => by have := badNorm i; simp [h,l2Norm,normSq] at this)
    1 (by simp) badTr (by norm_num [badTr]) pre 0 0 0 (by simp) hi
    (by norm_num) (by norm_num) (by intro v; simp only [Matrix.zero_mulVec]; have := l2Norm_nonneg v; norm_num [l2Norm,normSq] at *)
  have hh : empH badTr.γ badTr.S_tilde (badTr.y (Fin.last 640)) + 0 > (3/4:ℝ)*(1/16) := by
    change empH (1/16) bad 0 + 0 > _
    rw [empH_zero (by decide) (by norm_num)]
    norm_num
  dsimp only at hg
  exact (hg.2 hh).1

example : (Measure.dirac ()) {_ω | (-42:ℝ) > 1/4 } ≤ ENNReal.ofReal (1/4) :=
  theorem2_part2_pac_halfspaces (Measure.dirac ()) (D:=2) (n:=1)
    (α:=1/4) (β:=1/4) (by norm_num) (fun _ _ => ![1,0]) (fun _ => ![1,0])
    (fun _ => -42) (by norm_num [empErr,dot,Fin.sum_univ_two]) (by norm_num)

example : ∃ M : (Fin 1 → Fin 2 → ℝ) → Measure (Fin 2 → RoundTranscript 2 1),
    ProbZCDP M HammingAdj (rhoBudget 1 (1/4)) ∧
    ProbApproxDP (fun S => (M S).map (fun _ => (0 : Fin 2 → ℝ))) HammingAdj 1 (1/4) := by
  have ht := theorem1_alg1_schedule_probZCDP_and_probApproxDP (D:=2) (n:=1) (K:=1) (R:=2)
    (ε:=1) (δ:=1/4) (by norm_num) (by norm_num) (by norm_num) (1/16)
    (by decide) (by decide) (by decide) (fun _ => 0) (fun _ => (0 : Fin 2 → ℝ)) measurable_const
  exact ⟨_,ht⟩

example {ε δ : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) (hd : 0 < δ) (hd1 : δ < 1/2) :
    ε^2 / (8 * Real.log (1/δ)) ≤ rhoBudget ε δ := by
  set L := Real.log (1/δ)
  have hl : 1/2 ≤ L := by
    have := Real.log_le_sub_one_of_pos hd
    rw [show L = -Real.log δ by simp [L]]
    linarith
  have h := (rhoBudget_props he hd (by linarith)).2.1
  change rhoBudget ε δ + 2 * Real.sqrt (rhoBudget ε δ * L) = ε at h
  have hp := (rhoBudget_props he hd (by linarith)).1
  have hs := Real.sq_sqrt (mul_pos hp (by linarith : 0 < L)).le
  have ht : 0 ≤ Real.sqrt (rhoBudget ε δ * L) := Real.sqrt_nonneg _
  rw [div_le_iff₀ (by linarith : 0 < 8 * L)]
  nlinarith [mul_le_mul_of_nonneg_left (show 2*ε ≤ 4*L by linarith) hp.le,
    sq_nonneg (rhoBudget ε δ)]
```

</details>

<details>
<summary>Independent traversal appended to a separate copy of the target</summary>

```lean

open Lean Elab Command in
run_cmd do
  let e ← getEnv
  for (n,i) in e.constants.map₂.toList do
    let a ← liftCoreM (Lean.collectAxioms n)
    let k := match i with
      | .axiomInfo _ => "AXIOM"
      | .opaqueInfo _ => "OPAQUE"
      | .defnInfo _ => "def"
      | .thmInfo _ => "thm"
      | .inductInfo _ => "ind"
      | .recInfo _ => "rec"
      | .ctorInfo _ => "ctor"
      | _ => "other"
    logInfo m!"ROW {n} {k} {i.isUnsafe} {i.isPartial} {Lean.isExtern e n} {repr (Lean.Compiler.getImplementedBy? e n)} {a}"
    if i.isUnsafe || i.isPartial then
      logInfo m!"BODY {n} {i.type} {i.value? (allowOpaque := true)}"
```

</details>

<details>
<summary>All 434 distinct declarations, kind and transitive axiom set</summary>

Private names reflect the temporary elaboration. A dash denotes an empty dependency set. All rows had false unsafe, partial and extern flags and no implementation override. Sorted inventory SHA-256 is `4382efbb1c663560726cb613516e4889674a1c07bb7a4a5947a33497b92bea0c`.

```text
DPTheory.Paper06.Alg1PrivacySpec ind propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec._sizeOf_1 def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec._sizeOf_inst def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.casesOn def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.ctorIdx def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.hK thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.hR thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.hn thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.hρ_pos thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.mk ctor propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.mk._flat_ctor def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.mk.inj thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.mk.injEq thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.mk.noConfusion def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.mk.sizeOf_spec thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.noConfusion def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.noConfusionType def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.rec rec propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.recOn def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.varG def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.varG._proof_1 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.varG._proof_2 thm propext
DPTheory.Paper06.Alg1PrivacySpec.varG._proof_3 thm propext
DPTheory.Paper06.Alg1PrivacySpec.varG_ne_zero thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.varL def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.varL._proof_1 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.varL_ne_zero thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.varM def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.varM._proof_1 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.varM_ne_zero thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.varZ def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.varZ_ne_zero thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.γ def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1PrivacySpec.ρ_round def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1Trace ind propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1Trace.B def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1Trace.B0_eq thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1Trace._sizeOf_1 def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1Trace._sizeOf_inst def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1Trace.casesOn def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1Trace.ctorIdx def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1Trace.halted def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1Trace.mk ctor propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1Trace.mk._flat_ctor def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1Trace.mk.inj thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1Trace.mk.injEq thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1Trace.mk.noConfusion def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1Trace.mk.sizeOf_spec thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1Trace.noConfusion def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1Trace.noConfusionType def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1Trace.rec rec propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1Trace.recOn def propext,Classical.choice,Quot.sound
DPTheory.Paper06.Alg1Trace.w_out def propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory ind propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.S_tilde def propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory._sizeOf_1 def propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory._sizeOf_inst def propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.casesOn def propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.ctorIdx def propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.hK thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.hn thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.hnorm thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.hx_def thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.hy0 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.hy_step thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.hz0 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.hz_step thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.hγ thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.mk ctor propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.mk._flat_ctor def propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.mk.inj thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.mk.injEq thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.mk.noConfusion def propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.mk.sizeOf_spec thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.noConfusion def propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.noConfusionType def propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.rec rec propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.recOn def propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.x def propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.y def propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.y_mem_ball thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.z def propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.z_mem_ball thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.γ def propext,Classical.choice,Quot.sound
DPTheory.Paper06.LCTrajectory.ξ def propext,Classical.choice,Quot.sound
DPTheory.Paper06.MatLe def propext,Classical.choice,Quot.sound
DPTheory.Paper06.OpNormLe def propext,Classical.choice,Quot.sound
DPTheory.Paper06.RoundTranscript def propext,Classical.choice,Quot.sound
DPTheory.Paper06.abs_dot_le_l2Norm_mul thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.access1_grad_sensitivity thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.access2_empH_sensitivity thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.access3_dualMass_sensitivity thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.access4_secondMoment_sensitivity thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.alg1Access1Measure def propext,Classical.choice,Quot.sound
DPTheory.Paper06.alg1Access1Measure._proof_1 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.alg1Access1Measure_probZCDP thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.alg1Access2Measure def propext,Classical.choice,Quot.sound
DPTheory.Paper06.alg1Access2Measure._proof_1 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.alg1Access2Measure_probZCDP thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.alg1Access3Measure def propext,Classical.choice,Quot.sound
DPTheory.Paper06.alg1Access3Measure._proof_1 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.alg1Access3Measure_probZCDP thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.alg1RoundMeasure def propext,Classical.choice,Quot.sound
DPTheory.Paper06.alg1RoundMeasure._proof_1 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.alg1RoundMeasure_probZCDP thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.alphaLC def propext,Classical.choice,Quot.sound
DPTheory.Paper06.alphaLC_pos thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.bigALC def propext,Classical.choice,Quot.sound
DPTheory.Paper06.bigALCPrev def propext,Classical.choice,Quot.sound
DPTheory.Paper06.bigALCPrev.eq_1 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.bigALCPrev_succ thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.bigALCPrev_zero thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.bigALC_eq_div thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.bigALC_mul_one_sub_tau thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.bigALC_pos thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.bigALC_sub_prev thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.clip def propext,Classical.choice,Quot.sound
DPTheory.Paper06.clip_eq_left thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.clip_eq_right thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.clip_eq_self thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.clip_ge_left thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.clip_le_right thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.det_le_det_of_loewner thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.deterministic_nonconstant_not_probZCDP thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.dist_toEuclid thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.dot def propext,Classical.choice,Quot.sound
DPTheory.Paper06.dot.eq_1 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.dot_add_left thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.dot_add_right thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.dot_comm thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.dot_le_l2Norm_mul thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.dot_mulVec_eq_star_dotProduct thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.dot_mulVec_transpose thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.dot_neg_left thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.dot_neg_right thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.dot_self thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.dot_smul_left thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.dot_smul_right thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.dot_sq_le_normSq_mul thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.dot_sub_left thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.dot_sub_right thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.dot_sum_left thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.dot_sum_right thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.dot_zero_left thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.dot_zero_right thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.empDualMass def propext,Classical.choice,Quot.sound
DPTheory.Paper06.empDualVec def propext,Classical.choice,Quot.sound
DPTheory.Paper06.empErr def propext,Classical.choice,Quot.sound
DPTheory.Paper06.empH def propext,Classical.choice,Quot.sound
DPTheory.Paper06.empH_zero thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.empPsi def propext,Classical.choice,Quot.sound
DPTheory.Paper06.empPsi_convex_and_smooth thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.empSecondMomentMat def propext,Classical.choice,Quot.sound
DPTheory.Paper06.empSecondMomentMat.eq_1 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.feasibleCone def propext,Classical.choice,Quot.sound
DPTheory.Paper06.flattenMat def propext,Classical.choice,Quot.sound
DPTheory.Paper06.flattenMat.eq_1 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.frobNorm def propext,Classical.choice,Quot.sound
DPTheory.Paper06.frobNormSq def propext,Classical.choice,Quot.sound
DPTheory.Paper06.frobNormSq_outer thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.gaussianRealKernel def propext,Classical.choice,Quot.sound
DPTheory.Paper06.gaussianRealKernel.congr_simp thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.gaussianReal_eq_withDensity_ratio thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.gaussianVecKernel def propext,Classical.choice,Quot.sound
DPTheory.Paper06.gaussianVecKernel.congr_simp thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.gaussianVecMeasure def propext,Classical.choice,Quot.sound
DPTheory.Paper06.gaussianVecMeasure.eq_1 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.gaussianVecMeasure_eq_withDensity_ratio thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.gaussianVecMeasure_eq_withDensity_volume thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.gaussianVecPDF def propext,Classical.choice,Quot.sound
DPTheory.Paper06.gaussianVecPDF.eq_1 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.gaussianVecRatio def propext,Classical.choice,Quot.sound
DPTheory.Paper06.gaussianVecRatio.eq_1 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.gradEmpPsi def propext,Classical.choice,Quot.sound
DPTheory.Paper06.gradEmpPsi.eq_1 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.hGamma def propext,Classical.choice,Quot.sound
DPTheory.Paper06.hGamma.eq_1 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.hGamma_eq_min thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.hGamma_le_one thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.hGamma_nonneg thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.hGamma_of_ge thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.hGamma_of_mem thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.hGamma_of_nonpos thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.halting_sandwich thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.halting_sandwich_pointwise thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.hammingAdj_exists_diff thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.instIsMarkovKernelGaussianReal thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.instIsMarkovKernelGaussianVec thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.instIsProbabilityMeasureGaussianVecMeasure thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.inv_two_alpha_tau_gt thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.l2Norm def propext,Classical.choice,Quot.sound
DPTheory.Paper06.l2Norm.eq_1 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.l2Norm_add_le thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.l2Norm_eq_zero_iff thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.l2Norm_neg thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.l2Norm_nonneg thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.l2Norm_normalizeVec_eq_one thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.l2Norm_normalizeVec_le_one thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.l2Norm_smul thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.l2Norm_sq thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.l2Norm_sub_le thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.l2Norm_sum_le thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.lcAllQueryPoints def propext,Classical.choice,Quot.sound
DPTheory.Paper06.lcAllQueryPoints._proof_1 thm -
DPTheory.Paper06.lcQueryPoint def propext,Classical.choice,Quot.sound
DPTheory.Paper06.lcState def propext,Classical.choice,Quot.sound
DPTheory.Paper06.lcState._f def propext,Classical.choice,Quot.sound
DPTheory.Paper06.lcState._proof_1 thm propext
DPTheory.Paper06.lcState._sunfold def propext,Classical.choice,Quot.sound
DPTheory.Paper06.lcState.match_1 def propext,Classical.choice,Quot.sound
DPTheory.Paper06.lcWeight def propext,Classical.choice,Quot.sound
DPTheory.Paper06.lemma1_hadamard_norm_to_roundness thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.lemma1_roundness_ball_inscribed thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.lemma1_roundness_bool_log thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.lemma1_roundness_volume_ratio thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.lemma2_accelerated_primal_dual thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.lemma3_cone_volume_growth thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.lemma4_fp_volume_growth_factor thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.lemma4_part1_unconditional_conditioning thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.lemma4_perturbed_bounds_and_halting_sandwich thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.lintegral_gaussianPDF_ratio_rpow thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.lintegral_gaussianVecRatio_rpow thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.localDualWeight def propext,Classical.choice,Quot.sound
DPTheory.Paper06.localDualWeight_le_one thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.localDualWeight_nonneg thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.measurable_const_smul_vec thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.measurable_dot_left thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.measurable_empDualMass thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.measurable_empH thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.measurable_empSecondMomentFlat thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.measurable_gaussianPDF_comp thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.measurable_gaussianPDF_uncurry thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.measurable_gaussianReal_comp thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.measurable_gaussianVecMeasure_comp thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.measurable_gradEmpPsi thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.measurable_hGamma thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.measurable_l2Norm thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.measurable_lcAllQueryPoints thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.measurable_lcQueryPoint thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.measurable_lcState thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.measurable_lcState._f def propext,Classical.choice,Quot.sound
DPTheory.Paper06.measurable_localDualWeight thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.measurable_projBall thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.measurable_qGamma thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.normSq def propext,Classical.choice,Quot.sound
DPTheory.Paper06.normSq.eq_1 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.normSq_add thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.normSq_eq_zero_iff thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.normSq_flattenMat thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.normSq_neg thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.normSq_nonneg thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.normSq_smul thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.normSq_star_eigenvectorUnitary_mulVec thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.normSq_sub thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.norm_toEuclid thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.normalizeVec def propext,Classical.choice,Quot.sound
DPTheory.Paper06.normalizeVec.eq_1 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.one_add_sum_le_prod_one_add thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.one_le_prod_real thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.opNormLe_abs_quad thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.pd_pointwise_ge thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.pd_pointwise_identity thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.precondDataset def propext,Classical.choice,Quot.sound
DPTheory.Paper06.precondDataset.eq_1 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.precondDataset_norm_le_one thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.probApproxDP_postprocess_map thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.probZCDP_adaptive_compProd_gaussianReal thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.probZCDP_adaptive_compProd_gaussianVec thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.probZCDP_adaptive_pi_gaussianVec thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.probZCDP_adaptive_pi_of_density thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.probZCDP_map_equiv thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.probZCDP_toProbApproxDP thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.probZCDP_toProbApproxDP_calibrated thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.projBall def propext,Classical.choice,Quot.sound
DPTheory.Paper06.projBall_mem thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.projBall_optimality thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.projBall_prox_max thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.psiGamma def propext,Classical.choice,Quot.sound
DPTheory.Paper06.psiGamma._proof_1 thm propext
DPTheory.Paper06.psiGamma_convex_and_smooth thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.psiGamma_lipschitz thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.psiGamma_nonneg thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.qGamma def propext,Classical.choice,Quot.sound
DPTheory.Paper06.qGamma_le_one thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.qGamma_lipschitz thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.qGamma_nonneg thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.qGamma_of_ge thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.qGamma_of_mem thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.qGamma_of_nonpos thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.rAGD def propext,Classical.choice,Quot.sound
DPTheory.Paper06.remark1_momentum_noise_cancellation thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.remark2_quarter_net_constant thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.remark2_quarter_net_eigen_bound thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.renyiDiv_compProd_of_density thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.renyiDiv_extract_moment thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.renyiDiv_le_of_moment thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.renyiDiv_map_equiv thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.renyiDiv_pi_le_sum thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.renyiDiv_prod_le_add thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.rhoBudget def propext,Classical.choice,Quot.sound
DPTheory.Paper06.rhoBudget_ge_standard thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.rhoBudget_props thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.roundCount def propext,Classical.choice,Quot.sound
DPTheory.Paper06.roundCount_props thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.smul_mat_mulVec thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.smul_one_mulVec thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.specMap def propext,Classical.choice,Quot.sound
DPTheory.Paper06.specMap.congr_simp thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.specMap_det thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.specMap_eigenvalue_ge_of_loewner thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.specMap_id thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.specMap_isHermitian thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.specMap_mul thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.specMap_one thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.specMap_quadForm thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.sq_le_two_pow_two_mul_sub_one thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.sum_alphaLC thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.sum_fin_succ_eq thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.sum_sq_fin_succ thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.table2_constant_1300_continuous thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.table2_constant_1300_discrete thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.tauLC def propext,Classical.choice,Quot.sound
DPTheory.Paper06.tauLC_le_one thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.tauLC_pos thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.theorem1_alg1_schedule_probZCDP_and_probApproxDP thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.theorem1_privacy_adaptive_probApproxDP thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.theorem1_privacy_adaptive_probZCDP thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.theorem2_arithmetic_complexity thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.theorem2_part1_absolute_violations thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.theorem2_part1_homogeneous_lp thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.theorem2_part2_pac_halfspaces thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.theorem2_volume_contradiction_termination thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.toEuclid def propext,Classical.choice,Quot.sound
DPTheory.Paper06.toEuclid._proof_1 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.toEuclid.eq_1 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.unconditional_rescaling_conditioning thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.unitBall def propext,Classical.choice,Quot.sound
DPTheory.Paper06.unitSphere def propext,Classical.choice,Quot.sound
DPTheory.Paper06.volume_growth_constant_bounds thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.witness_lemma1_bool_d2 thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.witness_lemma2_primal_dual_concrete thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.witness_theorem1_alg1_concrete thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.witness_unconditional_rescaling_adversarial thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.zero_measure_not_probApproxDP thm propext,Classical.choice,Quot.sound
DPTheory.Paper06.zero_measure_not_probZCDP thm propext,Classical.choice,Quot.sound
MeasurableEquiv.piFinSuccAbove.eq_1 thm propext,Classical.choice,Quot.sound
MeasurableEquiv.prodComm.eq_1 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.bigALC_eq_div._simp_1_1 thm propext
_private._stdin.0.DPTheory.Paper06.bigALC_eq_div._simp_1_2 thm propext
_private._stdin.0.DPTheory.Paper06.bigALC_eq_div._simp_1_3 thm propext
_private._stdin.0.DPTheory.Paper06.bigALC_eq_div._simp_1_4 thm propext
_private._stdin.0.DPTheory.Paper06.bigALC_eq_div._simp_1_5 thm propext
_private._stdin.0.DPTheory.Paper06.bigALC_eq_div._simp_1_6 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.bigALC_eq_div._simp_1_7 thm propext
_private._stdin.0.DPTheory.Paper06.bigALC_mul_one_sub_tau._simp_1_1 thm propext
_private._stdin.0.DPTheory.Paper06.bigALC_mul_one_sub_tau._simp_1_2 thm propext
_private._stdin.0.DPTheory.Paper06.bigALC_mul_one_sub_tau._simp_1_3 thm propext
_private._stdin.0.DPTheory.Paper06.bigALC_mul_one_sub_tau._simp_1_4 thm propext
_private._stdin.0.DPTheory.Paper06.bigALC_mul_one_sub_tau._simp_1_5 thm propext
_private._stdin.0.DPTheory.Paper06.bigALC_mul_one_sub_tau._simp_1_6 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.bigALC_mul_one_sub_tau._simp_1_7 thm propext
_private._stdin.0.DPTheory.Paper06.deterministic_nonconstant_not_probZCDP.match_1_1 def propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.frobNormSq_outer._simp_1_1 thm propext,Quot.sound
_private._stdin.0.DPTheory.Paper06.frobNormSq_outer._simp_1_2 thm propext,Quot.sound
_private._stdin.0.DPTheory.Paper06.hammingAdj_exists_diff._proof_1_1 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.instIsMarkovKernelGaussianReal._proof_1 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.instIsProbabilityMeasureGaussianVecMeasure._proof_1 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.lemma1_hadamard_norm_to_roundness._proof_1_1 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.lemma1_roundness_ball_inscribed._proof_1_1 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.lemma1_roundness_bool_log._proof_1_1 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.lemma2_accelerated_primal_dual._proof_1_1 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.lemma2_accelerated_primal_dual._proof_1_2 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.lemma2_accelerated_primal_dual._proof_1_3 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.lemma2_accelerated_primal_dual._proof_1_4 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.lemma2_accelerated_primal_dual._simp_1_10 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.lemma2_accelerated_primal_dual._simp_1_11 thm propext
_private._stdin.0.DPTheory.Paper06.lemma2_accelerated_primal_dual._simp_1_5 thm propext
_private._stdin.0.DPTheory.Paper06.lemma2_accelerated_primal_dual._simp_1_6 thm propext
_private._stdin.0.DPTheory.Paper06.lemma2_accelerated_primal_dual._simp_1_7 thm propext
_private._stdin.0.DPTheory.Paper06.lemma2_accelerated_primal_dual._simp_1_8 thm propext
_private._stdin.0.DPTheory.Paper06.lemma2_accelerated_primal_dual._simp_1_9 thm propext
_private._stdin.0.DPTheory.Paper06.lemma3_cone_volume_growth._proof_1_1 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.lemma3_cone_volume_growth._proof_1_19 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.lemma3_cone_volume_growth._simp_1_10 thm propext
_private._stdin.0.DPTheory.Paper06.lemma3_cone_volume_growth._simp_1_4 thm propext
_private._stdin.0.DPTheory.Paper06.lemma3_cone_volume_growth._simp_1_5 thm propext
_private._stdin.0.DPTheory.Paper06.lemma3_cone_volume_growth._simp_1_6 thm propext
_private._stdin.0.DPTheory.Paper06.lemma3_cone_volume_growth._simp_1_7 thm propext
_private._stdin.0.DPTheory.Paper06.lemma3_cone_volume_growth._simp_1_8 thm propext
_private._stdin.0.DPTheory.Paper06.lemma3_cone_volume_growth._simp_1_9 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.lemma3_cone_volume_growth.match_1_12 def propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.lemma3_cone_volume_growth.match_1_14 def propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.lemma3_cone_volume_growth.match_1_20 def propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.lemma4_fp_volume_growth_factor._proof_1_1 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.lemma4_part1_unconditional_conditioning._proof_1_1 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.lemma4_part1_unconditional_conditioning._proof_1_2 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.lemma4_part1_unconditional_conditioning._proof_1_3 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.lemma4_part1_unconditional_conditioning._proof_1_4 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.lemma4_perturbed_bounds_and_halting_sandwich._simp_1_1 thm propext
_private._stdin.0.DPTheory.Paper06.lemma4_perturbed_bounds_and_halting_sandwich._simp_1_2 thm propext
_private._stdin.0.DPTheory.Paper06.lemma4_perturbed_bounds_and_halting_sandwich._simp_1_3 thm propext
_private._stdin.0.DPTheory.Paper06.lemma4_perturbed_bounds_and_halting_sandwich._simp_1_4 thm propext
_private._stdin.0.DPTheory.Paper06.lemma4_perturbed_bounds_and_halting_sandwich._simp_1_5 thm propext
_private._stdin.0.DPTheory.Paper06.lemma4_perturbed_bounds_and_halting_sandwich._simp_1_6 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.lemma4_perturbed_bounds_and_halting_sandwich._simp_1_7 thm propext
_private._stdin.0.DPTheory.Paper06.measurable_gaussianReal_comp.match_1_1 def propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.measurable_gaussianVecMeasure_comp.match_1_1 def propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.measurable_lcState.match_1_1 def -
_private._stdin.0.DPTheory.Paper06.probZCDP_adaptive_pi_gaussianVec.match_1_1 def propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.probZCDP_adaptive_pi_of_density.match_1_1 def -
_private._stdin.0.DPTheory.Paper06.projBall_prox_max._simp_1_1 thm propext
_private._stdin.0.DPTheory.Paper06.projBall_prox_max._simp_1_2 thm propext
_private._stdin.0.DPTheory.Paper06.projBall_prox_max._simp_1_3 thm propext
_private._stdin.0.DPTheory.Paper06.projBall_prox_max._simp_1_4 thm propext
_private._stdin.0.DPTheory.Paper06.projBall_prox_max._simp_1_5 thm propext
_private._stdin.0.DPTheory.Paper06.projBall_prox_max._simp_1_6 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.projBall_prox_max._simp_1_7 thm propext
_private._stdin.0.DPTheory.Paper06.sq_le_two_pow_two_mul_sub_one._proof_1_1 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.sq_le_two_pow_two_mul_sub_one._proof_1_2 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.sq_le_two_pow_two_mul_sub_one._proof_1_3 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.table2_constant_1300_continuous._proof_1_1 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.table2_constant_1300_discrete._proof_1_1 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.theorem2_arithmetic_complexity._proof_1_1 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.theorem2_part1_homogeneous_lp._proof_1_1 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.theorem2_part1_homogeneous_lp._proof_1_4 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.theorem2_part1_homogeneous_lp.match_1_2 def propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.theorem2_volume_contradiction_termination._proof_1_3 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.theorem2_volume_contradiction_termination._proof_1_4 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.theorem2_volume_contradiction_termination._proof_1_5 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.theorem2_volume_contradiction_termination._proof_1_6 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.theorem2_volume_contradiction_termination._proof_1_7 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.theorem2_volume_contradiction_termination._simp_1_8 thm propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.theorem2_volume_contradiction_termination.match_1_1 def propext,Classical.choice,Quot.sound
_private._stdin.0.DPTheory.Paper06.witness_lemma1_bool_d2._proof_1_1 thm propext,Classical.choice,Quot.sound
```

</details>
