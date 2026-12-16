# Paper 11 · Round-2 Lean 4 sign-off audit

**MAJOR REVISION.** The main remaining issue is the distance between the advertised conditional inputs and the actual population theorems. Theorem 1 and Theorem 3(2) accept the generalization estimates the learning-model lemmas are supposed to supply. Theorem 2 derives the peeled estimates, but only on the active branch and from already integrated ball-supremum bounds. I would sign off the transcript, the empirical reduction, the ERM upper bound, the lower-bound constructions and the shared-curvature repair separately. I found no contradiction in the Lean conclusions.

L refers to [the audited module](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper11_NonConvexSCO.lean), T to [the source paper](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob13_book.tex). The identifiers below follow the [Round-1 report](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/REVIEW_Paper11_ASTRA.md). I distinguish conditional theorems from the paper statements and from their descriptions in the module. A valid conditional inequality can leave a substantive part of the proof open.

## Decision and required repairs

1. **Connect the generalization results or narrow the scope explicitly** (P1-1, P1-2, P0-2). L53–64 describes general-space chain-rule and product-law MGF inputs. L5311–5321 and L8702–8707 require the resulting expectation bounds. Supply Markov kernels agreeing pointwise with the mechanisms, apply the learning-model lemmas with the KL and MGF hypotheses, and convert the joint integrals with `Measure.integral_compProd`. In the general Fact 1 interface control the actual joint KL including finiteness. Where the connection remains external, name the exact expectation inequalities in the scope table.
2. **Finish or delimit Theorem 2** (P0-1). Add the public exit case and accurately describe the active-case interface. If the intended external result is just a finite maximum estimate, derive the ball estimates from a cardinality-controlled net and that estimate.
3. **Correct the witness and the equality claim** (P1-7, P2-1). Both discrepancies have concrete counterexamples below. Qualify Proposition 1's smoothness scope and Proposition 4's almost-sure selector convention.

## Round-1 disposition

### P0-1 · Theorem 2 — substantial repair, incomplete coverage

L5508–5537 and L6015–6225 match T665–695. The exact factor is `(q−1)/(4q²)`, zero at q=1. Given the active K bound and positive parameters, `spiderTranscriptMech_iterate_second_moment` uses the actual tracking-error moments, bounds each velocity second moment by 36L², and proves integrability and the R₀² bound through t=Kq, including endpoint and independent uniform output. The caller obtains the K bound from the iteration theorem.

L6297–6675 partitions the entire space into measurable disjoint shells, bounds shell probabilities by Markov, applies set-integral Cauchy–Schwarz and controls the countable sums. `peeled_shell_recombination` needs a dominating process and its moment estimates, as expected. L6790–7025 transfers both radii to the joint laws, applies recombination twice, uses the segment identity for the normalized endpoint error, and supplies empirical utility. This fixes the arbitrary-constant problem of L5888. The constants are 5√2(√3+10) and 650, giving the additional √1300 in the final first term and the correct √(d log(en)/n) dependence.

Two limits remain relative to T511–517 and T665–772.

* [`theorem2_peeled_full_budget_output`](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper11_NonConvexSCO.lean:6689) at L6696–6697 requires u<1 and mu²<1. At d=n=1 every allowed calibration has 0<ρ<1 so u>1. This is a valid input to the paper. L4766 and L4834 handle the exit law and privacy. L6689 does not give its population rate. The scalar L5888 requires active-style estimates and does not close this case. Bound the exit risk by L and absorb it using u≥1 or m^(1/3)u^(2/3)≥1 and the calibration.
* L6259 `ballGradSup_le_net` proves discretization given a nonempty covering set. L6730–6741 `hZ_mink` already bounds the L₂ and L₄ norms of **the entire ball supremum for every R≥0**. The caller never invokes the net lemma. The covering cardinality, union bound, integration and Minkowski step in T698–730 are outside this derivation. L5693 simplifies supplied scalar bounds. L6699–6733 also asks for the segment FTC identity and interval integrability, matching Markov kernels, joint measurability and integrability including second moments. L65–69 and L6685–6688 underdescribe this interface. The hypotheses are considerably more specific than the old final-rate assumptions.

### P0-2 · Theorem 3 — ERM and lower-bound core repaired, SCO transfer conditional

* **ERM upper, L8374–8672 versus T779–851.** [`theorem3_part1_erm_upper_bound`](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper11_NonConvexSCO.lean:8624). Localization uses a genuine derivative and gap, compact minimization and interior first-order optimality. The exported conclusion is existence of a small-gradient point. The proof uses restricted Lebesgue volume, a good ball, exponential tails and tail integration. `alg2ERM` uses the stated r and R. `theorem3_part1_erm_upper_bound` gives guarded pure privacy on all datasets and the integral bound for every gap-admissible S. The explicit derivative premise matches the paper. Round 1's arbitrary objective with a fictitious zero gradient no longer works here.
* **SCO upper, L8676–8857 versus T853–878.** [`theorem3_part2_sco_upper_bound`](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper11_NonConvexSCO.lean:8689). The cap, two pure privacy budgets, adjacent KL ≤ ε′²/2, deterministic population localization, i.i.d. empirical deviation there, and final risk arithmetic are real. The premise `hGen` is exactly the expected output gradient gap ≤ L/√n + Lε′. Adjacent KL and the i.i.d. estimate at a fixed point do not by themselves discharge it in this proof. The result also assumes the population derivative, gap, measurability and integrability. This is a useful conditional SCO theorem.
* **Geometry and ERM lower, L8858–9486.** [`theorem3_part3_erm_lower_bound_ge16`](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper11_NonConvexSCO.lean:9155) and [`theorem3_part3_erm_lower_bound_small_n`](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper11_NonConvexSCO.lean:9314). The differentiable funnel, optional zero example, smoothness and descent are certified. `exists_euclidean_packing` derives a separated packing from volume and maximality. For n≥16, an admissible family is chosen before quantifying over the private algorithm. Rounding and disjoint success balls give expected norm ≥ p₁L′/(4√2) on some member. For 1≤n<16 the adjacent pair along ±r₀e₁ works in every positive dimension and gives a maximum ≥ L′/(30√2e). Both require 0<ε≤1 as in T547–552.
* **SCO privacy lower, L9487–9756.** [`theorem3_part3_sco_privacy_lower_bound`](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper11_NonConvexSCO.lean:9502). The i.i.d. Bernoulli mask, common coupling, count truncation, Hamming group bound and disjoint balls lead to the expected norm ≥ p₄L′/(8√2) for arbitrary ε>0. The risk is written explicitly as a mask integral with gradient p₄ times the funnel gradient. This is the two-atom mixture by construction. A generic pushforward identity to `sampleLaw` and `popGrad` is not exported.
* **SCO statistical lower, L9757–10243.** [`theorem3_part3_sco_statistical_lower_bound`](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper11_NonConvexSCO.lean:9757). Two genuine product laws, population gaps, measurable gradient regions and randomized decision probabilities reduce to the finite Le Cam bound. Every probability-valued algorithm is covered. The constant is (1−1/√3)/(16√2) times L′/√n. Lean uses radial funnels centered at ±r₀e₁ in d dimensions, a valid variant of T995's coordinate-only loss. The two SCO lower bounds are separate worst-case examples on different alphabets. The paper's combined order follows by taking the larger worst-case contribution for an algorithm family over instances. There is no single formal minimax sum theorem.

### P0-3 · Proposition 3 — resolved

`prop3_one_step_denoising_probZCDP` and its helpers at L10726–11005 match T1065–1085 at the gradient level. The hypothesis bounds across-sample differences of g_U by 2L. The shared βP⊥w cancels in sensitivity. No global bound on the full gradient remains. The split projections, range and projected smoothness are for the same empirical field used by the final Gaussian kernel. The mechanism composes M_T with this conditional query at variance 4L²/(n²ρ) and maps the pair to the stated update. L10820–10924 establishes integrability through the conditional bound before integrating. The two utility inequalities apply to that very law given the first-stage integrability and α_U bound. L12743–12817 uses two nonzero coordinate subspaces, sample-dependent signs and a first-stage complement of 1000. This defeats the previous incompatibility. The theorem works with vector fields directly, without deriving them from scalar losses.

### P1-1 · Learning model — partially resolved

L1153–1210 defines both population integrals, the product sample, the kernel joint, its output marginal and the independent product. L2476 proves the i.i.d. Hilbert estimate, and L2587 gives a finite discrete PMF joint/product KL theorem. These are substantive. L2677, L2703 and L2726 put the correct gradient gap and endpoint Y on the correct measures, with the corrected constants. Each takes the full joint KL bound and relevant product exponential estimates. L1417 still bounds an arbitrary real I_WS assuming its chain inequality. There is no general-space joint KL in that statement. A finite-output PMF theorem cannot directly cover a Gaussian output. L1135 alone also supplies neither integrability in z nor differentiation of the population integral. In particular one should state the conditions identifying `popGrad` with the derivative of `popRisk` when interpreting Theorem 1. This is a scope and application issue, not a finding of an invalid DV inequality.

### P1-2 · Algorithm 1 — output and empirical proof resolved, population link partial

L3047–3069 and L4711–4928 implement the public choice, the independent uniform pre-update index, a distinct terminal iterate, and guarded privacy including public exit. L3470 is the active iteration bound. L4281–4710 and L4929–5281 handle prefix laws, affine Gaussian moments, finite moments, the closed tracking recurrence, telescoping descent, error summation and the uniform-index identity. The empirical inequality retains the normalized endpoint term as in the paper. `theorem1_throttled_population_rate` at L5292–5495 handles both branches and returns the actual iterated population integral and privacy. Its local comment L5283–5291 accurately acknowledges the two external estimates. The discrepancy is with the weaker list in the module introduction. Neither learning-model lemma is applied there.

### P1-3 · Corollaries — resolved at stated finite-comparison scope

L5967 corrects the threshold to b>(2−a)/10 when a≥1/3 and handles equality at a=1/3. L5984–6003 selects one of three mechanisms using fixed public bounds and carries common privacy and a risk upper bound by their minimum. It does not assert equality with the smallest actual risk. L8277 and L8356 include the extra dimension test for both SCO comparisons. These are exponent and finite tests. No imported single-pass algorithm, varying-log asymptotics or uniform lower-bound refutation is established here.

### P1-4 · Proposition 1 — sharp result with narrower smoothness

`prop1_no_needle_in_haystack_sharp` at L10310–10474 uses descent and compactness to get Δ/α, the actual sum derivative, zero-private constant output and the M−1 count. It requires a **global** quadratic descent bound for one β. T1028 only requires locally Lipschitz gradient. For example F₀(x)=x⁴ has locally Lipschitz gradient and gap zero at zero, but descent from zero would force x⁴≤βx²/2 for all x. The sharp proof works in the smooth subcase. A local version can use a bound on a compact neighborhood of the descent path, or the scope can say globally smooth.

### P1-5 · Proposition 4 — law-level repair with a boundary qualification

L11335–11589 certifies derivatives and regularity for any admissible curvature, including the witness chosen in L11977. L11590–11769 constructs the empirical objective and measurable selector. `prop4_objpert_end_to_end` with its period lemma at L11770–12212 proves the Gaussian period estimate, constructs neighbors and a measurable event with mass ≥ p_core−τ against zero, and proves failure for τ<p_core and δ<p_core−τ. The strict direction corrects T1136. The control L12881 uses the actual Gaussian law.

At |b|=L/2, L11600 returns failure even if a minimizer exists. For L=β=2, η₀=1, n=2, both examples false and b=1, x=−1 minimizes the perturbed objective. The two cutoff values are null under a nondegenerate Gaussian, so this does not change the DP failure. State the convention almost surely or prove equivalence of laws. L11609 establishes optimality only inside the cutoff. The symbolic result is for the defined selector and event. Its failure clause needs positive slack, unlike the unconditional event estimate.

### P1-6 · Strict gate — resolved

L12953–12980 rejects forbidden flags without exceptions. The Round-1 suffix trick now fails. The independent enumeration below includes generated and private entries.

### P1-7 · Witnesses and controls — partially resolved

L12342–12458 advertises a single active run. Privacy uses the throttled budget, while count and utility use 1/100. At m=1, x=1/100, the actual square-root budget is min(1/√(8 log 20), 100^(−2/5)), strictly greater than 1/10. Thus the actual u is strictly **less** than 1/10. Both runs are active and the shifted Huber gradient is nonzero. The count and noise parameters nevertheless refer to the wrong budget. Use ρ_th throughout and prove the active inequalities. The proof's constant dataset is legitimate for a data-dependent loss.

L12465 uses a real iterate moment but three identical selector candidates. L12525 invokes the ERM upper theorem and all four lower results, retaining only privacy and the large-n ERM lower guarantee among those conclusions. The other specializations typecheck without applying a randomized test. L12609 uses real bumps and the nontrivial split. Its Proposition 2 feature probe at L12735 uses a singleton vector with entries 1/4, outside the source corners. Its L12790 regularity check uses η₀=1/2 separately from the counterexample's existential η₀. Apply the general regularity theorem to the returned curvature. L12824–12891 now distinguishes a genuine unnoised release failure, a scalar floor comparison and actual Gaussian objective perturbation failure.

### P2-1 · Appendices A.2/A.3 — false equality annotation remains

L4144 proves the correct exponents −1/10 and −1/4. It does not model the Huber trajectory or limit in T623–634. L4179 gives the geometric-mean identities. The comment on `appendixA3_quad_reg_min_over_D` at L4211–4215 claims equality at D=(6/r₁)^(3/4), but the theorem proves only a lower bound. L4253–4265 derives the sharp coefficient **4·2^(1/4)/3^(3/4)** and drops 2^(1/4). At r₁=6, D=1 the printed lower bound is 4·2^(3/4)<8, while the objective is 8. Keep the factor and prove attainment, or delete the equality claim and describe this as an order lower bound. The paper's Θ order in T647 is unaffected.

### P2-2 · Proposition 2 — resolved

`prop2_linear_fingerprinting_diff` at L10586 differentiates the finite weighted sum and applies the corner bound to the weighted bias. It allows arbitrary real coefficients and vectors satisfying the bias assumption, a valid generalization covering every finite probability distribution on the source cube. No normalization is needed for this algebraic statement. T1046–1064 has finite support, so an infinite-support differentiation theorem is unnecessary.

## Verification record

* Lean 4.37.0. Required command exited **0** with **0 errors and 0 warnings**. The 49 lines are axiom reports, their continuations and the gate result. No leanchecker run.
* SHA-256 before `d6a92715f6e554a73606f8a104ef6cbd5b49cae75933eae059e1ae8b1784c9dd`
* SHA-256 after  `d6a92715f6e554a73606f8a104ef6cbd5b49cae75933eae059e1ae8b1784c9dd`
* The new report is the only project file written by this audit. Probe sources, output and compiled modules were kept under `/tmp/p11r2.bDNhkN`.

```bash
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper11_NonConvexSCO.lean
```

**Independent inventory.** I verified the complete target was a byte-identical prefix of the scratch module. I appended a separate EOF inventory using the Round-1 enumeration code, collected all local constants from the environment without name filters, and checked a distinct per-name row for every entry. The scratch module replaces the module component in private names. This is a fresh elaboration and dependency sweep using Lean's collector, without kernel replay. The target's own gate is the last command and its success log is the last line (12980). No subsequent declaration. Source inspection also found no proof holes or native_decide.

**639 distinct entries** including generated declarations. 1 ctor, 73 def, 1 ind, 1 rec, 563 theorem. Zero axiom, opaque, unsafe, partial, implemented_by or extern declarations. No suffix or generated-code exemptions. No dependency outside the allowed three.

| Transitive axiom set | Count |
|---|---:|
| `#[]` | 13 |
| `#[propext, Classical.choice, Quot.sound]` | 438 |
| `#[propext, Quot.sound]` | 9 |
| `#[propext]` | 179 |

## Adversarial Lean probes

The scratch module imports the independently built copy. The final probes and single-budget control compiled with exit 0 and no diagnostics.

| Probe | Result |
|---|---|
| `budget_mismatch` | Proves 1/100 < ρ_th at the exact public settings in witness 1. |
| `single_budget` | Reworks witness 1 in scratch space with ρ_th in the count, active output and endpoint noise. Proves the active conditions and exercises privacy and utility at that budget on the shifted Huber example. |
| `strict_at_claimed_optimizer` | Proves D*=1 and strict inequality at r₁=6. |
| `cutoff` | Proves simultaneous failure output and existence of a finite global minimizer for the same adjacent-family loss at b=1. |
| `valid_exit` | Refutes the first active hypothesis at d=n=1 for all allowed ε and δ. |
| Selector and probability guard | All three branches, including both tie priorities, work for arbitrary candidates. The zero measure fails guarded zCDP. |
| Packing | Extracts four pairwise 2-separated points in dimension two with the packing theorem at R=4 and r₀=1. |
| Randomized testing | Specializes the statistical lower theorem to n=d=1 and a sample-dependent biased coin returning zero or the unit vector. Proves strictly positive maximum of the two expected risks. |
| Tamper test | In a separate module with the exact current gate, `unsafe def Test.ctorIdx._impl : Nat := 7` causes exit 1 with `Paper11 audit gate failed: unsafe declaration Test.ctorIdx._impl`. |

<details>
<summary>Reproduction and probe source</summary>

From the project directory with Elan on PATH, save the following Lean blocks under a fresh temporary directory as indicated. The tamper command is expected to exit 1.

```bash
f=DPTheory/Papers/Paper11_NonConvexSCO.lean
a=/tmp/p11r2.bDNhkN
(cat "$f" && echo && cat "$a/sweep") > "$a/Audit.lean"
cmp -n "$(stat -c%s "$f")" "$f" "$a/Audit.lean"
lake env lean -R "$a" -o "$a/Audit.olean" "$a/Audit.lean" > "$a/log" 2>&1
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH" && lean -j2 -R "$1" -o "$1/Probes.olean" "$1/Probes.lean" && lean -j2 "$1/Single.lean"' _ "$a"
{ echo 'import Lean'; echo 'unsafe def Test.ctorIdx._impl : Nat := 7'; tail -n +12953 "$f"; } > "$a/Tamper.lean"
lake env lean "$a/Tamper.lean"
```

[sweep](/tmp/p11r2.bDNhkN/sweep)

```lean
open Lean Elab Command in
run_cmd do
  let e ← getEnv
  let mut count := 0
  for (n,v) in e.constants.map₂.toList do
    count := count + 1
    let a ← liftCoreM (Lean.collectAxioms n)
    let impl := Lean.Compiler.getImplementedBy? e n
    let kind := match v with
    | .axiomInfo _ => "AXIOM"
    | .opaqueInfo _ => "OPAQUE"
    | .thmInfo _ => "theorem"
    | .defnInfo _ => "def"
    | .inductInfo _ => "ind"
    | .ctorInfo _ => "ctor"
    | .recInfo _ => "rec"
    | .quotInfo _ => "quot"
    let bad := a.any fun x => !#[`propext,`Classical.choice,`Quot.sound].contains x
    let flag := bad || v.isUnsafe || v.isPartial || impl.isSome || Lean.isExtern e n || kind == "AXIOM" || kind == "OPAQUE"
    IO.println s!"ROW {n} {kind} {a} flag={flag} badAx={bad} unsafe={v.isUnsafe} partial={v.isPartial} impl={impl} extern={Lean.isExtern e n}"
  IO.println s!"TOTAL {count}"

```

[Probes.lean](/tmp/p11r2.bDNhkN/Probes.lean)

```lean
import Audit
open DPTheory DPTheory.Paper11 MeasureTheory ProbabilityTheory
set_option maxHeartbeats 2000000

theorem budget_mismatch :
    1 / 100 < (spiderSqrtRhoPrime true 1 100 1 1 1 1 (1 / 10)) ^ 2 := by
  have hlog20_lt : Real.log (2 / (1 / 10 : ℝ)) < 4 := by
    rw [show (2 / (1 / 10 : ℝ)) = 20 by norm_num, Real.log_lt_iff_lt_exp (by norm_num)]
    have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he4 : (2.7 : ℝ) ^ 4 ≤ Real.exp 4 := by
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by norm_num) he1 4
    norm_num at he4 ⊢; linarith
  have hr : (1 / 100 : ℝ) < spiderRho 1 (1 / 10) := by
    unfold spiderRho
    have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2 / (1 / 10))
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hx : (1 / 10 : ℝ) < (1 / 100 : ℝ) ^ (2 / 5 : ℝ) := by
    by_contra! h
    have h5 := pow_le_pow_left₀ (by positivity) h 5
    rw [← Real.rpow_natCast (_ ^ _) 5, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 100)] at h5
    norm_num at h5
  have hs : (1 / 10 : ℝ) < spiderSqrtRhoPrime true 1 100 1 1 1 1 (1 / 10) := by
    unfold spiderSqrtRhoPrime
    simp only [↓reduceIte]
    apply lt_min
    · rw [Real.lt_sqrt (by norm_num)]
      linarith
    · apply lt_max_of_lt_left
      simpa [spiderM, spiderX] using hx
  nlinarith

theorem strict_at_claimed_optimizer :
    (6 / (6 : ℝ)) ^ (3 / 4 : ℝ) = 1 ∧
    (4 / (3 : ℝ) ^ (3 / 4 : ℝ)) * (6 : ℝ) ^ (3 / 4 : ℝ) <
      (1 : ℝ) ^ (1 / 3 : ℝ) * 6 + 2 / 1 := by
  constructor
  · norm_num
  have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (3 / 4 : ℝ) < 1)
  rw [Real.rpow_one] at h
  rw [div_mul_eq_mul_div, mul_div_assoc,
      ← Real.div_rpow (by norm_num) (by norm_num)]
  norm_num
  linarith

theorem cutoff :
    objPertSelect 2 2 1 (fun _ : Fin 2 => false) 1 = Sum.inr () ∧
    ∀ x : ℝ, objPertEmpObj 2 2 1 (fun _ : Fin 2 => false) (-1) + 1 * (-1) ≤
      objPertEmpObj 2 2 1 (fun _ : Fin 2 => false) x + 1 * x := by
  constructor
  · norm_num [objPertSelect]
  intro x
  norm_num [objPertEmpObj, huberWeakQuad, Fin.sum_univ_two]
  split
  · nlinarith [sq_nonneg (x + 1)]
  · linarith [neg_le_abs x]

example (A B C : Bool → Measure ℝ) :
    unifiedPublicSelector A B C 1 1 2 = A ∧
    unifiedPublicSelector A B C 2 1 1 = B ∧
    unifiedPublicSelector A B C 3 2 1 = C := by norm_num [unifiedPublicSelector]

example : ¬ ProbZCDP (fun _ : Bool => (0 : Measure ℝ)) (fun _ _ => True) 1 := by
  intro h
  have hh := (h.1 true).measure_univ
  simp at hh

theorem valid_exit {ε δ : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ < 1 / 2) :
    ¬ spiderX 1 1 / Real.sqrt (spiderRho ε δ) < 1 := by
  have hc := zcdp_rho_calibration he he' hd hd'
  have hp : 0 < spiderRho ε δ := hc.1
  have hl : spiderRho ε δ < 1 := hc.2.1
  rw [not_lt, le_div_iff₀ (Real.sqrt_pos.mpr hp)]
  simp only [one_mul, spiderX, Nat.cast_one, Real.sqrt_one, div_one]
  rw [Real.sqrt_le_left (by norm_num)]
  linarith

example : ∃ c : Fin 4 → Vec 2, Pairwise (fun i j => 2 ≤ ‖c i - c j‖) := by
  obtain ⟨m,c,_,hm,_,hs⟩ := exists_euclidean_packing (d := 2) (by decide)
    (R := 4) (r₀ := 1) (by norm_num) (by norm_num)
  norm_num at hm hs
  have h4 : 4 ≤ m := by exact_mod_cast hm
  exact ⟨fun i => c (Fin.castLE h4 i), fun i j hij =>
    hs (fun he => hij (Fin.ext (congrArg (fun x : Fin m => x.val) he)))⟩

noncomputable def coinOut (S : Fin 1 → Bool) : Measure (Vec 1) :=
  ((biasedBernPMF (1 / 2) (by norm_num) (by norm_num)).map
    (fun t => if t = S 0 then (0 : Vec 1) else EuclideanSpace.single (0 : Fin 1) 1)).toMeasure

noncomputable def coinRisk (P : Measure Bool) : ℝ :=
  ∫ S : Fin 1 → Bool, ∫ w, ‖popGrad P
    (fun w z => (1 / 2 : ℝ) • huberFunnelGrad 1 1
      (if z then EuclideanSpace.single (0 : Fin 1) 1 else -EuclideanSpace.single (0 : Fin 1) 1) w)
    w‖ ∂coinOut S ∂Measure.pi (fun _ : Fin 1 => P)

example : 0 < max (coinRisk (biasedBernPMF (1 / 2) (by norm_num) (by norm_num)).toMeasure)
    (coinRisk (biasedBernPMF (-(1 / 2)) (by norm_num) (by norm_num)).toMeasure) := by
  have hr := (theorem3_part3_sco_statistical_lower_bound (d := 1) (n := 1)
    (by decide) (by decide) (L := 1) (β := 1) (Δ := 1)
    (by norm_num) (by norm_num) (by norm_num)).2.2.2 coinOut
    (fun _ => by unfold coinOut; infer_instance)
  have hc : (0 : ℝ) < 1 - 1 / Real.sqrt 3 := by
    have h : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith
  have hh := lt_of_lt_of_le (by positivity) hr
  simpa [coinRisk, show (⟨0, by decide⟩ : Fin 1) = 0 from rfl] using hh

```

[Single.lean](/tmp/p11r2.bDNhkN/Single.lean)

```lean
import Probes
open DPTheory DPTheory.Paper11 MeasureTheory ProbabilityTheory
set_option maxHeartbeats 2000000
theorem single_budget :
    let hSL := (huberOpt_smoothLip (d := 1) (L := 1) (β := 1) (L' := 1)
      (by norm_num) (by norm_num) le_rfl).1
    let ρ_th : ℝ := (spiderSqrtRhoPrime true 1 100 1 1 1 1 (1 / 10)) ^ 2
    let u0 : ℝ := spiderX 1 100 / Real.sqrt ρ_th
    let K0 : ℕ := spiderK (spiderM 1 1 1) u0
    let q0 : ℕ := spiderQ u0 K0
    ProbZCDP (spiderOutputMech true (Δ := 1) (ε := 1) (δ := 1 / 10) (by norm_num : 0 < 100) hSL)
      HammingAdj ρ_th ∧
    ProbApproxDP (spiderOutputMech true (Δ := 1) (ε := 1) (δ := 1 / 10) (by norm_num : 0 < 100) hSL)
      HammingAdj 1 (1 / 10) ∧
    ((K0 * q0 : ℕ) : ℝ) < 4 / u0 ^ 2 ∧
    (∃ (S : Fin 100 → Option (Vec 1)),
      empGrad (huberOptGrad (d := 1) 1 (1 / 1)) S 0 ≠ 0 ∧
      ∫ w, ‖empGrad (huberOptGrad (d := 1) 1 (1 / 1)) S w‖
        ∂(spiderActiveOutputMech (by norm_num : 0 < 100) hSL K0 q0
          (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
          (Nat.ceil_pos.mpr (by
            have hK : 0 < K0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
            have hu : 0 < u0 := by
              have hp : 0 < ρ_th := lt_trans (by norm_num) budget_mismatch
              dsimp only [u0, spiderX]; positivity
            positivity))
          (spiderEta 1 q0 u0 K0)
          (Real.sqrt (spiderSigma1Sq K0 1 ρ_th 100))
          (Real.sqrt (spiderC2Sq K0 q0 1 ρ_th 100)) S) ≤
        4 * 1 * (spiderM 1 1 1) ^ (1 / 3 : ℝ) * u0 ^ (2 / 3 : ℝ) +
          2 * Real.sqrt 3 * 1 * u0 +
          Real.sqrt (2 * ∫ w,
            (normRiskDiff (huberFunnel 1 1 (finToVec (d := 1) fun _ => 1))
              (empRisk (huberOptLoss (d := 1) 1 (1 / 1)) S) 0 w) ^ 2
            ∂(spiderActiveEndpointMech (by norm_num : 0 < 100) hSL K0 q0
              (spiderEta 1 q0 u0 K0)
              (Real.sqrt (spiderSigma1Sq K0 1 ρ_th 100))
              (Real.sqrt (spiderC2Sq K0 q0 1 ρ_th 100)) S))) := by
  intro hSL ρ_th u0 K0 q0
  have hp : (1 / 100 : ℝ) < ρ_th := budget_mismatch
  have hp0 : 0 < ρ_th := by linarith
  have hρ_le : ρ_th ≤ spiderRho 1 (1 / 10) := by
    have hc : 0 < spiderRho 1 (1 / 10) :=
      (zcdp_rho_calibration (ε := 1) (δ := 1 / 10) (by norm_num) le_rfl (by norm_num) (by norm_num)).1
    dsimp only [ρ_th, spiderSqrtRhoPrime, ↓reduceIte]
    apply le_trans (sq_le_sq' _ (min_le_left _ _)) (Real.sq_sqrt hc.le).le
    exact le_trans (neg_nonpos.mpr (Real.sqrt_nonneg _)) (by unfold spiderM spiderX; positivity)
  have hdp := spiderOutputMech_probZCDP_and_probApproxDP true (d := 1) (n := 100)
    (L := 1) (β := 1) (Δ := 1) (ε := 1) (δ := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hSL
  have hu_pos : 0 < u0 := by unfold u0 spiderX; positivity
  have hu_lt : u0 < 1 := by
    dsimp only [u0, spiderX]
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hp0), one_mul, Real.lt_sqrt (by positivity)]
    norm_num
    linarith
  have hmu : 1 * u0 ^ 2 < 1 := by nlinarith
  have hiter := spider_iteration_bound (d := 1) (n := 100) (m := 1) (u := u0)
    (ρ' := ρ_th) (ε := 1) (δ := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num)
    hu_pos hu_lt hmu hp0 rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hρ_le
  -- Nonconstant dataset `S : Fin 100 → Option (Vec 1)` with `c = e₁` at every sample
  let c₁ : Vec 1 := finToVec fun _ => 1
  let S : Fin 100 → Option (Vec 1) := fun _ => some c₁
  have hnorm_c1 : ‖(0 : Vec 1) - c₁‖ = 1 := by
    rw [zero_sub, norm_neg]
    have hsq := vec_norm_sq_eq_sum c₁
    simp only [Fin.sum_univ_one] at hsq
    have h0 : c₁.ofLp 0 = 1 := rfl
    rw [h0, one_pow] at hsq
    have := congrArg Real.sqrt hsq
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  have hS_grad_ne : empGrad (huberOptGrad (d := 1) 1 (1 / 1)) S 0 ≠ 0 := by
    intro h0
    have hc := congrArg (fun v : Vec 1 => v.ofLp 0) h0
    simp only [empGrad, S, huberOptGrad, huberFunnelGrad, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin] at hc
    rw [hnorm_c1] at hc
    simp only [PiLp.smul_apply, smul_eq_mul, nsmul_eq_mul, PiLp.sub_apply, PiLp.zero_apply] at hc
    have hc0 : c₁.ofLp 0 = 1 := rfl
    rw [hc0] at hc
    norm_num at hc
  have hF_meas : Measurable (huberFunnel 1 1 c₁) :=
    (continuous_iff_continuousAt.mpr fun w =>
      (huberFunnel_hasFDerivAt (by norm_num : (0 : ℝ) < 1) c₁ w).continuousAt).measurable
  have hF_Δ : ∀ w : Vec 1, huberFunnel 1 1 c₁ 0 - huberFunnel 1 1 c₁ w ≤ 1 := by
    intro w
    have h0_le : huberFunnel 1 1 c₁ 0 ≤ 1 := by
      unfold huberFunnel; rw [hnorm_c1]
      have hrt : Real.sqrt (1 ^ 2 + 1 ^ 2) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    have hw_nn : 0 ≤ huberFunnel 1 1 c₁ w := by
      unfold huberFunnel
      have h1 : (1 : ℝ) ≤ Real.sqrt (‖w - c₁‖ ^ 2 + 1 ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg ‖w - c₁‖]
      linarith
    linarith
  have hF_diff : ∀ w : Vec 1, |huberFunnel 1 1 c₁ 0 - huberFunnel 1 1 c₁ w| ≤ 1 * ‖w‖ := by
    intro w
    simpa [huberOptLoss, zero_sub, norm_neg] using hSL.lip (some c₁) 0 w
  have hutil := spiderActiveOutputMech_empirical_utility (d := 1) (n := 100)
    (L := 1) (β := 1) (Δ := 1) (ρ' := ρ_th)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp0
    hSL (huberFunnel 1 1 c₁) hF_meas hF_Δ hF_diff S
  have hm1 : spiderM 1 1 1 = 1 := by unfold spiderM; norm_num
  have hKq_lt : ((K0 * q0 : ℕ) : ℝ) < 4 / u0 ^ 2 := by
    have h := hiter.2.2.2.1
    rw [← hm1] at h
    simpa [K0, q0, Nat.cast_mul] using h
  exact ⟨hdp.1, hdp.2, hKq_lt, ⟨S, hS_grad_ne, hutil.2⟩⟩

```

</details>

<details>
<summary>All 639 local names, kinds and transitive axiom sets</summary>

```text
DPTheory.HammingAdj.congr_simp theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.IndividualSmoothLip ind #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.IndividualSmoothLip.casesOn def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.IndividualSmoothLip.descent theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.IndividualSmoothLip.grad_lip theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.IndividualSmoothLip.grad_norm_le theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.IndividualSmoothLip.lip theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.IndividualSmoothLip.mk ctor #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.IndividualSmoothLip.mk._flat_ctor def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.IndividualSmoothLip.rec rec #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.IndividualSmoothLip.recOn def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.Vec def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.adaptivePi_map_prefix theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.affineGaussianKernel def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.affineGaussianKernel._proof_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.affineGaussianKernel.congr_simp theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.affineGaussian_second_moment theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.alg2ERM def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.alg2ERM._proof_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.alg2ERM._proof_2 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.alg2ERM.eq_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.alg2SCO def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.alg2SCO.eq_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.appendixA1_learning_model theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.appendixA1_sharpened_second_moment theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.appendixA2_unfloored_throttle_blowup theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.appendixA3_quad_reg_geomean theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.appendixA3_quad_reg_min_over_D theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.ballGradSup def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.ballGradSup_bddAbove theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.ballGradSup_le_net theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.ballGradSup_nonneg theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.bernPMF def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.bernPMF._proof_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.bernPMF.eq_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.biasedBernPMF def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.biasedBernPMF._proof_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.biasedBernPMF.congr_simp theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.biasedBernPMF.eq_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.bump1D def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.bump1D.eq_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.bump1DDeriv def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.bump1DDeriv.eq_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.bump1D_hasDerivAt theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.closedBall_volume_ratio theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.const_probZCDP theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.contExpMechBall def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.contExpMechBall_expected_grad_norm theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.contExpMechBall_probPureDP theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.contExpMechBall_tail theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.contExpPartition def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.contExpPartition_pos_ne_top theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.corollary1_public_selector theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.corollary1_unified_regime_dominance theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.corollary2_combined_sco_refutation theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.corollary2_refutation_inequalities theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.donsker_varadhan_ineq theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.dyadicShell def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.dyadicShell.eq_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.dyadicShell.eq_2 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.dyadicShell.match_1 def #[]
DPTheory.Paper11.dyadicShell.match_1.congr_eq_1 theorem #[]
DPTheory.Paper11.dyadicShell.match_1.congr_eq_2 theorem #[]
DPTheory.Paper11.dyadicShell_iUnion_eq_univ theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.dyadicShell_markov_prob theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.dyadicShell_measurable theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.dyadicShell_pairwise_disjoint theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.empGrad def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.empGrad.eq_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.empGradDiff_sensitivity theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.empGrad_add_shared_sensitivity theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.empGrad_continuous theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.empGrad_lip theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.empGrad_norm_le theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.empGrad_sensitivity theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.empRisk def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.empRisk_descent theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.epsDeltaClose_of_renyiDiv_le theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.exists_euclidean_packing theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.fact1_zcdp_klDiv_joint_prod_fin theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.fact1_zcdp_klDiv_joint_prod_fin._proof_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.fact1_zcdp_mutual_info theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.fact1_zcdp_mutual_info_fin theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.finToVec def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.finToVec._proof_1 theorem #[propext]
DPTheory.Paper11.finToVec_norm_sq theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.gaussianVecMech def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.gaussianVecMech_probZCDP theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.gaussian_core_prob_gt_one_fifth theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.gradNormExpMechPMF def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.gradNormExpMechPMF_probPureDP theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.hammingAdj_exists_single_diff theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.hilbert_avg_variance_bound theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.hilbert_avg_variance_bound_iid theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.huberFunnel def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.huberFunnelGrad def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.huberFunnelGrad.eq_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.huberFunnel_hasFDerivAt theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.huberFunnel_properties theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.huberOptGrad def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.huberOptGrad.eq_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.huberOptGrad.eq_2 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.huberOptLoss def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.huberOptLoss.eq_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.huberOptLoss.eq_2 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.huberOptLoss.match_1 def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.huberOptLoss.match_1.congr_eq_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.huberOptLoss.match_1.congr_eq_2 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.huberOpt_smoothLip theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.huberWeakQuad def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.huberWeakQuadDeriv def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.huberWeakQuad_hasDerivAt theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.instIsMarkovKernelAffineGaussianKernel theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.instIsMarkovKernelSpiderStep theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.instIsProbabilityMeasureGaussianVecMech theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.instIsProbabilityMeasureJointSampleOutputLaw theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.instIsProbabilityMeasureOutputMarginalLaw theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.instIsProbabilityMeasureProdSampleOutputLaw theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.instIsProbabilityMeasureSampleLaw theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.instIsProbabilityMeasureSpiderActiveEndpointMech theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.instIsProbabilityMeasureSpiderActiveOutputMech theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.instIsProbabilityMeasureSpiderTranscriptMech theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.instIsProbabilityMeasureSpiderUniformIdx theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.instIsProbabilityMeasureStdGaussianVec theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.integral_le_of_exp_tail theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.jointSampleOutputLaw def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.klDiv_le_of_forall_renyiDiv_le theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.klDiv_le_of_probZCDP theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.kl_convex_second_arg_fin theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.lemma1a_bounded_diff theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.lemma1a_gradient_generalization theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.lemma1a_learning_model theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.lemma1b_gaussian_mgf_const theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.lemma1b_learning_model theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.lemma1b_part_a_pointwise theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.lemma1b_part_b_second_moment theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.lemma1b_slope_bounded theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.log_le_two_div_exp_sqrt theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.negcontrol_objpert_support_separation theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.negcontrol_unfloored_throttle_violates_floor theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.negcontrol_unnoised_empGrad_fails_all_dp theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.normRiskDiff def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.norm_grad_sub_le_ballGradSup theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.objPertCosLoss def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.objPertCosLoss.eq_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.objPertCosLoss_hasDerivAt theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.objPertEmpObj def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.objPertMech def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.objPertMech._proof_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.objPertMinVal def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.objPertSelect def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.objPertSelect_properties theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.outputMarginalLaw def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.outputMarginalLaw.eq_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.peeled_ZR_moments theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.peeled_dyadic_series_bounds theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.peeled_dyadic_tsum_bounds theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.peeled_eta_c2_cancel theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.peeled_iterate_radius_bound theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.peeled_net_entropy_bound theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.peeled_normRiskDiff_le_ballSup theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.peeled_shell_log_bound theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.peeled_shell_recombination theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.peeled_velocity_second_moment_induction theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.popGrad def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.popGrad.eq_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.popRisk def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.probZCDP_adaptive_compProd theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.probZCDP_adaptive_pi theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.probZCDP_postprocess_map theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.probZCDP_to_probApproxDP theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.probZCDP_to_probApproxDP_calibrated theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.prodSampleOutputLaw def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.prop1_no_needle_in_haystack theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.prop1_no_needle_in_haystack_sharp theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.prop2_linear_fingerprinting_collapse theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.prop2_linear_fingerprinting_diff theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.prop3_compProd_step_bound theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.prop3_gradFS_continuous theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.prop3_gradFS_measurable theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.prop3_inner_gaussian_bound theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.prop3_one_step_denoising_collapse theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.prop3_one_step_denoising_probZCDP theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.prop3_one_step_denoising_utility theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.prop4_gaussian_period_sum_bound theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.prop4_objpert_1d_smoothLip theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.prop4_objpert_end_to_end theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.prop4_objpert_loss_regularity theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.prop4_objpert_step1_trough_elimination theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.prop4_objpert_unique_min_and_dp_failure theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.prop4_support_separation_fails_dp theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.renyiDiv_compProd_le theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.renyiDiv_le_iff_moment_le theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.renyiDiv_map_le theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.renyiDiv_pi_le_sum theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.sampleLaw def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.setIntegral_le_sqrt_mul_sqrt_measure theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderActiveEndpointMech def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderActiveEndpointMech.congr_simp theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderActiveOutputMech def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderActiveOutputMech._proof_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderActiveOutputMech.congr_simp theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderActiveOutputMech_empirical_utility theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderActiveOutputMech_empirical_utility._proof_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderActiveOutputMech_integral_eq theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderActiveOutputMech_probZCDP theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderActiveOutput_map_measurable theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderC2Sq def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderEndpointMech def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderEndpointMech.congr_simp theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderEndpointMech_probZCDP_and_probApproxDP theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderErrorAt def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderErrorAt._proof_1 theorem #[]
DPTheory.Paper11.spiderErrorAt_measurable theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderEta def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderEta._proof_1 theorem #[propext]
DPTheory.Paper11.spiderIterate def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderIterate.eq_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderIterateAt def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderIterateAt.congr_simp theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderIterateAt.eq_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderIterateAt_measurable theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderIterateAt_succ_sub theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderIterate_measurable theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderK def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderK._proof_1 theorem #[propext]
DPTheory.Paper11.spiderM def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderOutputMech def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderOutputMech._proof_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderOutputMech._proof_2 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderOutputMech.congr_simp theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderOutputMech_probZCDP_and_probApproxDP theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderPrefix def #[]
DPTheory.Paper11.spiderPrefix._proof_1 theorem #[]
DPTheory.Paper11.spiderPrefix.congr_simp theorem #[]
DPTheory.Paper11.spiderPrefix.eq_1 theorem #[]
DPTheory.Paper11.spiderPrefix_measurable theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderQ def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderRho def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderRho._proof_1 theorem #[propext]
DPTheory.Paper11.spiderRoundMean def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderRoundMean.eq_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderRoundMean.eq_2 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderRoundMean.match_1 def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderRoundMean.match_1.congr_eq_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderRoundMean.match_1.congr_eq_2 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderRoundMean_measurable theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderRoundSigma def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderRoundSigma.eq_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderRoundSigma.eq_2 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderRoundSigma_measurable theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderSigma1Sq def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderSqrtRhoPrime def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderSqrtRhoPrime._proof_1 theorem #[propext]
DPTheory.Paper11.spiderStepKernel def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderStepKernel.congr_simp theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderTranscriptMech def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderTranscriptMech.congr_simp theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderTranscriptMech_error_variance_closed theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderTranscriptMech_error_variance_closed._proof_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderTranscriptMech_error_variance_closed._proof_2 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderTranscriptMech_error_variance_closed._proof_3 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderTranscriptMech_iterate_second_moment theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderTranscriptMech_moments_rec theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderTranscriptMech_probApproxDP theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderTranscriptMech_probZCDP theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderU def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderU.eq_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderUniformIdx def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderUniformIdx._proof_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderX def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spiderX.eq_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spider_error_sum_bound theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spider_iteration_bound theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spider_master_empirical_bound theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spider_pop_tradeoff_rhoprime theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spider_smoothness_step_identity theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.spider_step_coeff_nonpos theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.stdGaussianVec def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.stdGaussianVec_coord_integrable theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.stdGaussianVec_coord_mean theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.stdGaussianVec_coord_sq theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.stdGaussianVec_coord_sq_integrable theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.stdGaussianVec_map_affine theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.stdGaussianVec_norm_integrable theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.stdGaussianVec_norm_le_sqrt_d theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.stdGaussianVec_norm_sq theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.stdGaussianVec_norm_sq_integrable theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem1_floor_dominated theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem1_throttled_explicit_eps_delta theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem1_throttled_explicit_rho theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem1_throttled_population_rate theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem2_peeled_full_budget theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem2_peeled_full_budget_output theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem3_erm_log_tightness theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem3_part1_erm_upper_bound theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem3_part2_sco_upper_bound theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem3_part3_erm_lower_bound_ge16 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem3_part3_erm_lower_bound_small_n theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem3_part3_erm_packing_lower_bound theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem3_part3_erm_small_n_lower_bound theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem3_part3_huber_1d_separation theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem3_part3_sco_packing_contradiction theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem3_part3_sco_privacy_lower_bound theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem3_part3_sco_privacy_lower_bound._proof_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem3_part3_sco_privacy_lower_bound._proof_2 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem3_part3_sco_privacy_lower_bound._proof_3 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem3_part3_sco_statistical_lower_bound theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem3_part3_statistical_le_cam theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem3_part3_statistical_le_cam._proof_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem3_part3_statistical_le_cam._proof_2 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem3_part3_statistical_le_cam._proof_3 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem3_part3_statistical_le_cam._proof_4 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem3_quadratic_localization theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem3_quadratic_localization_exists theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem3_unified_packing_ineq theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.theorem3_upper_bounds_algebra theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.unifiedPublicSelector def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.vecToFin def #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.vec_norm_sq_eq_sum theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.witness_peeled_and_unified theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.witness_peeled_and_unified._proof_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.witness_peeled_and_unified._proof_2 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.witness_peeled_and_unified._proof_3 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.witness_pure_dp_and_corollary2 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.witness_spider_privacy_and_iterations theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.witness_spider_privacy_and_iterations._proof_1 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.witness_spider_privacy_and_iterations._proof_2 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.witness_spider_privacy_and_iterations._proof_3 theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.witness_structural_barriers theorem #[propext, Classical.choice, Quot.sound]
DPTheory.Paper11.zcdp_rho_calibration theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.adaptivePi_map_prefix.match_1_1 def #[]
_private.Audit.0.DPTheory.Paper11.affineGaussian_second_moment._abel_1_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.appendixA1_learning_model._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.appendixA1_learning_model._simp_1_2 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.appendixA1_learning_model._simp_1_3 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.appendixA1_learning_model._simp_1_4 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.appendixA1_learning_model._simp_1_5 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.appendixA1_learning_model._simp_1_6 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.appendixA1_learning_model._simp_1_7 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.appendixA1_sharpened_second_moment._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.appendixA1_sharpened_second_moment._simp_1_2 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.appendixA1_sharpened_second_moment._simp_1_3 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.appendixA1_sharpened_second_moment._simp_1_4 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.appendixA1_sharpened_second_moment._simp_1_5 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.appendixA1_sharpened_second_moment._simp_1_6 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.appendixA1_sharpened_second_moment._simp_1_7 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.appendixA2_unfloored_throttle_blowup._proof_1_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.ballGradSup_le_net._abel_1_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.contExpMechBall_probPureDP._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.contExpMechBall_probPureDP._simp_1_2 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.contExpMechBall_probPureDP._simp_1_3 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.contExpMechBall_probPureDP._simp_1_4 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.contExpMechBall_probPureDP._simp_1_5 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.contExpMechBall_probPureDP._simp_1_6 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.contExpMechBall_probPureDP._simp_1_7 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.contExpPartition_pos_ne_top._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.contExpPartition_pos_ne_top._simp_1_2 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.contExpPartition_pos_ne_top._simp_1_3 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.contExpPartition_pos_ne_top._simp_1_4 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.contExpPartition_pos_ne_top._simp_1_5 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.contExpPartition_pos_ne_top._simp_1_6 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.contExpPartition_pos_ne_top._simp_1_7 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.continuous_finset_sum_local theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.dyadicShell.match_1.eq_1 theorem #[]
_private.Audit.0.DPTheory.Paper11.dyadicShell.match_1.eq_2 theorem #[]
_private.Audit.0.DPTheory.Paper11.dyadicShell.match_1.splitter def #[]
_private.Audit.0.DPTheory.Paper11.dyadicShell_iUnion_eq_univ._proof_1_3 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.dyadicShell_iUnion_eq_univ._proof_1_4 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.dyadicShell_iUnion_eq_univ._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.dyadicShell_iUnion_eq_univ._simp_1_2 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.dyadicShell_pairwise_disjoint._proof_1_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.dyadicShell_pairwise_disjoint._proof_1_2 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.dyadicShell_pairwise_disjoint._proof_1_3 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.empGradDiff_sensitivity._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.empGradDiff_sensitivity._simp_1_2 theorem #[propext, Quot.sound]
_private.Audit.0.DPTheory.Paper11.empGrad_lip._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.empGrad_lip._simp_1_2 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.empGrad_lip._simp_1_3 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.empGrad_lip._simp_1_4 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.empGrad_lip._simp_1_5 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.empGrad_lip._simp_1_6 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.empGrad_lip._simp_1_7 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.empGrad_norm_le._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.empGrad_norm_le._simp_1_2 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.empGrad_norm_le._simp_1_3 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.empGrad_norm_le._simp_1_4 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.empGrad_norm_le._simp_1_5 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.empGrad_norm_le._simp_1_6 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.empGrad_norm_le._simp_1_7 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.empRisk_descent._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.empRisk_descent._simp_1_2 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.empRisk_descent._simp_1_3 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.empRisk_descent._simp_1_4 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.empRisk_descent._simp_1_5 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.empRisk_descent._simp_1_6 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.empRisk_descent._simp_1_7 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.ennreal_finset_prod_rpow theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.exists_euclidean_packing._abel_1_3 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.exists_euclidean_packing._proof_1_12 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.exists_euclidean_packing._proof_1_13 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.exists_euclidean_packing._proof_1_5 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.exists_euclidean_packing._proof_1_7 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.exists_euclidean_packing._proof_1_8 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.exists_euclidean_packing._simp_1_10 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.exists_euclidean_packing._simp_1_11 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.exists_euclidean_packing._simp_1_4 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.exists_euclidean_packing._simp_1_6 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.exists_euclidean_packing._simp_1_9 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.exists_euclidean_packing.match_1_1 def #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.fact1_zcdp_mutual_info_fin._proof_1_5 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.fact1_zcdp_mutual_info_fin._simp_1_1 theorem #[propext, Quot.sound]
_private.Audit.0.DPTheory.Paper11.fact1_zcdp_mutual_info_fin._simp_1_2 theorem #[]
_private.Audit.0.DPTheory.Paper11.fact1_zcdp_mutual_info_fin._simp_1_3 theorem #[propext, Quot.sound]
_private.Audit.0.DPTheory.Paper11.fact1_zcdp_mutual_info_fin._simp_1_4 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.fact1_zcdp_mutual_info_fin._simp_1_6 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.hilbert_avg_variance_bound._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.hilbert_avg_variance_bound._simp_1_2 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.hilbert_avg_variance_bound._simp_1_3 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.hilbert_avg_variance_bound._simp_1_4 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.hilbert_avg_variance_bound._simp_1_5 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.hilbert_avg_variance_bound._simp_1_6 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.hilbert_avg_variance_bound._simp_1_7 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.huberFunnel_hasFDerivAt._simp_1_2 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.huberFunnel_hasFDerivAt._simp_1_3 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.huberFunnel_hasFDerivAt._simp_1_4 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.huberFunnel_hasFDerivAt._simp_1_5 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.huberFunnel_hasFDerivAt._simp_1_6 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.huberFunnel_hasFDerivAt._simp_1_7 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.huberFunnel_hasFDerivAt._simp_1_8 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.huberFunnel_properties._abel_1_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.huberFunnel_properties._simp_1_2 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.huberOptLoss.match_1.eq_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.huberOptLoss.match_1.eq_2 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.huberOptLoss.match_1.splitter def #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.huberOpt_smoothLip._abel_1_3 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.huberWeakQuad_hasDerivAt._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.instIsProbabilityMeasureGaussianVecMech._proof_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.instIsProbabilityMeasureJointSampleOutputLaw._proof_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.instIsProbabilityMeasureProdSampleOutputLaw._proof_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.instIsProbabilityMeasureSampleLaw._proof_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.instIsProbabilityMeasureStdGaussianVec._proof_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.integrable_finset_sum_local theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.integral_finset_sum_local theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.integral_le_of_exp_tail._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.integral_le_of_exp_tail._simp_1_2 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.integral_le_of_exp_tail._simp_1_3 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.lemma1a_bounded_diff._abel_1_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.lemma1b_part_a_pointwise._simp_1_1 theorem #[propext, Quot.sound]
_private.Audit.0.DPTheory.Paper11.lemma1b_part_a_pointwise._simp_1_2 theorem #[propext, Quot.sound]
_private.Audit.0.DPTheory.Paper11.lemma1b_part_a_pointwise._simp_1_3 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.lemma1b_part_a_pointwise._simp_1_4 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.lemma1b_part_a_pointwise._simp_1_5 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.lemma1b_part_a_pointwise._simp_1_6 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.lemma1b_part_a_pointwise._simp_1_7 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.lemma1b_part_a_pointwise._simp_1_8 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.lemma1b_part_a_pointwise._simp_1_9 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.lintegral_pi_fin_prod theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.negcontrol_unnoised_empGrad_fails_all_dp._simp_1_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.negcontrol_unnoised_empGrad_fails_all_dp._simp_1_2 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.negcontrol_unnoised_empGrad_fails_all_dp._simp_1_3 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.objPertSelect_properties._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.objPertSelect_properties._simp_1_2 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.objPertSelect_properties._simp_1_3 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.objPertSelect_properties._simp_1_4 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.objPertSelect_properties._simp_1_5 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.objPertSelect_properties._simp_1_6 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.objPertSelect_properties._simp_1_7 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.peeled_eta_c2_cancel._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.peeled_eta_c2_cancel._simp_1_2 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.peeled_eta_c2_cancel._simp_1_3 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.peeled_eta_c2_cancel._simp_1_4 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.peeled_eta_c2_cancel._simp_1_5 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.peeled_eta_c2_cancel._simp_1_6 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.peeled_eta_c2_cancel._simp_1_7 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.peeled_shell_recombination._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop1_no_needle_in_haystack._proof_1_3 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop1_no_needle_in_haystack._simp_1_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop1_no_needle_in_haystack._simp_1_2 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop1_no_needle_in_haystack_sharp._abel_1_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop1_no_needle_in_haystack_sharp._proof_1_4 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop1_no_needle_in_haystack_sharp._simp_1_2 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop1_no_needle_in_haystack_sharp._simp_1_3 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop2_linear_fingerprinting_collapse._proof_1_4 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop2_linear_fingerprinting_collapse._simp_1_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop2_linear_fingerprinting_collapse._simp_1_10 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop2_linear_fingerprinting_collapse._simp_1_11 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop2_linear_fingerprinting_collapse._simp_1_2 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop2_linear_fingerprinting_collapse._simp_1_3 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop2_linear_fingerprinting_collapse._simp_1_5 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop2_linear_fingerprinting_collapse._simp_1_6 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop2_linear_fingerprinting_collapse._simp_1_7 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop2_linear_fingerprinting_collapse._simp_1_8 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop2_linear_fingerprinting_collapse._simp_1_9 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop2_linear_fingerprinting_diff._abel_1_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop4_gaussian_period_sum_bound._proof_1_12 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop4_gaussian_period_sum_bound._proof_1_13 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop4_gaussian_period_sum_bound._proof_1_8 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop4_gaussian_period_sum_bound._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_gaussian_period_sum_bound._simp_1_10 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_gaussian_period_sum_bound._simp_1_11 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop4_gaussian_period_sum_bound._simp_1_2 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_gaussian_period_sum_bound._simp_1_3 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_gaussian_period_sum_bound._simp_1_4 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_gaussian_period_sum_bound._simp_1_5 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_gaussian_period_sum_bound._simp_1_6 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop4_gaussian_period_sum_bound._simp_1_7 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_gaussian_period_sum_bound._simp_1_9 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_end_to_end._proof_1_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_end_to_end._simp_1_10 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_end_to_end._simp_1_11 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_end_to_end._simp_1_12 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_end_to_end._simp_1_13 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_end_to_end._simp_1_14 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_end_to_end._simp_1_17 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_end_to_end._simp_1_2 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_end_to_end._simp_1_3 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_end_to_end._simp_1_5 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_end_to_end._simp_1_6 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_end_to_end._simp_1_7 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_end_to_end._simp_1_8 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_end_to_end._simp_1_9 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_end_to_end.match_1_15 def #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_loss_regularity._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_loss_regularity._simp_1_2 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_loss_regularity._simp_1_3 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_loss_regularity._simp_1_4 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_loss_regularity._simp_1_5 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_loss_regularity._simp_1_6 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_loss_regularity._simp_1_7 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_unique_min_and_dp_failure._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_unique_min_and_dp_failure._simp_1_2 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_unique_min_and_dp_failure._simp_1_3 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_unique_min_and_dp_failure._simp_1_4 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_unique_min_and_dp_failure._simp_1_5 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_unique_min_and_dp_failure._simp_1_6 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.prop4_objpert_unique_min_and_dp_failure._simp_1_7 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.renyiDiv_pi_le_sum._simp_1_1 theorem #[propext, Quot.sound]
_private.Audit.0.DPTheory.Paper11.renyiDiv_pi_le_sum._simp_1_2 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.spiderActiveOutputMech_empirical_utility._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.spiderActiveOutputMech_empirical_utility._simp_1_10 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.spiderActiveOutputMech_empirical_utility._simp_1_11 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.spiderActiveOutputMech_empirical_utility._simp_1_12 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.spiderActiveOutputMech_empirical_utility._simp_1_13 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.spiderActiveOutputMech_empirical_utility._simp_1_5 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.spiderActiveOutputMech_empirical_utility._simp_1_7 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.spiderActiveOutputMech_empirical_utility._simp_1_8 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.spiderActiveOutputMech_empirical_utility._simp_1_9 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.spiderActiveOutputMech_integral_eq._simp_1_2 theorem #[propext, Quot.sound]
_private.Audit.0.DPTheory.Paper11.spiderEndpointMech_probZCDP_and_probApproxDP._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.spiderEndpointMech_probZCDP_and_probApproxDP._simp_1_2 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.spiderOutputMech_probZCDP_and_probApproxDP._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.spiderOutputMech_probZCDP_and_probApproxDP._simp_1_2 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.spiderRoundMean.match_1.eq_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.spiderRoundMean.match_1.eq_2 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.spiderRoundMean.match_1.splitter def #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.spiderTranscriptMech_error_variance_closed._proof_1_3 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.spiderTranscriptMech_iterate_second_moment._abel_1_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.spiderTranscriptMech_iterate_second_moment._simp_1_10 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.spiderTranscriptMech_iterate_second_moment._simp_1_11 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.spiderTranscriptMech_iterate_second_moment._simp_1_12 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.spiderTranscriptMech_iterate_second_moment._simp_1_13 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.spiderTranscriptMech_iterate_second_moment._simp_1_14 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.spiderTranscriptMech_iterate_second_moment._simp_1_6 theorem #[propext, Quot.sound]
_private.Audit.0.DPTheory.Paper11.spiderTranscriptMech_iterate_second_moment._simp_1_7 theorem #[propext, Quot.sound]
_private.Audit.0.DPTheory.Paper11.spiderTranscriptMech_iterate_second_moment._simp_1_8 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.spiderTranscriptMech_iterate_second_moment._simp_1_9 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.spiderTranscriptMech_moments_rec._abel_1_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.spiderTranscriptMech_moments_rec._abel_1_5 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.spiderTranscriptMech_moments_rec._proof_1_6 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.spiderTranscriptMech_probZCDP._proof_1_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.spiderTranscriptMech_probZCDP._proof_1_10 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.spiderTranscriptMech_probZCDP._proof_1_6 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.spiderTranscriptMech_probZCDP._proof_1_7 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.spiderTranscriptMech_probZCDP._proof_1_8 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.spiderTranscriptMech_probZCDP._proof_1_9 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.spider_error_sum_bound._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.spider_master_empirical_bound._proof_1_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_erm_lower_bound_ge16._abel_1_5 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_erm_lower_bound_ge16._proof_1_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_erm_lower_bound_ge16._proof_1_2 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_erm_lower_bound_ge16._proof_1_6 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_erm_lower_bound_ge16._simp_1_3 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_erm_lower_bound_ge16._simp_1_4 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_erm_lower_bound_ge16._simp_1_7 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_erm_lower_bound_ge16._simp_1_8 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_erm_lower_bound_ge16._simp_1_9 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_erm_lower_bound_small_n._abel_1_7 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_erm_lower_bound_small_n._proof_1_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_erm_lower_bound_small_n._simp_1_10 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_erm_lower_bound_small_n._simp_1_2 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_erm_lower_bound_small_n._simp_1_3 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_erm_lower_bound_small_n._simp_1_4 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_erm_lower_bound_small_n._simp_1_8 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_erm_lower_bound_small_n._simp_1_9 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_erm_packing_lower_bound._proof_1_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_erm_packing_lower_bound._proof_1_2 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_erm_packing_lower_bound._proof_1_3 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_sco_privacy_lower_bound._abel_1_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_sco_privacy_lower_bound._simp_1_3 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_sco_privacy_lower_bound._simp_1_4 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_sco_privacy_lower_bound._simp_1_5 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_sco_privacy_lower_bound._simp_1_6 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_sco_privacy_lower_bound._simp_1_7 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_sco_privacy_lower_bound._simp_1_8 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_sco_statistical_lower_bound._simp_1_3 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_sco_statistical_lower_bound._simp_1_4 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_sco_statistical_lower_bound._simp_1_5 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_sco_statistical_lower_bound._simp_1_6 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_sco_statistical_lower_bound._simp_1_7 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_sco_statistical_lower_bound._simp_1_8 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_sco_statistical_lower_bound._simp_1_9 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_statistical_le_cam._simp_1_10 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_statistical_le_cam._simp_1_11 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_statistical_le_cam._simp_1_12 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_statistical_le_cam._simp_1_3 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_statistical_le_cam._simp_1_4 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_statistical_le_cam._simp_1_5 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_statistical_le_cam._simp_1_6 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_statistical_le_cam._simp_1_7 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_statistical_le_cam._simp_1_8 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_part3_statistical_le_cam._simp_1_9 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_quadratic_localization._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_quadratic_localization._simp_1_2 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_quadratic_localization._simp_1_3 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_quadratic_localization._simp_1_4 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_quadratic_localization._simp_1_5 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_quadratic_localization._simp_1_6 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_quadratic_localization._simp_1_7 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_quadratic_localization_exists._simp_1_1 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_unified_packing_ineq._simp_1_1 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_unified_packing_ineq._simp_1_2 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_unified_packing_ineq._simp_1_3 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_unified_packing_ineq._simp_1_4 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_unified_packing_ineq._simp_1_5 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.theorem3_unified_packing_ineq._simp_1_6 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.theorem3_unified_packing_ineq._simp_1_7 theorem #[propext]
_private.Audit.0.DPTheory.Paper11.witness_structural_barriers._proof_1_2 theorem #[propext, Classical.choice, Quot.sound]
_private.Audit.0.DPTheory.Paper11.witness_structural_barriers._proof_1_3 theorem #[propext, Classical.choice, Quot.sound]
```

</details>
