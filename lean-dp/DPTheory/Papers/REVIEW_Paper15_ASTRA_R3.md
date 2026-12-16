# Paper 15 · Round 3 Lean 4 sign-off audit

**MINOR REVISION.** The new conditional proofs resolve the main Round-2 objections. I would sign off on the estimator, attack and finite projection reductions with the precise scopes below. I would revise the inventory before signing off on its claims about the paper. In particular, the Fano bracket can be negative under the theorem's own hypotheses. The proof correctly handles that case. The sample-size calculation also covers only part of the estimator's budget.

I used Round 2's standard of correspondence, allowing named analytic inputs. L refers to lines in `Paper15_SparsePCA.lean`, T to `sources/prob21_book.tex`. The results below distinguish the proved conditional implications from full Gaussian sparse PCA rates.

| Round-2 finding | Round-3 disposition | Decisive check |
|---|---|---|
| P1-3 | Closed for privacy | L6898–7066 integrates the fixed-start kernel against an independent probability law. |
| P1-4 | Estimator and boosting closed. Rate check partial | L8766–9483 proves the bound for the actual output. L9490–9587 supplies the doubling selection budget under auxiliary inequalities. |
| P1-5 | Named conditional bridges closed | L11814, 12786, 13296 and 14017. The packing statement has limited range and its comment overstates an intermediate inequality. |
| P1-6 | Closed for a supplied graded span | L14642, 15921, 16045–16120 and 16421–16473. Identifying that span with all ordinary polynomials remains external. |
| P2-3 | Tournament fixed. Witness coverage qualified | L16888–16964 proves a nontrivial probability bound. The score example has identical original and resampled observations. |
| P2-4 | Open in part | L115–116, 171–217, 219–248 and the corresponding docstrings need the qualifications below. |

## P1-3 · Randomized hybrid

`unifSphereInitMeasure` maps independent standard normals through `normalizeOrE0` (L6070–6075, 6898–6906). This is the normalized Gaussian construction of T917. The zero fallback is total. Lean proves probability mass one and the pointwise normalization lemma. Rotational invariance or equality to a separately defined surface measure is outside this proof.

L6909–7012 proves measurability in the initializer by locating its one direct use in the dense stage. Later steps depend on history. L7014–7022 defines `hybridGsppmRandInitEstimator` by bind. L7026–7066 proves `cor_2_2_hybrid_gsppm_randInit_probApproxDP` by integrating the fixed-start inequalities, so the additive charge stays δ. The same initializer law is used for adjacent inputs. L16657 specializes this to five nonempty stages, d=s=2, T=R=1 and ten rows. Positive sizes, disjoint slots (with a general existence lemma at L6111), positive caps and R≥1 remain premises. This resolves the initializer issue for privacy. The exact floor partition, empty-batch branches (T452, 923) and hybrid accuracy have separate proof obligations.

## P1-4 · Output law, rate and risk

**Actual law.** L7620–7993 handles negative correlations, including w=e₀ and v=−e₀. Reorienting v preserves angle and turns θ|⟨w,v⟩| times the oriented spike into θ⟨w,v⟩v. The released vector embeds the selected signed `powerIterate` values plus ξ. Injectivity controls its norm. L7876–7894 explicitly identifies normalization after scaling by the reciprocal of θ|⟨w,v⟩| and excludes the zero branch on success, as required by T641–654.

L7995 bounds the actual exponential anchor law using diagonal tolerance θ/(8s). L8090 transfers the perturbed top-k event to the without-replacement PMF. L8398 and 8512 use the sign-adjusted transitions inside the two step bounds. L8535 and 8916–9040 factor the transcript so each fixed history sees a fresh independent batch. L9041–9077 proves the final marginal identity, including measurability of the estimator. L9078–9128 excludes non-unit outputs. L9131–9483 charges 3β/20 for initialization and 2β/(5(T+2)) for each of T+1 releases. The final statement of `thm_2_gsppm_estimator_accuracy` is on `P_data.bind (gsppmEstimator …)` itself. No supplied `hgood`, path equation or terminal accuracy implication survives.

**Rate limitation.** L8780–8819 has three concentration families, `hStep0_conc`, `hRound_stat` and `hRound_gauss`. The last two include final refinement. Five further conditions calibrate the deterministic budgets, namely `hStep0_exp`, `hM_cal`, `hDoub_τ`, `hDoub_gauss` and `hFinal_bud`. Even granting the three probability inputs leaves these conditions.

`gsppm_rate_budget_from_sample_bound` fixes the original extra-T problem for selection. It assumes mₜ ≥ n4⁻ᵗ/8 and mₜ ≥ n/(8T), two statistical lower bounds with factors 4096s²L and 8192sTL over θ², and a privacy lower bound with factor 8192sTBₜ√Lδ Mₜ over θε. It proves the γ-dependent bound for √(L/mₜ) plus peeling. L16684 verifies the old 1/256 example and separately exercises this helper. The sT term is absorbed if T≤s.

L115–116 goes further than this type. The helper does not derive its assumptions from the floors and logs of T448–450 and T472–480, absorb the linear Bernstein term and constant of T583–585, or supply Gaussian and final budgets. The size of η_gauss is unrestricted by this helper. Increasing it preserves an upper-tail premise while eventually breaking L8796 or 8802. The helper is used in the witness, outside the estimator proof. Describe it as a sufficient doubling selection calculation. A claim of the full paper rate requires a specialization choosing all thresholds and deriving all five conditions, including T591–594 and T647–654.

**Boosting.** L9592–9706 implements a measurable first strict-majority 2α-ball selector with fallback and independent disjoint runs. L9717–10064 proves privacy, the 3α tail and expected squared risk for the same `boostedMajorityEstimator`. The product-law factorization at L9938–9945 and strict-majority bound at L9982 are material. For q=2√(β₀(1−β₀)), the proof uses qᴹ≤α² and 9α²+qᴹ≤10α². This covers T728 as a general reduction. It requires measurable base, unit outputs almost surely for each dataset, base privacy and accuracy, and the repetition inequality. The GSPPM accuracy conclusion alone exports unit outputs under the mixed law. The two results are not a single specialized boosted-GSPPM theorem.

## P1-5 · Estimation and testing

**Score.** L11172–11239 defines the oriented clipped estimate and tangent score from T1095–1104. L11464–11483 uses the same prior, sample family and estimator in both laws. L11378 and 11639–11798 swap the indexed observation with a fresh draw, compare adjacent inputs on a common score preimage and integrate in both directions. L11913 invokes this with the actual privacy proof. L11916–11964 derives Bayesian projected error ≤2α² from worst-case risk. L11966–12012 feeds both results into the old scalar reduction, including a separate contradiction at n=0. Thus the Round-2 estimator-elimination objection applies only to the retained helper. The new `thm_3a_score_attack_coupled_estimator_lb` enforces 2≤s≤d and yields 3√(1+θ)(s−1)/(17.6θαε). The sample law is a parameter. Integrability, Stein, centering, moments and the fresh-score tail remain assumptions on these specific laws.

**Packing.** L12786–12984 constructs unit-restricted measurable decoding balls with radius 1.5α and separation >3α. Success ≥5/9 follows from risk on the first marginals. The second marginal is common. Markov truncation at h=⌈4n·8θα/√(1+θ)⌉ charges 1/4, avoiding exponentiation of an expectation. The conclusion log(2M/9)≤hε and its sample bound with the ceiling correction follow.

**Correction required at L189–195 and 12775–12785.** L12940–12972 splits on hε≥log M. In that branch the log conclusion already holds. Only in the other branch does δ≤ε/(12M) give a penalty ≤1/12 and a bracket ≥2/9. The unconditional bracket claim is false. At M=5, ε=1, δ=1/60 and h≥10 the bracket
`5/9 − 1/4 − (exp(h)−1)/(60(exp(1)−1))`
is negative. This is feasible even with the remaining Lean premises. Take s=2, d=6, the five standard basis codewords in dimension five, α=1/64, θ=100 and n=60. Couple each dataset of repeated lifted spikes to the all-zero dataset. The stipulated distance bound uses 8θα/√(1+θ)>1, so distance 60 qualifies and h≥240. Output a uniformly chosen normalized row with unit fallback. Changing one row costs at most 1/60 in event probability, and packing risk is zero. This example tests the abstract theorem, which permits point masses. The proved log inequality remains sound.

The theorem requires M≥5. At M=5 and ε=1 the sample bound itself is negative. At s=d=2 the one-dimensional code permits only two distinct unit vectors. T1177's two-point fallback, the non-private Fano term of T1200, and conversion of log M to the claimed dimension rate need separate treatment. The inventory should list these alongside the omitted code and Gaussian coupling constructions.

**Quarter-net and forward KL.** L13296–13336 uses a unit covering witness to derive squared alignment ≥15/16, then bounds the miss event by the single-direction failure before using the actual detector. Null maximum concentration, alternative directional concentration and the privacy size inequality are supplied. Cardinality and the statistical rate in T1217–1231 remain external. L13590 and 13776–14015 give the uniform forward binary lower bound and mixed-law privacy upper bound. L14017–14057 derives both sample inequalities in the requested direction without reverse KL. The factor log(1/β)/6 stays positive as β approaches 1/3. The expected Hamming bound and forward output KL≤nθ²/4 are hypotheses. The latter is mandatory in the combined signature despite the “Optional” comment at L14025.

## P1-6 · Sequence, mixture and test space

L14642–14737 uses the actual floor, exponential signal and ceiling from T1319–1326, with C≥1. It proves eventual support-count domination and convergence of nθ²/s² to zero. This supplies the arithmetic asymptotics. It does not construct an exhaustive search algorithm or prove recovery.

L15921–16043 defines the alternative by averaging the supplied full-observation laws over size-s supports and all d signs. Every on-support sign assignment has the same 2^(d−s) multiplicity. For s≤d this is a probability law. L16045–16054 defines a finite span and a concrete projection whose coefficients are alternative expectations. L16072 requires a unique constant at degree zero, integrability, null orthonormality, odd cancellation and pairwise even coefficient sums on the spike family. The latter is a substantial per-pair input, before averaging. There is no full-density L² assumption at θ=1.

The proof computes the mean, removes the constant and collapses the cross terms by orthonormality. L16191–16343 derives the norm identity using the mixture and the per-pair input. L16366–16410 proves the projection identity for the same projection and every test in the span. The two former premises are local proof results. For n≥1, 1≤s≤d, D≥2 and r=2enθ²D²/min(s²,d)<1 the undivided bound also covers zero variance. The divided bound requires positive variance. L16421–16473 applies it eventually for varying spaces, measures and tests as r→0. This resolves Round 2's objection to scalar continuity alone.

**Scope correction at L209–217 and 16044–16071.** The function `deg` is a label on an arbitrary finite family on an arbitrary Ω. The type contains no condition that ordinary polynomials of total degree ≤D belong to that span. In the actual witness L17064–17068 the family consists of 1, x and y on two signs with labels 0, 2 and 2. The degree-two function xy is orthogonal to all three under the uniform null and has norm one. A Lean probe with the verbatim predicate and witness family refuted its membership by evaluating all four points. This is a counterexample to automatic spanning, fully consistent with the proved result. State the span explicitly and list the Hermite spanning identification on the Gaussian sample space as external, alongside orthogonality and coefficient identities. To export the ordinary polynomial statement, add a bridge from bounded total degree to span membership.

## P2-3 and P2-4 · Witnesses and inventory

- L16888–16964 tests a genuinely bad orthogonal candidate on 400 identical rows. Sensitivity 8/400 and gap 7/80 give ceiling 2 exp(−35/16) ≈ 0.2244. Both the strict comparison with 1/2 and the PMF event bound are in the type.
- L16657 and 16684 exercise randomized privacy and the new rate helper. L16969 tests the forward KL helper on reversed Bernoulli probabilities at β=1/4. These do not assert full Gaussian utility.
- L16781 tests both comparisons with a real private initializer, but each conditional sample is Dirac at the spike. The fresh sample equals the replaced row almost surely. Moreover, the score vanishes by tangent orthogonality on the prior support. This tests the interface only. A two-atom conditional law that changes the initializer's odds would exercise a nonidentity swap. A full Stein witness is a separate task.
- L17005–17279 uses a four-point null and nonconstant alternative. The displayed test has null variance one and mixture shift c/2 by direct averaging, where c=√(1/2)/100. Its exported type proves positive variance and the SNR bound. It omits the nonzero shift and projection equality claimed in the comment. The general theorem supplies the latter internally.
- The four-way inventory now distinguishes the decoupled helpers, actual mechanisms and most external inputs. Qualify “unconditional” tails at L78–79 by their fixed-data good-event premises. L242–246 should scope the ε and δ ranges to the listed approximate GSPPM privacy results. The general boosted estimator inherits its base budgets without an upper guard. L12987 is a finite ceiling comparison. The earlier separation and risk caveats still apply.

## Regression evidence

I recovered the first 12,135 lines of the temporary Round-2 audit module and verified SHA-256 `d7fefae10a68ecc04edcbc854f04f553c84430dbf2f131d4ddbd3441db28ded7` against the previous report. A zero-context diff and a comment-stripped declaration scan found all 355 earlier named source declarations retained, with 71 additional names. Two old theorem blocks changed. L7148 replaces the uniform trajectory premise by the correlation-dependent one, and L16888 strengthens and resizes the tournament witness. Both are signature changes for clients. I found no weakening of the previously certified mechanism results.

The earlier detector and corruption proofs (L3751, 3787), radial privacy (L1176), injective sampling and strict order law (L4527, 5114), concrete approximate and pure stages (L5178, 5279), zero-ρ conversions (L1838–1920), sum-ratio bound (L5821), fixed-start privacy (L6418, 6488, 6852) and both raw-output negative controls (L17330, 17416) are unchanged. The same applies to the actual tournament probability reduction (L14466). This comparison does not imply compatibility for arbitrary downstream users of the two changed signatures.

## Verification record

Lean 4.37.0, aarch64 Linux, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. The requested standalone command exited **0 with 0 errors and 0 warnings**. Output comprised 49 axiom reports and a passing gate. I did not run leanchecker or modify an existing Lean file, Lake configuration or earlier report. Temporary checks used a separate directory under `/tmp`.

```bash
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper15_SparsePCA.lean
```

| Target SHA-256 | Value |
|---|---|
| Before | `baed54ac009a4d20bee6e416256445a2e92ee8ecca486eee182bdd929f8a0780` |
| After | `baed54ac009a4d20bee6e416256445a2e92ee8ecca486eee182bdd929f8a0780` |

**Independent sweep.** The final source command is the gate from L17503 through EOF at L17532. No declarations follow it. I verified the entire original byte sequence as the prefix of a temporary module, appended the enumeration below, and compiled that module separately with exit 0. I checked every name, kind, flag and transitive axiom set from the resulting records without a namespace filter. The independent enumeration uses Lean's own `collectAxioms` and shares its trust in Lean and imported modules. Its counts are independent of the target's counters.

| Environment kind | No axioms | propext only | propext and Quot.sound | All three | Total |
|---|---:|---:|---:|---:|---:|
| Definitions | 14 | 1 | 0 | 118 | 133 |
| Theorem entries | 17 | 219 | 11 | 731 | 978 |
| Total | 31 | 220 | 11 | 849 | **1,111** |

All 1,111 names were distinct, including eight outside the Paper15 name path. No dependency outside {propext, Classical.choice, Quot.sound} occurred. Zero unsafe, axiom, opaque, extern or implemented_by entries. After normalizing only the temporary private module prefix, all 873 Round-2 manifest entries retained their kind and axiom set. There are 238 additional entries. A separate nested-comment and string stripped source scan found no placeholder, authored partial, native proof shortcut, hidden axiom or option override. The gate is the only `run_cmd`.

**Partial companion.** The sole partial entry is `DPTheory.Paper15.stirling2._unsafe_rec`, with unsafe=false and no axioms. The printed body implements the three boundary cases 1, 0, 0 and the successor case (j+1)S(m,j+1)+S(m,j). Both recursive calls decrease the first argument from m+1 to m, exactly matching L15181–15185. Scanning local types and available values found only its self-reference. The ordinary `stirling2` entry is total and axiom-free. This checks the actual exception to the gate's suffix rule.

<details>
<summary>Independent enumeration command appended after the unmodified source</summary>

```lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (n,i) in env.constants.map₂.toList do
    let a ← liftCoreM (Lean.collectAxioms n)
    let k := match i with
      | .defnInfo _ => "def"
      | .thmInfo _ => "thm"
      | _ => "other"
    IO.println s!"ROW|{n}|{k}|{i.isUnsafe}|{i.isPartial}|{Lean.isExtern env n}|{(Lean.Compiler.getImplementedBy? env n).isSome}|{a.toList}"
    if let some v := i.value? then
      if i.isPartial then logInfo m!"BODY {n} {i.type} := {v}"
      for u in v.getUsedConstants ++ i.type.getUsedConstants do
        if u.toString.endsWith "_unsafe_rec" then IO.println s!"REF {n} {u}"
```

</details>

<details>
<summary>Three adversarial Lean checks</summary>

The temporary file used the target's imports and copied the definitions at L15496 and L16045–16047. The examples below compiled successfully. The auxiliary file alone produced a deprecation warning for `Real.exp_nat_mul`. These checks address the actual witness span, the numerical bracket at h=10 and the sign of the sample prefactor. The full repeated-dataset construction above is a mathematical argument.

```lean
open MeasureTheory ProbabilityTheory InformationTheory Set Finset Real
open scoped ENNReal NNReal BigOperators
namespace RoundThree
def rademacherSign (b : Bool) : ℝ := if b then 1 else -1
def IsDegLeDTest {Ω ι : Type*} [Fintype ι] (deg : ι → ℕ) (D : ℕ)
    (φ : ι → Ω → ℝ) (f : Ω → ℝ) : Prop :=
  ∃ c : ι → ℝ, ∀ ω, f ω = ∑ α ∈ Finset.univ.filter (fun α : ι => deg α ≤ D), c α * φ α ω
example :
    let deg : Fin 3 → ℕ := fun a => if a.1 = 0 then 0 else 2
    let φ : Fin 3 → (Fin 2 → Bool) → ℝ := fun a w =>
      if a.1 = 0 then 1 else if a.1 = 1 then rademacherSign (w 0) else rademacherSign (w 1)
    ¬ IsDegLeDTest deg 2 φ (fun w => rademacherSign (w 0) * rademacherSign (w 1)) := by
  intro deg φ h
  obtain ⟨c,hc⟩ := h
  have he : Finset.univ.filter (fun a : Fin 3 => deg a ≤ 2) = Finset.univ := by decide
  simp only [he] at hc
  have h1 := hc (fun _ => false)
  have h2 := hc (fun _ => true)
  have h3 := hc (fun j => decide (j = 0))
  have h4 := hc (fun j => decide (j = 1))
  norm_num [Fin.sum_univ_three, φ, rademacherSign] at h1 h2 h3 h4
  linarith

example : (1:ℝ) - 4/9 - 1/4 - (1/60) *
    ((Real.exp (10*1) - 1) / (Real.exp 1 - 1)) < 0 := by
  have hu : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hl : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hh : (2:ℝ)^10 < Real.exp (10*1) := by
    rw [show (10:ℝ)*1 = (10:ℕ) * (1:ℝ) by norm_num,Real.exp_nat_mul]
    gcongr
  have hx : 500 < (Real.exp (10*1) - 1) / (Real.exp 1 - 1) := by
    rw [lt_div_iff₀ (by linarith : 0 < Real.exp 1 - 1)]
    linarith
  linarith

example : Real.log ((2/9 : ℝ) * 5) / 1 - 1 < 0 := by
  have h : (2/9 : ℝ)*5 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [div_one, sub_neg, Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 2/9*5)]
  exact h
end RoundThree
```

</details>

<details>
<summary>Full independent enumeration by declaration</summary>

`P` denotes propext, `C` Classical.choice, `Q` Quot.sound and `-` the empty set. Private names carry the prefix `_private._stdin.0` emitted for the temporary module.

```text
thm PCQ DPTheory.HammingAdj.congr_simp
def PCQ DPTheory.Paper15.DetectSet
thm PCQ DPTheory.Paper15.DetectSet.eq_1
def PCQ DPTheory.Paper15.InKs
def PCQ DPTheory.Paper15.IsDegLeDTest
def PCQ DPTheory.Paper15.IsPSDMat
def PCQ DPTheory.Paper15.IsSparseUnit
def PCQ DPTheory.Paper15.IsSymmMat
def PCQ DPTheory.Paper15.IsTopK
def PCQ DPTheory.Paper15.IsUnitVec
thm PCQ DPTheory.Paper15.IsUnitVec.l2Norm_eq_one
thm PCQ DPTheory.Paper15.ProbApproxDP.adaptive_parallel_pi
thm PCQ DPTheory.Paper15.ProbPureDP.adaptive_parallel_pi
thm PCQ DPTheory.Paper15.ProbPureDP.adaptive_pmf_compProd
thm PCQ DPTheory.Paper15.ProbPureDP.adaptive_pmf_pi_lt
thm PCQ DPTheory.Paper15.ProbPureDP.toProbZCDP
thm PCQ DPTheory.Paper15.ProbZCDP.adaptive_pmf_compProd
thm PCQ DPTheory.Paper15.ProbZCDP.adaptive_pmf_pi
thm PCQ DPTheory.Paper15.ProbZCDP.adaptive_pmf_pi_lt
thm PCQ DPTheory.Paper15.ProbZCDP.eq_of_zero
thm PCQ DPTheory.Paper15.ProbZCDP.prod_comp
thm PCQ DPTheory.Paper15.ProbZCDP.toProbApproxDP
thm PCQ DPTheory.Paper15.ProbZCDP.toProbApproxDP_nonneg
thm PCQ DPTheory.Paper15.ProbZCDP.toProbPureDP_zero
thm PCQ DPTheory.Paper15.abs_clipScalar_le
thm PCQ DPTheory.Paper15.abs_dot_le_l2Norm_mul
thm PCQ DPTheory.Paper15.abs_frobInner_le_frobNorm_mul
def PCQ DPTheory.Paper15.adaptivePMFPi
def PCQ DPTheory.Paper15.adaptivePMFPi._f
def PCQ DPTheory.Paper15.adaptivePMFPi._sunfold
thm PCQ DPTheory.Paper15.adaptivePMFPi.eq_1
thm PCQ DPTheory.Paper15.adaptivePMFPi.eq_2
thm PCQ DPTheory.Paper15.adaptivePMFPi.eq_def
def -   DPTheory.Paper15.adaptivePMFPi.match_1
thm -   DPTheory.Paper15.adaptivePMFPi.match_1.congr_eq_1
thm -   DPTheory.Paper15.adaptivePMFPi.match_1.congr_eq_2
thm PCQ DPTheory.Paper15.approxDP_clipped_expectation_bound
thm PCQ DPTheory.Paper15.approxSolver_sensitivity
def PCQ DPTheory.Paper15.basisE0
thm PCQ DPTheory.Paper15.basisE0.eq_1
thm PCQ DPTheory.Paper15.basisE0_isSparseUnit
def PCQ DPTheory.Paper15.basisE1
thm PCQ DPTheory.Paper15.basisE1_isUnit
thm PCQ DPTheory.Paper15.bool_forward_kl_uniform_lb
thm PCQ DPTheory.Paper15.bool_klDiv_bind_le_coupling_pureDP
def PCQ DPTheory.Paper15.boostedMajorityEstimator
thm PCQ DPTheory.Paper15.bousquet_rescaling_amgm
def PCQ DPTheory.Paper15.clipL2
thm PCQ DPTheory.Paper15.clipL2_dist_le_of_mem
thm PCQ DPTheory.Paper15.clipL2_eq_self
def PCQ DPTheory.Paper15.clipScalar
thm PCQ DPTheory.Paper15.clipScalar_eq_self
thm PCQ DPTheory.Paper15.competingExp_orderedTopK_measure
thm PCQ DPTheory.Paper15.cor_2_1_pure_gsppm_end_to_end_probPureDP
thm PCQ DPTheory.Paper15.cor_2_1_pure_gsppm_multi_batch_probPureDP
thm PCQ DPTheory.Paper15.cor_2_2_hybrid_gsppm_end_to_end_probApproxDP
thm PCQ DPTheory.Paper15.cor_2_2_hybrid_gsppm_randInit_probApproxDP
def PCQ DPTheory.Paper15.cosineSqPrior
thm PCQ DPTheory.Paper15.cosineSqPrior.eq_1
def PCQ DPTheory.Paper15.cosineSqPrior1D
def PCQ DPTheory.Paper15.cosineSqPriorDeriv
def PCQ DPTheory.Paper15.cosineSqPriorPi
thm PCQ DPTheory.Paper15.cosineSqPriorPi_ae_l2Norm_le
thm PCQ DPTheory.Paper15.cosineSqPrior_boundary_zero
thm PCQ DPTheory.Paper15.cosineSqPrior_fisher_info
thm PCQ DPTheory.Paper15.cosineSqPrior_integral_eq_one
def PCQ DPTheory.Paper15.densePowerIterate
thm PCQ DPTheory.Paper15.densePowerIterate.eq_1
thm PCQ DPTheory.Paper15.densePowerIterate_sensitivity
def PCQ DPTheory.Paper15.denseWarmStartStepMeasure
thm PCQ DPTheory.Paper15.denseWarmStartStepMeasure._proof_1
thm PCQ DPTheory.Paper15.denseWarmStartStepMeasure.congr_simp
thm PCQ DPTheory.Paper15.denseWarmStartStep_probApproxDP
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
def PCQ DPTheory.Paper15.embedSelected
thm PCQ DPTheory.Paper15.embedSelected_injective_identities
thm PCQ DPTheory.Paper15.exists_disjoint_slot_of_sum_le
def PCQ DPTheory.Paper15.expMechSubsetPMF
thm PCQ DPTheory.Paper15.expMechSubsetPMF._proof_2
thm PCQ DPTheory.Paper15.expMechSubsetPMF.congr_simp
thm PCQ DPTheory.Paper15.expMechSubsetPMF.eq_1
thm PCQ DPTheory.Paper15.expMechSubsetPMF_apply_mem
thm PCQ DPTheory.Paper15.expMechSubsetPMF_apply_notMem
thm PCQ DPTheory.Paper15.expMechSubsetPMF_mem_support_iff
thm PCQ DPTheory.Paper15.expMechSubsetPMF_probPureDP
def PCQ DPTheory.Paper15.expPartitionSubset
thm PCQ DPTheory.Paper15.expPartitionSubset.congr_simp
thm PCQ DPTheory.Paper15.expPartitionSubset_pos
def PCQ DPTheory.Paper15.expProbMeasure
thm PCQ DPTheory.Paper15.expProbMeasure_Ioi
def PCQ DPTheory.Paper15.extractLastVec
thm PCQ DPTheory.Paper15.extractLastVec.congr_simp
def PCQ DPTheory.Paper15.extractLastVec.match_1
thm PCQ DPTheory.Paper15.factorial_ge_div_exp_pow
def PCQ DPTheory.Paper15.fallingFact
thm PCQ DPTheory.Paper15.fallingFact.eq_1
thm PCQ DPTheory.Paper15.fallingFact_eq_descFactorial
thm PCQ DPTheory.Paper15.fallingFact_eq_zero_of_lt
thm PCQ DPTheory.Paper15.fallingFact_mul_x
thm PCQ DPTheory.Paper15.fallingFact_succ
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
thm PCQ DPTheory.Paper15.gaussianVecMech_eq_map_add
thm PCQ DPTheory.Paper15.gaussianVecMech_probZCDP
def PCQ DPTheory.Paper15.gsppmApproxStepMeasure
thm P   DPTheory.Paper15.gsppmApproxStepMeasure._proof_1
thm PCQ DPTheory.Paper15.gsppmApproxStepMeasure._proof_2
thm PCQ DPTheory.Paper15.gsppmApproxStepMeasure._proof_3
thm PCQ DPTheory.Paper15.gsppmApproxStepMeasure._proof_4
thm PCQ DPTheory.Paper15.gsppmApproxStepMeasure.congr_simp
thm PCQ DPTheory.Paper15.gsppmApproxStepMeasure_doubling_failure_le
thm PCQ DPTheory.Paper15.gsppmApproxStepMeasure_final_failure_le
def PCQ DPTheory.Paper15.gsppmEstimator
def PCQ DPTheory.Paper15.gsppmInitMeasure
thm P   DPTheory.Paper15.gsppmInitMeasure._proof_1
thm PCQ DPTheory.Paper15.gsppmInitMeasure.congr_simp
thm PCQ DPTheory.Paper15.gsppmInitMeasure_anchor_failure_le
thm PCQ DPTheory.Paper15.gsppmInitMeasure_probPureDP
def PCQ DPTheory.Paper15.gsppmInitScore
thm PCQ DPTheory.Paper15.gsppmInitScore_sensitivity
def PCQ DPTheory.Paper15.gsppmPureStepMeasure
thm PCQ DPTheory.Paper15.gsppmPureStepMeasure.congr_simp
def P   DPTheory.Paper15.gsppmScheduleK
thm PCQ DPTheory.Paper15.gsppmScheduleK_bounds
def PCQ DPTheory.Paper15.gsppmStageKernel
thm PCQ DPTheory.Paper15.gsppmStageKernel._proof_1
thm PCQ DPTheory.Paper15.gsppmStageKernel.congr_simp
thm PCQ DPTheory.Paper15.gsppm_batch_probZCDP_and_probApproxDP
thm PCQ DPTheory.Paper15.gsppm_batch_weights_sum_lt_one
thm PCQ DPTheory.Paper15.gsppm_doubling_step
thm PCQ DPTheory.Paper15.gsppm_powerIterate_sensitivity
thm PCQ DPTheory.Paper15.gsppm_pure_batch_probPureDP
thm PCQ DPTheory.Paper15.gsppm_rate_budget_from_sample_bound
thm PCQ DPTheory.Paper15.gsppm_ratio_cancel
thm PCQ DPTheory.Paper15.gsppm_sign_adjusted_doubling_step
thm PCQ DPTheory.Paper15.gsppm_sign_adjusted_final_step
thm PCQ DPTheory.Paper15.gsppm_step0_anchor_correlation
thm PCQ DPTheory.Paper15.gsppm_zcdp_budget_lt_eps
thm PCQ DPTheory.Paper15.gumbel_topK_order_law_eq_peelNoReplPMF
thm PCQ DPTheory.Paper15.hasDerivAt_cosh_real
thm PCQ DPTheory.Paper15.hasDerivAt_cosineSqPrior
thm PCQ DPTheory.Paper15.hasDerivAt_sinh_real
thm PCQ DPTheory.Paper15.hasDerivAt_stdGaussPDF
def PCQ DPTheory.Paper15.hybridGsppmEstimator
thm PCQ DPTheory.Paper15.hybridGsppmEstimator.congr_simp
def PCQ DPTheory.Paper15.hybridGsppmRandInitEstimator
def PCQ DPTheory.Paper15.hybridGsppmStageKernel
thm PCQ DPTheory.Paper15.hybridGsppmStageKernel._proof_2
thm PCQ DPTheory.Paper15.hybridGsppmStageKernel._proof_4
thm PCQ DPTheory.Paper15.hybridGsppmStageKernel._proof_5
thm PCQ DPTheory.Paper15.hybridGsppmStageKernel._proof_6
thm P   DPTheory.Paper15.hybridGsppmStageKernel._proof_7
thm PCQ DPTheory.Paper15.hybridGsppmStageKernel._proof_8
def PCQ DPTheory.Paper15.hybridSelMeasure
thm P   DPTheory.Paper15.hybridSelMeasure._proof_1
thm PCQ DPTheory.Paper15.hybridSelMeasure_probPureDP
def PCQ DPTheory.Paper15.hybridSelScore
thm PCQ DPTheory.Paper15.hybridSelScore_sensitivity
thm PCQ DPTheory.Paper15.hypergeom_falling_factorial_le_poisson
thm PCQ DPTheory.Paper15.hypergeom_overlap_fallingFact_moment
thm PCQ DPTheory.Paper15.hypergeom_overlap_moment_le
thm PCQ DPTheory.Paper15.inKs_inner_ball
thm PCQ DPTheory.Paper15.inKs_outer_radius
thm PCQ DPTheory.Paper15.instIsMarkovKernelGsppmStage
thm PCQ DPTheory.Paper15.instIsMarkovKernelHybridGsppmStage
thm PCQ DPTheory.Paper15.instIsMarkovKernelPureGsppmStage
thm PCQ DPTheory.Paper15.instIsProbabilityMeasureGaussianVecMech
thm PCQ DPTheory.Paper15.integrable_l2LaplaceWeight
thm PCQ DPTheory.Paper15.integrable_sq_mul_stdGaussPDF
thm PCQ DPTheory.Paper15.integrable_stdGaussPDF
thm PCQ DPTheory.Paper15.integral_Ioi_exp_neg_mul
thm PCQ DPTheory.Paper15.integral_Ioi_sq_mul_stdGaussPDF
thm PCQ DPTheory.Paper15.integral_laplacePDFReal
thm PCQ DPTheory.Paper15.integral_sparseRademacherMixtureMeasure
thm PCQ DPTheory.Paper15.isProbabilityMeasure_cosineSqPrior1D
thm PCQ DPTheory.Paper15.isProbabilityMeasure_denseWarmStartStepMeasure
thm PCQ DPTheory.Paper15.isProbabilityMeasure_expProbMeasure
thm PCQ DPTheory.Paper15.isProbabilityMeasure_gsppmApproxStepMeasure
thm PCQ DPTheory.Paper15.isProbabilityMeasure_gsppmInitMeasure
thm PCQ DPTheory.Paper15.isProbabilityMeasure_gsppmPureStepMeasure
thm PCQ DPTheory.Paper15.isProbabilityMeasure_hybridSelMeasure
thm PCQ DPTheory.Paper15.isProbabilityMeasure_l2BallLaplaceMeasure
thm PCQ DPTheory.Paper15.isProbabilityMeasure_laplaceMeasure
thm PCQ DPTheory.Paper15.isProbabilityMeasure_sparseRademacherMixtureMeasure
thm PCQ DPTheory.Paper15.isProbabilityMeasure_unifSphereInitMeasure
thm PCQ DPTheory.Paper15.klFun_perspective_le
def PCQ DPTheory.Paper15.l1Norm
thm PCQ DPTheory.Paper15.l1Norm_le_sqrt_mul_l2Norm
def PCQ DPTheory.Paper15.l2BallLaplaceMeasure
def PCQ DPTheory.Paper15.l2BallLaplaceMech
thm PCQ DPTheory.Paper15.l2BallLaplaceMech_probPureDP
def PCQ DPTheory.Paper15.l2LaplaceNormConst
thm PCQ DPTheory.Paper15.l2LaplaceNormConst_pos
def PCQ DPTheory.Paper15.l2LaplaceWeight
thm PCQ DPTheory.Paper15.l2LaplaceWeight_pos
def PCQ DPTheory.Paper15.l2Norm
thm PCQ DPTheory.Paper15.l2Norm.eq_1
thm PCQ DPTheory.Paper15.l2Norm_add_le
thm PCQ DPTheory.Paper15.l2Norm_clipL2_le
thm PCQ DPTheory.Paper15.l2Norm_nonneg
thm PCQ DPTheory.Paper15.l2Norm_sq
thm PCQ DPTheory.Paper15.l2Norm_sub_le
def PCQ DPTheory.Paper15.laplaceMeasure
thm PCQ DPTheory.Paper15.laplaceMeasure_abs_tail_eq
thm PCQ DPTheory.Paper15.laplaceMeasure_eq_map_add
thm PCQ DPTheory.Paper15.laplaceMeasure_translated_abs_tail_eq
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
thm PCQ DPTheory.Paper15.lintegral_pi_update_coord
thm PCQ DPTheory.Paper15.log_cosh_sub_le_half_sq_sub
def PCQ DPTheory.Paper15.lowDegProj
def PCQ DPTheory.Paper15.majorityBallSelect
thm PCQ DPTheory.Paper15.majorityBallSelect.congr_simp
thm PCQ DPTheory.Paper15.majorityBallSelect.eq_1
def PCQ DPTheory.Paper15.majorityBallSelectAux
def PCQ DPTheory.Paper15.majorityBallSelectAux._f
thm PCQ DPTheory.Paper15.majorityBallSelectAux._proof_4
def PCQ DPTheory.Paper15.majorityBallSelectAux._sunfold
thm PCQ DPTheory.Paper15.majorityBallSelectAux.congr_simp
thm PCQ DPTheory.Paper15.majorityBallSelectAux.eq_def
def PCQ DPTheory.Paper15.majorityBallSelectAux.match_1
thm PCQ DPTheory.Paper15.majorityBallSelectAux_spec
thm PCQ DPTheory.Paper15.majority_ball_consensus_boosting
thm PCQ DPTheory.Paper15.majority_ball_consensus_chernoff_tail
thm PCQ DPTheory.Paper15.markov_sinAngle_decoding
def PCQ DPTheory.Paper15.matL1Norm
def PCQ DPTheory.Paper15.matTrace
thm PCQ DPTheory.Paper15.measurableSet_orderedTopKExpEvent
thm PCQ DPTheory.Paper15.measurable_denseWarmStartStepMeasure
thm PCQ DPTheory.Paper15.measurable_embedNorm
thm PCQ DPTheory.Paper15.measurable_embedSelected
thm PCQ DPTheory.Paper15.measurable_expProbDensity
thm PCQ DPTheory.Paper15.measurable_extractLastVec
thm PCQ DPTheory.Paper15.measurable_gaussianVecMech
thm PCQ DPTheory.Paper15.measurable_gsppmApproxStepMeasure
thm PCQ DPTheory.Paper15.measurable_gsppmApproxStepMeasure_joint
thm PCQ DPTheory.Paper15.measurable_gsppmInitMeasure_data
thm PCQ DPTheory.Paper15.measurable_gsppmPureStepMeasure
thm PCQ DPTheory.Paper15.measurable_hybridGsppmEstimator_init
thm PCQ DPTheory.Paper15.measurable_hybridSelMeasure
thm PCQ DPTheory.Paper15.measurable_l2BallLaplaceMech
thm PCQ DPTheory.Paper15.measurable_l2LaplaceWeight
thm PCQ DPTheory.Paper15.measurable_l2Norm
thm PCQ DPTheory.Paper15.measurable_laplaceMech
thm PCQ DPTheory.Paper15.measurable_laplacePDFReal
thm PCQ DPTheory.Paper15.measurable_majorityBallSelect
thm PCQ DPTheory.Paper15.measurable_normalizeOrE0
thm PCQ DPTheory.Paper15.measurable_peelNoRepl_powerIterate
thm PCQ DPTheory.Paper15.measurable_powerIterate_joint
thm PCQ DPTheory.Paper15.measurable_powerIterate_vec
thm PCQ DPTheory.Paper15.measurable_riemannianUHat
thm PCQ DPTheory.Paper15.measurable_scoreAttackVal_joint
thm PCQ DPTheory.Paper15.measurable_scoreMap
thm PCQ DPTheory.Paper15.measurePreserving_resampSwap
thm PCQ DPTheory.Paper15.mills_ratio_lower_bound
thm PCQ DPTheory.Paper15.neg_control_unnoised_powerIterate_not_zcdp
thm PCQ DPTheory.Paper15.neg_control_unnoised_truncDetect_not_dp
thm PCQ DPTheory.Paper15.nonvac_bool_forward_kl_uniform
thm PCQ DPTheory.Paper15.nonvac_cor_2_1_pure_gsppm_end_to_end
thm PCQ DPTheory.Paper15.nonvac_cor_2_1_pure_gsppm_end_to_end._proof_2
thm PCQ DPTheory.Paper15.nonvac_cor_2_1_pure_gsppm_end_to_end._proof_3
thm PCQ DPTheory.Paper15.nonvac_cor_2_1_pure_gsppm_end_to_end._proof_4
thm PCQ DPTheory.Paper15.nonvac_cor_2_2_hybrid_gsppm_end_to_end
thm PCQ DPTheory.Paper15.nonvac_cor_2_2_hybrid_gsppm_end_to_end._proof_2
thm PCQ DPTheory.Paper15.nonvac_cor_2_2_hybrid_gsppm_end_to_end._proof_5
thm PCQ DPTheory.Paper15.nonvac_cor_2_2_hybrid_randInit
thm PCQ DPTheory.Paper15.nonvac_gsppm_rate_budget
thm PCQ DPTheory.Paper15.nonvac_lemma_4_1_minkowski
thm PCQ DPTheory.Paper15.nonvac_lemma_4_1_minkowski_swap
thm PCQ DPTheory.Paper15.nonvac_rem_3_1_subsampling
thm PCQ DPTheory.Paper15.nonvac_rem_3_1_subsampling._proof_1
thm PCQ DPTheory.Paper15.nonvac_rem_3_1_subsampling._proof_2
thm PCQ DPTheory.Paper15.nonvac_thm_1_truncSDP_detect
thm PCQ DPTheory.Paper15.nonvac_thm_1_truncSDP_detect_s2
thm PCQ DPTheory.Paper15.nonvac_thm_2_gsppm_batch
thm PCQ DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end
thm PCQ DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end._proof_2
thm PCQ DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end._proof_6
thm PCQ DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end._proof_8
thm PCQ DPTheory.Paper15.nonvac_thm_3a_score_attack
thm PCQ DPTheory.Paper15.nonvac_thm_3a_score_attack_bridge
thm PCQ DPTheory.Paper15.nonvac_thm_3b_quarterNet_detect
thm PCQ DPTheory.Paper15.nonvac_thm_3b_tournament
thm PCQ DPTheory.Paper15.nonvac_thm_3b_tournament._proof_1
thm PCQ DPTheory.Paper15.nonvac_thm_3b_tournament_utility
thm PCQ DPTheory.Paper15.nonvac_thm_3c_low_degree
thm PCQ DPTheory.Paper15.nonvac_thm_3c_low_degree_poly
thm PCQ DPTheory.Paper15.nonvac_thm_3c_low_degree_poly._proof_1
thm PCQ DPTheory.Paper15.nonvac_thm_3c_low_degree_poly._proof_4
def PCQ DPTheory.Paper15.normSq
thm PCQ DPTheory.Paper15.normSq.eq_1
thm PCQ DPTheory.Paper15.normSq_add
thm PCQ DPTheory.Paper15.normSq_neg
thm PCQ DPTheory.Paper15.normSq_nonneg
thm PCQ DPTheory.Paper15.normSq_restrictVec
thm PCQ DPTheory.Paper15.normSq_smul
thm PCQ DPTheory.Paper15.normSq_sub
thm PCQ DPTheory.Paper15.normSq_sub_eq_radial_add_sinSqAngle
def PCQ DPTheory.Paper15.normalizeOrE0
thm PCQ DPTheory.Paper15.normalizeOrE0.congr_simp
thm PCQ DPTheory.Paper15.normalizeOrE0_isUnitVec
def PCQ DPTheory.Paper15.oddDoubleFact
thm PCQ DPTheory.Paper15.oddDoubleFact.eq_1
thm PCQ DPTheory.Paper15.oddDoubleFact_le_pow
thm PCQ DPTheory.Paper15.open_window_exact_thresholds
thm PCQ DPTheory.Paper15.open_window_sum_ratio_peak
def PCQ DPTheory.Paper15.orderedTopKExpEvent
thm PCQ DPTheory.Paper15.orderedTopKExpEvent.eq_1
def PCQ DPTheory.Paper15.outerProd
thm PCQ DPTheory.Paper15.outerProd.eq_1
thm PCQ DPTheory.Paper15.outerProd_mem_Ks
def PCQ DPTheory.Paper15.peelNoReplPMF
thm PCQ DPTheory.Paper15.peelNoReplPMF.eq_1
thm PCQ DPTheory.Paper15.peelNoReplPMF_apply_eq_plackettLuce
thm PCQ DPTheory.Paper15.peelNoReplPMF_bad_support_le
thm PCQ DPTheory.Paper15.peelNoReplPMF_no_repeats_d2_k2
thm PCQ DPTheory.Paper15.peelNoReplPMF_probPureDP
thm PCQ DPTheory.Paper15.peelNoReplPMF_probZCDP
thm PCQ DPTheory.Paper15.peelNoReplPMF_support_card_eq
thm PCQ DPTheory.Paper15.peelNoReplPMF_support_injective
def PCQ DPTheory.Paper15.peelStepPMF
thm P   DPTheory.Paper15.peelStepPMF._proof_1
thm PCQ DPTheory.Paper15.peelStepPMF.congr_simp
thm PCQ DPTheory.Paper15.pi_map_disjoint_slot_eq
def PCQ DPTheory.Paper15.plackettLuceWeight
thm PCQ DPTheory.Paper15.plackettLuceWeight.eq_1
thm PCQ DPTheory.Paper15.poly_regime_necessary_counterexample
thm PCQ DPTheory.Paper15.poly_regime_necessary_counterexample_full
thm PCQ DPTheory.Paper15.poly_regime_necessary_counterexample_vanishing
def PCQ DPTheory.Paper15.powerIterate
thm PCQ DPTheory.Paper15.psd_entry_sq_le_diag_mul
def PCQ DPTheory.Paper15.pureGsppmEstimator
def PCQ DPTheory.Paper15.pureGsppmStageKernel
thm PCQ DPTheory.Paper15.pureGsppmStageKernel._proof_1
def PCQ DPTheory.Paper15.quadForm
thm PCQ DPTheory.Paper15.quadForm.eq_1
thm PCQ DPTheory.Paper15.quadForm_clipL2_le
thm PCQ DPTheory.Paper15.quadForm_outerProd
def PCQ DPTheory.Paper15.quarterNetDetectMech
thm P   DPTheory.Paper15.quarterNetDetectMech._proof_1
def PCQ DPTheory.Paper15.quarterNetDetectStat
thm PCQ DPTheory.Paper15.quarterNetDetectStat._proof_1
thm PCQ DPTheory.Paper15.quarterNetDetectStat.congr_simp
thm PCQ DPTheory.Paper15.quarterNetDetectStat_sensitivity
def PCQ DPTheory.Paper15.rademacherSign
thm PCQ DPTheory.Paper15.rademacherSign.eq_1
thm PCQ DPTheory.Paper15.rademacher_subset_even_moment_le
thm PCQ DPTheory.Paper15.rem_3_1_asymptotic_separation
thm PCQ DPTheory.Paper15.rem_3_1_subsampling_probApproxDP
thm PCQ DPTheory.Paper15.rem_3_1_subsampling_probApproxDP._proof_1
thm PCQ DPTheory.Paper15.rem_3_1_subsampling_probApproxDP._proof_2
thm PCQ DPTheory.Paper15.rem_risk_conversion_and_s1
thm PCQ DPTheory.Paper15.rem_risk_conversion_boosted_10_alpha_sq
def PCQ DPTheory.Paper15.remainingIndices
thm PCQ DPTheory.Paper15.remainingIndices_nonempty
thm PCQ DPTheory.Paper15.renyiDiv_map_equiv
thm PCQ DPTheory.Paper15.renyiDiv_pi_le_sum
thm PCQ DPTheory.Paper15.renyiDiv_prod_le_add
def PCQ DPTheory.Paper15.restrictVec
thm PCQ DPTheory.Paper15.restrictVec.eq_1
def PCQ DPTheory.Paper15.rfCoeff
thm PCQ DPTheory.Paper15.rfCoeff.eq_1
thm PCQ DPTheory.Paper15.rfCoeff_succ_mul
thm PCQ DPTheory.Paper15.rfCoeff_zero
def PCQ DPTheory.Paper15.riemannianSpike
thm PCQ DPTheory.Paper15.riemannianSpike._proof_2
thm PCQ DPTheory.Paper15.riemannianSpike.congr_simp
thm PCQ DPTheory.Paper15.riemannianSpike.eq_1
thm PCQ DPTheory.Paper15.riemannianSpike_mem_sparseUnit
def PCQ DPTheory.Paper15.riemannianTangentVec
thm PCQ DPTheory.Paper15.riemannianTangentVec.congr_simp
thm PCQ DPTheory.Paper15.riemannianTangentVec.eq_1
thm PCQ DPTheory.Paper15.riemannianTangentVec_ortho_and_normSq
def PCQ DPTheory.Paper15.riemannianUHat
thm PCQ DPTheory.Paper15.riemannianUHat.congr_simp
thm PCQ DPTheory.Paper15.riemannianUHat_dist_le
thm PCQ DPTheory.Paper15.riemannian_proj_sinAngle_bound
thm PCQ DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_2
thm PCQ DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_4
def PCQ DPTheory.Paper15.risingFact
thm PCQ DPTheory.Paper15.risingFact.eq_1
thm PCQ DPTheory.Paper15.risingFact_chu_vandermonde
thm PCQ DPTheory.Paper15.risingFact_le_add_pow
def PCQ DPTheory.Paper15.scoreAttackVal
thm PCQ DPTheory.Paper15.scoreAttackVal.congr_simp
def PCQ DPTheory.Paper15.scoreLawOrig
thm PCQ DPTheory.Paper15.scoreLawOrig.congr_simp
thm PCQ DPTheory.Paper15.scoreLawOrig_approxDP_pair
def PCQ DPTheory.Paper15.scoreLawResamp
thm PCQ DPTheory.Paper15.scoreLawResamp.congr_simp
thm PCQ DPTheory.Paper15.sign_reorient_props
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
def PCQ DPTheory.Paper15.sparseRademacherMixtureMeasure
thm PCQ DPTheory.Paper15.sparseRademacherMixtureMeasure._proof_1
def PCQ DPTheory.Paper15.sparseRademacherOverlapMoment
thm PCQ DPTheory.Paper15.sparseRademacherOverlapMoment_le
def PCQ DPTheory.Paper15.sparseRademacherVec
def PCQ DPTheory.Paper15.spikedCovInvMat
def PCQ DPTheory.Paper15.spikedCovMat
thm PCQ DPTheory.Paper15.spikedCov_sherman_morrison_and_trace
def PCQ DPTheory.Paper15.stdGaussPDF
thm PCQ DPTheory.Paper15.stdGaussPDF.eq_1
thm PCQ DPTheory.Paper15.stdGaussPDF_eq_gaussianPDFReal
thm PCQ DPTheory.Paper15.stdGaussPDF_pos
def PCQ DPTheory.Paper15.stdGaussTail
def -   DPTheory.Paper15.stirling2
def -   DPTheory.Paper15.stirling2._f
def -   DPTheory.Paper15.stirling2._sunfold
def -   DPTheory.Paper15.stirling2._unsafe_rec
thm -   DPTheory.Paper15.stirling2.eq_1
thm -   DPTheory.Paper15.stirling2.eq_2
thm -   DPTheory.Paper15.stirling2.eq_3
thm -   DPTheory.Paper15.stirling2.eq_4
thm -   DPTheory.Paper15.stirling2.eq_def
def -   DPTheory.Paper15.stirling2.match_1
thm -   DPTheory.Paper15.stirling2.match_1.congr_eq_1
thm -   DPTheory.Paper15.stirling2.match_1.congr_eq_2
thm -   DPTheory.Paper15.stirling2.match_1.congr_eq_3
thm -   DPTheory.Paper15.stirling2.match_1.congr_eq_4
thm PCQ DPTheory.Paper15.stirling2_eq_zero_of_lt
thm PCQ DPTheory.Paper15.stirling2_fallingFact_expansion
thm PCQ DPTheory.Paper15.stirling2_le_choose_mul_m_pow
thm PCQ DPTheory.Paper15.stirling2_le_choose_mul_pow
thm PCQ DPTheory.Paper15.stirling_binomial_moment_bound
def PCQ DPTheory.Paper15.supportCard
thm PCQ DPTheory.Paper15.supportCard.eq_1
thm PCQ DPTheory.Paper15.tendsto_mul_stdGaussPDF_atTop
def PCQ DPTheory.Paper15.tensorCoeffSum
thm PCQ DPTheory.Paper15.tensorCoeffSum_eq
thm PCQ DPTheory.Paper15.thm_1_detection_margin_separation
thm PCQ DPTheory.Paper15.thm_1_laplace_tail_bound
thm PCQ DPTheory.Paper15.thm_1_truncSDP_detect_accuracy
thm PCQ DPTheory.Paper15.thm_1_truncSDP_detect_probPureDP
thm PCQ DPTheory.Paper15.thm_2_gsppm_end_to_end_probApproxDP
thm PCQ DPTheory.Paper15.thm_2_gsppm_estimator_accuracy
thm PCQ DPTheory.Paper15.thm_2_gsppm_final_refinement
thm PCQ DPTheory.Paper15.thm_2_gsppm_joint_good_event_trajectory
thm PCQ DPTheory.Paper15.thm_2_gsppm_multi_batch_probApproxDP
thm PCQ DPTheory.Paper15.thm_2_gsppm_prob_error_union_bound
thm PCQ DPTheory.Paper15.thm_3a_packing_fano_sample_lb
thm PCQ DPTheory.Paper15.thm_3a_packing_fano_sample_lb._proof_2
thm PCQ DPTheory.Paper15.thm_3a_pureDP_packing_bound
thm PCQ DPTheory.Paper15.thm_3a_score_attack_coupled_estimator_lb
thm PCQ DPTheory.Paper15.thm_3a_score_attack_estimator_lb
thm PCQ DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound
thm PCQ DPTheory.Paper15.thm_3a_truncated_coupling_approxDP_fano
thm PCQ DPTheory.Paper15.thm_3b_binary_testing_forward_kl_lb
thm PCQ DPTheory.Paper15.thm_3b_binary_testing_kl_lb
thm PCQ DPTheory.Paper15.thm_3b_known_v_kl_and_binary_lb
thm PCQ DPTheory.Paper15.thm_3b_pureDP_kl_hamming_bound
thm PCQ DPTheory.Paper15.thm_3b_quarterNet_detect_accuracy
thm PCQ DPTheory.Paper15.thm_3b_quarterNet_detect_covered
thm PCQ DPTheory.Paper15.thm_3b_quarterNet_detect_probPureDP
thm PCQ DPTheory.Paper15.thm_3b_tournament_clipping_bias_integral
thm PCQ DPTheory.Paper15.thm_3b_tournament_probPureDP
thm PCQ DPTheory.Paper15.thm_3b_tournament_separation_and_utility
thm PCQ DPTheory.Paper15.thm_3b_tournament_utility_prob_bound
thm PCQ DPTheory.Paper15.thm_3c_low_degree_asymptotic_vanishing
thm PCQ DPTheory.Paper15.thm_3c_low_degree_cauchy_schwarz_test
thm PCQ DPTheory.Paper15.thm_3c_low_degree_connected_test
thm PCQ DPTheory.Paper15.thm_3c_low_degree_polynomial_test_bound
thm PCQ DPTheory.Paper15.thm_3c_low_degree_polynomial_test_vanishing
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
thm PCQ DPTheory.Paper15.truncDetectStat_corruption_robustness
thm PCQ DPTheory.Paper15.truncDetectStat_sensitivity
def PCQ DPTheory.Paper15.truncObj
thm PCQ DPTheory.Paper15.truncObj_concave_and_lipschitz
def PCQ DPTheory.Paper15.truncSDPDetectMech
def PCQ DPTheory.Paper15.truncSDPNoisyScore
thm P   DPTheory.Paper15.truncSDPNoisyScore._proof_1
thm P   DPTheory.Paper15.truncSDPNoisyScore._proof_2
thm PCQ DPTheory.Paper15.truncSDP_s1_interior_counterexample
def PCQ DPTheory.Paper15.unifSphereInitMeasure
thm PCQ DPTheory.boltzmannPMF.congr_simp
thm PCQ DPTheory.expMechPMF.congr_simp
thm PCQ DPTheory.expMechPMF.eq_1
thm PCQ DPTheory.expPartition.eq_1
thm PCQ DPTheory.optScore.congr_simp
thm PCQ MeasurableEquiv.piCurry.eq_1
thm PCQ ProbabilityTheory.Kernel.ofFunOfCountable.congr_simp
def -   _private._stdin.0.DPTheory.Paper15.ProbApproxDP.adaptive_parallel_pi.match_1_1
def -   _private._stdin.0.DPTheory.Paper15.ProbPureDP.adaptive_parallel_pi.match_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.ProbPureDP.adaptive_pmf_pi_lt._proof_1_2
def -   _private._stdin.0.DPTheory.Paper15.ProbPureDP.adaptive_pmf_pi_lt.match_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.ProbPureDP.toProbZCDP._simp_1_1
def PCQ _private._stdin.0.DPTheory.Paper15.ProbPureDP.toProbZCDP.match_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.ProbZCDP.adaptive_pmf_pi._proof_1_4
def -   _private._stdin.0.DPTheory.Paper15.ProbZCDP.adaptive_pmf_pi.match_1_2
thm -   _private._stdin.0.DPTheory.Paper15.adaptivePMFPi.match_1.eq_1
thm -   _private._stdin.0.DPTheory.Paper15.adaptivePMFPi.match_1.eq_2
def -   _private._stdin.0.DPTheory.Paper15.adaptivePMFPi.match_1.splitter
thm P   _private._stdin.0.DPTheory.Paper15.approxDP_clipped_expectation_bound._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.approxDP_clipped_expectation_bound._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.approxDP_clipped_expectation_bound._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.approxDP_clipped_expectation_bound._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.approxDP_clipped_expectation_bound._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.approxDP_clipped_expectation_bound._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.approxDP_clipped_expectation_bound._simp_1_7
thm P   _private._stdin.0.DPTheory.Paper15.approxSolver_sensitivity._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.approxSolver_sensitivity._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.approxSolver_sensitivity._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.approxSolver_sensitivity._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.approxSolver_sensitivity._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.approxSolver_sensitivity._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.approxSolver_sensitivity._simp_1_7
thm PQ  _private._stdin.0.DPTheory.Paper15.competingExp_orderedTopK_measure._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.competingExp_orderedTopK_measure._simp_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.competingExp_orderedTopK_measure._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.competingExp_orderedTopK_measure._simp_1_6
thm PCQ _private._stdin.0.DPTheory.Paper15.competingExp_orderedTopK_measure._simp_1_7
thm PCQ _private._stdin.0.DPTheory.Paper15.competingExp_orderedTopK_measure._simp_1_8
thm PCQ _private._stdin.0.DPTheory.Paper15.cor_2_2_hybrid_gsppm_end_to_end_probApproxDP._proof_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.cor_2_2_hybrid_gsppm_end_to_end_probApproxDP._proof_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.cosineSqPriorPi_ae_l2Norm_le._proof_1_1
thm P   _private._stdin.0.DPTheory.Paper15.cosineSqPrior_fisher_info._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.cosineSqPrior_fisher_info._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.cosineSqPrior_fisher_info._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.cosineSqPrior_fisher_info._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.cosineSqPrior_fisher_info._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.cosineSqPrior_fisher_info._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.cosineSqPrior_fisher_info._simp_1_7
thm P   _private._stdin.0.DPTheory.Paper15.cosineSqPrior_integral_eq_one._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.cosineSqPrior_integral_eq_one._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.cosineSqPrior_integral_eq_one._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.cosineSqPrior_integral_eq_one._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.cosineSqPrior_integral_eq_one._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.cosineSqPrior_integral_eq_one._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.cosineSqPrior_integral_eq_one._simp_1_7
thm PCQ _private._stdin.0.DPTheory.Paper15.densePowerIterate_sensitivity._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.densePowerIterate_sensitivity._simp_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.densePowerIterate_sensitivity._simp_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.detectSet_nonempty._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.detectSet_nonempty._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.detectSet_nonempty._simp_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.disjoint_batch_hamming_split._proof_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.disjoint_batch_hamming_split._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.disjoint_batch_hamming_split._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.disjoint_batch_hamming_split._simp_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.disjoint_batch_hamming_split._simp_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.dual_geom_reverse_weight_lower._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.dual_geom_reverse_weight_lower._proof_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.exists_disjoint_slot_of_sum_le._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.exists_disjoint_slot_of_sum_le._proof_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.exists_disjoint_slot_of_sum_le._proof_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.exists_disjoint_slot_of_sum_le._proof_1_4
thm P   _private._stdin.0.DPTheory.Paper15.expMechSubsetPMF_probPureDP._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.expMechSubsetPMF_probPureDP._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.expMechSubsetPMF_probPureDP._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.expMechSubsetPMF_probPureDP._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.expMechSubsetPMF_probPureDP._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.expMechSubsetPMF_probPureDP._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.expMechSubsetPMF_probPureDP._simp_1_7
thm PCQ _private._stdin.0.DPTheory.Paper15.finset_sum_measure_apply
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppmApproxStepMeasure_doubling_failure_le._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppmApproxStepMeasure_doubling_failure_le._proof_1_2
thm P   _private._stdin.0.DPTheory.Paper15.gsppmApproxStepMeasure_doubling_failure_le._simp_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppmApproxStepMeasure_final_failure_le._proof_1_1
thm P   _private._stdin.0.DPTheory.Paper15.gsppmApproxStepMeasure_final_failure_le._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppmInitMeasure_anchor_failure_le._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppmInitMeasure_anchor_failure_le._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppmInitMeasure_anchor_failure_le._simp_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppmInitMeasure_anchor_failure_le._simp_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppmInitScore_sensitivity._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppmInitScore_sensitivity._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppmInitScore_sensitivity._simp_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppmScheduleK_bounds._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppmStageKernel_apply_ne_zero
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppm_doubling_step._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppm_powerIterate_sensitivity._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppm_powerIterate_sensitivity._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppm_powerIterate_sensitivity._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.gsppm_pure_batch_probPureDP._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.gsppm_pure_batch_probPureDP._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.gsppm_pure_batch_probPureDP._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.gsppm_pure_batch_probPureDP._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.gsppm_pure_batch_probPureDP._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppm_pure_batch_probPureDP._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.gsppm_pure_batch_probPureDP._simp_1_7
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppm_rate_budget_from_sample_bound._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppm_rate_budget_from_sample_bound._proof_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppm_sign_adjusted_doubling_step._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppm_sign_adjusted_doubling_step._proof_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppm_sign_adjusted_doubling_step._proof_1_3
thm P   _private._stdin.0.DPTheory.Paper15.gsppm_sign_adjusted_final_step._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.gsppm_sign_adjusted_final_step._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.gsppm_sign_adjusted_final_step._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.gsppm_sign_adjusted_final_step._simp_1_5
thm P   _private._stdin.0.DPTheory.Paper15.gsppm_sign_adjusted_final_step._simp_1_6
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppm_sign_adjusted_final_step._simp_1_7
thm P   _private._stdin.0.DPTheory.Paper15.gsppm_sign_adjusted_final_step._simp_1_8
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppm_step0_anchor_correlation._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppm_step0_anchor_correlation._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.gsppm_step0_anchor_correlation._simp_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.gumbel_topK_order_law_eq_peelNoReplPMF._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.gumbel_topK_order_law_eq_peelNoReplPMF._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.hasDerivAt_cosineSqPrior._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.hasDerivAt_cosineSqPrior._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.hasDerivAt_cosineSqPrior._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.hasDerivAt_cosineSqPrior._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.hasDerivAt_cosineSqPrior._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.hasDerivAt_cosineSqPrior._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.hasDerivAt_cosineSqPrior._simp_1_7
thm PCQ _private._stdin.0.DPTheory.Paper15.hybridGsppmStageKernel._proof_1
thm PCQ _private._stdin.0.DPTheory.Paper15.hybridGsppmStageKernel._proof_3
thm PCQ _private._stdin.0.DPTheory.Paper15.hybridGsppmStageKernel_at_dense_init
thm PCQ _private._stdin.0.DPTheory.Paper15.hybridGsppmStageKernel_at_dense_init._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.hybridGsppmStageKernel_indep_of_ne
thm PCQ _private._stdin.0.DPTheory.Paper15.hybridSelScore_sensitivity._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.hybridSelScore_sensitivity._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.hybridSelScore_sensitivity._simp_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.hypergeom_falling_factorial_le_poisson._proof_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.hypergeom_falling_factorial_le_poisson._proof_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.hypergeom_falling_factorial_le_poisson._proof_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.hypergeom_overlap_fallingFact_moment._proof_1_6
thm PCQ _private._stdin.0.DPTheory.Paper15.hypergeom_overlap_fallingFact_moment._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.hypergeom_overlap_fallingFact_moment._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.hypergeom_overlap_fallingFact_moment._simp_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.hypergeom_overlap_fallingFact_moment._simp_1_4
thm PQ  _private._stdin.0.DPTheory.Paper15.hypergeom_overlap_fallingFact_moment._simp_1_5
thm P   _private._stdin.0.DPTheory.Paper15.inKs_inner_ball._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.instIsProbabilityMeasureGaussianVecMech._proof_1
thm PCQ _private._stdin.0.DPTheory.Paper15.integrable_finset_sum_aux
thm PCQ _private._stdin.0.DPTheory.Paper15.integrable_finset_sum_measure_aux
thm PCQ _private._stdin.0.DPTheory.Paper15.integrable_finset_sum_measure_aux._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.integral_finset_sum_aux
thm PCQ _private._stdin.0.DPTheory.Paper15.integral_finset_sum_measure_aux
thm P   _private._stdin.0.DPTheory.Paper15.klFun_perspective_le._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.klFun_perspective_le._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.klFun_perspective_le._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.klFun_perspective_le._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.klFun_perspective_le._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.klFun_perspective_le._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.klFun_perspective_le._simp_1_7
thm PCQ _private._stdin.0.DPTheory.Paper15.l1Norm_le_sqrt_mul_l2Norm._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.l1Norm_le_sqrt_mul_l2Norm._simp_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.l1Norm_le_sqrt_mul_l2Norm._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.laplaceMeasure_abs_tail_eq._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.laplaceMeasure_abs_tail_eq._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.laplaceMeasure_abs_tail_eq._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.laplaceMeasure_abs_tail_eq._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.lemma_3_1_gauss_trunc._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.lemma_3_1_gauss_trunc._simp_1_10
thm P   _private._stdin.0.DPTheory.Paper15.lemma_3_1_gauss_trunc._simp_1_11
thm P   _private._stdin.0.DPTheory.Paper15.lemma_3_1_gauss_trunc._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.lemma_3_1_gauss_trunc._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.lemma_3_1_gauss_trunc._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.lemma_3_1_gauss_trunc._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.lemma_3_1_gauss_trunc._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.lemma_3_1_gauss_trunc._simp_1_7
thm P   _private._stdin.0.DPTheory.Paper15.lemma_3_1_gauss_trunc._simp_1_9
thm PCQ _private._stdin.0.DPTheory.Paper15.lemma_4_1_minkowski_swapping._proof_1_1
thm P   _private._stdin.0.DPTheory.Paper15.lemma_4_1_minkowski_swapping._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.lemma_4_1_minkowski_swapping._simp_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.lemma_4_1_minkowski_swapping._simp_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.lemma_4_1_minkowski_swapping._simp_1_5
thm P   _private._stdin.0.DPTheory.Paper15.lemma_4_1_minkowski_swapping._simp_1_6
thm PCQ _private._stdin.0.DPTheory.Paper15.lemma_4_1_minkowski_tail._proof_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.lemma_4_1_minkowski_tail._simp_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.lemma_4_1_minkowski_tail._simp_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.lemma_4_1_minkowski_tail._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.liftedPackingVec._proof_1
thm PCQ _private._stdin.0.DPTheory.Paper15.liftedPackingVec_geometry._proof_1
thm PCQ _private._stdin.0.DPTheory.Paper15.liftedPackingVec_geometry._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.liftedPackingVec_geometry._proof_1_12
thm PCQ _private._stdin.0.DPTheory.Paper15.liftedPackingVec_geometry._proof_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.liftedPackingVec_geometry._proof_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.liftedPackingVec_geometry._proof_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.liftedPackingVec_geometry._proof_1_6
thm PCQ _private._stdin.0.DPTheory.Paper15.liftedPackingVec_geometry._proof_1_7
thm PCQ _private._stdin.0.DPTheory.Paper15.liftedPackingVec_geometry._proof_1_8
thm PCQ _private._stdin.0.DPTheory.Paper15.liftedPackingVec_geometry._simp_1_10
thm PCQ _private._stdin.0.DPTheory.Paper15.liftedPackingVec_geometry._simp_1_9
def PCQ _private._stdin.0.DPTheory.Paper15.liftedPackingVec_geometry.match_1_13
thm P   _private._stdin.0.DPTheory.Paper15.lintegral_pi_update_coord._simp_1_1
thm PQ  _private._stdin.0.DPTheory.Paper15.lintegral_pi_update_coord._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.lintegral_pi_update_coord._simp_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.majorityBallSelectAux._proof_3
thm PCQ _private._stdin.0.DPTheory.Paper15.majorityBallSelectAux.match_1.eq_1
thm PCQ _private._stdin.0.DPTheory.Paper15.majorityBallSelectAux.match_1.eq_2
def PCQ _private._stdin.0.DPTheory.Paper15.majorityBallSelectAux.match_1.splitter
thm PCQ _private._stdin.0.DPTheory.Paper15.majorityBallSelectAux_spec._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.majorityBallSelectAux_spec._proof_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.majority_ball_consensus_boosting._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.majority_ball_consensus_boosting._proof_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.majority_ball_consensus_boosting._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.majority_ball_consensus_boosting._simp_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.majority_ball_consensus_chernoff_tail._proof_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.majority_ball_consensus_chernoff_tail._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.majority_ball_consensus_chernoff_tail._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.majority_ball_consensus_chernoff_tail._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.majority_ball_consensus_chernoff_tail._simp_1_5
thm P   _private._stdin.0.DPTheory.Paper15.majority_ball_consensus_chernoff_tail._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.majority_ball_consensus_chernoff_tail._simp_1_7
thm PCQ _private._stdin.0.DPTheory.Paper15.majority_ball_consensus_chernoff_tail._simp_1_8
def PCQ _private._stdin.0.DPTheory.Paper15.markov_sinAngle_decoding.match_1_1
def PCQ _private._stdin.0.DPTheory.Paper15.markov_sinAngle_decoding.match_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.measurable_adaptivePi_single_param
thm PCQ _private._stdin.0.DPTheory.Paper15.measurable_adaptivePi_single_param._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.measurable_comp_uncurry
thm PCQ _private._stdin.0.DPTheory.Paper15.measurable_embedSelected._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.measurable_embedSelected._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.measurable_gsppmStageKernel_joint
thm PCQ _private._stdin.0.DPTheory.Paper15.measurable_hybridSelMeasure._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.measurable_hybridSelMeasure._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.measurable_majorityBallSelect._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.measurable_majorityBallSelect._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.measurable_majorityBallSelect._simp_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.measurable_majorityBallSelect._simp_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.measurable_majorityBallSelect._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.measurable_majorityBallSelect._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.measurePreserving_resampSwap._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.measurePreserving_resampSwap._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.measurePreserving_resampSwap._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.measurePreserving_resampSwap._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.mills_ratio_lower_bound._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.mills_ratio_lower_bound._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.mills_ratio_lower_bound._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.mills_ratio_lower_bound._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.mills_ratio_lower_bound._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.mills_ratio_lower_bound._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.mills_ratio_lower_bound._simp_1_7
thm PCQ _private._stdin.0.DPTheory.Paper15.minkowski_swap_pointwise
thm P   _private._stdin.0.DPTheory.Paper15.neg_control_unnoised_truncDetect_not_dp._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_cor_2_1_pure_gsppm_end_to_end._proof_1
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_cor_2_2_hybrid_gsppm_end_to_end._proof_1
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_cor_2_2_hybrid_gsppm_end_to_end._proof_3
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_cor_2_2_hybrid_gsppm_end_to_end._proof_4
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_gsppm_rate_budget._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_gsppm_rate_budget._proof_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_lemma_4_1_minkowski_swap._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_rem_3_1_subsampling._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_thm_1_truncSDP_detect._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_thm_1_truncSDP_detect._proof_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_thm_1_truncSDP_detect_s2._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_thm_1_truncSDP_detect_s2._proof_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_thm_1_truncSDP_detect_s2._proof_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_thm_2_gsppm_batch._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end._proof_1
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end._proof_3
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end._proof_4
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end._proof_7
thm P   _private._stdin.0.DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end._simp_5
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_thm_3b_quarterNet_detect._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_thm_3b_tournament._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_thm_3b_tournament_utility._proof_1_2
thm P   _private._stdin.0.DPTheory.Paper15.nonvac_thm_3b_tournament_utility._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_thm_3c_low_degree._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_thm_3c_low_degree._proof_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_thm_3c_low_degree._proof_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_thm_3c_low_degree_poly._proof_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.nonvac_thm_3c_low_degree_poly._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.nonvac_thm_3c_low_degree_poly._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.nonvac_thm_3c_low_degree_poly._simp_1_5
thm P   _private._stdin.0.DPTheory.Paper15.nonvac_thm_3c_low_degree_poly._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.nonvac_thm_3c_low_degree_poly._simp_1_7
thm P   _private._stdin.0.DPTheory.Paper15.nonvac_thm_3c_low_degree_poly._simp_1_8
def -   _private._stdin.0.DPTheory.Paper15.nonvac_thm_3c_low_degree_poly.match_2
thm P   _private._stdin.0.DPTheory.Paper15.normSq_sub_eq_radial_add_sinSqAngle._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.normSq_sub_eq_radial_add_sinSqAngle._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.normSq_sub_eq_radial_add_sinSqAngle._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.normSq_sub_eq_radial_add_sinSqAngle._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.normSq_sub_eq_radial_add_sinSqAngle._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.normSq_sub_eq_radial_add_sinSqAngle._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.normSq_sub_eq_radial_add_sinSqAngle._simp_1_7
thm PCQ _private._stdin.0.DPTheory.Paper15.oddDoubleFact_le_pow._proof_1_1
def PCQ _private._stdin.0.DPTheory.Paper15.open_window_exact_thresholds.match_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.peelNoReplPMF_apply_eq_plackettLuce._simp_1_6
thm PCQ _private._stdin.0.DPTheory.Paper15.peelNoReplPMF_apply_eq_plackettLuce._simp_1_7
thm PCQ _private._stdin.0.DPTheory.Paper15.peelNoReplPMF_apply_eq_plackettLuce._simp_1_8
thm P   _private._stdin.0.DPTheory.Paper15.peelNoReplPMF_bad_support_le._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.peelNoReplPMF_bad_support_le._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.peelNoReplPMF_bad_support_le._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.peelNoReplPMF_bad_support_le._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.peelNoReplPMF_bad_support_le._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.perspective_klFun_jensen_aux
thm P   _private._stdin.0.DPTheory.Paper15.perspective_klFun_jensen_aux._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.perspective_klFun_jensen_aux._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.perspective_klFun_jensen_aux._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.perspective_klFun_jensen_aux._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.perspective_klFun_jensen_aux._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.perspective_klFun_jensen_aux._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.perspective_klFun_jensen_aux._simp_1_7
thm P   _private._stdin.0.DPTheory.Paper15.pi_map_disjoint_slot_eq._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.pi_map_disjoint_slot_eq._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.pi_map_disjoint_slot_eq._simp_1_3
def -   _private._stdin.0.DPTheory.Paper15.pi_map_disjoint_slot_eq.match_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.poly_regime_necessary_counterexample_full._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.poly_regime_necessary_counterexample_vanishing._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.poly_regime_necessary_counterexample_vanishing._proof_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.poly_regime_necessary_counterexample_vanishing._proof_1_3
thm PQ  _private._stdin.0.DPTheory.Paper15.psd_entry_sq_le_diag_mul._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.quarterNetDetectStat_sensitivity._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.quarterNetDetectStat_sensitivity._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.quarterNetDetectStat_sensitivity._simp_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.rademacher_subset_even_moment_le._proof_1_7
thm PCQ _private._stdin.0.DPTheory.Paper15.rademacher_subset_even_moment_le._proof_1_8
thm PCQ _private._stdin.0.DPTheory.Paper15.rademacher_subset_even_moment_le._proof_1_9
thm PCQ _private._stdin.0.DPTheory.Paper15.rademacher_subset_even_moment_le._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.rademacher_subset_even_moment_le._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.rademacher_subset_even_moment_le._simp_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.rademacher_subset_even_moment_le._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.rem_3_1_subsampling_probApproxDP._proof_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.rem_3_1_subsampling_probApproxDP._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.rem_3_1_subsampling_probApproxDP._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.rem_3_1_subsampling_probApproxDP._simp_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.rem_3_1_subsampling_probApproxDP._simp_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.rem_3_1_subsampling_probApproxDP._simp_1_6
thm PCQ _private._stdin.0.DPTheory.Paper15.rem_risk_conversion_and_s1._simp_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.rem_risk_conversion_and_s1._simp_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.rem_risk_conversion_and_s1._simp_1_5
def PCQ _private._stdin.0.DPTheory.Paper15.rem_risk_conversion_and_s1.match_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.rem_risk_conversion_boosted_10_alpha_sq._proof_1_8
thm P   _private._stdin.0.DPTheory.Paper15.rem_risk_conversion_boosted_10_alpha_sq._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.rem_risk_conversion_boosted_10_alpha_sq._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.rem_risk_conversion_boosted_10_alpha_sq._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.rem_risk_conversion_boosted_10_alpha_sq._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.rem_risk_conversion_boosted_10_alpha_sq._simp_1_5
thm P   _private._stdin.0.DPTheory.Paper15.rem_risk_conversion_boosted_10_alpha_sq._simp_1_6
thm PCQ _private._stdin.0.DPTheory.Paper15.rem_risk_conversion_boosted_10_alpha_sq._simp_1_7
def PCQ _private._stdin.0.DPTheory.Paper15.rem_risk_conversion_boosted_10_alpha_sq.match_1_12
thm PCQ _private._stdin.0.DPTheory.Paper15.remainingIndices_nonempty._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.renyiDiv_extract
thm P   _private._stdin.0.DPTheory.Paper15.rfCoeff_succ_mul._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.rfCoeff_succ_mul._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.rfCoeff_succ_mul._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.rfCoeff_succ_mul._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.rfCoeff_succ_mul._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.rfCoeff_succ_mul._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.rfCoeff_succ_mul._simp_1_7
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannianSpike._proof_1
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannianSpike_mem_sparseUnit._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannianSpike_mem_sparseUnit._proof_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannianSpike_mem_sparseUnit._proof_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannianSpike_mem_sparseUnit._proof_1_6
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannianSpike_mem_sparseUnit._proof_1_7
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannianSpike_mem_sparseUnit._proof_1_8
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannianSpike_mem_sparseUnit._simp_1_10
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannianSpike_mem_sparseUnit._simp_1_9
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannianTangentVec_ortho_and_normSq._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannianTangentVec_ortho_and_normSq._proof_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannianTangentVec_ortho_and_normSq._proof_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannianTangentVec_ortho_and_normSq._proof_1_6
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannianTangentVec_ortho_and_normSq._proof_1_7
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannianUHat_dist_le._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_10
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_11
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_12
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_13
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_6
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_7
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_8
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_1_9
thm PCQ _private._stdin.0.DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_3
thm PCQ _private._stdin.0.DPTheory.Paper15.risingFact_chu_vandermonde._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.risingFact_chu_vandermonde._proof_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.scoreLawOrig_approxDP_pair._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.scoreLawOrig_approxDP_pair._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.sign_reorient_props._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.sign_reorient_props._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.sign_reorient_props._simp_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.sparseRademacherOverlapMoment_le._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.sparseRademacherOverlapMoment_le._simp_1_10
thm P   _private._stdin.0.DPTheory.Paper15.sparseRademacherOverlapMoment_le._simp_1_11
thm PQ  _private._stdin.0.DPTheory.Paper15.sparseRademacherOverlapMoment_le._simp_1_12
thm PCQ _private._stdin.0.DPTheory.Paper15.sparseRademacherOverlapMoment_le._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.sparseRademacherOverlapMoment_le._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.sparseRademacherOverlapMoment_le._simp_1_5
thm P   _private._stdin.0.DPTheory.Paper15.sparseRademacherOverlapMoment_le._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.sparseRademacherOverlapMoment_le._simp_1_7
thm P   _private._stdin.0.DPTheory.Paper15.sparseRademacherOverlapMoment_le._simp_1_8
thm P   _private._stdin.0.DPTheory.Paper15.sparseRademacherOverlapMoment_le._simp_1_9
thm PQ  _private._stdin.0.DPTheory.Paper15.spikedCov_sherman_morrison_and_trace._simp_1_1
thm PQ  _private._stdin.0.DPTheory.Paper15.spikedCov_sherman_morrison_and_trace._simp_1_2
thm -   _private._stdin.0.DPTheory.Paper15.stirling2.match_1.eq_1
thm -   _private._stdin.0.DPTheory.Paper15.stirling2.match_1.eq_2
thm -   _private._stdin.0.DPTheory.Paper15.stirling2.match_1.eq_3
thm -   _private._stdin.0.DPTheory.Paper15.stirling2.match_1.eq_4
def -   _private._stdin.0.DPTheory.Paper15.stirling2.match_1.splitter
thm PCQ _private._stdin.0.DPTheory.Paper15.stirling2_eq_zero_of_lt._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.stirling2_eq_zero_of_lt._proof_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.stirling2_eq_zero_of_lt._proof_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.stirling2_eq_zero_of_lt._proof_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.stirling2_le_choose_mul_pow._proof_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.stirling2_le_choose_mul_pow._proof_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.stirling2_le_choose_mul_pow._proof_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.tensorCoeffSum_eq._proof_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.tensorCoeffSum_eq._proof_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.tensorCoeffSum_eq._proof_1_7
thm PCQ _private._stdin.0.DPTheory.Paper15.tensorCoeffSum_eq._proof_1_8
thm PCQ _private._stdin.0.DPTheory.Paper15.tensorCoeffSum_eq._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.tensorCoeffSum_eq._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.tensorCoeffSum_eq._simp_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.tensorCoeffSum_eq._simp_1_6
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_1_truncSDP_detect_accuracy._simp_1_1
thm PQ  _private._stdin.0.DPTheory.Paper15.thm_1_truncSDP_detect_accuracy._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.thm_1_truncSDP_detect_accuracy._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.thm_1_truncSDP_detect_accuracy._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.thm_1_truncSDP_detect_accuracy._simp_1_5
thm P   _private._stdin.0.DPTheory.Paper15.thm_1_truncSDP_detect_accuracy._simp_1_6
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_1_truncSDP_detect_probPureDP._simp_1_1
thm PQ  _private._stdin.0.DPTheory.Paper15.thm_1_truncSDP_detect_probPureDP._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_estimator_accuracy._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_estimator_accuracy._proof_1_14
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_estimator_accuracy._proof_1_15
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_estimator_accuracy._proof_1_16
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_estimator_accuracy._proof_1_17
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_estimator_accuracy._proof_1_7
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_estimator_accuracy._proof_1_8
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_estimator_accuracy._proof_1_9
thm P   _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_estimator_accuracy._simp_1_10
thm P   _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_estimator_accuracy._simp_1_11
thm P   _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_estimator_accuracy._simp_1_12
thm P   _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_estimator_accuracy._simp_1_13
thm P   _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_estimator_accuracy._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_estimator_accuracy._simp_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_estimator_accuracy._simp_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_estimator_accuracy._simp_1_5
thm P   _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_final_refinement._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_final_refinement._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_final_refinement._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_final_refinement._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_final_refinement._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_final_refinement._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_final_refinement._simp_1_7
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_final_refinement._simp_1_9
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_joint_good_event_trajectory._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_joint_good_event_trajectory._proof_1_2
thm P   _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_prob_error_union_bound._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_prob_error_union_bound._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_prob_error_union_bound._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.thm_2_gsppm_prob_error_union_bound._simp_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3a_packing_fano_sample_lb._proof_1
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3a_packing_fano_sample_lb._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3a_packing_fano_sample_lb._proof_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3a_packing_fano_sample_lb._proof_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3a_packing_fano_sample_lb._proof_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3a_packing_fano_sample_lb._proof_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3a_packing_fano_sample_lb._proof_1_8
thm P   _private._stdin.0.DPTheory.Paper15.thm_3a_packing_fano_sample_lb._simp_1_10
thm P   _private._stdin.0.DPTheory.Paper15.thm_3a_packing_fano_sample_lb._simp_1_11
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3a_packing_fano_sample_lb._simp_1_12
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3a_packing_fano_sample_lb._simp_1_13
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3a_packing_fano_sample_lb._simp_1_14
thm P   _private._stdin.0.DPTheory.Paper15.thm_3a_packing_fano_sample_lb._simp_1_15
thm P   _private._stdin.0.DPTheory.Paper15.thm_3a_packing_fano_sample_lb._simp_1_16
thm P   _private._stdin.0.DPTheory.Paper15.thm_3a_packing_fano_sample_lb._simp_1_17
thm P   _private._stdin.0.DPTheory.Paper15.thm_3a_packing_fano_sample_lb._simp_1_18
thm P   _private._stdin.0.DPTheory.Paper15.thm_3a_packing_fano_sample_lb._simp_1_19
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3a_packing_fano_sample_lb._simp_1_20
thm P   _private._stdin.0.DPTheory.Paper15.thm_3a_packing_fano_sample_lb._simp_1_21
thm P   _private._stdin.0.DPTheory.Paper15.thm_3a_packing_fano_sample_lb._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.thm_3a_packing_fano_sample_lb._simp_1_7
thm P   _private._stdin.0.DPTheory.Paper15.thm_3a_packing_fano_sample_lb._simp_1_9
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3a_score_attack_coupled_estimator_lb._proof_1_5
thm P   _private._stdin.0.DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound._simp_1_7
thm P   _private._stdin.0.DPTheory.Paper15.thm_3b_binary_testing_kl_lb._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.thm_3b_binary_testing_kl_lb._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.thm_3b_binary_testing_kl_lb._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.thm_3b_binary_testing_kl_lb._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.thm_3b_binary_testing_kl_lb._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3b_binary_testing_kl_lb._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.thm_3b_binary_testing_kl_lb._simp_1_7
thm P   _private._stdin.0.DPTheory.Paper15.thm_3b_quarterNet_detect_accuracy._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3b_quarterNet_detect_accuracy._simp_1_2
thm PQ  _private._stdin.0.DPTheory.Paper15.thm_3b_quarterNet_detect_accuracy._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.thm_3b_quarterNet_detect_accuracy._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.thm_3b_quarterNet_detect_accuracy._simp_1_5
thm P   _private._stdin.0.DPTheory.Paper15.thm_3b_quarterNet_detect_accuracy._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.thm_3b_quarterNet_detect_accuracy._simp_1_8
thm P   _private._stdin.0.DPTheory.Paper15.thm_3b_quarterNet_detect_accuracy._simp_1_9
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3b_quarterNet_detect_probPureDP._simp_1_1
thm PQ  _private._stdin.0.DPTheory.Paper15.thm_3b_quarterNet_detect_probPureDP._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.thm_3b_tournament_clipping_bias_integral._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.thm_3b_tournament_clipping_bias_integral._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.thm_3b_tournament_clipping_bias_integral._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.thm_3b_tournament_clipping_bias_integral._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.thm_3b_tournament_clipping_bias_integral._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3b_tournament_clipping_bias_integral._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.thm_3b_tournament_clipping_bias_integral._simp_1_7
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_polynomial_test_bound._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_polynomial_test_bound._proof_1_10
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_polynomial_test_bound._proof_1_11
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_polynomial_test_bound._proof_1_12
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_polynomial_test_bound._proof_1_13
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_polynomial_test_bound._proof_1_14
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_polynomial_test_bound._proof_1_15
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_polynomial_test_bound._proof_1_16
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_polynomial_test_bound._proof_1_17
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_polynomial_test_bound._proof_1_7
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_polynomial_test_bound._proof_1_8
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_polynomial_test_bound._proof_1_9
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_polynomial_test_bound._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_polynomial_test_bound._simp_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_polynomial_test_bound._simp_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_polynomial_test_bound._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_polynomial_test_bound._simp_1_6
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_10
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_11
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_12
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_6
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_7
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_8
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._proof_1_9
thm P   _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._simp_1_13
thm P   _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._simp_1_14
thm P   _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._simp_1_15
thm P   _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._simp_1_16
thm P   _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._simp_1_17
thm PCQ _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._simp_1_18
thm P   _private._stdin.0.DPTheory.Paper15.thm_3c_low_degree_term_and_sum_bound._simp_1_19
thm PCQ _private._stdin.0.DPTheory.Paper15.topK_normSq_ge_ratio._proof_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.topK_normSq_ge_ratio._proof_1_6
thm PCQ _private._stdin.0.DPTheory.Paper15.topK_normSq_ge_ratio._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.topK_normSq_ge_ratio._simp_1_3
thm PCQ _private._stdin.0.DPTheory.Paper15.topK_normSq_ge_ratio._simp_1_4
thm PCQ _private._stdin.0.DPTheory.Paper15.tournament_eligible_nonempty._proof_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.tournament_eligible_nonempty._proof_1_2
thm P   _private._stdin.0.DPTheory.Paper15.truncB_H1_bias_lt._simp_1_1
thm P   _private._stdin.0.DPTheory.Paper15.truncB_H1_bias_lt._simp_1_2
thm P   _private._stdin.0.DPTheory.Paper15.truncB_H1_bias_lt._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.truncB_H1_bias_lt._simp_1_4
thm P   _private._stdin.0.DPTheory.Paper15.truncB_H1_bias_lt._simp_1_5
thm PCQ _private._stdin.0.DPTheory.Paper15.truncB_H1_bias_lt._simp_1_6
thm P   _private._stdin.0.DPTheory.Paper15.truncB_H1_bias_lt._simp_1_7
thm P   _private._stdin.0.DPTheory.Paper15.truncDetectStat_corruption_robustness._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.truncDetectStat_sensitivity._simp_1_1
thm PCQ _private._stdin.0.DPTheory.Paper15.truncDetectStat_sensitivity._simp_1_2
thm PCQ _private._stdin.0.DPTheory.Paper15.truncDetectStat_sensitivity._simp_1_3
thm P   _private._stdin.0.DPTheory.Paper15.truncSDP_s1_interior_counterexample._simp_1_1
```

</details>
