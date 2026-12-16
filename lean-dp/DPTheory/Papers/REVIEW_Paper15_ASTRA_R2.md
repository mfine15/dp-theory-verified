# Paper 15 · Round 2 sign-off audit

**MAJOR REVISION.** The replacement sampler fixes the Round-1 counterexample. Both detectors now have conditional error bounds for the actual randomized decisions. The principal blockers are the missing connection from the GSPPM output law to risk and the missing connection from estimator privacy and risk to the score laws. The low-degree calculation also stops short of the polynomial-test statement. These are gaps in correspondence to the paper. I found no false Lean theorem or violation of the proved privacy inequalities.

I used the Round-1 standard of correspondence to the supplied paper, allowing explicitly identified analytic inputs. L denotes the audited Lean file and T denotes `sources/prob21_book.tex`. “Closed” refers to the specific Round-1 request. It does not certify every result of the paper.

| Round 1 | Round 2 | Decisive evidence |
|---|---|---|
| P1-1 | Closed as a conditional reduction | L3696–3883 integrates the actual decision and bounds deterministic corruption. |
| P1-2 | Closed | L4439–5109 removes previously selected indices and proves the ordered law. L942–1145 supplies radial Laplace privacy. |
| P1-3 | Concrete stage privacy closed, hybrid scope qualified | L6349, 6419, 6783 construct estimators. L6797 fixes the dense initializer. |
| P1-4 | **Open** | L6909 and 7061 do not compose into a statement about the estimator. The uniform error budget also costs more than the paper's analysis. |
| P1-5 | **Open** | L8301 admits elimination of the estimator from the sample bound. The packing and testing bridges remain conditional. |
| P1-6 | **Open at the polynomial endpoint** | L11488 connects the finite sums but assumes the norm and projection identities. L11538 is a scalar limit. |
| P2-1 | Closed | L1783–1875 handles zero ρ. Concrete approximate estimators restrict δ. |
| P2-2 | Closed up to constants | L5766 uses sums and proves a uniform upper bound and matching order example. |
| P2-3 | Requested mechanism exposure closed | L11591–11945 includes nontrivial support and stage witnesses. The tournament tail example exceeds one. |
| P2-4 | **Partly open** | Four sections exist at L36–192. Several claims of linkage and asymptotic coverage overstate the types. |

## Blockers

### P1-4 · What estimate is accurate?

L6847 derives an anchor correlation from a noisy maximizer. L6909–7054 starts from an assumed correlation, uses the swapping and doubling lemmas by induction, then applies final refinement. This is substantial deterministic progress. But `w, Shat, u, G, e, τ` are supplied arrays. The transition is an assumption. No equation identifies `u` with `powerIterate` on a batch or `e` with the selected residual plus the actual noise. In particular the final vector is `restrictVec Sfinal v + eF`. The paper (T641–654) obtains that vector by dividing the released vector by θγ. Lean never identifies their normalized outputs. The paper also reorients the spike to the current correlation (T576,641). The Lean premises use one fixed v with absolute correlations. An explicit sign convention is needed when lifting an actual path, for instance when the anchor is e₀ and v is −e₀.

L7061–7096 takes an arbitrary probability space, bad sets and output function. Its `hgood` already asserts accuracy on the common good event. It never invokes the trajectory theorem. There is no law with the required marginal, no construction of those bad sets from the adaptive transcript, and no implication from T472–480 to their error budgets. Even granting all four textbook concentration events does not supply these missing identifications.

**Rate check.** L6920–6927 requires τₜ ≤ θ/(32s) at every round. T606–625 only needs 2√k τₜ/(θγₜ) ≤ √(k/s)/4, equivalently τₜ ≤ θγₜ/(8√s). At s=k=64, θ=1, γ=1/2 and τ=1/256 the left side is 1/8, but the Lean cap is 1/2048. More generally the late batches have order n/T rows (T448–450). Substituting the T581–587 square-root Bernstein bound into the uniform cap requires order T s² log((T+2)d/β)/θ² samples by that argument. The paper uses growing γₜ to avoid this extra T. This is a mismatch of sufficient conditions, not a lower bound against the algorithm.

L7107 proves the correct product-law bound (2√(β₀(1−β₀)))ᴹ for failure of a strict majority, including ties. L5651 handles deterministic center geometry. L7322 converts a tail at α/√2 with failure α²/2 and almost-sure unit outputs into expected squared loss ≤ α². Its second clause identifies the projective direction given a nonzero coordinate of a one-sparse unit spike. These are useful separate results. They do not give the successful-anchor probability or the composed boosted estimator and converse 10α² bound of T724–729.

**Required repair.** Expose a joint realization with final marginal equal to the named estimator, or induct directly on its kernels. Derive the sign-adjusted transitions and final normalization on explicit good events, retain the γ-dependent budget, and use the trajectory result to discharge `hgood` for that output. State exactly which concentration inequalities remain inputs.

### P1-5 · The estimator can be removed

T695–703 starts from a worst-case risk guarantee. In L8301–8333 there is no risk hypothesis, spike law, resampling map, or equation defining μᵢ and νᵢ from M. The two event comparisons `hμν` and `hνμ` are supplied independently. The only use of `hM` is L8343, weakening δ to δ₀ for a separate conjunct. The proof of the n inequality really uses the Fisher integral, a Stein lower bound, Cauchy–Schwarz, moment bounds and tail transfer (L8357–8504). The privacy applied in that calculation is the assumed comparison of the two scalar laws.

The dimension-zero Lean probe below retains all the scalar-law hypotheses and recovers the same lower bound with no estimator argument. It supplies a constant Dirac mechanism internally. This demonstrates logical independence from the purported PCA estimator. It does not assert that the attack hypotheses hold for a constant estimator. Define the two laws using neighboring original and resampled inputs and a common measurable score. Derive their inequalities from `hM`, and state the Stein and moment inputs for that construction under the risk hypothesis.

**Other parts of P1-5**

- L9092 gives ≥5/9 success in a 1.5α ball under a unit-output risk bound. L9165–9260 integrates group privacy on H ≤ h and charges η on the tail, using the same measurable M, common second marginal and pairwise disjoint sets. It correctly yields M_pack(1−β_err−η−δ(exp(hε)−1)/(exp ε−1)) ≤ exp(hε), avoiding the Jensen error. It assumes success and the tail. It does not construct the decoding sets, specialize h and η from the TV control, ensure a positive bracket or derive the logarithmic sample rates of T1195–1208. L9268 proves finite ceiling inequalities for ε=δ², without PCA risk or a limit theorem.
- L9305–9580 implements the separate finite-net maximum, scale B/(nε), threshold 1+7θ/16, pure privacy and two error bounds via `bind`. Concentration on the actual maximum and the noise-size premise suffice. The 15/16 alignment implication is a separate conjunct. No covering hypothesis on the supplied family is used to establish concentration or its statistical rate (T1215–1231).
- L9582 proves a genuine symmetric binary KL bound and two n inequalities from two error bounds and **both** directed KL upper bounds on Bool laws. T1240–1248 displays only the forward bound. The reverse bound needs separate justification. Neither mixed-law bound is derived from an estimator and Gaussian data here. Also log(1/(3β)) degenerates as β approaches 1/3, so this expression alone gives no uniform constant times log(1/β) on the full interval.
- L10047–10329 proves private tournament selection and integrates the actual bad-index probability under uniform pairwise accuracy, exact eligibility, unit candidates, a close candidate and a sample inequality. The gap 7θα/16 and sensitivity 2B/n give the exponent −7εnθα/(64B). L10183 evaluates a tail majorant integral. It does not prove the Gaussian tail domination or the net size. The conditional probability step requested in Round 1 is closed.

### P1-6 · A connected moment bound with an assumed projection

The new combinatorics are real. L10684–10819 proves the rising-factorial convolution and the sum over all compositions of m into n slots. L10820–10935 gives the Stirling recurrence, falling-factorial expansion and coefficient bounds. L10946 counts ordered intersections of two uniform size-s supports, including zero for j>s. L11090 gives the ordinary moment bound (s²/d+m)ᵐ. L11150 bounds the finite sign average by (2m−1)!! |U|ᵐ. L11372–11478 averages over both independent supports and both sign vectors with the correct normalization.

L11488 uses these for the **same** L_D as in Cauchy–Schwarz and gets the finite r/(1−r) bound. This closes the missing algebra after the first equality of T1361–1367. It imposes no full-density L² assumption at θ=1. But `hLD_hermite` assumes that entire first equality. Ω is arbitrary, `E1_f` is a real, and the final implication takes the projection equation for f as a premise. There is no P₁, degree predicate, or theorem supplying that equation for every degree-bounded test. Even Hermite orthogonality alone would not give these identifications. L11538 proves continuity for an arbitrary sequence r→0. It has no test sequence, variance, law or degree. L10350 similarly proves a finite upper bound involving log(d)/s, which need not vanish for general s.

To close T1359–1406, state a finite polynomial test class and alternative expectation, link the two identities to a common finite projection under explicit coefficient and orthogonality hypotheses, and specialize the limit to tests with positive null variance or use the undivided inequality. Until then the certified endpoint is conditional on both identities.

## Mechanism and regression checks

**P1-1 — TruncSDP.** L3732 requires probability laws, a measurable uniformly accurate solver and concentration on the actual clipped statistic. The two size premises ensure solver error ≤ θ/16 and translated Laplace tail ≤ β/4 at θ/16 with scale 6B/(5nε). L3800–3883 takes preimages of the threshold decision and integrates against each law, charging β/3 and 3β/8 respectively in addition to the noise. Each error is ≤ β separately. The header's “Type I + Type II” should not be read as a bound on the sum. The two size inequalities cover solver and noise, leaving the dimension-dependent statistical term of T251 to the concentration assumptions. L3696 iterates sensitivity over a Hamming chain to give kB/n for the exact statistic. T432's corrupted-data risk guarantee still needs margin slack and a probability argument.

**P1-2 — Peeling and radial noise.** L4362–4384 gives exact support on the restricted set. L4439–4529 removes the image of the history and proves injectivity and image size k for k≤d. Both batch laws require that guard. L4578 proves the Plackett–Luce product, zero on non-injections. L4686–5109 uses independent exponential clocks of rates exp(c qᵢ) with c=ε₀/(2Δ). The transformed value −log(Uᵢ)/c has the score shift and Gumbel scale 1/c. The proof computes each strict injective order's probability and supplies `IsTopK` on that event. This is a genuine order-law result. The subsequent path analysis still needs to couple this representation to its errors. L942–1145 dominates the radial weight by an integrable product, proves a positive normalization and uses the triangle inequality for the likelihood ratio. L5123 and L5235–5280 charge the approximate and pure batches appropriately, including the pure split ε/(2k) per selection and radial scale 2√k Δ∞/ε (T675).

**P1-3 — Concrete privacy.** The capped diagonal score at L6085–6139 feeds a basis-vector release. L6178 and L6243 sample distinct indices from absolute clipped power scores, release selected signed values with the proper Gaussian or radial law, embed and normalize with the zero fallback. L6307 implements the geometric schedule. L6349–6396 and L6419–6463 use actual adaptive histories and return the last vector. L6727–6840 builds the sparse candidate, R≥1 dense steps, comparison of slots T and T+R, and final size-s release. The kernels discharge stage privacy and measurability in history internally. No arbitrary stage-DP premise survives.

These certificates cover positive batches with a supplied disjoint slot embedding, positive caps and free T, including T=0 despite the comment at L6357. They do not specialize all floors and caps or implement the empty-batch branch of T452. L6797 is uniform in a **fixed** dense start, even a non-unit one. T917 samples uniformly on the sphere. The fixed-start inequality is suitable for integration against a common independent initializer. The randomized mechanism and that integration are absent. This limits the literal algorithm claim, without invalidating the privacy theorem for each fixed input vector.

**P2-1 — Boundaries.** L1783 evaluates order two, deduces a unit Radon–Nikodym derivative almost everywhere, and obtains equal adjacent laws. L1855–1875 covers pure zero and the nonnegative-ρ conversion for 0<δ<1. Approximate GSPPM and hybrid require 0<ε≤1 and 0<δ<1/2. Pure GSPPM requires ε>0. The generic predicates still admit δ=1 and the general subsampling lemma still permits m=n. The restricted L9268 specialization ensures m<n. These distinctions are now explicit.

**P2-2 — Window.** L5766 matches the sums at T744–749, proves both min-form upper envelopes and a global bound 1+d^(1/3), and evaluates the exhibited point to (1+d^(1/3))/2. This suffices for the order of the peak. It is not exact maximization. For d=8, s=4, θ=1 the ratio is 3/2 at ε=1/2 and 11/7 at ε=2/3. Neither the full two-sided piecewise asymptotics nor the asymptotic window equivalences follow from these upper bounds alone.

**P2-3 — Witnesses and controls.** L11591–11654 exercises both detector branches and a genuine swap. L11663–11760 exposes the approximate, pure and hybrid laws with three, three and five nonempty stages respectively, and the k=d=2 batch with injective support. L11923 exposes the actual uniform mask. L11822 tests detector privacy. L11838 tests score separation against a genuinely bad candidate but its probability ceiling 2 exp(−7/320) exceeds 1. Increase n with the same repeated rows to make this a meaningful tail test. L11765 and L11901 still test arithmetic helpers, without realizing the new attack or projection. L11947 and L12033 retain the unnoised Dirac negative controls for the raw statistic and power coordinate. No regression found in those controls.

**P2-4 — Inventory.** The four headings now separate unconditional results, conditional results, omissions and budget boundaries. The omitted runtime, truncated noise, concentration, coding and analytic constructions are usefully identified. Correct L137–163 to say exactly which laws and identities are supplied, including the independent score comparisons, the assumed `hgood`, and the two KL directions. Record the fixed-initializer specialization. L126–136 should distinguish the finite polynomial-regime inequality at L10350 from convergence and the scalar limit at L11538 from polynomial testing. Describe the majority tail and risk conversion as separate from the boosted risk theorem.

## Verification record

Lean 4.37.0, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. Standalone command, **exit 0, 0 errors, 0 warnings**, 35 axiom reports and a passing gate. No leanchecker. No existing Lean file, Lake configuration, source or prior report edited. All auxiliary compilation and probes used `/tmp/p15r2_13413`.

```bash
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper15_SparsePCA.lean
```

| Target SHA-256 | Digest |
|---|---|
| Before | `d7fefae10a68ecc04edcbc854f04f553c84430dbf2f131d4ddbd3441db28ded7` |
| After | `d7fefae10a68ecc04edcbc854f04f553c84430dbf2f131d4ddbd3441db28ded7` |

**Independent sweep.** The gate begins at L12106 and ends at EOF, L12135. No subsequent declaration. I verified the bytes of a temporary module equal the original followed by the command below. It enumerates every local environment entry after the gate without a namespace filter. I parsed the records separately, checking distinct names, kinds, flags and every axiom set. This uses Lean's own `collectAxioms`, independent of the file's gate counters, and shares its trust in Lean and imported modules. Seven entries outside the Paper15 namespace are included. A separate nested-comment and string stripped source scan found no authored escape hatches, placeholders, or option changes.

| Local kind | None | propext | propext + Quot.sound | All three | Total |
|---|---:|---:|---:|---:|---:|
| Definitions | 12 | 1 | 0 | 99 | 112 |
| Theorem entries | 17 | 155 | 11 | 578 | 761 |
| Total | 29 | 156 | 11 | 677 | **873** |

Only propext, Classical.choice and Quot.sound occur. Zero unsafe, axiom, opaque, extern or implemented_by entries. One partial definition, `DPTheory.Paper15.stirling2._unsafe_rec`, has empty dependencies on axioms and is flagged unsafe=false. Its printed body matches L10820–10824, with base cases 1,0,0 and both recursive calls decreasing the first natural argument. The only local body using the companion is itself. The ordinary `stirling2` entry is total and axiom-free. The gate checks a suffix for partials, so this inspection matters.

**Adversarial results.** The positive suite compiled with exit 0 and no diagnostics (17 examples). The literal Round-1 probe still succeeds on the old unrestricted expression, a useful positive control. Replacing the second selection with the repaired step leaves the impossible goal `False` (intentional negative file, exit 1). Independently the suite proves both diagonal masses zero and refutes the full repeated-pair existential via image cardinality. A one-coordinate, two-pick example forces a repeat outside k≤d. Full selection in dimension three is surjective even at zero selection parameters. Other tests cover the probability guards, δ=1, zero ρ, T=0, Stirling boundaries, the tournament ceiling, ratio and trajectory examples, and removal of M from the sample lower bound.

<details>
<summary>Independent command appended to Audit15.lean</summary>

```lean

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
    if let .defnInfo v := i then
      if i.isPartial then logInfo m!"BODY {v.name} {v.type} := {v.value}"
    if let some v := i.value? then
      for u in v.getUsedConstants do
        if u.toString.endsWith "_unsafe_rec" then IO.println s!"USES {n} {u}"
```

</details>

<details>
<summary>Expected failure on the second pick</summary>

```lean
import Audit15
open DPTheory DPTheory.Paper15 MeasureTheory ProbabilityTheory
open scoped ENNReal
-- Replay the original strict positivity step at the second pick after selecting zero.
example (q : Unit → Fin 2 → ℝ) (Δ ε : ℝ) :
    (0 : Fin 2) ∈ (peelStepPMF q Δ ε 1 () (fun _ => 0)).support := by
  rw [peelStepPMF, dite_eq_left (by decide), expMechSubsetPMF_mem_support_iff]
  simp [remainingIndices]
```

</details>

<details>
<summary>Successful Lean probes</summary>

```lean
import Audit15
open DPTheory DPTheory.Paper15 MeasureTheory ProbabilityTheory
open scoped ENNReal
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


-- Both diagonal tuples have zero mass, even at zero scores and degenerate budgets.
example (q : Unit → Fin 2 → ℝ) (Δ ε : ℝ) (a : Fin 2) :
    peelNoReplPMF q Δ ε 2 () (fun _ => a) = 0 := by
  by_contra hn
  have hi := peelNoReplPMF_support_injective q Δ ε (le_refl 2) ()
    (sel := fun _ => a) (by rw [PMF.mem_support_iff]; exact hn)
  exact (by decide : (0 : Fin 2) ≠ 1) (hi rfl)

example (q : Unit → Fin 1 → ℝ) :
    ∃ h ∈ (peelNoReplPMF q 1 1 2 ()).support, h 0 = h 1 := by
  obtain ⟨h,hh⟩ := (peelNoReplPMF q 1 1 2 ()).support_nonempty
  exact ⟨h, hh, Subsingleton.elim _ _⟩

example (q : Unit → Fin 3 → ℝ) (h : Fin 3 → Fin 3)
    (hh : h ∈ (peelNoReplPMF q 0 0 3 ()).support) : Function.Surjective h :=
  (Finite.injective_iff_surjective).mp (peelNoReplPMF_support_injective q 0 0 (le_refl 3) () hh)

example (M : Bool → Measure Bool) (h : ProbZCDP M (fun _ _ => True) 0) :
    M true = M false ∧ ProbApproxDP M (fun _ _ => True) 0 (1/4) := by
  refine ⟨DPTheory.Paper15.ProbZCDP.eq_of_zero h trivial, ?_⟩
  simpa using DPTheory.Paper15.ProbZCDP.toProbApproxDP_nonneg (δ := 1/4) le_rfl
    (by norm_num) (by norm_num) h

example : stirling2 0 0 = 1 ∧ stirling2 5 2 = 15 ∧ stirling2 2 3 = 0 := by decide

example : 1 < (2 : ℝ) * Real.exp (-(1 * ((7 / 16 : ℝ) * 1 * (1 / 5)) / (2 * (2 * 4 / (4 : ℝ))))) := by
  linarith [Real.add_one_le_exp (-(1 * ((7 / 16 : ℝ) * 1 * (1 / 5)) / (2 * (2 * 4 / (4 : ℝ)))))]

example : let ratio := fun ε : ℝ => (min (4^2) (8 + 8/ε) + 4/ε)/(8 + 4/ε)
          ratio (1/2) < ratio (2/3) := by norm_num

-- s=k=64, γ=1/2, θ=1, τ=1/256
example : (2 * (8 : ℝ) * (1/256) / (1/2) ≤ 1/4) ∧ (1/32/64 : ℝ) < 1/256 := by norm_num

example {n s : ℕ} {θ ε δ α : ℝ}
    (hs : 2 ≤ s) (hθ : 0 < θ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / (16 * Real.pi))
    (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ (1 / 100 : ℝ) * ε ^ 2 * α ^ 2 / (s : ℝ))
    (μ ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hμν : ∀ i S, MeasurableSet S → μ i S ≤ ENNReal.ofReal (Real.exp ε) * ν i S + ENNReal.ofReal δ)
    (hνμ : ∀ i S, MeasurableSet S → ν i S ≤ ENNReal.ofReal (Real.exp ε) * μ i S + ENNReal.ofReal δ)
    (hintμ : ∀ i, Integrable (fun z : ℝ => z) (μ i))
    (hintν : ∀ i, Integrable (fun z : ℝ => z) (ν i))
    (hintμ2 : ∀ i, Integrable (fun z : ℝ => z ^ 2) (μ i))
    (hintν2 : ∀ i, Integrable (fun z : ℝ => z ^ 2) (ν i))
    (hmean0 : ∀ i, ∫ z, z ∂(ν i) = 0)
    -- Named Stein / Gaussian score-moment hypotheses from Appendix D.1 (T1084–1143)
    (hstein_lb :
      let γ : ℝ := 8 * Real.pi * α / Real.sqrt ((s : ℝ) - 1)
      let I_pi : ℝ := ∫ t in (-γ)..γ, (cosineSqPriorDeriv γ t) ^ 2 / cosineSqPrior γ t
      ((s : ℝ) - 1) - Real.sqrt (2 * α ^ 2) * Real.sqrt (((s : ℝ) - 1) * I_pi) ≤
        ∑ i : Fin n, ∫ z, z ∂(μ i))
    (hvar_ν : ∀ i, ∫ z, z ^ 2 ∂(ν i) ≤ 4 * (θ / Real.sqrt (1 + θ)) ^ 2 * α ^ 2)
    (hvar_μ : ∀ i, ∫ z, z ^ 2 ∂(μ i) ≤ 2 * (θ / Real.sqrt (1 + θ)) ^ 2 * (s : ℝ))
    (htail_ν : ∀ i,
      let b : ℝ := θ / Real.sqrt (1 + θ)
      let δ₀ : ℝ := (1 / 100 : ℝ) * ε ^ 2 * α ^ 2 / (s : ℝ)
      let T : ℝ := 2 * Real.sqrt 2 * b * Real.log (1 / δ₀)
      ν i {z : ℝ | T < |z|} ≤ ENNReal.ofReal (δ₀ ^ 2)) :
    (3 : ℝ) * Real.sqrt (1 + θ) * ((s : ℝ) - 1) / (17.6 * θ * α * ε) ≤ (n : ℝ) := by
  let M := fun _ : Fin n → Fin 0 → ℝ => Measure.dirac (0 : Fin 0 → ℝ)
  have hc : ProbApproxDP M HammingAdj ε δ := by
    refine ⟨fun _ => by dsimp [M]; infer_instance, hε0.le, hδ0, ?_⟩
    intro x y _ S _
    have he : 1 ≤ ENNReal.ofReal (Real.exp ε) := by
      simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp hε0.le)
    exact (le_mul_of_one_le_left' he).trans le_self_add
  exact (thm_3a_score_attack_estimator_lb hs hθ hε0 hε1 hα0 hα1 hδ0 hδ_le hc μ ν
    hμν hνμ hintμ hintν hintμ2 hintν2 hmean0 hstein_lb hvar_ν hvar_μ htail_ν).2

example (q : Unit → Fin 2 → ℝ) (Δ ε : ℝ) :
    (0 : Fin 2) ∉ (peelStepPMF q Δ ε 1 () (fun _ => 0)).support := by
  rw [peelStepPMF, dite_eq_left (by decide), expMechSubsetPMF_mem_support_iff]
  simp [remainingIndices]

-- A zero trajectory length still gives a genuine two-stage private estimator.
example (slot : ((r : Fin 2) × Fin ((fun _ : ℕ => 1) r)) ↪ Fin 2) :
    ProbApproxDP (gsppmEstimator (n := 2) (d := 2) 2 0 (by decide) le_rfl
      (fun _ => 1) slot (fun _ => 1) 1 (1/4)) HammingAdj 1 (1/4) := by
  exact thm_2_gsppm_end_to_end_probApproxDP 2 0 (by decide) le_rfl
    (fun _ => 1) (fun _ => by decide) slot (fun _ => 1) (fun _ => by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num)

example (q : Unit → Fin 2 → ℝ) (Δ ε : ℝ) :
    ¬ ∃ sel ∈ (peelNoReplPMF q Δ ε 2 ()).support, sel 0 = sel 1 := by
  rintro ⟨sel,h,he⟩
  have hc := peelNoReplPMF_support_card_eq q Δ ε (le_refl 2) () h
  have hs : Finset.univ.image sel ⊆ {sel 1} := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    fin_cases i <;> simp [he]
  have hle := Finset.card_le_card hs
  rw [hc, Finset.card_singleton] at hle
  omega
```

</details>

<details>
<summary>All 873 entries sorted by name. P = propext, C = Classical.choice, Q = Quot.sound, dash = none</summary>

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
def PCQ DPTheory.Paper15.cosineSqPrior
thm PCQ DPTheory.Paper15.cosineSqPrior.eq_1
def PCQ DPTheory.Paper15.cosineSqPriorDeriv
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
def PCQ DPTheory.Paper15.gsppmEstimator
def PCQ DPTheory.Paper15.gsppmInitMeasure
thm P   DPTheory.Paper15.gsppmInitMeasure._proof_1
thm PCQ DPTheory.Paper15.gsppmInitMeasure.congr_simp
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
thm PCQ DPTheory.Paper15.gsppm_ratio_cancel
thm PCQ DPTheory.Paper15.gsppm_step0_anchor_correlation
thm PCQ DPTheory.Paper15.gsppm_zcdp_budget_lt_eps
thm PCQ DPTheory.Paper15.gumbel_topK_order_law_eq_peelNoReplPMF
thm PCQ DPTheory.Paper15.hasDerivAt_cosh_real
thm PCQ DPTheory.Paper15.hasDerivAt_cosineSqPrior
thm PCQ DPTheory.Paper15.hasDerivAt_sinh_real
thm PCQ DPTheory.Paper15.hasDerivAt_stdGaussPDF
def PCQ DPTheory.Paper15.hybridGsppmEstimator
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
thm PCQ DPTheory.Paper15.isProbabilityMeasure_denseWarmStartStepMeasure
thm PCQ DPTheory.Paper15.isProbabilityMeasure_expProbMeasure
thm PCQ DPTheory.Paper15.isProbabilityMeasure_gsppmApproxStepMeasure
thm PCQ DPTheory.Paper15.isProbabilityMeasure_gsppmInitMeasure
thm PCQ DPTheory.Paper15.isProbabilityMeasure_gsppmPureStepMeasure
thm PCQ DPTheory.Paper15.isProbabilityMeasure_hybridSelMeasure
thm PCQ DPTheory.Paper15.isProbabilityMeasure_l2BallLaplaceMeasure
thm PCQ DPTheory.Paper15.isProbabilityMeasure_laplaceMeasure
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
thm PCQ DPTheory.Paper15.measurable_gsppmPureStepMeasure
thm PCQ DPTheory.Paper15.measurable_hybridSelMeasure
thm PCQ DPTheory.Paper15.measurable_l2BallLaplaceMech
thm PCQ DPTheory.Paper15.measurable_l2LaplaceWeight
thm PCQ DPTheory.Paper15.measurable_l2Norm
thm PCQ DPTheory.Paper15.measurable_laplaceMech
thm PCQ DPTheory.Paper15.measurable_laplacePDFReal
thm PCQ DPTheory.Paper15.measurable_normalizeOrE0
thm PCQ DPTheory.Paper15.measurable_peelNoRepl_powerIterate
thm PCQ DPTheory.Paper15.measurable_powerIterate_vec
thm PCQ DPTheory.Paper15.mills_ratio_lower_bound
thm PCQ DPTheory.Paper15.neg_control_unnoised_powerIterate_not_zcdp
thm PCQ DPTheory.Paper15.neg_control_unnoised_truncDetect_not_dp
thm PCQ DPTheory.Paper15.nonvac_cor_2_1_pure_gsppm_end_to_end
thm PCQ DPTheory.Paper15.nonvac_cor_2_1_pure_gsppm_end_to_end._proof_2
thm PCQ DPTheory.Paper15.nonvac_cor_2_1_pure_gsppm_end_to_end._proof_3
thm PCQ DPTheory.Paper15.nonvac_cor_2_1_pure_gsppm_end_to_end._proof_4
thm PCQ DPTheory.Paper15.nonvac_cor_2_2_hybrid_gsppm_end_to_end
thm PCQ DPTheory.Paper15.nonvac_cor_2_2_hybrid_gsppm_end_to_end._proof_2
thm PCQ DPTheory.Paper15.nonvac_cor_2_2_hybrid_gsppm_end_to_end._proof_5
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
thm PCQ DPTheory.Paper15.nonvac_thm_3b_quarterNet_detect
thm PCQ DPTheory.Paper15.nonvac_thm_3b_tournament
thm PCQ DPTheory.Paper15.nonvac_thm_3b_tournament._proof_1
thm PCQ DPTheory.Paper15.nonvac_thm_3b_tournament_utility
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
def PCQ DPTheory.Paper15.normalizeOrE0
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
thm PCQ DPTheory.Paper15.peelNoReplPMF_no_repeats_d2_k2
thm PCQ DPTheory.Paper15.peelNoReplPMF_probPureDP
thm PCQ DPTheory.Paper15.peelNoReplPMF_probZCDP
thm PCQ DPTheory.Paper15.peelNoReplPMF_support_card_eq
thm PCQ DPTheory.Paper15.peelNoReplPMF_support_injective
def PCQ DPTheory.Paper15.peelStepPMF
thm P   DPTheory.Paper15.peelStepPMF._proof_1
thm PCQ DPTheory.Paper15.peelStepPMF.congr_simp
def PCQ DPTheory.Paper15.plackettLuceWeight
thm PCQ DPTheory.Paper15.plackettLuceWeight.eq_1
thm PCQ DPTheory.Paper15.poly_regime_necessary_counterexample
thm PCQ DPTheory.Paper15.poly_regime_necessary_counterexample_full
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
thm PCQ DPTheory.Paper15.riemannian_proj_sinAngle_bound
thm PCQ DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_2
thm PCQ DPTheory.Paper15.riemannian_proj_sinAngle_bound._proof_4
def PCQ DPTheory.Paper15.risingFact
thm PCQ DPTheory.Paper15.risingFact.eq_1
thm PCQ DPTheory.Paper15.risingFact_chu_vandermonde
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
thm PCQ DPTheory.Paper15.thm_2_gsppm_final_refinement
thm PCQ DPTheory.Paper15.thm_2_gsppm_joint_good_event_trajectory
thm PCQ DPTheory.Paper15.thm_2_gsppm_multi_batch_probApproxDP
thm PCQ DPTheory.Paper15.thm_2_gsppm_prob_error_union_bound
thm PCQ DPTheory.Paper15.thm_3a_pureDP_packing_bound
thm PCQ DPTheory.Paper15.thm_3a_score_attack_estimator_lb
thm PCQ DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound
thm PCQ DPTheory.Paper15.thm_3a_truncated_coupling_approxDP_fano
thm PCQ DPTheory.Paper15.thm_3b_binary_testing_kl_lb
thm PCQ DPTheory.Paper15.thm_3b_known_v_kl_and_binary_lb
thm PCQ DPTheory.Paper15.thm_3b_pureDP_kl_hamming_bound
thm PCQ DPTheory.Paper15.thm_3b_quarterNet_detect_accuracy
thm PCQ DPTheory.Paper15.thm_3b_quarterNet_detect_probPureDP
thm PCQ DPTheory.Paper15.thm_3b_tournament_clipping_bias_integral
thm PCQ DPTheory.Paper15.thm_3b_tournament_probPureDP
thm PCQ DPTheory.Paper15.thm_3b_tournament_separation_and_utility
thm PCQ DPTheory.Paper15.thm_3b_tournament_utility_prob_bound
thm PCQ DPTheory.Paper15.thm_3c_low_degree_asymptotic_vanishing
thm PCQ DPTheory.Paper15.thm_3c_low_degree_cauchy_schwarz_test
thm PCQ DPTheory.Paper15.thm_3c_low_degree_connected_test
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
thm PCQ DPTheory.boltzmannPMF.congr_simp
thm PCQ DPTheory.expMechPMF.congr_simp
thm PCQ DPTheory.expMechPMF.eq_1
thm PCQ DPTheory.expPartition.eq_1
thm PCQ DPTheory.optScore.congr_simp
thm PCQ ProbabilityTheory.Kernel.ofFunOfCountable.congr_simp
def -   _private.Audit15.0.DPTheory.Paper15.ProbApproxDP.adaptive_parallel_pi.match_1_1
def -   _private.Audit15.0.DPTheory.Paper15.ProbPureDP.adaptive_parallel_pi.match_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.ProbPureDP.adaptive_pmf_pi_lt._proof_1_2
def -   _private.Audit15.0.DPTheory.Paper15.ProbPureDP.adaptive_pmf_pi_lt.match_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.ProbPureDP.toProbZCDP._simp_1_1
def PCQ _private.Audit15.0.DPTheory.Paper15.ProbPureDP.toProbZCDP.match_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.ProbZCDP.adaptive_pmf_pi._proof_1_4
def -   _private.Audit15.0.DPTheory.Paper15.ProbZCDP.adaptive_pmf_pi.match_1_2
thm -   _private.Audit15.0.DPTheory.Paper15.adaptivePMFPi.match_1.eq_1
thm -   _private.Audit15.0.DPTheory.Paper15.adaptivePMFPi.match_1.eq_2
def -   _private.Audit15.0.DPTheory.Paper15.adaptivePMFPi.match_1.splitter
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
thm PQ  _private.Audit15.0.DPTheory.Paper15.competingExp_orderedTopK_measure._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.competingExp_orderedTopK_measure._simp_1_4
thm PCQ _private.Audit15.0.DPTheory.Paper15.competingExp_orderedTopK_measure._simp_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.competingExp_orderedTopK_measure._simp_1_6
thm PCQ _private.Audit15.0.DPTheory.Paper15.competingExp_orderedTopK_measure._simp_1_7
thm PCQ _private.Audit15.0.DPTheory.Paper15.competingExp_orderedTopK_measure._simp_1_8
thm PCQ _private.Audit15.0.DPTheory.Paper15.cor_2_2_hybrid_gsppm_end_to_end_probApproxDP._proof_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.cor_2_2_hybrid_gsppm_end_to_end_probApproxDP._proof_1_3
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
thm PCQ _private.Audit15.0.DPTheory.Paper15.densePowerIterate_sensitivity._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.densePowerIterate_sensitivity._simp_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.densePowerIterate_sensitivity._simp_1_4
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
thm PCQ _private.Audit15.0.DPTheory.Paper15.exists_disjoint_slot_of_sum_le._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.exists_disjoint_slot_of_sum_le._proof_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.exists_disjoint_slot_of_sum_le._proof_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.exists_disjoint_slot_of_sum_le._proof_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.expMechSubsetPMF_probPureDP._simp_1_1
thm P   _private.Audit15.0.DPTheory.Paper15.expMechSubsetPMF_probPureDP._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.expMechSubsetPMF_probPureDP._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.expMechSubsetPMF_probPureDP._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.expMechSubsetPMF_probPureDP._simp_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.expMechSubsetPMF_probPureDP._simp_1_6
thm P   _private.Audit15.0.DPTheory.Paper15.expMechSubsetPMF_probPureDP._simp_1_7
thm PCQ _private.Audit15.0.DPTheory.Paper15.gsppmInitScore_sensitivity._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.gsppmInitScore_sensitivity._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.gsppmInitScore_sensitivity._simp_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.gsppmScheduleK_bounds._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.gsppm_doubling_step._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.gsppm_powerIterate_sensitivity._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.gsppm_powerIterate_sensitivity._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.gsppm_powerIterate_sensitivity._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.gsppm_pure_batch_probPureDP._simp_1_1
thm P   _private.Audit15.0.DPTheory.Paper15.gsppm_pure_batch_probPureDP._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.gsppm_pure_batch_probPureDP._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.gsppm_pure_batch_probPureDP._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.gsppm_pure_batch_probPureDP._simp_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.gsppm_pure_batch_probPureDP._simp_1_6
thm P   _private.Audit15.0.DPTheory.Paper15.gsppm_pure_batch_probPureDP._simp_1_7
thm PCQ _private.Audit15.0.DPTheory.Paper15.gsppm_step0_anchor_correlation._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.gsppm_step0_anchor_correlation._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.gsppm_step0_anchor_correlation._simp_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.gumbel_topK_order_law_eq_peelNoReplPMF._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.gumbel_topK_order_law_eq_peelNoReplPMF._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.hasDerivAt_cosineSqPrior._simp_1_1
thm P   _private.Audit15.0.DPTheory.Paper15.hasDerivAt_cosineSqPrior._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.hasDerivAt_cosineSqPrior._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.hasDerivAt_cosineSqPrior._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.hasDerivAt_cosineSqPrior._simp_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.hasDerivAt_cosineSqPrior._simp_1_6
thm P   _private.Audit15.0.DPTheory.Paper15.hasDerivAt_cosineSqPrior._simp_1_7
thm PCQ _private.Audit15.0.DPTheory.Paper15.hybridGsppmStageKernel._proof_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.hybridGsppmStageKernel._proof_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.hybridSelScore_sensitivity._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.hybridSelScore_sensitivity._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.hybridSelScore_sensitivity._simp_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.hypergeom_falling_factorial_le_poisson._proof_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.hypergeom_falling_factorial_le_poisson._proof_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.hypergeom_falling_factorial_le_poisson._proof_1_4
thm PCQ _private.Audit15.0.DPTheory.Paper15.hypergeom_overlap_fallingFact_moment._proof_1_6
thm PCQ _private.Audit15.0.DPTheory.Paper15.hypergeom_overlap_fallingFact_moment._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.hypergeom_overlap_fallingFact_moment._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.hypergeom_overlap_fallingFact_moment._simp_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.hypergeom_overlap_fallingFact_moment._simp_1_4
thm PQ  _private.Audit15.0.DPTheory.Paper15.hypergeom_overlap_fallingFact_moment._simp_1_5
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
thm P   _private.Audit15.0.DPTheory.Paper15.lintegral_pi_update_coord._simp_1_1
thm PQ  _private.Audit15.0.DPTheory.Paper15.lintegral_pi_update_coord._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.lintegral_pi_update_coord._simp_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.majority_ball_consensus_boosting._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.majority_ball_consensus_boosting._proof_1_4
thm PCQ _private.Audit15.0.DPTheory.Paper15.majority_ball_consensus_boosting._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.majority_ball_consensus_boosting._simp_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.majority_ball_consensus_chernoff_tail._proof_1_4
thm PCQ _private.Audit15.0.DPTheory.Paper15.majority_ball_consensus_chernoff_tail._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.majority_ball_consensus_chernoff_tail._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.majority_ball_consensus_chernoff_tail._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.majority_ball_consensus_chernoff_tail._simp_1_5
thm P   _private.Audit15.0.DPTheory.Paper15.majority_ball_consensus_chernoff_tail._simp_1_6
thm P   _private.Audit15.0.DPTheory.Paper15.majority_ball_consensus_chernoff_tail._simp_1_7
thm PCQ _private.Audit15.0.DPTheory.Paper15.majority_ball_consensus_chernoff_tail._simp_1_8
def PCQ _private.Audit15.0.DPTheory.Paper15.markov_sinAngle_decoding.match_1_1
def PCQ _private.Audit15.0.DPTheory.Paper15.markov_sinAngle_decoding.match_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.measurable_embedSelected._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.measurable_embedSelected._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.measurable_hybridSelMeasure._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.measurable_hybridSelMeasure._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.mills_ratio_lower_bound._simp_1_1
thm P   _private.Audit15.0.DPTheory.Paper15.mills_ratio_lower_bound._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.mills_ratio_lower_bound._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.mills_ratio_lower_bound._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.mills_ratio_lower_bound._simp_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.mills_ratio_lower_bound._simp_1_6
thm P   _private.Audit15.0.DPTheory.Paper15.mills_ratio_lower_bound._simp_1_7
thm PCQ _private.Audit15.0.DPTheory.Paper15.minkowski_swap_pointwise
thm P   _private.Audit15.0.DPTheory.Paper15.neg_control_unnoised_truncDetect_not_dp._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_cor_2_1_pure_gsppm_end_to_end._proof_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_cor_2_2_hybrid_gsppm_end_to_end._proof_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_cor_2_2_hybrid_gsppm_end_to_end._proof_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_cor_2_2_hybrid_gsppm_end_to_end._proof_4
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_lemma_4_1_minkowski_swap._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_rem_3_1_subsampling._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_thm_1_truncSDP_detect._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_thm_1_truncSDP_detect._proof_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_thm_1_truncSDP_detect_s2._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_thm_1_truncSDP_detect_s2._proof_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_thm_1_truncSDP_detect_s2._proof_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_thm_2_gsppm_batch._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end._proof_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end._proof_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end._proof_4
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end._proof_7
thm P   _private.Audit15.0.DPTheory.Paper15.nonvac_thm_2_gsppm_end_to_end._simp_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_thm_3b_quarterNet_detect._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_thm_3b_tournament._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.nonvac_thm_3b_tournament_utility._proof_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.nonvac_thm_3b_tournament_utility._simp_1_1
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
thm PCQ _private.Audit15.0.DPTheory.Paper15.oddDoubleFact_le_pow._proof_1_1
def PCQ _private.Audit15.0.DPTheory.Paper15.open_window_exact_thresholds.match_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.peelNoReplPMF_apply_eq_plackettLuce._simp_1_6
thm PCQ _private.Audit15.0.DPTheory.Paper15.peelNoReplPMF_apply_eq_plackettLuce._simp_1_7
thm PCQ _private.Audit15.0.DPTheory.Paper15.peelNoReplPMF_apply_eq_plackettLuce._simp_1_8
thm PCQ _private.Audit15.0.DPTheory.Paper15.poly_regime_necessary_counterexample_full._proof_1_1
thm PQ  _private.Audit15.0.DPTheory.Paper15.psd_entry_sq_le_diag_mul._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.quarterNetDetectStat_sensitivity._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.quarterNetDetectStat_sensitivity._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.quarterNetDetectStat_sensitivity._simp_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.rademacher_subset_even_moment_le._proof_1_7
thm PCQ _private.Audit15.0.DPTheory.Paper15.rademacher_subset_even_moment_le._proof_1_8
thm PCQ _private.Audit15.0.DPTheory.Paper15.rademacher_subset_even_moment_le._proof_1_9
thm PCQ _private.Audit15.0.DPTheory.Paper15.rademacher_subset_even_moment_le._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.rademacher_subset_even_moment_le._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.rademacher_subset_even_moment_le._simp_1_4
thm PCQ _private.Audit15.0.DPTheory.Paper15.rademacher_subset_even_moment_le._simp_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.rem_3_1_subsampling_probApproxDP._proof_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.rem_3_1_subsampling_probApproxDP._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.rem_3_1_subsampling_probApproxDP._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.rem_3_1_subsampling_probApproxDP._simp_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.rem_3_1_subsampling_probApproxDP._simp_1_4
thm PCQ _private.Audit15.0.DPTheory.Paper15.rem_3_1_subsampling_probApproxDP._simp_1_6
thm PCQ _private.Audit15.0.DPTheory.Paper15.rem_risk_conversion_and_s1._simp_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.rem_risk_conversion_and_s1._simp_1_4
thm PCQ _private.Audit15.0.DPTheory.Paper15.rem_risk_conversion_and_s1._simp_1_5
def PCQ _private.Audit15.0.DPTheory.Paper15.rem_risk_conversion_and_s1.match_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.remainingIndices_nonempty._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.renyiDiv_extract
thm P   _private.Audit15.0.DPTheory.Paper15.rfCoeff_succ_mul._simp_1_1
thm P   _private.Audit15.0.DPTheory.Paper15.rfCoeff_succ_mul._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.rfCoeff_succ_mul._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.rfCoeff_succ_mul._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.rfCoeff_succ_mul._simp_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.rfCoeff_succ_mul._simp_1_6
thm P   _private.Audit15.0.DPTheory.Paper15.rfCoeff_succ_mul._simp_1_7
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
thm PCQ _private.Audit15.0.DPTheory.Paper15.risingFact_chu_vandermonde._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.risingFact_chu_vandermonde._proof_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.sparseRademacherOverlapMoment_le._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.sparseRademacherOverlapMoment_le._simp_1_10
thm P   _private.Audit15.0.DPTheory.Paper15.sparseRademacherOverlapMoment_le._simp_1_11
thm PQ  _private.Audit15.0.DPTheory.Paper15.sparseRademacherOverlapMoment_le._simp_1_12
thm PCQ _private.Audit15.0.DPTheory.Paper15.sparseRademacherOverlapMoment_le._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.sparseRademacherOverlapMoment_le._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.sparseRademacherOverlapMoment_le._simp_1_5
thm P   _private.Audit15.0.DPTheory.Paper15.sparseRademacherOverlapMoment_le._simp_1_6
thm P   _private.Audit15.0.DPTheory.Paper15.sparseRademacherOverlapMoment_le._simp_1_7
thm P   _private.Audit15.0.DPTheory.Paper15.sparseRademacherOverlapMoment_le._simp_1_8
thm P   _private.Audit15.0.DPTheory.Paper15.sparseRademacherOverlapMoment_le._simp_1_9
thm PQ  _private.Audit15.0.DPTheory.Paper15.spikedCov_sherman_morrison_and_trace._simp_1_1
thm PQ  _private.Audit15.0.DPTheory.Paper15.spikedCov_sherman_morrison_and_trace._simp_1_2
thm -   _private.Audit15.0.DPTheory.Paper15.stirling2.match_1.eq_1
thm -   _private.Audit15.0.DPTheory.Paper15.stirling2.match_1.eq_2
thm -   _private.Audit15.0.DPTheory.Paper15.stirling2.match_1.eq_3
thm -   _private.Audit15.0.DPTheory.Paper15.stirling2.match_1.eq_4
def -   _private.Audit15.0.DPTheory.Paper15.stirling2.match_1.splitter
thm PCQ _private.Audit15.0.DPTheory.Paper15.stirling2_eq_zero_of_lt._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.stirling2_eq_zero_of_lt._proof_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.stirling2_eq_zero_of_lt._proof_1_4
thm PCQ _private.Audit15.0.DPTheory.Paper15.stirling2_eq_zero_of_lt._proof_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.stirling2_le_choose_mul_pow._proof_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.stirling2_le_choose_mul_pow._proof_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.stirling2_le_choose_mul_pow._proof_1_4
thm PCQ _private.Audit15.0.DPTheory.Paper15.tensorCoeffSum_eq._proof_1_4
thm PCQ _private.Audit15.0.DPTheory.Paper15.tensorCoeffSum_eq._proof_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.tensorCoeffSum_eq._proof_1_7
thm PCQ _private.Audit15.0.DPTheory.Paper15.tensorCoeffSum_eq._proof_1_8
thm PCQ _private.Audit15.0.DPTheory.Paper15.tensorCoeffSum_eq._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.tensorCoeffSum_eq._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.tensorCoeffSum_eq._simp_1_3
thm PCQ _private.Audit15.0.DPTheory.Paper15.tensorCoeffSum_eq._simp_1_6
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_1_truncSDP_detect_accuracy._simp_1_1
thm PQ  _private.Audit15.0.DPTheory.Paper15.thm_1_truncSDP_detect_accuracy._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.thm_1_truncSDP_detect_accuracy._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.thm_1_truncSDP_detect_accuracy._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.thm_1_truncSDP_detect_accuracy._simp_1_5
thm P   _private.Audit15.0.DPTheory.Paper15.thm_1_truncSDP_detect_accuracy._simp_1_6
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
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_2_gsppm_joint_good_event_trajectory._proof_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_2_gsppm_joint_good_event_trajectory._proof_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.thm_2_gsppm_prob_error_union_bound._simp_1_1
thm P   _private.Audit15.0.DPTheory.Paper15.thm_2_gsppm_prob_error_union_bound._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.thm_2_gsppm_prob_error_union_bound._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.thm_2_gsppm_prob_error_union_bound._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound._simp_1_1
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound._simp_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound._simp_1_6
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3a_score_attack_sample_lower_bound._simp_1_7
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3b_binary_testing_kl_lb._simp_1_1
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3b_binary_testing_kl_lb._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3b_binary_testing_kl_lb._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3b_binary_testing_kl_lb._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3b_binary_testing_kl_lb._simp_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_3b_binary_testing_kl_lb._simp_1_6
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3b_binary_testing_kl_lb._simp_1_7
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3b_quarterNet_detect_accuracy._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_3b_quarterNet_detect_accuracy._simp_1_2
thm PQ  _private.Audit15.0.DPTheory.Paper15.thm_3b_quarterNet_detect_accuracy._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3b_quarterNet_detect_accuracy._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3b_quarterNet_detect_accuracy._simp_1_5
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3b_quarterNet_detect_accuracy._simp_1_6
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3b_quarterNet_detect_accuracy._simp_1_8
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3b_quarterNet_detect_accuracy._simp_1_9
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_3b_quarterNet_detect_probPureDP._simp_1_1
thm PQ  _private.Audit15.0.DPTheory.Paper15.thm_3b_quarterNet_detect_probPureDP._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3b_tournament_clipping_bias_integral._simp_1_1
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3b_tournament_clipping_bias_integral._simp_1_2
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3b_tournament_clipping_bias_integral._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3b_tournament_clipping_bias_integral._simp_1_4
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3b_tournament_clipping_bias_integral._simp_1_5
thm PCQ _private.Audit15.0.DPTheory.Paper15.thm_3b_tournament_clipping_bias_integral._simp_1_6
thm P   _private.Audit15.0.DPTheory.Paper15.thm_3b_tournament_clipping_bias_integral._simp_1_7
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
thm P   _private.Audit15.0.DPTheory.Paper15.truncDetectStat_corruption_robustness._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.truncDetectStat_sensitivity._simp_1_1
thm PCQ _private.Audit15.0.DPTheory.Paper15.truncDetectStat_sensitivity._simp_1_2
thm PCQ _private.Audit15.0.DPTheory.Paper15.truncDetectStat_sensitivity._simp_1_3
thm P   _private.Audit15.0.DPTheory.Paper15.truncSDP_s1_interior_counterexample._simp_1_1
```

</details>

