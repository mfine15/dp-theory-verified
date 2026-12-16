# Paper 13 · Hostile Round 1 Lean audit

**MAJOR REVISION — P0 0 · P1 2 · P2 3**

The finite shuffle lower bounds and the two IKOS guarantees survived the audit. The release issue is the claim of coverage. The vector theorems quantify over a smaller analyzer class than advertised, and one of the four cases of Corollary 1 is missing. I found no false headline conclusion, hidden proof assumption of the desired bound, or probability bypass. P0 denotes a soundness failure or vacuous central claim, P1 a material gap in the claimed formalization, and P2 a narrower statement or documentation issue.

Line numbers below refer to [the audited Lean module](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper13_ShuffleDP.lean) and [the source paper](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob15_book.tex).

## Findings and closure criteria

### P1-1 · Finite analyzer randomness is missing from the scope disclosure

TeX 109–123 and 130–139 allow arbitrary randomized post-processing into real vectors. Lean 43–46 discloses finite W and M, but 2159–2180, 2570–2578, 3082ff and 3722ff also require `[Fintype ΩA]`. Line 2566 says “ANY randomized analyzer”. Fix one view and coordinate. Its output lies in the finite image of a function from ΩA. Even with constant messages and a singleton public coin, adding independent continuous noise or an integer with infinite support cannot be represented literally. The issue is independent of bias. The estimator can be arbitrarily inaccurate, asymmetric, unbounded across protocols, or biased. Also, “all discrete” at line 44 includes countably infinite alphabets that the types exclude.

State all three finiteness restrictions and qualify the theorem comments. To retain the arbitrary-analyzer claim over finite views, formalize reduction to the conditional barycenter for squared error. Handle unreachable views and infinite second moments explicitly using extended nonnegative loss. For finite-output selection and parity, a random table indexed by the finitely many views realizes every finite-output kernel. The independent seed itself poses no problem there. Extending W and M to standard Borel spaces is a separate, already acknowledged omission.

### P1-2 · Corollary 1(2) lacks the empirical branch

TeX 310–317 and 433–436 cover both population and empirical targets with and without the logarithm. Lean 3873, 3987 and 4082 give three branches. The fourth would assume uniform empirical MSE at most C d/(n² ε²) up to d ≤ n² ε²/(200 C) and conclude a bound proportional to min(n ε²,d)/ln(en). The existing empirical theorem imposes the smaller dimension cap and loses ln(1/δ) in the conclusion. Substituting δ = exp(−1) violates δ ≤ 1/(8n). The population theorem has a different risk. Neither is a direct instantiation.

Add the fourth statement or explicitly mark it absent at lines 60–69. A shared proof with a positive rate factor equal to ln(1/δ) or 1 should suffice. For d < 400L use L ≤ 2k ln(en). Otherwise A.1 applies and the cap forces the target below 1/160, giving L ≥ n ε²/(400 C) in the missing case.

### P2-1 · Distinguish finite inequalities from the remaining separation claims

The overview at 26–85 correctly excludes the central Gaussian and Exponential Mechanism proofs and the numerical table. It leaves the following boundaries unclear.

- A.1 uses only L = ε + k ln(en). TeX 359–360 also offers L = ln(Γ+1). An upper bound on this logarithm does not recover the stronger reciprocal lower bound.
- Corollaries 2 and 3 supply finite shuffle MSE inequalities. There is no non-private reconstruction comparison, explicit bit accounting, fixed-real-exponent rounding argument or asymptotic ratio. Corollary 3 uses integer k in the ceiling, whereas the paper uses (log n)^c. A.1 can handle a smaller integer budget by dimension monotonicity of the threshold.
- Corollary 4 at 5527 specializes distributional identification only. Its empirical D = n², k = o(n/log n) conclusion is derivable using the empirical theorem, but is absent from that statement. The strict-to-nonstrict limit remark at TeX 468–470, parity's central comparisons and the asymptotic communication and decay specializations in Appendix D are also outside the exported results.

List these boundaries and label the finite consequences accordingly. The narrower conclusions are useful even without the comparisons.

### P2-2 · Section 7 claims more witness coverage than it proves

Lines 10394–10399 claim satisfiability of every main hypothesis. The constant and randomized-response witnesses prove privacy. Only the small vector example directly instantiates its utility lower bound. No witness there establishes the success premises for selection or parity, or the uniform accuracy premises of Corollary 1. This is a gap in verification coverage, not evidence that the hypotheses are inconsistent. For example, with fixed finite dimension and sufficiently many users, high-fidelity finite randomized response at sufficiently large finite ε followed by empirical maximization or parity fitting can make identification successful. For parity the probability of deficient rank is at most (2^d−1)2^(−n) by a union bound, before allowing report errors.

Lines 10685–10698 prove only privacy at (0,1). They define no decoder and prove no exact risk. The Bool histogram determines its empirical fraction, but this alone neither falsifies a population MSE bound nor proves the precise 1/(8n) cutoff necessary. The d = 1 case also misses the positive simplified empirical regime d ≥ 400L. Narrow the claims or add decoder, loss and applicable-parameter witnesses. A failed bound at δ = 1 would establish the need for some restriction, not sharpness.

### P2-3 · State the loss and sharpening accurately

At 4204 an MSE lower bound is glossed as an ℓ₂ error bound. This directly controls root mean squared ℓ₂ error. It gives no such lower bound on expected norm or a success quantile without further arguments. For example, norm n with probability n⁻³ and zero otherwise has MSE 1/n and mean norm 1/n². At 2914 and 3079, “5×” applies to the linear coefficient (512/100), not the capped minimum. In saturation 1/40 is smaller than 1/32. Keep both bounds or take their maximum and specify which coefficient improves.

## Build and independent trust audit

Lean 4.37.0, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. The requested command ran directly on the original file.

```bash
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper13_ShuffleDP.lean
```

**Exit 0, 0 errors, 0 warnings.** The 44 axiom printouts and gate message are informational. No leanchecker run. No project Lean, configuration or source edits.

| SHA-256 of target | Digest |
|---|---|
| Before | `d912f64319d17e0fbf8fe1514189db57f1c1a9c39d8f86ba009d296406c3cef2` |
| After | `d912f64319d17e0fbf8fe1514189db57f1c1a9c39d8f86ba009d296406c3cef2` |

I copied the file under the same module path in /tmp/a13mf and appended a separate environment dump after the original gate. It recorded each local constant's name, kind, unsafe, partial and extern flags, implementation mapping and Lean.collectAxioms result. I then imported the temporary compiled module with `import all` and independently filtered the full environment by owning module index. Both sorted name lists matched exactly. No prefix filter excluded private or generated names. The original ends at the gate's log message on line 10787. The complete inventory is appended below. Its sorted names alone, UTF-8 with LF per name in C order, hash to `b67f3a451e289ccdb69e90141e04b94e0c29d88f6ecc702573eb49e3e064d482`.

- **780 unique constants** comprise 684 theorems, 93 definitions, one inductive, one constructor and one recursor. No custom axiom, opaque, unsafe, partial, extern or implemented-by declaration. No sorryAx or nonstandard axiom.
- **Zero** names ending in `._unsafe_rec` or `.ctorIdx._impl` in either pass. The ordinary `ShuffleProtocol.ctorIdx` is a safe definition with no implementation mapping. The gate's suffix exceptions were unused. A suffix alone would be insufficient evidence of provenance on a future revision.
- Axiom counts are 576 with all three, 151 with propext only, 39 with propext and Quot.sound, 4 with propext and Classical.choice, 1 with Classical.choice only and 9 with none. This is a dependency audit using Lean's collector, not independent kernel replay.

## Mathematical audit

### Section 2 and the public-coin reduction

**Pass within the finite model.** Lines 105–118, 214–220 and 613–644 implement a fixed PMF for W independent of the dataset, then the product of user kernels indexed by i, w and the user's own record. Conditional independence is exact. The sum of multisets at 566 preserves duplicates and variable lengths, erases labels and order, and retains W in the view. A uniform permutation followed by forgetting order gives this histogram. Padding by fresh Option.none commutes with aggregation (582ff), hence post-processing reveals no extra information. The analyst receives the view and independent seed separately from the protocol structure.

Lines 699–705 use the full discrete sigma algebra and normalized PMF measures. Defs.lean 78, 217–228 and 247 require replacement distance at most one, all measurable events, both ordered pairs, normalization and nonnegative ε,δ. Including identical datasets is harmless. No hidden event restriction, symmetry, dropout assumption or zero-mass mechanism. Empty M still allows empty output. Empty W cannot carry a PMF. The generic structure admits small n or zero k, but the headline lower bounds impose their own positive sizes.

### Section 3 and Appendix A

- **Lemma 1, 928–1284.** A reference dataset fixes one Q per w before i,x and the test slices. Uniform k-subsets of positions in a representative tuple weight repeated messages correctly. Containment, padded DP and counting give exp(ε) choose(nk,k), charging δ once. The positive-excess slices depend on W. The average excess bound does not assume DP conditional on each coin. The logarithm bound is strengthened to < L.
- **Lemma 2, 1286–1475.** The redistributed row is exactly min(p,Γq)+ρq. Row normalization, pointwise domination, per-row TV, weighted TV and the joint product cost nδ are separate conclusions. The algebra allows Γ ≥ 0 and arbitrary nonnegative weights pW, even zero. This permits a trivial weighted inequality in isolation. All four main applications at 2617, 3135, 4762 and 5776 use pmfReal P.publicCoin. Normalization is supplied by the PMF, so zero weights cannot erase the whole experiment.
- **Lemmas 3 and 4, 1477–2120.** Product KL superadditivity, the positive tilted mean and coordinate flip give the stated 32γ²/(1−4γ²)² multiplier. The mixture denominator is safe because every cube point has positive weight for 0 < γ < 1/2. If a mixture vanishes, every nonnegative contributing row vanishes there. Domination handles q = 0. Information.lean 1215–1233 uses total real division, so this check matters. The proof explicitly transports support at 2647, 2735, 3156 and 3215.
- **Theorem 1, 2122–2186 and 2221–2912.** The sign embedding has unit norm, the mean is proved by expectation and risk averages squared coordinate differences over datasets, views and analyzer coins. The Assouad proof reconstructs the view from the padded transcript. The estimator has no unbiasedness, bounded-range or accuracy premise. With γ = min(1/4,√(d/(nL))/16), two clipping costs give 2nδ ≤ 1/4, the remaining TV term is at most √2/3, and averaging gives a hard θ and the positive min(1/32,d/(512nL)). The upper endpoint δ = 1/(8n) is included.
- **A.1, 2921–3867.** Symmetric χ² controls squared Hellinger with coefficient 1/16 on common support. Product subadditivity, common W and reindexing flipped signs give the improved linear coefficient with γ² ≤ 1/20. The explicit variance (1−4γ²)/n and weighted Minkowski yield a deterministic dataset with RMS at least √P−1/√n. This can be nonpositive at small dimensions, exactly as in TeX. Both thresholds n ≥ 160 and d ≥ 400L guard squaring to obtain min(1/160,d/(400nL)).
- **Corollaries 1–3, 3873–4245.** The two population versions use all hard biases and signs, which is sufficient for a worst-case lower bound. The empirical version quantifies over every dataset. The 200C cap, ε range and factors 1/(2048C) and 1/(800C) agree with the derivations. The log-free population case also permits δ = 0. At d = n the cancellation and empirical guards are correct. At d = ceil(400L), both entries in the empirical minimum are ≥ 1/n. See the coverage findings above.

### Appendices B and C

**Proposition 1 and Theorem 2, 4247–5541.** The uniform Fourier coefficient and single-coordinate product tilt use true as +1. The unbiased bound is 2μ² ln(1/μ) and the χ² coefficient is 8α². The null has full input support even when α = 1/2 (4796, 4845). The distributional premise requires identification for each hard tilt. Strict error < α implies exactly that on this family. This suffices without assuming performance on all distributions. The empirical premise quantifies over every dataset and every competitor with ≤ α/2. Inclusive bad tails and a strict good gap at 5312–5455 avoid a tie loophole. Hoeffding plus union bound loses at most 1/6. Subtracting 1/D and 2nδ from 1/2 leaves ≥ 5/16 under D ≥ 16 and δ ≤ 1/(16n), yielding 25D/1024 > D/41. At α = 1/4 the Corollary 4 coefficient 25/64 follows.

**Theorem 3, 5544–6186.** The label counts simultaneous true bits modulo two. Walsh orthogonality gives Parseval with normalized coefficients and the factor 2⁻ᵈ on squared input mass. The contraction sums over secrets against the uniform labeled null and gives (Γ+1)/2. Support is explicit at 5824 and 5873. The success premise averages over one uniform secret shared by all n samples, with independent uniform inputs and correct labels. For d ≥ 4, δ ≤ 1/(8n), the remaining 17/48 gives 289/576 > 1/2 after scaling. Both strict inequalities are proved as a conjunction, including the real-exponent expression for n.

### Appendix D

**Part 1, 6217ff.** The size premise |X| ≤ n^k is the finite threshold behind the asymptotic claim. The padded singleton embedding is injective, Q is pushed forward from uniform X and Γ dominates each noiseless point mass. This establishes the limitation of per-user domination alone. It does not grant privacy to the identity shuffle.

**Part 2, failure, 6271–6998.** The first k−1 shares are uniform and the last enforces the sum. The exact mass is p^(1−k) on the hyperplane. Each user adds an independent fair bit, uses the same kernel and has Unit public coin. Restriction keeps p computed from the original n. The event is a size-k zero-sum submultiset of the actual view (6608), with probability ≥ 1/2 on the first adjacent dataset. A whole block cannot sum to zero on all ones since p ≥ 4. A compensating shift within a split block gives the 1/p bound without assuming independence from the omitted shares. Position counting and the floor lower bound give the stated 2 exp(ε′−k/22) loss. The proof requires only k ≥ 100 for failure. For large ε′ the threshold may be negative, so the resulting exclusion is informative only in the appropriate range.

**Full privacy, 7837–10390.** The Fourier, counting and analytic bounds are proved in the module. None is a hypothesis of the public theorem.

1. Translation by one proves character cancellation for each nonzero coefficient, including zero divisors modulo composite p. Parseval for the unnormalized transform gives p^N times the squared real mass. The block transform is zero unless constant, then the character of the user sum. Uniform permutation of independent blocks is explicit at 8149.
2. Both laws live on the same p^(nk−1)-point hyperplane. Cauchy–Schwarz and Parseval leave the factor 1/p. Globally constant frequencies cancel. The nonconstant sum is bounded by squared block-constancy probabilities (8168–8475).
3. Lean counts frequency fibers directly in place of the paper's random partition graph. Active vectors have c distinct values, 2 ≤ c ≤ n, and fibers k sᵣ. Ordering the image gives exactly c! labelings even with repeated sizes. At most p^c choices, the exact probability mult(n;s)/mult(nk;ks), and at most mult(nk;ks) vectors give the required p^(c−1)/c! sum (8476–9225).
4. The upper factorial bound is e√m(m/e)^m from antitonicity of the Stirling sequence. The numerator uses Mathlib's lower bound. This avoids assuming Robbins' estimate. Lines 9304–9438 recover the (3√(nk))^(1−c) factor. The entropy factor is ≥ n^(c−1), and prefix sums inject compositions into subsets. At 9706–9956 the resulting series uses R = 3 n^(7/2) √k (19/20)^k ≤ exp(−3(k−120 ln n−100)/80)/2. The geometric bound and square root give exactly 1/(2√2) and exponent −3/160.
5. The private helper at 9960 proves the real histogram is the permuted mixture mapped to a multiset and compares it in TV to the ideal sum mixture. The latter is a randomized post-processing of the true count plus Bin(n,1/2). The hockey-stick proof at 7066 handles both unit shifts and equality, using the threshold and Hoeffding. Averaging the post-processing over normalized seeds charges δ once. The TV transfer at 7374 and 10352 adds (1+exp ε)η. The public theorem discharges the modulus bound by flooring. It needs no divisibility for full privacy.

**Asymmetric remark, 7425–7834.** The first m users send singletons, the last m add independent fair bits. Fixed total message count makes the true count plus Bin(m,1/2) sufficient for the histogram. The exponent is −cε²(2m)/4. The separate restricted kernel agrees with the first half, and a distinguishing event excludes every δ′ < 1.

### Section 7 and hostile probes

The zero-measure example at 10406 genuinely separates bare and guarded privacy. The empty-message protocol works for nonnegative parameters. The n = 2, d = k = 1 witness uses δ = 1/16 exactly. Binary randomized response proves pure privacy and is input-dependent for ε > 0. At ε = 0 its rows coincide. The n = 3, k = 100 witness tests failure only, since k misses the full privacy threshold. The noiseless control excludes δ < 1 for n ≥ 1. See P2-2 for the limit of the final witness.

The following temporary Lean probes compiled with exit 0. They reject empty PMFs, negative ε, identity privacy at ε = 1000 and the δ = 1 substitution. They obtain strictly positive population loss for an estimator returning 99 or 100 at the exact δ boundary. They expose two real pitfalls in isolated helpers, zero weights in Lemma 2 and finite χ² on singular support, both blocked in the main uses. They also instantiate composite-modulus Parseval.

**Concrete simultaneous IKOS check.** At n = 300, k = 40000 and ε = ln 3, the same p gives full privacy for some δ < 1/4 and failure at δ′ = 1/4 for 100 users. This addresses the possibility that the displayed full δ is always ≥ 1 or the failure threshold always empty. The large k is a finite witness only. The proof uses exact Lean inequalities and no numerical enumeration. Its axiom printout contains exactly the three allowed axioms.

<details>
<summary>Reproducible probes against the compiled module</summary>

```lean
import DPTheory.Papers.Paper13_ShuffleDP
open DPTheory DPTheory.Paper13
open scoped BigOperators
example (p : PMF Empty) : False := by
  have h := pmfReal_sum_one p
  simp at h
example : ¬ (constShuffleProtocol Bool 2 1).IsShuffleDP (-1) 0 := by
  intro h
  have := h.2.1
  norm_num at this
example : ¬ (noiselessIdShuffleProtocol 2).IsShuffleDP 1000 (1/16) :=
  negcontrol_noiseless_identity_not_shuffleDP (by decide) _ _ (by norm_num)
example : ¬ ((1:ℝ) ≤ 1/(8*2)) := by norm_num
example : ∃ γ : ℝ, 0 < γ ∧ γ < 1/2 ∧ ∃ θ : Fin 1 → Bool,
    0 < popMSE (constShuffleProtocol (Fin 1 → Bool) 2 1) (uniformFintypePMF Bool)
       (fun _ _ b _ => if b then 99 else 100) γ θ := by
  obtain ⟨γ,hg,hu,θ,h⟩ := thm_1_biased_vector_mean_mse (d:=1) (n:=2) (k:=1)
    (by decide) (by decide) (by decide) (constShuffleProtocol _ _ _) (uniformFintypePMF Bool)
    (fun _ _ b _ => if b then 99 else 100) (ε:=0) (δ:=1/16)
    (witness_const_shuffleProtocol_isShuffleDP _ _ _ le_rfl (by norm_num)) (by norm_num)
  refine ⟨γ,hg,hu,θ,lt_of_lt_of_le ?_ h⟩
  have he := Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 1)
  have hl := Real.log_pos (show (1:ℝ) < Real.exp 1 * (↑(2:ℕ):ℝ) by push_cast; linarith)
  exact lt_min (by norm_num) (by positivity)
example (Ω : Type) [Fintype Ω] (f : Ω → ℝ) : ¬ Function.Surjective f := by
  intro h
  exact (Set.infinite_univ : (Set.univ : Set ℝ).Infinite) (h.range_eq ▸ Set.finite_range f)
example : tvFin (fun _ : Unit => (0:ℝ) * 1) (fun _ => 0 * 0) = 0 := by simp [tvFin]
example : chiSqFin (fun b : Bool => if b then 1 else 0)
                   (fun b => if b then 0 else 1) = 1 := by
  norm_num [chiSqFin,Fintype.sum_bool]
example : ∀ f : (Fin 2 → ZMod 6) → ℝ,
    ∑ a, ‖zmodFourier f a‖ ^ 2 = ((6:ℕ):ℝ)^2 * ∑ w, (f w)^2 :=
  fun f => parseval_zmod f
theorem smallExp {x : ℝ} (h : 9 ≤ x) : Real.exp (-x) ≤ 1/10 := by
  rw [Real.exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp x])
theorem ikosParams :
    let n : ℝ := 300
    let k : ℝ := 40000
    let ε := Real.log 3
    let c := (Real.exp ε - 1)/(2*(Real.exp ε+1))
    0 < ε ∧ 4/(Real.exp ε-1) ≤ n ∧ 120*Real.log n+100 ≤ k ∧
    Real.exp (-(c^2)*n/2) + (1+Real.exp ε)/(2*Real.sqrt 2) *
      Real.exp (-(3/160:ℝ)*(k-120*Real.log n-100)) < 1/4 ∧
    1/4 < 1/2 - 2*Real.exp (ε-k/22) := by
  dsimp only
  rw [Real.exp_log (by norm_num : (0:ℝ) < 3)]
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 300)
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  refine ⟨Real.log_pos (by norm_num), by norm_num, by linarith, ?_, ?_⟩
  · have hs : 7/5 ≤ Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hc : (1+3:ℝ)/(2*Real.sqrt 2) ≤ 10/7 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [neg_mul,neg_div,neg_mul]
    have a := smallExp (show (9:ℝ) ≤ ((3-1)/(2*(3+1)))^2*300/2 by norm_num)
    have b := smallExp (show (9:ℝ) ≤ 3/160*(40000-120*Real.log 300-100) by linarith)
    linarith [mul_le_mul hc b (Real.exp_pos _).le (by norm_num : (0:ℝ) ≤ 10/7)]
  · have h := smallExp (show (9:ℝ) ≤ -(Real.log 3-40000/22) by linarith)
    rw [neg_neg] at h
    linarith
example :
    let p : Unit → ℝ := fun _ => 1
    let μ := redistributedDensity p p 0
    tvFin (fun wy : Unit × (Fin 2 → Unit) =>
        (0:ℝ) * ∏ i : Fin 2, ∑ _x : Unit, (1:ℝ) * p (wy.2 i))
      (fun wy : Unit × (Fin 2 → Unit) =>
        (0:ℝ) * ∏ i : Fin 2, ∑ _x : Unit, (1:ℝ) * μ (wy.2 i)) ≤ ((2:ℕ):ℝ)*0 := by
  intro p μ
  have hh := lemma2_q_redistribution_clipping (X:=Unit) (n:=2) (δ:=0)
    (fun _ : Unit => 0) (by simp) (fun _ _ _ => p) (by simp [p]) (by simp [p])
    (fun _ => p) (by simp [p]) (by simp [p]) (Γ:=0) le_rfl (by simp)
  exact hh.2.2.2 (fun _ => 1) (by simp) (by simp)
theorem ikosGap : ∃ (p : ℕ) (_ : NeZero p) (δ : ℝ), δ < 1/4 ∧
    (ikosProtocol 300 40000 p (by decide)).IsShuffleDP (Real.log 3) δ ∧
    ¬ (ikosProtocol (300/3) 40000 p (by decide)).IsShuffleDP (Real.log 3) (1/4) := by
  obtain ⟨he, hn, hk, hδ, hf⟩ := ikosParams
  have ha := thm_4_part2_ikos_privacy_on_n (n:=300) (k:=40000) (by decide) he
    (by push_cast; exact hn) (by push_cast; exact hk)
  have hb := thm_4_part2_ikos_failure_on_n_div_3 (n:=300) (k:=40000) (ε':=Real.log 3) (δ':=1/4)
    (by decide) (by decide) (by decide) (by push_cast; exact hf)
  refine ⟨_, _, _, ?_, ha, hb⟩
  push_cast
  exact hδ
#print axioms ikosGap
```

</details>

<details>
<summary>All 780 local declarations with kind and transitive axiom set</summary>

P denotes propext, C denotes Classical.choice, Q denotes Quot.sound and a dash denotes no axioms. The last column gives the exact Lean name.

```text
def  P   DPTheory.Paper13.BoundedMultiset
thm  PCQ DPTheory.Paper13.M_ge_n_pow_sub_one
thm  PCQ DPTheory.Paper13.M_ge_pow_n_sub_one
def  PCQ DPTheory.Paper13.M_ge_pow_n_sub_one._f
ind  PCQ DPTheory.Paper13.ShuffleProtocol
def  PCQ DPTheory.Paper13.ShuffleProtocol.IsShuffleDP
thm  PCQ DPTheory.Paper13.ShuffleProtocol.IsShuffleDP.eq_1
thm  PCQ DPTheory.Paper13.ShuffleProtocol.IsShuffleDP.padded
def  PCQ DPTheory.Paper13.ShuffleProtocol._sizeOf_1
def  PCQ DPTheory.Paper13.ShuffleProtocol._sizeOf_inst
def  PCQ DPTheory.Paper13.ShuffleProtocol.casesOn
def  PCQ DPTheory.Paper13.ShuffleProtocol.ctorIdx
ctor PCQ DPTheory.Paper13.ShuffleProtocol.mk
def  PCQ DPTheory.Paper13.ShuffleProtocol.mk._flat_ctor
thm  PCQ DPTheory.Paper13.ShuffleProtocol.mk.inj
thm  PCQ DPTheory.Paper13.ShuffleProtocol.mk.injEq
def  PCQ DPTheory.Paper13.ShuffleProtocol.mk.noConfusion
thm  PCQ DPTheory.Paper13.ShuffleProtocol.mk.sizeOf_spec
def  PCQ DPTheory.Paper13.ShuffleProtocol.noConfusion
def  PCQ DPTheory.Paper13.ShuffleProtocol.noConfusionType
def  PCQ DPTheory.Paper13.ShuffleProtocol.paddedJointPMF
thm  PCQ DPTheory.Paper13.ShuffleProtocol.paddedJointPMF.eq_1
def  PCQ DPTheory.Paper13.ShuffleProtocol.paddedRandomizer
thm  PCQ DPTheory.Paper13.ShuffleProtocol.paddedRandomizer.eq_1
def  PCQ DPTheory.Paper13.ShuffleProtocol.paddedShuffleViewPMF
thm  PCQ DPTheory.Paper13.ShuffleProtocol.paddedShuffleViewPMF.eq_1
thm  PCQ DPTheory.Paper13.ShuffleProtocol.paddedShuffleViewPMF_eq_map
def  PCQ DPTheory.Paper13.ShuffleProtocol.publicCoin
def  PCQ DPTheory.Paper13.ShuffleProtocol.randomizer
def  PCQ DPTheory.Paper13.ShuffleProtocol.rawJointPMF
thm  PCQ DPTheory.Paper13.ShuffleProtocol.rawJointPMF.eq_1
rec  PCQ DPTheory.Paper13.ShuffleProtocol.rec
def  PCQ DPTheory.Paper13.ShuffleProtocol.recOn
def  PCQ DPTheory.Paper13.ShuffleProtocol.shuffleViewPMF
thm  PCQ DPTheory.Paper13.ShuffleProtocol.shuffleViewPMF.eq_1
thm  PCQ DPTheory.Paper13.abs_sum_sub_le_tvFin
thm  PCQ DPTheory.Paper13.assouad_popMSE_avg_ge
def  PCQ DPTheory.Paper13.asymTwoMsgProtocol
thm  PCQ DPTheory.Paper13.asymTwoMsgProtocol._proof_1
thm  PQ  DPTheory.Paper13.asymTwoMsgProtocol._proof_2
def  PCQ DPTheory.Paper13.asymTwoMsgRestricted
thm  PCQ DPTheory.Paper13.avg_sqrt_le_sqrt_avg
def  PCQ DPTheory.Paper13.bernBit
thm  PCQ DPTheory.Paper13.bernBit.eq_1
thm  PCQ DPTheory.Paper13.bernBit_nonneg
thm  PCQ DPTheory.Paper13.bernBit_sum_one
def  PCQ DPTheory.Paper13.biasedBit
thm  P   DPTheory.Paper13.biasedBit._proof_1
thm  PCQ DPTheory.Paper13.biasedBit.eq_1
thm  PCQ DPTheory.Paper13.biasedBit_nonneg
thm  PCQ DPTheory.Paper13.biasedBit_pos
thm  PCQ DPTheory.Paper13.biasedBit_sum_one
def  PCQ DPTheory.Paper13.biasedProd
thm  PCQ DPTheory.Paper13.biasedProd_nonneg
thm  PCQ DPTheory.Paper13.biasedProd_pos
thm  PCQ DPTheory.Paper13.biasedProd_sum_one
def  PCQ DPTheory.Paper13.binHalfPMF
thm  C   DPTheory.Paper13.binHalfPMF._proof_1
thm  PCQ DPTheory.Paper13.binHalfPMF.eq_1
thm  PCQ DPTheory.Paper13.binomial_half_approxDP
def  PCQ DPTheory.Paper13.boolCountFin
thm  PCQ DPTheory.Paper13.boolCountFin._proof_1
thm  PCQ DPTheory.Paper13.boolCountFin._proof_2
def  PCQ DPTheory.Paper13.boundedMultisetEquivSym
thm  PCQ DPTheory.Paper13.card_blockConst_perms
thm  PCQ DPTheory.Paper13.card_finset_card_eq
thm  PCQ DPTheory.Paper13.card_functions_with_fiber_sizes
def  PCQ DPTheory.Paper13.card_functions_with_fiber_sizes._f
thm  PCQ DPTheory.Paper13.card_posComp_le
thm  PCQ DPTheory.Paper13.choose_nk_k_lt_half_exp
def  PCQ DPTheory.Paper13.clippedExcess
thm  PCQ DPTheory.Paper13.clippedExcess_eq_one_sub_sum_min
def  PCQ DPTheory.Paper13.clippedSubDensity
def  PCQ DPTheory.Paper13.constShuffleProtocol
def  PCQ DPTheory.Paper13.coordMarg
thm  PCQ DPTheory.Paper13.coordMarg.congr_simp
thm  PCQ DPTheory.Paper13.cor_1_optimal_message_bound_emp
thm  PCQ DPTheory.Paper13.cor_1_optimal_message_bound_pop
thm  PCQ DPTheory.Paper13.cor_1_optimal_message_bound_pop_no_delta
thm  PCQ DPTheory.Paper13.cor_2_d_eq_n_separation
thm  PCQ DPTheory.Paper13.cor_3_polylog_bit_separation
thm  PCQ DPTheory.Paper13.cor_4_selection_separation
def  PCQ DPTheory.Paper13.eChar
thm  PCQ DPTheory.Paper13.eChar.eq_1
thm  PCQ DPTheory.Paper13.eChar_add
thm  PCQ DPTheory.Paper13.eChar_ne_one
thm  PCQ DPTheory.Paper13.eChar_sum
thm  PCQ DPTheory.Paper13.eChar_zero
def  PCQ DPTheory.Paper13.embedHypercube
thm  PCQ DPTheory.Paper13.embedHypercube_norm_sq
def  PCQ DPTheory.Paper13.empAttrMean
def  PCQ DPTheory.Paper13.empMSE
def  PCQ DPTheory.Paper13.empMean
thm  PCQ DPTheory.Paper13.empMean_variance_eq
def  PCQ DPTheory.Paper13.estMSEAt
thm  PCQ DPTheory.Paper13.exists_ge_of_avg_ge
thm  PCQ DPTheory.Paper13.exists_ikosShares_of_sum_eq
thm  PCQ DPTheory.Paper13.exists_powersetCard_submultiset
def  -   DPTheory.Paper13.flipCoord
thm  -   DPTheory.Paper13.flipCoord.eq_1
thm  PQ  DPTheory.Paper13.flipCoord_involutive
def  PCQ DPTheory.Paper13.fourierLevel1
thm  PCQ DPTheory.Paper13.hellingerSqFin_joint_same_marginal
thm  PCQ DPTheory.Paper13.hellingerSqFin_le_one
thm  PCQ DPTheory.Paper13.hellingerSqFin_le_symm_chiSqFin
thm  PCQ DPTheory.Paper13.hellingerSqFin_prod_le_sum
thm  PCQ DPTheory.Paper13.hoeffding_bernoulli_lower
thm  PCQ DPTheory.Paper13.hoeffding_bernoulli_upper
thm  PCQ DPTheory.Paper13.hoeffding_mgf_bernoulli
def  PCQ DPTheory.Paper13.ikosPermutedTuplePMF
thm  -   DPTheory.Paper13.ikosPermutedTuplePMF._proof_1
thm  PCQ DPTheory.Paper13.ikosPermutedTuplePMF.congr_simp
def  PCQ DPTheory.Paper13.ikosProtocol
thm  PCQ DPTheory.Paper13.ikosProtocol.congr_simp
thm  PCQ DPTheory.Paper13.ikosProtocol.eq_1
def  PCQ DPTheory.Paper13.ikosShareTuplePMF
thm  PCQ DPTheory.Paper13.ikosShareTuplePMF._proof_1
thm  PCQ DPTheory.Paper13.ikosShareTuplePMF.congr_simp
def  PCQ DPTheory.Paper13.ikosShares
thm  PCQ DPTheory.Paper13.ikosShares.congr_simp
thm  PCQ DPTheory.Paper13.ikosShares.eq_1
thm  PCQ DPTheory.Paper13.ikosShares_injective
thm  PCQ DPTheory.Paper13.ikosShares_sum
def  PCQ DPTheory.Paper13.ikosUserRand
thm  PCQ DPTheory.Paper13.ikosUserRand.congr_simp
thm  PCQ DPTheory.Paper13.ikosUserRand.eq_1
thm  PCQ DPTheory.Paper13.ikos_analytic_tv_bound
thm  PCQ DPTheory.Paper13.ikos_analytic_tv_bound._proof_2
thm  PCQ DPTheory.Paper13.ikos_analytic_tv_bound._proof_4
thm  PCQ DPTheory.Paper13.ikos_freq_profile_sum_le
thm  PCQ DPTheory.Paper13.ikos_p_bounds
thm  PCQ DPTheory.Paper13.ikos_subset_sum_zero_prob_le
thm  PCQ DPTheory.Paper13.ikos_tv_sq_le_fourier_sum
thm  PCQ DPTheory.Paper13.indicator_exists_sub_le_choose_mul_subMultisetPMF
def  PCQ DPTheory.Paper13.instDecidableIsBlockConst
def  PCQ DPTheory.Paper13.instFintypeBoundedMultiset
def  PCQ DPTheory.Paper13.isBlockConst
def  PCQ DPTheory.Paper13.jointPMF
thm  PCQ DPTheory.Paper13.jointPMF.eq_1
thm  PCQ DPTheory.Paper13.jointPMF_apply
thm  PCQ DPTheory.Paper13.klDivFin_joint_same_marginal
thm  PCQ DPTheory.Paper13.klDivFin_prod_eq_sum
thm  PCQ DPTheory.Paper13.klDivFin_superadd_pair
thm  PCQ DPTheory.Paper13.klDivFin_superadd_prod
thm  PCQ DPTheory.Paper13.l2_minkowski_weighted
thm  PCQ DPTheory.Paper13.lemma1_public_coin_domination
thm  PCQ DPTheory.Paper13.lemma2_q_redistribution_clipping
thm  PCQ DPTheory.Paper13.lemma3_biased_level1
thm  PCQ DPTheory.Paper13.lemma4_chi2_contraction
thm  PCQ DPTheory.Paper13.log_gamma_add_one_lt_L
thm  PCQ DPTheory.Paper13.log_gamma_add_one_lt_two_L
thm  PCQ DPTheory.Paper13.mem_posComp_iff
thm  PCQ DPTheory.Paper13.multinomial_le_M
thm  PCQ DPTheory.Paper13.multinomial_scaled_ge
thm  PCQ DPTheory.Paper13.multiset_card_filterMap_le
thm  PCQ DPTheory.Paper13.negcontrol_delta_one_allows_noiseless_exact_mean
thm  PCQ DPTheory.Paper13.negcontrol_noiseless_identity_not_shuffleDP
def  PCQ DPTheory.Paper13.noiselessIdShuffleProtocol
thm  PCQ DPTheory.Paper13.noiselessIdShuffleProtocol.eq_1
thm  PCQ DPTheory.Paper13.nonempty_finset_card_eq
thm  PCQ DPTheory.Paper13.norm_eChar
thm  PCQ DPTheory.Paper13.ofList_ofFn_repTuple
thm  PCQ DPTheory.Paper13.one_sub_hellingerSqFin
thm  PCQ DPTheory.Paper13.one_sub_prod_one_sub_le_sum
def  PQ  DPTheory.Paper13.padToSym
thm  PQ  DPTheory.Paper13.padToSym._proof_1
thm  PCQ DPTheory.Paper13.padToSym_unpadFromSym
def  PCQ DPTheory.Paper13.paddedShuffleHist
thm  PCQ DPTheory.Paper13.paddedShuffleHist._proof_1
thm  PCQ DPTheory.Paper13.paddedShuffleHist_eq_padToSym_shuffleHist
def  PCQ DPTheory.Paper13.paddedTranscriptLaw
thm  PCQ DPTheory.Paper13.paddedTranscriptLaw_nonneg
thm  PCQ DPTheory.Paper13.paddedTranscriptLaw_sum_one
def  PCQ DPTheory.Paper13.parityBit
def  PCQ DPTheory.Paper13.parityNullDist
thm  PCQ DPTheory.Paper13.parityNullDist_pos
thm  PCQ DPTheory.Paper13.parityNullDist_sum_one
def  PCQ DPTheory.Paper13.paritySampleDist
thm  PCQ DPTheory.Paper13.paritySampleDist_nonneg
thm  PCQ DPTheory.Paper13.paritySampleDist_sum_one
thm  PCQ DPTheory.Paper13.parity_chi2_contraction
thm  PCQ DPTheory.Paper13.parseval_boolean_cube
thm  PCQ DPTheory.Paper13.parseval_zmod
def  PCQ DPTheory.Paper13.permuteShares
thm  PCQ DPTheory.Paper13.permuteShares.eq_1
def  PCQ DPTheory.Paper13.piFinSnocEquiv
thm  PQ  DPTheory.Paper13.piFinSnocEquiv._proof_1
thm  PCQ DPTheory.Paper13.piFinSnocEquiv._proof_2
thm  PCQ DPTheory.Paper13.piFinSnocEquiv.eq_1
def  PCQ DPTheory.Paper13.pmfOfReal
thm  PCQ DPTheory.Paper13.pmfOfReal._proof_1
def  PCQ DPTheory.Paper13.pmfPi
thm  PCQ DPTheory.Paper13.pmfPi._proof_1
thm  PCQ DPTheory.Paper13.pmfPi_apply
thm  PCQ DPTheory.Paper13.pmfPi_real_apply
def  PCQ DPTheory.Paper13.pmfReal
thm  PCQ DPTheory.Paper13.pmfReal.eq_1
thm  PCQ DPTheory.Paper13.pmfReal_binHalfPMF
thm  PCQ DPTheory.Paper13.pmfReal_ikosShareTuplePMF
thm  PCQ DPTheory.Paper13.pmfReal_jointPMF
thm  PCQ DPTheory.Paper13.pmfReal_le_one
thm  PCQ DPTheory.Paper13.pmfReal_nonneg
thm  PCQ DPTheory.Paper13.pmfReal_pmfOfReal
thm  PCQ DPTheory.Paper13.pmfReal_sum_one
thm  PCQ DPTheory.Paper13.pmfReal_uniformFintypePMF
thm  PCQ DPTheory.Paper13.pmf_toMeasure_apply_finset
def  PCQ DPTheory.Paper13.popMSE
def  PCQ DPTheory.Paper13.popMean
thm  PCQ DPTheory.Paper13.popMean_eq_expectation
def  PCQ DPTheory.Paper13.posComp
thm  PCQ DPTheory.Paper13.pow_le_choose_nk_k
thm  PCQ DPTheory.Paper13.pow_self_mul_pow_self_le
thm  PCQ DPTheory.Paper13.probApproxDP_of_tvFin_close
thm  PCQ DPTheory.Paper13.prod_le_prod_nonneg
thm  PCQ DPTheory.Paper13.prop_1_selection_chi2
thm  PCQ DPTheory.Paper13.prop_1_unbiased_level1
def  PCQ DPTheory.Paper13.redistributedDensity
thm  PCQ DPTheory.Paper13.rem_asymmetric_2msg_extreme
def  PC  DPTheory.Paper13.repTuple
thm  PC  DPTheory.Paper13.repTuple._proof_1
thm  PC  DPTheory.Paper13.repTuple._proof_2
thm  PC  DPTheory.Paper13.repTuple.eq_1
def  PCQ DPTheory.Paper13.rrOneMsgShuffleProtocol
thm  PQ  DPTheory.Paper13.rrOneMsgShuffleProtocol._proof_1
thm  PCQ DPTheory.Paper13.rrOneMsgShuffleProtocol.eq_1
def  PCQ DPTheory.Paper13.selBit
thm  PCQ DPTheory.Paper13.selBit.eq_1
thm  PCQ DPTheory.Paper13.selBit_nonneg
thm  PCQ DPTheory.Paper13.selBit_sum_one
def  PCQ DPTheory.Paper13.selProd
thm  PCQ DPTheory.Paper13.selProd_nonneg
thm  PCQ DPTheory.Paper13.selProd_sub_unifCube
thm  PCQ DPTheory.Paper13.selProd_sum_one
thm  PCQ DPTheory.Paper13.selection_ident_prob_le
def  PCQ DPTheory.Paper13.shuffleHist
thm  PCQ DPTheory.Paper13.shuffleHist._proof_1
def  PCQ DPTheory.Paper13.sqL2Dist
thm  PCQ DPTheory.Paper13.star_eChar
thm  PCQ DPTheory.Paper13.stirling_factorial_upper_bound
def  PCQ DPTheory.Paper13.subMultisetPMF
thm  PCQ DPTheory.Paper13.subMultisetPMF._proof_1
thm  PCQ DPTheory.Paper13.subMultisetPMF.congr_simp
thm  PCQ DPTheory.Paper13.sum_eChar_mul
thm  PCQ DPTheory.Paper13.sum_prod_eval
thm  PCQ DPTheory.Paper13.thm_1_biased_vector_mean_mse
thm  PCQ DPTheory.Paper13.thm_2_attribute_selection_dist
thm  PCQ DPTheory.Paper13.thm_2_attribute_selection_emp
thm  PCQ DPTheory.Paper13.thm_3_parity_learning
thm  PCQ DPTheory.Paper13.thm_4_part1_domination_barrier
thm  PQ  DPTheory.Paper13.thm_4_part1_domination_barrier._proof_1
thm  PCQ DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3
thm  PCQ DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3._proof_2
thm  PCQ DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3._proof_4
thm  PCQ DPTheory.Paper13.thm_4_part2_ikos_privacy_on_n
thm  PCQ DPTheory.Paper13.thm_4_part2_ikos_privacy_on_n._proof_2
thm  PCQ DPTheory.Paper13.thm_4_part2_ikos_privacy_on_n._proof_4
thm  PCQ DPTheory.Paper13.thm_A1_sharpened_emp_mse
thm  PCQ DPTheory.Paper13.thm_A1_sharpened_pop_mse
def  P   DPTheory.Paper13.tupleToBoundedMultiset
thm  P   DPTheory.Paper13.tupleToBoundedMultiset._proof_1
thm  PCQ DPTheory.Paper13.tvFin_bool_eq_abs
thm  PCQ DPTheory.Paper13.tvFin_comm
thm  PCQ DPTheory.Paper13.tvFin_eq_sum_max_zero
thm  PCQ DPTheory.Paper13.tvFin_joint_same_marginal
thm  PCQ DPTheory.Paper13.tvFin_map_le
thm  PCQ DPTheory.Paper13.tvFin_mix_le
thm  PCQ DPTheory.Paper13.tvFin_prod_le_sum
thm  PCQ DPTheory.Paper13.tvFin_triangle
thm  PCQ DPTheory.Paper13.twenty_e_div_57_lt_exp_neg
def  PCQ DPTheory.Paper13.unifCube
thm  PCQ DPTheory.Paper13.unifCube_eq_prod
thm  PCQ DPTheory.Paper13.unifCube_pos
thm  PCQ DPTheory.Paper13.unifCube_sum_one
def  PCQ DPTheory.Paper13.uniformFintypePMF
thm  PCQ DPTheory.Paper13.uniformFintypePMF._proof_1
thm  PCQ DPTheory.Paper13.uniformFintypePMF._proof_2
thm  PCQ DPTheory.Paper13.uniformFintypePMF.congr_simp
def  PCQ DPTheory.Paper13.unpadFromSym
thm  PCQ DPTheory.Paper13.unpadFromSym._proof_1
thm  PCQ DPTheory.Paper13.unpadFromSym_padToSym
def  PCQ DPTheory.Paper13.walshChar
thm  PCQ DPTheory.Paper13.walshChar_eq_if_parityBit
thm  PCQ DPTheory.Paper13.walshChar_orthog
thm  PCQ DPTheory.Paper13.witness_const_shuffleProtocol_isShuffleDP
thm  PCQ DPTheory.Paper13.witness_ikos_failure_n3_k100
thm  -   DPTheory.Paper13.witness_ikos_failure_n3_k100._proof_1
thm  PCQ DPTheory.Paper13.witness_ikos_failure_n3_k100._proof_3
thm  PCQ DPTheory.Paper13.witness_rr_1msg_shuffleProtocol_isShuffleDP
thm  PCQ DPTheory.Paper13.witness_thm1_hypotheses_satisfiable
thm  PCQ DPTheory.Paper13.zero_measure_not_probApproxDP
def  PCQ DPTheory.Paper13.zmodFourier
thm  PCQ DPTheory.Paper13.zmodFourier.congr_simp
thm  PCQ DPTheory.Paper13.zmodFourier.eq_1
thm  PCQ DPTheory.Paper13.zmodFourier_ikosShareTuplePMF
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.M_ge_n_pow_sub_one._proof_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.M_ge_n_pow_sub_one._proof_1_4
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.M_ge_n_pow_sub_one._proof_1_5
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.M_ge_n_pow_sub_one._proof_1_6
def  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.M_ge_n_pow_sub_one.match_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.M_ge_pow_n_sub_one._proof_1_10
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.M_ge_pow_n_sub_one._proof_1_11
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.M_ge_pow_n_sub_one._proof_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.M_ge_pow_n_sub_one._proof_1_6
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.M_ge_pow_n_sub_one._proof_1_9
def  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.M_ge_pow_n_sub_one.match_1_1
def  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.M_ge_pow_n_sub_one.match_1_4
def  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.M_ge_pow_n_sub_one.match_1_7
def  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ShuffleProtocol.paddedShuffleViewPMF_eq_map.match_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.assouad_popMSE_avg_ge._proof_1_1
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.assouad_popMSE_avg_ge._simp_1_10
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.assouad_popMSE_avg_ge._simp_1_4
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.assouad_popMSE_avg_ge._simp_1_5
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.assouad_popMSE_avg_ge._simp_1_6
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.assouad_popMSE_avg_ge._simp_1_7
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.assouad_popMSE_avg_ge._simp_1_9
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.avg_sqrt_le_sqrt_avg._simp_1_1
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.avg_sqrt_le_sqrt_avg._simp_1_2
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.avg_sqrt_le_sqrt_avg._simp_1_3
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.avg_sqrt_le_sqrt_avg._simp_1_4
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.avg_sqrt_le_sqrt_avg._simp_1_5
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.avg_sqrt_le_sqrt_avg._simp_1_6
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.avg_sqrt_le_sqrt_avg._simp_1_7
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.binomial_half_approxDP._proof_1_10
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.binomial_half_approxDP._proof_1_12
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.binomial_half_approxDP._proof_1_13
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.binomial_half_approxDP._proof_1_14
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.binomial_half_approxDP._proof_1_15
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.binomial_half_approxDP._proof_1_16
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.binomial_half_approxDP._proof_1_17
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.binomial_half_approxDP._proof_1_18
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.binomial_half_approxDP._proof_1_19
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.binomial_half_approxDP._proof_1_20
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.binomial_half_approxDP._proof_1_21
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.binomial_half_approxDP._proof_1_22
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.binomial_half_approxDP._proof_1_23
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.binomial_half_approxDP._proof_1_24
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.binomial_half_approxDP._proof_1_25
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.binomial_half_approxDP._proof_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.binomial_half_approxDP._proof_1_4
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.binomial_half_approxDP._proof_1_5
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.binomial_half_approxDP._proof_1_6
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.binomial_half_approxDP._proof_1_7
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.binomial_half_approxDP._proof_1_8
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.binomial_half_approxDP._proof_1_9
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.binomial_half_approxDP._simp_1_11
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_blockConst_perms._proof_1_5
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_blockConst_perms._simp_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_blockConst_perms._simp_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_blockConst_perms._simp_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_blockConst_perms._simp_1_4
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_blockConst_perms._simp_1_6
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_functions_with_fiber_sizes._proof_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_functions_with_fiber_sizes._proof_1_8
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_functions_with_fiber_sizes._proof_1_9
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_functions_with_fiber_sizes._simp_1_10
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_functions_with_fiber_sizes._simp_1_4
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_functions_with_fiber_sizes._simp_1_5
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_functions_with_fiber_sizes._simp_1_6
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_functions_with_fiber_sizes._simp_1_7
def  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_functions_with_fiber_sizes.match_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_10
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_11
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_12
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_13
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_14
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_15
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_16
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_17
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_18
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_19
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_20
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_21
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_22
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_23
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_24
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_25
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_26
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_27
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_28
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_29
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_32
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_33
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_34
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_4
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_6
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_8
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._proof_1_9
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._simp_1_30
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._simp_1_31
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._simp_1_5
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le._simp_1_7
def  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.card_posComp_le.match_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.choose_nk_k_lt_half_exp._proof_1_16
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.choose_nk_k_lt_half_exp._proof_1_4
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.choose_nk_k_lt_half_exp._proof_1_5
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.choose_nk_k_lt_half_exp._proof_1_6
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.choose_nk_k_lt_half_exp._proof_1_7
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.choose_nk_k_lt_half_exp._proof_1_8
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.choose_nk_k_lt_half_exp._simp_1_1
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.choose_nk_k_lt_half_exp._simp_1_10
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.choose_nk_k_lt_half_exp._simp_1_11
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.choose_nk_k_lt_half_exp._simp_1_12
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.choose_nk_k_lt_half_exp._simp_1_13
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.choose_nk_k_lt_half_exp._simp_1_14
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.choose_nk_k_lt_half_exp._simp_1_15
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.choose_nk_k_lt_half_exp._simp_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.choose_nk_k_lt_half_exp._simp_1_3
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.choose_nk_k_lt_half_exp._simp_1_9
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_1_optimal_message_bound_emp._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_1_optimal_message_bound_emp._proof_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_1_optimal_message_bound_emp._proof_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_1_optimal_message_bound_pop._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_1_optimal_message_bound_pop._proof_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_1_optimal_message_bound_pop._proof_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_1_optimal_message_bound_pop_no_delta._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_1_optimal_message_bound_pop_no_delta._proof_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_1_optimal_message_bound_pop_no_delta._proof_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_2_d_eq_n_separation._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_2_d_eq_n_separation._proof_1_10
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_2_d_eq_n_separation._proof_1_9
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_2_d_eq_n_separation._simp_1_2
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_2_d_eq_n_separation._simp_1_3
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_2_d_eq_n_separation._simp_1_4
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_2_d_eq_n_separation._simp_1_5
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_2_d_eq_n_separation._simp_1_6
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_2_d_eq_n_separation._simp_1_7
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_2_d_eq_n_separation._simp_1_8
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_3_polylog_bit_separation._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_3_polylog_bit_separation._proof_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_3_polylog_bit_separation._proof_1_3
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.eChar_add._simp_1_1
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.eChar_add._simp_1_2
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.eChar_add._simp_1_3
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.eChar_add._simp_1_4
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.eChar_add._simp_1_5
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.eChar_add._simp_1_6
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.eChar_add._simp_1_7
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.eChar_ne_one._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.embedHypercube_norm_sq._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.empMean_variance_eq._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.empMean_variance_eq._proof_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.empMean_variance_eq._simp_1_10
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.empMean_variance_eq._simp_1_11
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.empMean_variance_eq._simp_1_3
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.empMean_variance_eq._simp_1_4
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.empMean_variance_eq._simp_1_5
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.empMean_variance_eq._simp_1_6
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.empMean_variance_eq._simp_1_7
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.empMean_variance_eq._simp_1_8
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.empMean_variance_eq._simp_1_9
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.exists_ge_of_avg_ge._simp_1_1
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.exists_ge_of_avg_ge._simp_1_2
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.exists_ge_of_avg_ge._simp_1_3
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.exists_ge_of_avg_ge._simp_1_4
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.exists_ge_of_avg_ge._simp_1_5
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.exists_ge_of_avg_ge._simp_1_6
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.exists_ge_of_avg_ge._simp_1_7
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.exists_ikosShares_of_sum_eq._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.exists_ikosShares_of_sum_eq._proof_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.exists_ikosShares_of_sum_eq._proof_1_4
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.exists_ikosShares_of_sum_eq._proof_1_6
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.exists_ikosShares_of_sum_eq._proof_1_7
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.exists_ikosShares_of_sum_eq._proof_1_8
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.exists_ikosShares_of_sum_eq._proof_1_9
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.exists_ikosShares_of_sum_eq._simp_1_5
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.hellingerSqFin_joint_same_marginal._simp_1_1
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.hoeffding_mgf_bernoulli._simp_1_1
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.hoeffding_mgf_bernoulli._simp_1_2
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.hoeffding_mgf_bernoulli._simp_1_3
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.hoeffding_mgf_bernoulli._simp_1_4
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.hoeffding_mgf_bernoulli._simp_1_5
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.hoeffding_mgf_bernoulli._simp_1_6
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.hoeffding_mgf_bernoulli._simp_1_7
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikosShares_injective._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikosShares_sum._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikosShares_sum._proof_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikosShares_sum._proof_1_4
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikosShares_sum._proof_1_5
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_analytic_tv_bound._proof_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_analytic_tv_bound._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_analytic_tv_bound._proof_1_10
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_analytic_tv_bound._proof_1_11
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_analytic_tv_bound._proof_1_12
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_analytic_tv_bound._proof_1_13
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_analytic_tv_bound._proof_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_analytic_tv_bound._proof_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_analytic_tv_bound._proof_1_4
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_analytic_tv_bound._proof_1_5
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_analytic_tv_bound._proof_1_8
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_analytic_tv_bound._proof_1_9
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_analytic_tv_bound._proof_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_freq_profile_sum_le._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_freq_profile_sum_le._proof_1_15
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_freq_profile_sum_le._proof_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_freq_profile_sum_le._proof_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_freq_profile_sum_le._proof_1_7
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_freq_profile_sum_le._simp_1_10
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_freq_profile_sum_le._simp_1_11
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_freq_profile_sum_le._simp_1_12
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_freq_profile_sum_le._simp_1_13
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_freq_profile_sum_le._simp_1_14
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_freq_profile_sum_le._simp_1_4
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_freq_profile_sum_le._simp_1_5
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_freq_profile_sum_le._simp_1_6
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_freq_profile_sum_le._simp_1_8
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_freq_profile_sum_le._simp_1_9
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_p_bounds._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_subset_sum_zero_prob_le._proof_1_1
def  -   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_subset_sum_zero_prob_le.match_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_tv_sq_le_fourier_sum._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_tv_sq_le_fourier_sum._proof_1_8
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_tv_sq_le_fourier_sum._simp_1_10
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_tv_sq_le_fourier_sum._simp_1_11
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_tv_sq_le_fourier_sum._simp_1_12
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_tv_sq_le_fourier_sum._simp_1_13
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_tv_sq_le_fourier_sum._simp_1_14
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_tv_sq_le_fourier_sum._simp_1_15
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_tv_sq_le_fourier_sum._simp_1_16
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_tv_sq_le_fourier_sum._simp_1_18
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_tv_sq_le_fourier_sum._simp_1_19
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_tv_sq_le_fourier_sum._simp_1_20
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_tv_sq_le_fourier_sum._simp_1_9
def  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.ikos_tv_sq_le_fourier_sum.match_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.indicator_exists_sub_le_choose_mul_subMultisetPMF._proof_1_2
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.klDivFin_prod_eq_sum._simp_1_1
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.klDivFin_prod_eq_sum._simp_1_2
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.klDivFin_superadd_pair._simp_1_1
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.klDivFin_superadd_pair._simp_1_10
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.klDivFin_superadd_pair._simp_1_4
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.klDivFin_superadd_pair._simp_1_5
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.klDivFin_superadd_pair._simp_1_6
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.klDivFin_superadd_pair._simp_1_7
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.klDivFin_superadd_pair._simp_1_8
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.klDivFin_superadd_pair._simp_1_9
def  -   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.klDivFin_superadd_pair.match_1_2
def  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.klDivFin_superadd_prod.match_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.lemma1_public_coin_domination._proof_1_1
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.lemma2_q_redistribution_clipping._simp_1_1
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.lemma2_q_redistribution_clipping._simp_1_2
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.lemma3_biased_level1._simp_1_1
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.lemma3_biased_level1._simp_1_3
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.lemma3_biased_level1._simp_1_4
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.lemma3_biased_level1._simp_1_5
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.lemma3_biased_level1._simp_1_6
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.lemma3_biased_level1._simp_1_7
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.lemma3_biased_level1._simp_1_8
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.lemma3_biased_level1._simp_1_9
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.lemma4_chi2_contraction._simp_1_1
thm  -   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.lemma4_chi2_contraction._simp_1_2
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.lemma4_chi2_contraction._simp_1_3
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.lemma4_chi2_contraction._simp_1_4
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.lemma4_chi2_contraction._simp_1_5
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.lemma4_chi2_contraction._simp_1_6
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.lemma4_chi2_contraction._simp_1_7
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.lemma4_chi2_contraction._simp_1_8
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.lemma4_chi2_contraction._simp_1_9
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.log_gamma_add_one_lt_L._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.log_gamma_add_one_lt_L._proof_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.log_gamma_add_one_lt_two_L._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.mem_posComp_iff._simp_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.mem_posComp_iff._simp_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.mem_posComp_iff._simp_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.multinomial_le_M._proof_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.multinomial_le_M._proof_1_4
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.multinomial_le_M._simp_1_5
def  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.multinomial_le_M.match_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.multinomial_scaled_ge._proof_1_10
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.multinomial_scaled_ge._proof_1_11
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.multinomial_scaled_ge._proof_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.multinomial_scaled_ge._proof_1_4
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.multinomial_scaled_ge._proof_1_7
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.multinomial_scaled_ge._proof_1_8
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.multinomial_scaled_ge._proof_1_9
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.multinomial_scaled_ge._simp_1_5
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.multinomial_scaled_ge._simp_1_6
def  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.multinomial_scaled_ge.match_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.multiset_card_filterMap_le._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.multiset_card_filterMap_le._proof_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.negcontrol_noiseless_identity_not_shuffleDP._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.negcontrol_noiseless_identity_not_shuffleDP._proof_1_7
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.negcontrol_noiseless_identity_not_shuffleDP._simp_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.negcontrol_noiseless_identity_not_shuffleDP._simp_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.nonempty_finset_card_eq._proof_1_1
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.one_sub_hellingerSqFin._simp_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.paddedShuffleHist_eq_padToSym_shuffleHist._proof_1_1
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.paddedTranscriptLaw_sum_one._simp_1_1
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.parseval_boolean_cube._simp_1_1
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.parseval_boolean_cube._simp_1_2
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.parseval_boolean_cube._simp_1_3
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.parseval_boolean_cube._simp_1_4
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.parseval_boolean_cube._simp_1_5
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.parseval_boolean_cube._simp_1_6
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.parseval_boolean_cube._simp_1_7
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.parseval_boolean_cube._simp_1_8
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.pmfReal_binHalfPMF._simp_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.pmfReal_binHalfPMF._simp_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.pow_le_choose_nk_k._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.pow_le_choose_nk_k._proof_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.pow_self_mul_pow_self_le._proof_1_8
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.pow_self_mul_pow_self_le._proof_1_9
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.pow_self_mul_pow_self_le._simp_1_1
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.pow_self_mul_pow_self_le._simp_1_2
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.pow_self_mul_pow_self_le._simp_1_3
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.pow_self_mul_pow_self_le._simp_1_4
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.pow_self_mul_pow_self_le._simp_1_5
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.pow_self_mul_pow_self_le._simp_1_6
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.pow_self_mul_pow_self_le._simp_1_7
thm  -   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.prop_1_selection_chi2._simp_1_1
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.prop_1_selection_chi2._simp_1_2
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.prop_1_selection_chi2._simp_1_3
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.prop_1_selection_chi2._simp_1_4
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.prop_1_selection_chi2._simp_1_5
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.prop_1_selection_chi2._simp_1_6
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.prop_1_selection_chi2._simp_1_7
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.prop_1_selection_chi2._simp_1_8
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.prop_1_unbiased_level1._simp_1_1
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.prop_1_unbiased_level1._simp_1_2
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.prop_1_unbiased_level1._simp_1_3
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.prop_1_unbiased_level1._simp_1_4
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.prop_1_unbiased_level1._simp_1_5
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.prop_1_unbiased_level1._simp_1_6
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.prop_1_unbiased_level1._simp_1_7
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.prop_1_unbiased_level1._simp_1_8
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_10
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_11
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_12
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_13
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_14
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_15
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_16
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_18
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_19
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_20
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_21
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_22
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_23
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_24
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_25
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_26
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_27
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_28
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_29
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_30
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_31
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_32
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_33
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_4
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_5
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_7
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_8
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._proof_1_9
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._simp_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._simp_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_asymmetric_2msg_extreme._simp_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.selection_ident_prob_le._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.selection_ident_prob_le._proof_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.selection_ident_prob_le._proof_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.selection_ident_prob_le._proof_1_5
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.selection_ident_prob_le._simp_1_10
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.selection_ident_prob_le._simp_1_11
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.selection_ident_prob_le._simp_1_12
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.selection_ident_prob_le._simp_1_15
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.selection_ident_prob_le._simp_1_4
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.selection_ident_prob_le._simp_1_6
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.selection_ident_prob_le._simp_1_7
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.selection_ident_prob_le._simp_1_8
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.selection_ident_prob_le._simp_1_9
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.stirling_factorial_upper_bound._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.stirling_factorial_upper_bound._proof_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_1_biased_vector_mean_mse._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_1_biased_vector_mean_mse._proof_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_1_biased_vector_mean_mse._proof_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_1_biased_vector_mean_mse._proof_1_4
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_1_biased_vector_mean_mse._simp_1_10
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_1_biased_vector_mean_mse._simp_1_11
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_1_biased_vector_mean_mse._simp_1_12
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_1_biased_vector_mean_mse._simp_1_5
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_1_biased_vector_mean_mse._simp_1_6
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_1_biased_vector_mean_mse._simp_1_7
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_1_biased_vector_mean_mse._simp_1_8
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_1_biased_vector_mean_mse._simp_1_9
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_2_attribute_selection_dist._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_2_attribute_selection_dist._proof_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_2_attribute_selection_dist._proof_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_2_attribute_selection_dist._proof_1_4
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_2_attribute_selection_dist._simp_1_10
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_2_attribute_selection_dist._simp_1_11
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_2_attribute_selection_dist._simp_1_5
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_2_attribute_selection_dist._simp_1_6
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_2_attribute_selection_dist._simp_1_7
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_2_attribute_selection_dist._simp_1_8
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_2_attribute_selection_dist._simp_1_9
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_2_attribute_selection_emp._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_2_attribute_selection_emp._proof_1_12
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_2_attribute_selection_emp._proof_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_2_attribute_selection_emp._proof_1_3
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_2_attribute_selection_emp._simp_1_10
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_2_attribute_selection_emp._simp_1_11
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_2_attribute_selection_emp._simp_1_4
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_2_attribute_selection_emp._simp_1_5
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_2_attribute_selection_emp._simp_1_6
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_2_attribute_selection_emp._simp_1_7
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_2_attribute_selection_emp._simp_1_8
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_2_attribute_selection_emp._simp_1_9
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_3_parity_learning._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_3_parity_learning._proof_1_13
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_3_parity_learning._proof_1_14
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_3_parity_learning._simp_1_12
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_3_parity_learning._simp_1_2
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_3_parity_learning._simp_1_3
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_3_parity_learning._simp_1_4
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_3_parity_learning._simp_1_5
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_3_parity_learning._simp_1_6
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_3_parity_learning._simp_1_7
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_3_parity_learning._simp_1_8
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_3_parity_learning._simp_1_9
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3._proof_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3._proof_1_20
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3._proof_1_21
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3._proof_1_22
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3._proof_1_23
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3._proof_1_25
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3._proof_1_4
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3._proof_1_5
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3._proof_3
thm  -   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3._simp_1_15
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3._simp_1_16
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3._simp_1_17
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3._simp_1_18
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3._simp_1_6
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3._simp_1_7
def  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3.match_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_privacy_on_n._proof_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_privacy_on_n._proof_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_privacy_on_n_aux
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_privacy_on_n_aux._simp_1_10
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_privacy_on_n_aux._simp_1_11
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_privacy_on_n_aux._simp_1_12
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_privacy_on_n_aux._simp_1_14
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_4_part2_ikos_privacy_on_n_aux._simp_1_9
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_emp_mse._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_emp_mse._proof_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_emp_mse._proof_1_4
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_emp_mse._simp_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse._proof_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse._proof_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse._proof_1_4
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse._simp_1_10
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse._simp_1_11
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse._simp_1_12
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse._simp_1_13
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse._simp_1_5
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse._simp_1_6
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse._simp_1_7
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse._simp_1_8
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse._simp_1_9
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.tvFin_prod_le_sum._simp_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.walshChar_eq_if_parityBit._proof_1_1
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.walshChar_orthog._simp_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.witness_ikos_failure_n3_k100._proof_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.witness_rr_1msg_shuffleProtocol_isShuffleDP._proof_1_5
def  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.witness_rr_1msg_shuffleProtocol_isShuffleDP.match_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.witness_thm1_hypotheses_satisfiable._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.witness_thm1_hypotheses_satisfiable._proof_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.zmodFourier_ikosShareTuplePMF._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.zmodFourier_ikosShareTuplePMF._proof_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.zmodFourier_ikosShareTuplePMF._proof_1_5
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.zmodFourier_ikosShareTuplePMF._proof_1_6
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.zmodFourier_ikosShareTuplePMF._proof_1_8
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.zmodFourier_ikosShareTuplePMF._simp_1_10
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.zmodFourier_ikosShareTuplePMF._simp_1_11
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.zmodFourier_ikosShareTuplePMF._simp_1_12
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.zmodFourier_ikosShareTuplePMF._simp_1_13
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.zmodFourier_ikosShareTuplePMF._simp_1_14
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.zmodFourier_ikosShareTuplePMF._simp_1_15
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.zmodFourier_ikosShareTuplePMF._simp_1_4
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.zmodFourier_ikosShareTuplePMF._simp_1_9
```

</details>
