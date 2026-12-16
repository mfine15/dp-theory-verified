# Paper 13 · Round-2 Lean 4 sign-off

**ACCEPT — all five Round-1 findings closed.** No blocking regression found. The result covers arbitrary measurable analyzers over finite views. Standard Borel public coins and message alphabets beyond the finite case remain outside the formalization. One optional edit concerns a tie between two bounds.

Reviewed the [Lean module](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper13_ShuffleDP.lean) against the [paper](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob15_book.tex) and [Round-1 report](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/REVIEW_Paper13_ASTRA.md). Line references below use the audited revision unless marked TeX.

## Build and integrity

Lean 4.37.0 on aarch64 Linux, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. The required direct invocation was

```bash
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper13_ShuffleDP.lean
```

**Exit 0, 0 errors, 0 warnings.** All 68 axiom printouts and the gate message were informational. No leanchecker run. The only project file written was this new report. The temporary compilation and probes used a separate directory under `/tmp`.

| Target SHA-256 | Digest |
|---|---|
| Before | `a9e1057d3d27fbb95af68882aa44197abc133e37eb689c61f75a0a5512d12d35` |
| After | `a9e1057d3d27fbb95af68882aa44197abc133e37eb689c61f75a0a5512d12d35` |

## Independent enumeration and regression checks

I compiled a byte-identical copy under the same module name with a temporary root and output path. Its log matched the direct build byte for byte. A separate `import all` sweep selected constants by owning module index over the whole environment. It imposed no namespace filter, no expected count and no suffix exceptions. For each constant I compared Lean's axiom collector with a separate walk through local types, bodies including theorem proofs, and inductive constructors. The walk used Lean's axiom summaries at imported dependencies. Both results agreed throughout. This check trusts Lean and imported libraries and does not replay the kernel independently.

* **873 unique constants** comprise 764 theorems, 106 definitions, one inductive, one constructor and one recursor. The name-list SHA-256 is `84e77ac84646ea6aa5f5207f04d32a08c0ee32b300be4f0ec422042d82713064` for sorted UTF-8 names with one LF each.
* **Axioms** are all three allowed axioms for 652 declarations, propext alone for 161, propext and Quot.sound for 44, propext and Classical.choice for four, Classical.choice alone for one, and none for 11. No sorryAx, additional axiom, opaque, unsafe, partial, extern or implemented-by declaration.
* **Helper exceptions** were unused. Zero names ended in `._unsafe_rec` or `.ctorIdx._impl`. The ordinary `ShuffleProtocol.ctorIdx` is a safe definition with no implementation mapping. The gate at 12793–12820 ends with the log message at EOF. Nothing follows it. The imported count agrees with the gate.
* **Regression baseline.** The first 10,787 lines of the archived temporary Round-1 copy hash to `d912f64319d17e0fbf8fe1514189db57f1c1a9c39d8f86ba009d296406c3cef2`, matching Round 1. Its compiled inventory reproduced the reported 780 names and name digest. All 294 names outside the private prefix survived. All 763 shared names matched in kind, Lean type hash and axiom set. The 17 retired names were private A.1 proof and simplifier auxiliaries. There are 110 new names. I also reviewed the source diff, including the generalized A.1 proofs and the wrappers preserving the original signatures. The existing model, clipping and contraction arguments, original selection and parity proofs and IKOS bounds are intact. Type hashes are a regression check, not a proof of semantic equivalence.

## Findings against the Round-1 closure criteria

### P1-1 — Closed for finite public coins and finite message alphabets

The scope note at lines 42–61 explicitly excludes countably infinite as well as uncountable W and M. Their cardinalities have no common upper bound. The base statements require finite analyzer coins. The new results remove this last restriction on finite views, as needed for TeX 109–123 and 130–139. The hard domain is the embedded sign cube. Restricting a protocol on the ball to that cube suffices for the lower bound.

* **Kernel and loss (6530–6591).** A assigns a probability measure on real vectors to every public coin and bounded histogram. On the finite discrete view space this needs no additional measurability premise. The analyzer sees neither the raw dataset nor a secret parameter. The measurable pushforward lemma proves both normalization and equality with the direct seed integral. The joint risk is a finite sum of view mass times an extended nonnegative integral. Infinite loss is never converted to a real by `toReal`.
* **Barycenter (6592–6736).** The proof first separates the infinite-loss case. In that case the coordinate integrals may have Lean's default value for nonintegrable functions. Only the trivial bound by infinity is used. In the finite case the sum controls every coordinate square, and the bound by one plus the square gives first moments. Integrating the supporting line of the square and summing proves the conditional inequality. Multiplication by the view probability preserves it even at zero mass. The population step checks the sign of the product weights. The surrogate depends only on the kernel and view, so the same deterministic estimator works for all datasets and targets.
* **Transfer (6739–6907).** Theorem 1 retains the hard bias, sign vector and minimum with constants 32 and 512. The named A.1 lifts use the conventional L = ε + k ln(en). They preserve the population minimum, take the positive part before squaring the RMS difference, and retain both guards on the simplified empirical bound. The four Corollary 1 lifts transfer the uniform upper bounds in the correct direction, checking nonnegativity before reflecting inequalities through `ofReal`. Only the two logarithmic rates require δ > 0.
* **Finite output (6911–7090).** The table law is the product over views of their output PMFs. Summing out every entry except the queried one gives its exact marginal for every event. One independent table suffices because the analyzer is queried once. The seed law is fixed before sampling the data. The measurable pushforward uses disjoint singleton preimages. The distributional selection lift retains identification for each hard tilt, the empirical lift retains every dataset and every competitor with ≤ α/2, and parity retains a shared uniform secret and both strict conclusions. No success premise is weakened by conditioning on the view.

### P1-2 — Closed

Lines 4302–4385 and 6890–6907 give the fourth case of TeX 310–317 and 433–436. For 0 < ε ≤ 1, C ≥ 1, n ≥ 200C, d ≤ n²ε²/(200C), and δ ≤ 1/(8n), the premise is empirical MSE ≤ Cd/(n²ε²) on **every** dataset. The conclusion is k ≥ min(nε²,d)/(800C ln(en)). Nonnegativity of δ comes from guarded privacy. The statement even permits pure privacy.

For d < 400L the dimension term suffices. At equality and above, n ≥ 160 and the A.1 simplified bound applies. The accuracy cap gives at most 1/200, excluding the 1/160 branch. Cancelling positive factors yields L ≥ nε²/(400C). In both branches L ≤ 2k ln(en) gives the displayed factor. Neither the proof nor the lifted statement substitutes a special δ into a logarithmic theorem.

### P2-1 — Closed with explicit scope limits

* At 3132, 3555, 3575, 3799, 3950 and 3974 the common A.1 proofs require ln(Γ+1) ≤ L, with Γ = exp(ε) choose(nk,k). Γ ≥ 2 supplies positivity. The exact-log versions take equality, including in the empirical threshold. The original versions use the strict logarithmic estimate in the valid direction. This resolves the reciprocal issue in TeX 359–378.
* At 5770 the boundary argument assumes identification for every admissible larger tilt. Non-strict error ≤ α forces that identification since each wrong coordinate loses α+η. For a putative positive deficit g, taking η = min((1/2−α)/2, g/(4nL)) costs at most g/2, a contradiction. This is the finite hard-family implication of TeX 468–470. It does not assume identification at a tie or extend the limit to α = 1/2.
* At 5829 the empirical specialization uses D = n², n ≥ 4, α = 1/4, error ≤ 1/8, δ ≤ 1/(16n) and the explicit Hoeffding guard. Cancelling n gives L ≥ 25n/64. At constant ε this rules out k = o(n/log n) eventually. The export is the finite inequality.
* Lines 89–124 and 4386–4422 distinguish the finite results from full comparisons. The Gaussian and Exponential Mechanism comparisons, non-private reconstruction, bit accounting, real-exponent rounding, asymptotic ratios, parity and IKOS growth specializations and numerical table remain outside the claims. Corollaries 2–4 and the exact-log A.1 exports themselves still take finite seeds. The general reductions suffice for the corresponding extensions. Section 5b lists the direct wrappers.

### P2-2 — Closed for the witnesses actually claimed

The revised list at 11300–11317 names the specific cases. It makes no claim to a separate successful empirical-selection instance or witnesses for every accuracy branch.

| Lines | What the proof establishes |
|---|---|
| 11620–11713 | Each user sends the singleton sign vector. Summing its embedded coordinates over the actual histogram and dividing by n gives the empirical mean. The theorem conjoins (0,1)-privacy, zero risk on every dataset, and a strictly positive simplified bound under both size guards. The earlier Boolean witness alone proves privacy. |
| 11719 ff. | With n = 300, k = 40000 and ε = ln 3, the same modulus from the full cohort is used at 300 and 100 users. Full privacy holds for some δ < 1/4, while privacy fails at 1/4 on the restriction. The two guarantees hold simultaneously. |
| 11787 ff., 11948–12151 | One-message q-ary randomized response gives pure privacy. With D = 16, n = 10, ε = 30 and α = 1/2, the selected column is the unique all-true one on the good event. The other 15 columns each have probability 2⁻¹⁰ of mimicking it. The proof includes report fidelity and succeeds for every tilted coordinate. |
| 12157 ff. | With d = 4, n = 10 and ε = 10 the decoder chooses a consistent secret. Each of 15 wrong secrets survives all labels with probability 2⁻¹⁰. Faithful reports and uniqueness suffice, then the proof averages over the secret. |
| 12685–12707 | With d = 1, n = 1000, ε = 1, δ = 0 and C = 5, debiasing binary reports by (e+1)/(e−1) gives population MSE ≤ 5/n uniformly in the bias and sign. This meets the log-free population target at n = 200C. |

The success and accuracy witnesses actually invoke the respective lower bounds. Large finite ε for identification is allowed. The δ = 1 counterexample shows that removing the restriction entirely fails for empirical MSE. It establishes neither necessity of the exact 1/(8n) cutoff nor failure of a population bound.

### P2-3 — Closed, with one optional wording edit

Lines 83–85, 2966 and 3567–3574 correctly confine the factor 512/100 to the linear coefficient and compare the caps in the right direction. Lines 4415–4421 identify root mean squared Euclidean error and explicitly exclude conclusions about expected norm and quantiles.

At 3570, replace “strictly best constant everywhere” with “the stronger of these two bounds at each parameter value.” Writing x = d/(nL), the bounds coincide at x = 64/5. Their maximum need not strictly improve either one, and no global optimality theorem is proved. For example n = 2, k = 1, d = 64 and ε = 3/2 − ln 2 attain the tie. One can choose the hard instance from whichever bound is larger. The two proofs need not produce the same bias. This is a prose nit only.

## Adversarial Lean probes

Both final probe files compiled against the temporary module with exit 0 and no diagnostics. They import the ordinary public interface. The full source appears below.

1. A countably supported law puts mass 2⁻⁽ⁱ⁺¹⁾ at √(2ⁱ) in one coordinate. Lean proves normalization and infinite loss at zero because every term contributes 1/2. The weighted loss is zero exactly at zero view mass and infinite otherwise. A separate equality proves that changing an analyzer arbitrarily off the support leaves full risk unchanged.
2. An arbitrary probability law on ℝ, mapped into one coordinate, gives strictly positive worst-case population loss for the constant two-user protocol at δ = 1/16. The barycenter comparison also accepts the divergent law. Both exact-log A.1 conclusions were derived in the probes by adapting the conventional-L wrappers to the exact-log finite-seed theorems. Those combined wrappers are probe results, not additional module exports.
3. The log-free empirical lift accepts ε = C = 1, n = d = 200, δ = 0 at equality in both size conditions. This checks applicability under a supplied uniform risk bound, without asserting a protocol attains it.
4. A Boolean table preserves an arbitrary event marginal. The successful selection and parity witnesses were converted to point kernels and used to recover the other strict inequalities via the kernel lifts. The empirical kernel lift also yields the D = n² specialization directly at error 1/8.
5. The noiseless Boolean identity fails even at ε = 1000 and δ = 999/1000. At n = 160 and d = ⌈400 ln(160e)⌉, the vector decoder satisfies (0,1)-privacy and excludes the existence of even one dataset meeting the positive empirical lower bound. The probe separately rejects δ = 1 at the audited threshold. The rational tie calculation checks the prose nit.

<details>
<summary>Independent sweep</summary>

```lean
module
import all DPTheory.Papers.Paper13_ShuffleDP
import Lean
open Lean Elab Command in
run_cmd do
  let e ← getEnv
  let some idx := e.getModuleIdx? `DPTheory.Papers.Paper13_ShuffleDP | throwError "absent"
  let mut rows : Array String := #[]
  for (c,v) in e.constants.toList do
    unless e.getModuleIdxFor? c == some idx do continue
    let kind ← match v with
      | .thmInfo _ => pure "thm"
      | .defnInfo _ => pure "def"
      | .inductInfo _ => pure "ind"
      | .ctorInfo _ => pure "ctor"
      | .recInfo _ => pure "rec"
      | _ => throwError "unexpected {c}"
    if v.isUnsafe || v.isPartial || (Lean.Compiler.getImplementedBy? e c).isSome || Lean.isExtern e c || c.toString.endsWith "._unsafe_rec" || c.toString.endsWith ".ctorIdx._impl" then
      throwError "special {c}"
    let axs ← liftCoreM <| Lean.collectAxioms c
    let mut todo := [c]
    let mut seen : NameSet := {}
    let mut found : NameSet := {}
    repeat
      let x :: xs := todo | break
      todo := xs
      if seen.contains x then continue
      seen := seen.insert x
      if e.getModuleIdxFor? x != some idx then
        for a in (← liftCoreM <| Lean.collectAxioms x) do found := found.insert a
      else
        let some info := e.find? x | throwError "missing {x}"
        todo := info.type.getUsedConstants.toList ++ todo
        if let some b := info.value? true then todo := b.getUsedConstants.toList ++ todo
        if let .inductInfo i := info then todo := i.ctors ++ todo
    unless (found.toArray.qsort Name.lt) == (axs.qsort Name.lt) do throwError "mismatch {c} {axs} {found.toArray}"
    unless axs.all (fun a => #[`propext, `Classical.choice, `Quot.sound].contains a) do throwError "bad {c} {axs}"
    let code := (if axs.contains `propext then "P" else "") ++ (if axs.contains `Classical.choice then "C" else "") ++ (if axs.contains `Quot.sound then "Q" else "")
    rows := rows.push s!"{c} {kind} {if code.isEmpty then "-" else code} {hash v.type}"
  IO.FS.writeFile "/tmp/p13r2.PtFcv5/rows" (String.intercalate "\n" rows.toList ++ "\n")
```

</details>

<details>
<summary>Analyzer and negative-control probes</summary>

```lean
import DPTheory.Papers.Paper13_ShuffleDP
open DPTheory DPTheory.Paper13 MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
abbrev V := Fin 1 → ℝ
def tailLaw : Measure V := Measure.sum fun i : ℕ =>
  ENNReal.ofReal (1 / 2 / (2:ℝ)^i) • Measure.dirac (fun _ => Real.sqrt ((2:ℝ)^i) : V)
instance : IsProbabilityMeasure tailLaw := by
  constructor
  rw [tailLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hasSum_geometric_two' 1).summable,
    (hasSum_geometric_two' 1).tsum_eq, ENNReal.ofReal_one]

theorem divergent : (∫⁻ u, ENNReal.ofReal (sqL2Dist 1 u 0) ∂tailLaw) = ⊤ := by
  rw [tailLaw, lintegral_sum_measure]
  refine Eq.trans ?_ (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ)
    (show ENNReal.ofReal (1/2) ≠ 0 by positivity))
  apply tsum_congr
  intro i
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  simp only [sqL2Dist, Fin.sum_univ_one, Pi.zero_apply, sub_zero, Real.sq_sqrt (by positivity : 0 ≤ (2:ℝ)^i)]
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity)]

example (p : ℝ≥0∞) :
    p * (∫⁻ u, ENNReal.ofReal (sqL2Dist 1 u 0) ∂tailLaw) = if p = 0 then 0 else ⊤ := by
  rw [divergent]
  split
  · subst p; simp
  · exact ENNReal.mul_top (by assumption)

abbrev CP := constShuffleProtocol (Fin 1 → Bool) 2 1
example (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1/2 ∧ ∃ θ : Fin 1 → Bool,
      0 < popMSEENN CP (fun _ _ => μ.map (fun x _ => x)) γ θ := by
  let f := fun (_ : Unit) (_ : BoundedMultiset Unit (2*1)) (x : ℝ) (_ : Fin 1) => x
  have hf : ∀ w h, Measurable (f w h) := fun _ _ => Measurable.of_eval fun _ => measurable_id
  have hp : ∀ w h, IsProbabilityMeasure (μ.map (f w h)) :=
    (estMSEAtENN_pushforward CP μ f hf (fun _ _ => false) 0).1
  obtain ⟨γ,hg,hu,θ,h⟩ := thm_1_biased_vector_mean_mse_arbitrary_analyzer
    (by decide) (by decide) (by decide) CP (fun w h => μ.map (f w h)) (ε:=0) (δ:=1/16)
    (witness_const_shuffleProtocol_isShuffleDP _ _ _ le_rfl (by norm_num)) (by norm_num)
  refine ⟨γ,hg,hu,θ,lt_of_lt_of_le ?_ h⟩
  have he := Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 1)
  have hl := Real.log_pos (show (1:ℝ) < Real.exp 1 * (↑(2:ℕ):ℝ) by push_cast; linarith)
  exact ENNReal.ofReal_pos.mpr (lt_min (by norm_num) (by positivity))

example (D : Fin 2 → (Fin 1 → Bool)) :
    ENNReal.ofReal (estMSEAt CP (PMF.pure ()) (fun w h _ =>
      barycenterEst (n:=2) (k:=1) (fun _ _ => tailLaw) w h) D 0) ≤
      estMSEAtENN CP (fun _ _ => tailLaw) D 0 :=
  estMSEAtENN_barycenter_le CP (fun _ _ => tailLaw) D 0

example (K : Bool → PMF Bool) (v : Bool) :
    (∑ t : Bool → Bool, if t v = true then pmfReal (pmfPiFintype K) t else 0) =
      pmfReal (K v) true := by
  rw [exists_finite_seed_realizing_kernel K v (fun b => b = true)]
  simp

example : ¬ (noiselessIdShuffleProtocol 2).IsShuffleDP 1000 (999/1000) :=
  negcontrol_noiseless_identity_not_shuffleDP (by decide) _ _ (by norm_num)
example : ¬ ((1:ℝ) ≤ 1/(8*160)) := by norm_num

example : ∃ d : ℕ, (noiselessVecShuffleProtocol d 160).IsShuffleDP 0 1 ∧
    ¬ ∃ D, min (1/160:ℝ) ((d:ℝ)/(400 * (↑(160:ℕ):ℝ) *
      (0 + 1 * Real.log (Real.exp 1 * (↑(160:ℕ):ℝ))))) ≤
        empMSE (noiselessVecShuffleProtocol d 160) (PMF.pure ()) (exactEmpMeanDecoder d 160) D := by
  let x := 400 * Real.log (Real.exp 1 * (↑(160:ℕ):ℝ))
  obtain ⟨hp,hz,hpos⟩ := negcontrol_delta_one_violates_emp_mse_bound (n:=160) (by decide) (Nat.le_ceil x)
  refine ⟨_,hp,?_⟩
  rintro ⟨D,h⟩
  rw [hz D] at h
  exact (not_le.mpr hpos) h

example {W M : Type} [Fintype W] [Fintype M] [DecidableEq M]
    (P : ShuffleProtocol (Fin 200 → Bool) W M 200 1)
    (A : W → BoundedMultiset M (200 * 1) → Measure (Fin 200 → ℝ))
    [∀ w h, IsProbabilityMeasure (A w h)]
    (hp : P.IsShuffleDP 1 0)
    (acc : ∀ D, empMSEENN P A D ≤ ENNReal.ofReal (1 / 200)) :
    (1 / 800 : ℝ) * (200 / Real.log (Real.exp 1 * 200)) ≤ 1 := by
  have h := cor_1_optimal_message_bound_emp_no_delta_arbitrary_analyzer
    (by decide) (by decide) (by decide) P A (C:=1) (by norm_num) le_rfl (by norm_num)
    le_rfl hp (by norm_num) (by norm_num) (by norm_num; exact acc)
  norm_num at h
  exact h

example : min (1/32:ℝ) ((64/5)/512) = min (1/40:ℝ) ((64/5)/100) := by norm_num

lemma unitMass {B : Type} [DecidableEq B] (s : Unit → B) (b : B) :
    (∑ w : Unit, if s w = b then pmfReal (PMF.pure ()) w else 0) =
      pmfReal (PMF.pure (s ())) b := by
  by_cases h : s () = b
  · subst b; simp [pmfReal]
  · simp [pmfReal, PMF.pure_apply, h, Ne.symm h]

example : (16:ℝ)/41 < 10 * (1/2:ℝ)^2 * (30 + 1 * Real.log (Real.exp 1 * 10)) := by
  obtain ⟨P,s,hp,hs,_⟩ := witness_thm2_selection_dist_hypotheses_satisfiable
  have h := thm_2_attribute_selection_dist_kernel (by decide) (by decide) (by decide)
    P (fun w h => PMF.pure (s w h ())) hp (by norm_num) (α:=1/2) (by norm_num) le_rfl
    (by
      intro j
      simpa only [unitMass] using hs j)
  simpa using h.2

example : (2:ℝ)^(((4:ℝ)-1)/(1+1)) / Real.exp ((1+10)/(1+1)) < 10 := by
  classical
  obtain ⟨P,s,hp,hs,_⟩ := witness_thm3_parity_hypotheses_satisfiable
  have h := thm_3_parity_learning_kernel (by decide) (by decide) (by decide)
    P (fun w h => PMF.pure (s w h ())) hp (by norm_num)
    (by simpa only [unitMass] using hs)
  simpa using h.2

theorem thm_A1_sharpened_pop_mse_logGamma_probe
    {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    {n k d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (A : W → BoundedMultiset M (n * k) → Measure (Fin d → ℝ))
    [∀ w h, IsProbabilityMeasure (A w h)]
    {ε δ : ℝ} (hDP : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (8 * (n : ℝ))) :
    let L := Real.log (Real.exp ε * (Nat.choose (n * k) k : ℝ) + 1)
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 / 2 ∧ ∃ θ : Fin d → Bool,
      ENNReal.ofReal (min (1 / 40) ((d : ℝ) / (100 * (n : ℝ) * L))) ≤ popMSEENN P A γ θ := by
  intro L
  obtain ⟨γ, hγ0, hγ1, θ, hlb⟩ :=
    thm_A1_sharpened_pop_mse_logGamma hn hd hk P (PMF.pure ()) (fun w h _ => barycenterEst A w h) hDP hδ
  have hγabs : |γ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hγ1.le⟩
  exact ⟨γ, hγ0, hγ1, θ, (ENNReal.ofReal_le_ofReal hlb).trans (popMSEENN_barycenter_le P A hγabs θ)⟩

/-- **Theorem A.1 Part 2 (Arbitrary Measurable Analyzer Lift, no `[Fintype ΩA]`)**:
holds for any probability-measure analyzer kernel `A` into `ℝ^d` (using `ENNReal.ofReal` for the
extended nonnegative empirical MSE). -/
theorem thm_A1_sharpened_emp_mse_logGamma_probe
    {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    {n k d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (A : W → BoundedMultiset M (n * k) → Measure (Fin d → ℝ))
    [∀ w h, IsProbabilityMeasure (A w h)]
    {ε δ : ℝ} (hDP : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (8 * (n : ℝ))) :
    let L := Real.log (Real.exp ε * (Nat.choose (n * k) k : ℝ) + 1)
    let Pval := min (1 / 40) ((d : ℝ) / (100 * (n : ℝ) * L))
    (∃ D : Fin n → (Fin d → Bool),
      ENNReal.ofReal ((max 0 (Real.sqrt Pval - 1 / Real.sqrt (n : ℝ))) ^ 2) ≤ empMSEENN P A D) ∧
    (160 ≤ n → 400 * L ≤ (d : ℝ) →
      ∃ D : Fin n → (Fin d → Bool),
        ENNReal.ofReal (min (1 / 160) ((d : ℝ) / (400 * (n : ℝ) * L))) ≤ empMSEENN P A D) := by
  intro L Pval
  obtain ⟨⟨D₁, h1⟩, h2⟩ :=
    thm_A1_sharpened_emp_mse_logGamma hn hd hk P (PMF.pure ()) (fun w h _ => barycenterEst A w h) hDP hδ
  constructor
  · refine ⟨D₁, ?_⟩
    have hemp_nn : 0 ≤ empMSE P (PMF.pure ()) (fun w h _ => barycenterEst A w h) D₁ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (pmfReal_nonneg _ _)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (pmfReal_nonneg _ _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hmax_le : max 0 (Real.sqrt Pval - 1 / Real.sqrt (n : ℝ)) ≤
        Real.sqrt (empMSE P (PMF.pure ()) (fun w h _ => barycenterEst A w h) D₁) :=
      max_le (Real.sqrt_nonneg _) h1
    have hsq : (max 0 (Real.sqrt Pval - 1 / Real.sqrt (n : ℝ))) ^ 2 ≤
        empMSE P (PMF.pure ()) (fun w h _ => barycenterEst A w h) D₁ := by
      have hnn_m : 0 ≤ max 0 (Real.sqrt Pval - 1 / Real.sqrt (n : ℝ)) := le_max_left _ _
      nlinarith [hmax_le, hnn_m, Real.sq_sqrt hemp_nn]
    exact (ENNReal.ofReal_le_ofReal hsq).trans (empMSEENN_barycenter_le P A D₁)
  · intro hn160 hd400
    obtain ⟨D₂, hlb⟩ := h2 hn160 hd400
    exact ⟨D₂, (ENNReal.ofReal_le_ofReal hlb).trans (empMSEENN_barycenter_le P A D₂)⟩
```

</details>

<details>
<summary>Empirical selection and unreachable views</summary>

```lean
import DPTheory.Papers.Paper13_ShuffleDP
open DPTheory DPTheory.Paper13 MeasureTheory
open scoped ENNReal BigOperators

example {W M : Type} [Fintype W] [Fintype M] [DecidableEq M] {n k : ℕ}
    (hn : 4 ≤ n) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin (n * n) → Bool) W M n k)
    (K : W → BoundedMultiset M (n * k) → PMF (Fin (n * n)))
    {ε δ : ℝ} (hp : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (16 * (n : ℝ)))
    (hg : Real.sqrt (8 * Real.log (6 * ((n * n : ℕ) : ℝ)) / (n : ℝ)) ≤ 1 / 4)
    (hs : ∀ X : Fin n → (Fin (n * n) → Bool),
      (2 / 3 : ℝ) ≤ ∑ wh : W × BoundedMultiset M (n * k), pmfReal (P.shuffleViewPMF X) wh *
        ∑ b : Fin (n*n), if (∀ j, empAttrMean X j - empAttrMean X b ≤ 1/8)
          then pmfReal (K wh.1 wh.2) b else 0) :
    (25 / 64 : ℝ) * (n : ℝ) ≤ ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) := by
  have hD : 16 ≤ n*n := by nlinarith
  have h := (thm_2_attribute_selection_emp_kernel (by omega) hD hk P K hp hδ
    (α:=1/4) (by norm_num) (by norm_num) hg (by rw [show (1/4:ℝ)/2 = 1/8 by norm_num]; exact hs)).1
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  push_cast at h
  nlinarith

example {W M : Type} [Fintype W] [Fintype M] [DecidableEq M] {n k d : ℕ}
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (A B : W → BoundedMultiset M (n * k) → Measure (Fin d → ℝ))
    (X : Fin n → (Fin d → Bool)) (v : Fin d → ℝ)
    (h : ∀ w y, P.shuffleViewPMF X (w,y) ≠ 0 → A w y = B w y) :
    estMSEAtENN P A X v = estMSEAtENN P B X v := by
  unfold estMSEAtENN
  refine Finset.sum_congr rfl ?_
  rintro ⟨w,y⟩ _
  by_cases hh : P.shuffleViewPMF X (w,y) = 0
  · simp only [hh, zero_mul]
  · rw [h w y hh]
```

</details>

<details>
<summary>Complete declaration inventory</summary>

P denotes propext, C denotes Classical.choice, Q denotes Quot.sound and a dash denotes no axioms.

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
def  PCQ DPTheory.Paper13.barycenterEst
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
thm  PCQ DPTheory.Paper13.cor_1_optimal_message_bound_emp_arbitrary_analyzer
thm  PCQ DPTheory.Paper13.cor_1_optimal_message_bound_emp_no_delta
thm  PCQ DPTheory.Paper13.cor_1_optimal_message_bound_emp_no_delta_arbitrary_analyzer
thm  PCQ DPTheory.Paper13.cor_1_optimal_message_bound_pop
thm  PCQ DPTheory.Paper13.cor_1_optimal_message_bound_pop_arbitrary_analyzer
thm  PCQ DPTheory.Paper13.cor_1_optimal_message_bound_pop_no_delta
thm  PCQ DPTheory.Paper13.cor_1_optimal_message_bound_pop_no_delta_arbitrary_analyzer
thm  PCQ DPTheory.Paper13.cor_2_d_eq_n_separation
thm  PCQ DPTheory.Paper13.cor_3_polylog_bit_separation
thm  PCQ DPTheory.Paper13.cor_4_selection_emp_at_D_eq_n_sq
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
def  PCQ DPTheory.Paper13.empMSEENN
thm  PCQ DPTheory.Paper13.empMSEENN_barycenter_le
def  PCQ DPTheory.Paper13.empMean
thm  PCQ DPTheory.Paper13.empMean_variance_eq
def  PCQ DPTheory.Paper13.estMSEAt
def  PCQ DPTheory.Paper13.estMSEAtENN
thm  PCQ DPTheory.Paper13.estMSEAtENN_barycenter_le
thm  PCQ DPTheory.Paper13.estMSEAtENN_pushforward
def  PCQ DPTheory.Paper13.exactEmpMeanDecoder
thm  PCQ DPTheory.Paper13.exists_finite_seed_realizing_kernel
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
thm  PCQ DPTheory.Paper13.negcontrol_delta_one_violates_emp_mse_bound
thm  PCQ DPTheory.Paper13.negcontrol_noiseless_identity_not_shuffleDP
def  PCQ DPTheory.Paper13.noiselessIdShuffleProtocol
thm  PCQ DPTheory.Paper13.noiselessIdShuffleProtocol.eq_1
def  PCQ DPTheory.Paper13.noiselessVecShuffleProtocol
thm  PQ  DPTheory.Paper13.noiselessVecShuffleProtocol._proof_1
thm  PCQ DPTheory.Paper13.noiselessVecShuffleProtocol.eq_1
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
thm  PCQ DPTheory.Paper13.paritySampleDist.eq_1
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
def  PCQ DPTheory.Paper13.pmfPiFintype
thm  PCQ DPTheory.Paper13.pmfPiFintype._proof_1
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
thm  PCQ DPTheory.Paper13.pmfReal_pmfPiFintype_apply
thm  PCQ DPTheory.Paper13.pmfReal_pushforwardPMF
thm  PCQ DPTheory.Paper13.pmfReal_sum_one
thm  PCQ DPTheory.Paper13.pmfReal_uniformFintypePMF
thm  PCQ DPTheory.Paper13.pmf_toMeasure_apply_finset
def  PCQ DPTheory.Paper13.popMSE
def  PCQ DPTheory.Paper13.popMSEENN
thm  PCQ DPTheory.Paper13.popMSEENN_barycenter_le
def  PCQ DPTheory.Paper13.popMean
thm  PCQ DPTheory.Paper13.popMean_eq_expectation
def  PCQ DPTheory.Paper13.posComp
thm  PCQ DPTheory.Paper13.pow_le_choose_nk_k
thm  PCQ DPTheory.Paper13.pow_self_mul_pow_self_le
thm  PCQ DPTheory.Paper13.probApproxDP_of_tvFin_close
thm  PCQ DPTheory.Paper13.prod_le_prod_nonneg
thm  PCQ DPTheory.Paper13.prop_1_selection_chi2
thm  PCQ DPTheory.Paper13.prop_1_unbiased_level1
def  PCQ DPTheory.Paper13.pushforwardPMF
thm  PCQ DPTheory.Paper13.pushforwardPMF._proof_1
def  PCQ DPTheory.Paper13.qaryRRPMF
thm  PCQ DPTheory.Paper13.qaryRRPMF._proof_1
thm  PCQ DPTheory.Paper13.qaryRRPMF._proof_2
thm  PCQ DPTheory.Paper13.qaryRRPMF.congr_simp
def  PCQ DPTheory.Paper13.qaryRRShuffleProtocol
thm  PQ  DPTheory.Paper13.qaryRRShuffleProtocol._proof_1
thm  PCQ DPTheory.Paper13.qaryRRShuffleProtocol.congr_simp
thm  PCQ DPTheory.Paper13.qaryRRShuffleProtocol.eq_1
thm  PCQ DPTheory.Paper13.qaryRR_truthful_hist_prob_ge
thm  PCQ DPTheory.Paper13.qaryRR_truthful_hist_prob_ge._proof_1
def  PCQ DPTheory.Paper13.redistributedDensity
thm  PCQ DPTheory.Paper13.rem_2_selection_boundary_ties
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
thm  PCQ DPTheory.Paper13.sqL2Dist.eq_1
thm  PCQ DPTheory.Paper13.sqL2Dist_barycenter_le_lintegral
thm  PCQ DPTheory.Paper13.star_eChar
thm  PCQ DPTheory.Paper13.stirling_factorial_upper_bound
def  PCQ DPTheory.Paper13.subMultisetPMF
thm  PCQ DPTheory.Paper13.subMultisetPMF._proof_1
thm  PCQ DPTheory.Paper13.subMultisetPMF.congr_simp
thm  PCQ DPTheory.Paper13.sum_eChar_mul
thm  PCQ DPTheory.Paper13.sum_pmfReal_pmfPiFintype_eval
thm  PCQ DPTheory.Paper13.sum_prod_eval
thm  PCQ DPTheory.Paper13.thm_1_biased_vector_mean_mse
thm  PCQ DPTheory.Paper13.thm_1_biased_vector_mean_mse_arbitrary_analyzer
thm  PCQ DPTheory.Paper13.thm_2_attribute_selection_dist
thm  PCQ DPTheory.Paper13.thm_2_attribute_selection_dist_kernel
thm  PCQ DPTheory.Paper13.thm_2_attribute_selection_emp
thm  PCQ DPTheory.Paper13.thm_2_attribute_selection_emp_kernel
thm  PCQ DPTheory.Paper13.thm_3_parity_learning
thm  PCQ DPTheory.Paper13.thm_3_parity_learning_kernel
thm  PCQ DPTheory.Paper13.thm_4_part1_domination_barrier
thm  PQ  DPTheory.Paper13.thm_4_part1_domination_barrier._proof_1
thm  PCQ DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3
thm  PCQ DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3._proof_2
thm  PCQ DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3._proof_4
thm  PCQ DPTheory.Paper13.thm_4_part2_ikos_privacy_on_n
thm  PCQ DPTheory.Paper13.thm_4_part2_ikos_privacy_on_n._proof_2
thm  PCQ DPTheory.Paper13.thm_4_part2_ikos_privacy_on_n._proof_4
thm  PCQ DPTheory.Paper13.thm_A1_sharpened_emp_mse
thm  PCQ DPTheory.Paper13.thm_A1_sharpened_emp_mse_arbitrary_analyzer
thm  PCQ DPTheory.Paper13.thm_A1_sharpened_emp_mse_logGamma
thm  PCQ DPTheory.Paper13.thm_A1_sharpened_pop_mse
thm  PCQ DPTheory.Paper13.thm_A1_sharpened_pop_mse_arbitrary_analyzer
thm  PCQ DPTheory.Paper13.thm_A1_sharpened_pop_mse_logGamma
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
thm  PCQ DPTheory.Paper13.witness_cor1_pop_no_delta_hypotheses_satisfiable
thm  PCQ DPTheory.Paper13.witness_ikos_failure_n3_k100
thm  -   DPTheory.Paper13.witness_ikos_failure_n3_k100._proof_1
thm  PCQ DPTheory.Paper13.witness_ikos_failure_n3_k100._proof_3
thm  PCQ DPTheory.Paper13.witness_ikos_simultaneous_gap
thm  PCQ DPTheory.Paper13.witness_ikos_simultaneous_gap._proof_2
thm  PCQ DPTheory.Paper13.witness_ikos_simultaneous_gap._proof_4
thm  -   DPTheory.Paper13.witness_ikos_simultaneous_gap._proof_5
thm  PCQ DPTheory.Paper13.witness_qaryRR_shuffleProtocol_isShuffleDP
thm  PCQ DPTheory.Paper13.witness_rr_1msg_shuffleProtocol_isShuffleDP
thm  PCQ DPTheory.Paper13.witness_thm1_hypotheses_satisfiable
thm  PCQ DPTheory.Paper13.witness_thm2_selection_dist_hypotheses_satisfiable
thm  PCQ DPTheory.Paper13.witness_thm3_parity_hypotheses_satisfiable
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
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_1_optimal_message_bound_emp_no_delta._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_1_optimal_message_bound_emp_no_delta._proof_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_1_optimal_message_bound_emp_no_delta._proof_1_3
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
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_4_selection_emp_at_D_eq_n_sq._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.cor_4_selection_emp_at_D_eq_n_sq._proof_1_2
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
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.negcontrol_delta_one_violates_emp_mse_bound._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.negcontrol_delta_one_violates_emp_mse_bound._proof_1_2
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.negcontrol_delta_one_violates_emp_mse_bound._simp_1_8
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
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_2_selection_boundary_ties._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_2_selection_boundary_ties._proof_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rem_2_selection_boundary_ties._proof_1_3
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
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rr_popMSE_le_five_div_n
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rr_popMSE_le_five_div_n._proof_1_1
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rr_popMSE_le_five_div_n._simp_1_10
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rr_popMSE_le_five_div_n._simp_1_11
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rr_popMSE_le_five_div_n._simp_1_12
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rr_popMSE_le_five_div_n._simp_1_13
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rr_popMSE_le_five_div_n._simp_1_14
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rr_popMSE_le_five_div_n._simp_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rr_popMSE_le_five_div_n._simp_1_4
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rr_popMSE_le_five_div_n._simp_1_5
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rr_popMSE_le_five_div_n._simp_1_6
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rr_popMSE_le_five_div_n._simp_1_7
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rr_popMSE_le_five_div_n._simp_1_8
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.rr_popMSE_le_five_div_n._simp_1_9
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
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_emp_mse_of_log_le
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_emp_mse_of_log_le._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_emp_mse_of_log_le._proof_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_emp_mse_of_log_le._proof_1_4
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_emp_mse_of_log_le._simp_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse_of_log_le
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse_of_log_le._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse_of_log_le._proof_1_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse_of_log_le._proof_1_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse_of_log_le._proof_1_4
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse_of_log_le._simp_1_10
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse_of_log_le._simp_1_11
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse_of_log_le._simp_1_12
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse_of_log_le._simp_1_13
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse_of_log_le._simp_1_5
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse_of_log_le._simp_1_6
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse_of_log_le._simp_1_7
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse_of_log_le._simp_1_8
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.thm_A1_sharpened_pop_mse_of_log_le._simp_1_9
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.tvFin_prod_le_sum._simp_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.walshChar_eq_if_parityBit._proof_1_1
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.walshChar_orthog._simp_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.witness_ikos_failure_n3_k100._proof_2
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.witness_ikos_simultaneous_gap._proof_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.witness_ikos_simultaneous_gap._proof_3
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.witness_qaryRR_shuffleProtocol_isShuffleDP._proof_1_6
def  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.witness_qaryRR_shuffleProtocol_isShuffleDP.match_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.witness_rr_1msg_shuffleProtocol_isShuffleDP._proof_1_5
def  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.witness_rr_1msg_shuffleProtocol_isShuffleDP.match_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.witness_thm1_hypotheses_satisfiable._proof_1_1
thm  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.witness_thm1_hypotheses_satisfiable._proof_1_2
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.witness_thm2_selection_dist_hypotheses_satisfiable._simp_1_3
def  -   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.witness_thm2_selection_dist_hypotheses_satisfiable.match_1_1
thm  P   _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.witness_thm3_parity_hypotheses_satisfiable._simp_1_3
thm  PQ  _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.witness_thm3_parity_hypotheses_satisfiable._simp_1_5
def  PCQ _private.DPTheory.Papers.Paper13_ShuffleDP.0.DPTheory.Paper13.witness_thm3_parity_hypotheses_satisfiable.match_1_1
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

